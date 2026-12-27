import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s34460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 270361) (lf 810731499300257808) (lf 270361) (lf 270361)) (node (lf 12249124497688531386436) (lf 9150566944242804670516) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 1062977062656868447) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268778629) (lf 3424633) (lf 10268778629) (lf 10268778629)) (node (lf 133603213631667) (lf 1117010363385823248) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512453668972421186) (lf 9298140910026889052236) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 107762072190996) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1116999920173121560) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 7896134288639582126104) (lf 16711622839) (lf 16711622839)) (node (lf 15101288653) (lf 1062926485121916940) (lf 15101288653) (lf 15101288653)) (node (lf 1153060609606975724) (lf 127556637229126) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 101715631349909) (lf 1116999922186387510) (lf 101715631349909) (lf 101715631349909)) (node (lf 12027736546106338197510) (lf 8265123215508996046876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852630117) (lf 16376127604) (lf 7852630117) (lf 7852630117)) (lf 3424537))) (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 30239724199943) (lf 927827290380009488) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906513101) (lf 8265069186607118663734) (lf 15906513101) (lf 15906513101)) (node (lf 202317522337872) (lf 127552476479496) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 13624270987) (lf 89620398407696) (lf 13624270987) (lf 13624270987)) (node (lf 7852204085) (lf 8264843990133075312664) (lf 7852204085) (lf 7852204085)) (node (lf 14161584277) (lf 9298276023513268551766) (lf 14161584277) (lf 14161584277)) (node (lf 66528440295513) (lf 101166210285606) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99516071190675) (lf 918820090991370268) (lf 99516071190675) (lf 99516071190675)) (node (lf 855786745484361882) (lf 918820090991198236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980222109) (lf 1004413777510744084) (lf 16980222109) (lf 16980222109)) (node (lf 2023615) (lf 129756465823826) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 112163609403468) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 918836583665713198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 1044940129259290680) (lf 16577798375) (lf 16577798375)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 1908921) (lf 918833285130780688) (lf 1908921) (lf 1908921)) (node (lf 131405666967751) (lf 9298122885732774887482) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 115458116829196) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758472325) (lf 117660831105040) (lf 13758472325) (lf 13758472325)) (node (lf 65424767508503) (lf 7527082313574408159256) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 882780300131205128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185273) (lf 129753781469226) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 102265520603182) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 900819991501651996) (lf 1564859) (lf 1564859)) (node (lf 17248821457) (lf 14966636582) (lf 17248821457) (lf 17248821457)) (node (lf 3293443) (lf 8707773031077955321912) (lf 3293443) (lf 3293443))) (node (node (lf 10537361549) (lf 1008918479804039244) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 1008923970718318638) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 122608834773062) (lf 136904835899593) (lf 136904835899593)) (lf 3473719))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 117661166649360) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223437) (lf 1008926176720978010) (lf 6510223437) (lf 6510223437)) (node (lf 16980549875) (lf 8707754992490189996044) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361898505) (lf 109962102767640) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 8264979098121896673304) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510616) (lf 666609717040283660) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846315707) (lf 12348751928) (lf 16846315707) (lf 16846315707))) (node (node (lf 7896026202252887867526) (lf 1008913530995081268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1459221259480481796) (lf 1117002669220626460) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876163) (lf 14966931530) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 936859779073704010) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 1117010368419266646) (lf 1826977) (lf 1826977)) (node (lf 8634058124478226456770) (lf 9150422829054728552500) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 122609505861712) (lf 16040943819) (lf 16040943819)) (lf 3195205)))) (node (node (node (node (lf 548869) (lf 3408207) (lf 548869) (lf 548869)) (node (lf 794657) (lf 918817891967762448) (lf 794657) (lf 794657)) (node (lf 14027432139) (lf 9298276004821570879540) (lf 14027432139) (lf 14027432139)) (node (lf 909419) (lf 81372987424776) (lf 909419) (lf 909419))) (node (node (lf 900803497552822404) (lf 3219847) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061901273753084066) (lf 1117015860944044048) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698602707) (lf 8265105228598277226574) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 115458653700116) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 107212853067804) (lf 12013756563) (lf 12013756563)) (node (lf 136901614280857) (lf 8265105198911463276568) (lf 136901614280857) (lf 136901614280857)) (node (lf 1794205) (lf 14966489108) (lf 1794205) (lf 1794205)) (node (lf 1720442135784570974) (lf 115462277578826) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 828750302635278484) (lf 109964250529850) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 127007486189767) (lf 837768490630152238) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443580645) (lf 909818390569893926) (lf 16443580645) (lf 16443580645)) (lf 3490077))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1134992876326060048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758931085) (lf 9298276005921082507318) (lf 13758931085) (lf 13758931085)) (node (lf 7852679219) (lf 7674674271766769500168) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 13086605328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 819738698689396760) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007189) (lf 9298276029010826690656) (lf 2007189) (lf 2007189)) (node (lf 66528306077753) (lf 115459861659686) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147925139) (lf 963877533110681628) (lf 12147925139) (lf 12147925139)) (node (lf 9224227823600260169882) (lf 1116978477548290076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 945837291984273428) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 129757942218856) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 123158725419104) (lf 12550627475) (lf 12550627475)) (node (lf 128107132035271) (lf 112163608428590) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 909834883244310596) (lf 16040911015) (lf 16040911015)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1135006070465789968) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 927853686846767180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 134149814779916) (lf 2007157) (lf 2007157))) (node (node (lf 1140973579) (lf 136350381572112) (lf 1140973579) (lf 1140973579)) (node (lf 11437512781245968695318) (lf 9150395792063801491480) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1108007568553951430) (lf 936823495659749384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 108863597101106) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838675991) (lf 113262784528430) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 9297978754052024352796) (lf 565315) (lf 565315)) (node (lf 876645) (lf 14966734898) (lf 876645) (lf 876645)) (node (lf 3416479) (lf 9002947957855609290808) (lf 3416479) (lf 3416479))) (node (node (lf 10537312397) (lf 963883583041880142) (lf 10537312397) (lf 10537312397)) (node (lf 99740291233317385855918146) (lf 1135030259721961518) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117020816129425608) (lf 936859779543466058) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309881))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 1360147563759845390) (lf 138551887888400) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12396644407632502292496) (lf 1135030264822464608) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980582645) (lf 8707773006888699510796) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035389081661512728588) (lf 918817891968114712) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825655833) (lf 927851484602286104) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844703002698) (lf 882782499154460684) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9298289549712696230074) (lf 108864805060676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48929945346057) (lf 1135006073083625524) (lf 48929945346057) (lf 48929945346057)) (node (lf 112713432342661) (lf 8043699236229295472668) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 14094426194) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 1044949469739286608) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 1008926176385433690) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 963880283500363828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 115455096979538) (lf 15772246187) (lf 15772246187)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 123156108116120) (lf 1008889885857349648) (lf 123156108116120) (lf 123156108116120)) (node (lf 130305886871749) (lf 918844287360794678) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 97865662087176) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 1482805) (lf 6641530511643681980440) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 9150593980134220103758) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 134150351650836) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 3959840811) (lf 9150566928849641881624) (lf 3959840811) (lf 3959840811)) (node (lf 2072801) (lf 801722103908155412) (lf 2072801) (lf 2072801)) (node (lf 2105567) (lf 134153975529546) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 963872585778118714) (lf 1269787) (lf 1269787)) (node (lf 127007083520135) (lf 1116991671687872558) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 1044926379995160614) (lf 16443547845) (lf 16443547845)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 13422149648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1135017069743407162) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 81373255860236) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559941) (lf 107214597963792) (lf 15944059559941) (lf 15944059559941)) (node (lf 134152768102578) (lf 927825091356901400) (lf 134152768102578) (lf 134152768102578)) (node (lf 48934106587207) (lf 666607518017028104) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466164280) (lf 134151559610406) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857181) (lf 900818891990007836) (lf 3959857181) (lf 3959857181)) (node (lf 1827035) (lf 122605479329812) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 8707691956389057855526) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 138551887888419) (lf 14698373275) (lf 14698373275)) (node (lf 114912455598217) (lf 136352864600110) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 945863680263340100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506479))) (node (node (node (lf 1543577607) (lf 3342691) (lf 1543577607) (lf 1543577607)) (node (lf 12550758539) (lf 1135007169977434128) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 1117004871196672076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 8707691942095406694412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154239499) (lf 734172511369134104) (lf 3154239499) (lf 3154239499)) (node (lf 100617327796375) (lf 7527091320773662916632) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 105012487979016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 11946098738) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 136352529055790) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 8264979100320919928860) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 13154902084) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 7674755369545411149892) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1117005970372755534) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 7527091336166825705524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 122609103208522) (lf 7315742763) (lf 7315742763)) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 3178869) (lf 13745036271621) (lf 13745036271621)) (node (lf 92487031319405306755432466) (lf 1117004865827602448) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008921229322191048) (lf 8265069198701746569292) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712114357) (lf 9002947933666353479692) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422724115) (lf 963877532842246168) (lf 3422724115) (lf 3422724115)) (node (lf 8120639541) (lf 1117002668952191000) (lf 8120639541) (lf 8120639541)) (node (lf 14698569931) (lf 1004413776973873164) (lf 14698569931) (lf 14698569931)) (node (lf 1711436586065756268) (lf 13154058308) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 48932092846101) (lf 109963377926198) (lf 48932092846101) (lf 48932092846101)) (node (lf 15369609413) (lf 7896134290838605381660) (lf 15369609413) (lf 15369609413)) (node (lf 1925283) (lf 778328) (lf 1925283) (lf 1925283)) (lf 3522833)) (node (node (lf 1564815) (lf 1117015863829921888) (lf 1564815) (lf 1564815)) (node (lf 44535388921869) (lf 8265060178308352278580) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1098993770618060882) (lf 7315693645) (lf 7315693645)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 810733698323546128) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 1135017069474971702) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726417) (lf 111059801817096) (lf 7315726417) (lf 7315726417))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 3557187605) (lf 7526974227183351070744) (lf 3557187605) (lf 3557187605)) (node (lf 1728709) (lf 9150566962934502342742) (lf 1728709) (lf 1728709)) (node (lf 16577650871) (lf 8560226080294565445652) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836929063844724740) (lf 878304192388087836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 67623924949035) (lf 810733698323693596) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980385949) (lf 1004410478975811604) (lf 16980385949) (lf 16980385949)) (node (lf 2056415) (lf 129756331606096) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489772093634) (lf 1008906378532012078) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 891813887665029176) (lf 7047274535) (lf 7047274535)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 138546786975760) (lf 12416508041) (lf 12416508041)) (node (lf 100949364644900102929432590) (lf 9298077849736501100602) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 107761535320076) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474035109892) (lf 112163272884240) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1499191) (lf 1134990677302951960) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 14966390792) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775554745) (lf 111062083518506) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 10537312389) (lf 10537312389)) (node (lf 1024053) (lf 8043591149838238384156) (lf 1024053) (lf 1024053)) (node (lf 1585320401457315920) (lf 1062972117538930708) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227907) (lf 7674728341350577111096) (lf 3227907) (lf 3227907))) (node (node (lf 1946329101) (lf 927853686511222860) (lf 1946329101) (lf 1946329101)) (node (lf 936859236700815496) (lf 1135019264605519918) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621361843598311524) (lf 909835982755938374) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 1400973) (lf 1008908577555300368) (lf 1400973) (lf 1400973)) (node (lf 44535523155985) (lf 1117005970708299854) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724936103172250566708) (lf 7748515293456293724172) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301985295) (lf 819744752580083736) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 9150404799263056248856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1044909887320743944) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 108863999754296) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 878304193998700596) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 927851484870721564) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 13288333382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 936856480538820676) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 981902379597906006) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 900822192135553076) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 1099000918181838922) (lf 16040960235) (lf 16040960235)) (lf 3506497))) (node (node (node (lf 1188963496839159812) (lf 3309941) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 102816485367955) (lf 1117005965339246608) (lf 102816485367955) (lf 102816485367955)) (node (lf 123159329734856) (lf 8265105227498765598796) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 91269397528596) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570256915) (lf 1008889885857701912) (lf 5570256915) (lf 5570256915)) (node (lf 12416639157) (lf 8043699234030272217112) (lf 12416639157) (lf 12416639157)) (node (lf 16846119067) (lf 76972190007308) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719085) (lf 111063962566726) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210760) (lf 963870386754863158) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 8043744272225569259548) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 15571083368) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 2214830097) (lf 1135043456478969976) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162629) (lf 8265069185507607035956) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484331) (lf 129749620613208) (lf 16980484331) (lf 16980484331)) (lf 3195211))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 6509830169) (lf 819738698689216528) (lf 6509830169) (lf 6509830169)) (node (lf 12249124497688531386380) (lf 9298140896832749518900) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484301) (lf 1099005865245966440) (lf 16980484301) (lf 16980484301))) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 133602945163411) (lf 1135024762163740688) (lf 133602945163411) (lf 133602945163411)) (node (lf 12470404365078690807826) (lf 9150593979034708475980) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896951) (lf 108861583835156) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 1134996726496591896) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 8265069170114444247064) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101288605) (lf 1099000914021089292) (lf 15101288605) (lf 15101288605)) (node (lf 1007727) (lf 129755660517446) (lf 1007727) (lf 1007727))) (node (node (lf 101715094446217) (lf 1135007172595253302) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736550504384708614) (lf 9298167905236374257692) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 16375513183) (lf 7315693637) (lf 7315693637)) (lf 3244315))) (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 963856087935844368) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432077) (lf 9150512902146787754038) (lf 14027432077) (lf 14027432077)) (node (lf 202317388120144) (lf 129751499767816) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 11476885643) (lf 107212584452112) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 9150287705672744402968) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400341) (lf 9150593986731289870426) (lf 16443400341) (lf 16443400341)) (node (lf 66528440295481) (lf 107763280150566) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876947) (lf 918841536836894748) (lf 10268876947) (lf 10268876947)) (node (lf 1126004372998078634) (lf 927827290380156956) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135030266031079580) (lf 936830092729516052) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 1958111) (lf 15570108504) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 113263121031246) (lf 10537361547) (lf 10537361547)) (node (lf 114912455614661) (lf 1008908577555300398) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1044936275599810616) (lf 15638257863) (lf 15638257863)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 1908873) (lf 963869282075574288) (lf 1908873) (lf 1908873)) (node (lf 114912858267791) (lf 9150566947541339553850) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 9395961868) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758603405) (lf 119859854393360) (lf 13758603405) (lf 13758603405)) (node (lf 30239992635415) (lf 7600869289869380583448) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 1004410478170505224) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 134151828045866) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910035) (lf 13423108142) (lf 1677910035) (lf 1677910035)) (node (lf 1564855) (lf 7527091322972686172188) (lf 1564855) (lf 1564855)) (node (lf 15101206689) (lf 12819185706) (lf 15101206689) (lf 15101206689)) (node (lf 3318163) (lf 936849883469054008) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 1117004870861127756) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081294923) (lf 1117010363385823278) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 1044943972181205062) (lf 16712016101) (lf 16712016101)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 119860189937680) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 1117012567778066522) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576181) (lf 7674755338759085572108) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44531361882121) (lf 109964250251288) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 9150422813661565763608) (lf 3825655861) (lf 3825655861)) (node (lf 1549304248956297240) (lf 12818939916) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846250203) (lf 127555697705016) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253401) (lf 1116991671687872547) (lf 1253401) (lf 1253401)) (node (lf 11953940561512599404548) (lf 1135017067730141212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 13960208464) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 8707800062571324244042) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 1135024764781297750) (lf 1269911) (lf 1269911)) (node (lf 8043708269824413548682) (lf 9297996781644673400884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 1062963868517261392) (lf 16040943787) (lf 16040943787)) (lf 3227973)))) (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 10805813401) (lf 927825091356721168) (lf 10805813401) (lf 10805813401)) (node (lf 130306155323595) (lf 900822192269770806) (lf 130306155323595) (lf 130306155323595)) (node (lf 909415) (lf 7674512142180183867400) (lf 909415) (lf 909415))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 1135030259721961488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9150548944137946316878) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 9932832788) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 810733698323603484) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 9150548914451132366872) (lf 16711622809) (lf 16711622809)) (node (lf 14698520733) (lf 747678908379611156) (lf 14698520733) (lf 14698520733)) (node (lf 2105595) (lf 13556711498) (lf 2105595) (lf 2105595))) (node (node (lf 828746454143238280) (lf 918836589504331834) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 113812943986823) (lf 109963242799150) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241477) (lf 936839988334166054) (lf 15638241477) (lf 15638241477)) (lf 3359007))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 12282290311) (lf 98959536537616) (lf 12282290311) (lf 12282290311)) (node (lf 130305886822541) (lf 918844287629230138) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896979) (lf 936823495189987336) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155085) (lf 98966985670672) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 837753097467314200) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443285653) (lf 1564767) (lf 16443285653) (lf 16443285653)) (node (lf 66528305946681) (lf 11140792358) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86321931657349) (lf 981891931620196380) (lf 86321931657349) (lf 86321931657349)) (node (lf 483381) (lf 1134992876326207516) (lf 483381) (lf 483381)) (node (lf 778327) (lf 1004418175557320724) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 134155988795496) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 123158725681248) (lf 14698111123) (lf 14698111123)) (node (lf 114912455614601) (lf 113263120072750) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1004413780731969604) (lf 16577781959) (lf 16577781959)) (lf 3359023))) (node (node (node (lf 882786900221427845) (lf 3195235) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994520702000933650442) (lf 109963377033232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8191291231262545068174) (lf 963882483865796684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867123) (lf 7231952416195958210572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973575) (lf 136352529055760) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 9297969744653746339864) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 945860934235734024) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 111062620389426) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691175955) (lf 117660831105070) (lf 3691175955) (lf 3691175955)) (node (lf 581699) (lf 900822190524940316) (lf 581699) (lf 581699)) (node (lf 942181) (lf 12819300408) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 1098979471933505592) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 981897981551394894) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99739700883462732043010058) (lf 1135043453861691438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 1004417079669555274) (lf 1925227) (lf 1925227)) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 927853678659469328) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1135043458961997944) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104933028021) (lf 936825694213242892) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035389081661512728584) (lf 918841536568459288) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8120639543) (lf 963880281621315608) (lf 8120639543) (lf 8120639543)) (node (lf 12765570287405265141786) (lf 1004410478438940684) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2072701) (lf 111063828348996) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 1135006070465912884) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369576645) (lf 8265060165114212745244) (lf 15369576645) (lf 15369576645)) (node (lf 1892515) (lf 14093639762) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 1062963868517204048) (lf 3440913) (lf 3440913))) (node (node (lf 1237135) (lf 1117012567442522202) (lf 1237135) (lf 1237135)) (node (lf 1679437) (lf 1008916279774150708) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 122609640079442) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1116976278524854288) (lf 319523) (lf 319523)) (node (lf 112713566560397) (lf 963880283634581558) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 101164197019656) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 3825639475) (lf 6715317487938654404632) (lf 3825639475) (lf 3825639475)) (node (lf 16309182611) (lf 9298167932724164952142) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 7674674278363839266836) (lf 16577880247) (lf 16577880247))) (node (node (lf 29138736029715) (lf 819744752848519196) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959775259) (lf 9150593950447406153752) (lf 3959775259) (lf 3959775259)) (node (lf 1843357) (lf 1004400583371014164) (lf 1843357) (lf 1843357)) (node (lf 2105535) (lf 115462680232016) (lf 2105535) (lf 2105535))) (node (node (lf 1946378259) (lf 963877535123947578) (lf 1946378259) (lf 1946378259)) (node (lf 127008023109831) (lf 1135006070465789998) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008067021611204) (lf 1062940778773078054) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3522847))) (node (node (node (lf 872488965) (lf 3473755) (lf 872488965) (lf 872488965)) (node (lf 1515687) (lf 112155286683664) (lf 1515687) (lf 1515687)) (node (lf 44535523139655) (lf 7896125300132025040954) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 91268860657676) (lf 7718199347) (lf 7718199347))) (node (node (lf 42332338626565) (lf 102265520603152) (lf 42332338626565) (lf 42332338626565)) (node (lf 1098979476296319124) (lf 963853888912736280) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426915254355) (lf 1004384089891045384) (lf 65426915254355) (lf 65426915254355)) (node (lf 13872496543863466033208) (lf 97867943788586) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268876933) (lf 1116982328255512604) (lf 10268876933) (lf 10268876933)) (node (lf 8389091381) (lf 7527082315773431414812) (lf 8389091381) (lf 8389091381)) (node (lf 1827031) (lf 1044940126843371540) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 891803991590617126) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 138551888207996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595131529) (lf 138551887888430) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 107758515585092) (lf 1908841) (lf 1908841)) (lf 3522863))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 15772115115) (lf 109963645501456) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 1135019269706186828) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250681396) (lf 7305793435686459179020) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301723147) (lf 878287699444989976) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 7600878297068635340824) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769431) (lf 74773166751752) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 127555295051826) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 138549404860462) (lf 12282175639) (lf 12282175639)) (node (lf 1630403) (lf 9150422815860589019164) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 13154115652) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 7748542345840383574084) (lf 3227913) (lf 3227913))) (node (node (lf 778267) (lf 1135020366734786638) (lf 778267) (lf 778267)) (node (lf 120410416455883) (lf 8264961099116549947444) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960491) (lf 1044946171204460618) (lf 7449960491) (lf 7449960491)) (lf 3408193))) (node (node (node (lf 9739988966106397196292) (lf 3195253) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816619602099) (lf 1135019264605519888) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912791199944) (lf 9150512914241415659596) (lf 114912791199944) (lf 114912791199944)) (node (lf 16980549861) (lf 8707809035685718540300) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 981891931351760920) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 1135017067461705752) (lf 66524279119897) (lf 66524279119897)) (node (lf 14698569883) (lf 1004417075508805644) (lf 14698569883) (lf 14698569883)) (node (lf 139105067245805) (lf 127556503011396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48930482233353) (lf 109964250497078) (lf 48930482233353) (lf 48930482233353)) (node (lf 13758931077) (lf 8043708243428550230044) (lf 13758931077) (lf 13758931077)) (node (lf 1990851) (lf 1826904) (lf 1990851) (lf 1990851)) (lf 3391763)) (node (node (lf 8191210140627507527822) (lf 1117015865977405536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 9150503893848021368884) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501005) (lf 1099000918718709842) (lf 8389501005) (lf 8389501005)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 837755296490422288) (lf 1400995) (lf 1400995)) (node (lf 14027432133) (lf 7896125297933001785398) (lf 14027432133) (lf 14027432133)) (node (lf 1657385143260479568) (lf 114358336749576) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 7852171315) (lf 7600761203478323494936) (lf 7852171315) (lf 7852171315)) (node (lf 2007251) (lf 9298140915524447191126) (lf 2007251) (lf 2007251)) (node (lf 9150697582724241866934) (lf 9002947938064399990804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931262867980292) (lf 109964250284060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 67623924883483) (lf 819740897712652316) (lf 67623924883483) (lf 67623924883483)) (node (lf 2072781) (lf 891794096455729172) (lf 2072781) (lf 2072781)) (node (lf 2056383) (lf 134154378182736) (lf 2056383) (lf 2056383))) (node (node (lf 6107127827) (lf 1008913531397734458) (lf 6107127827) (lf 6107127827)) (node (lf 7896134315035445444742) (lf 1116992771199516718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798631) (lf 936849883938816056) (lf 7986798631) (lf 7986798631)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 15637880999) (lf 819754091852234768) (lf 15637880999) (lf 15637880999)) (node (lf 114912858300615) (lf 8265069188806141919290) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662515) (lf 108861046964236) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 113260637044752) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796967) (lf 6715425574329711493144) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 747672311309844488) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283625) (lf 114360618450986) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147990677) (lf 98966985670702) (lf 12147990677) (lf 12147990677)) (node (lf 1024029) (lf 8264952078723155656732) (lf 1024029) (lf 1024029)) (node (lf 1585320401457315872) (lf 1098983322371915796) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3252619) (lf 882806687940509752) (lf 3252619) (lf 3252619))) (node (node (lf 10477894764999764770828) (lf 963882483530252364) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1044945627757707400) (lf 1008919572671741998) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 1004417079401119814) (lf 136904835915977) (lf 136904835915977)) (lf 3326259))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 1941675) (lf 1135009369000722448) (lf 1941675) (lf 1941675)) (node (lf 6510223439) (lf 1008923977697722454) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028083) (lf 882782498684698636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 878301993096364056) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 9297978751853001097240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248956297302) (lf 1062954524547579912) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599019) (lf 111063023042616) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 109964250480692) (lf 12282159239) (lf 12282159239)) (node (lf 1459221259950268482) (lf 963880281889751068) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1892581) (lf 14966898758) (lf 1892581) (lf 1892581)) (node (lf 3522827) (lf 8707800059272789360708) (lf 3522827) (lf 3522827))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 7527109350565335220276) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 945870277333106768) (lf 16846266603) (lf 16846266603)) (lf 3522881))) (node (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 133603213615283) (lf 1135020364117164048) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 9150548943038434689100) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 93468420816916) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570453523) (lf 1008913529116033048) (lf 5570453523) (lf 5570453523)) (node (lf 101717107974297) (lf 8265060162915189489688) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 122604942458892) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050869) (lf 114362497499206) (lf 17249050869) (lf 17249050869))) (node (node (lf 84122774184073) (lf 1008906383028650038) (lf 84122774184073) (lf 84122774184073)) (node (lf 47834057990151) (lf 8265105201110486532124) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 15839256684) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 270365) (lf 1135043458626453624) (lf 270365) (lf 270365)) (node (lf 44535388872717) (lf 9298086853637220974644) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 129757338239064) (lf 15906726093) (lf 15906726093)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 270353) (lf 837753097467133968) (lf 270353) (lf 270353)) (node (lf 12249124497688531337228) (lf 9150593965840568942644) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1135037413930598604) (lf 1099008066416705644) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13490004101) (lf 3539321) (lf 13490004101) (lf 13490004101)) (node (lf 133603213598867) (lf 1008926169741606928) (lf 133603213598867) (lf 133603213598867)) (node (lf 12470512451469747699730) (lf 9298167931624653324364) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798679) (lf 111060607123476) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 1135014318682636312) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 9150512885654113337368) (lf 12416622745) (lf 12416622745)) (node (lf 1794253) (lf 12819005460) (lf 1794253) (lf 1794253)) (node (lf 1007711) (lf 134153707094086) (lf 1007711) (lf 1007711))) (node (node (lf 6789122479188201341064) (lf 1135014320695902262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 98531217821735768159698950) (lf 9298275991627431346204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 16376389748) (lf 7852564549) (lf 7852564549)) (lf 3391773))) (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1008892084880637968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323533) (lf 8265123229802647207990) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 134149546344456) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 89620666875920) (lf 13624369291) (lf 13624369291)) (node (lf 7852171285) (lf 9297861658262689251352) (lf 7852171285) (lf 7852171285)) (node (lf 2007237) (lf 9298167939321234718810) (lf 2007237) (lf 2007237)) (node (lf 66528440164409) (lf 108862791794726) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 99516339626131) (lf 927848736091652124) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078618) (lf 963856087935991836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1004417076045676564) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 15838576728) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 117661167542358) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147973) (lf 1116994970222805038) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1062950674377728056) (lf 15638257831) (lf 15638257831)) (lf 3260715))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 15637880969) (lf 1008905279020367888) (lf 15637880969) (lf 15637880969)) (node (lf 131405532717255) (lf 9298167921729048674362) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 127552744914956) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095354028164) (lf 123156241842192) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633258023) (lf 7896017195049270280216) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 891787499385962504) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360888) (lf 101167015591986) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677910023) (lf 13423370286) (lf 1677910023) (lf 1677910023)) (node (lf 21475295264) (lf 8264961085922410414108) (lf 21475295264) (lf 21475295264)) (node (lf 1153045214564843680) (lf 14966669354) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326211) (lf 8560226100085774745656) (lf 3326211) (lf 3326211))) (node (node (lf 10805813397) (lf 1135019267223158860) (lf 10805813397) (lf 10805813397)) (node (lf 58829979639883) (lf 1135024762163740718) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241481) (lf 1062958370959122502) (lf 15638241481) (lf 15638241481)) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 1360147563759878182) (lf 123158724870160) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 5436448785) (lf 1135026966287581274) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 7748542315054057996300) (lf 16443662517) (lf 16443662517))) (node (node (lf 82209907356971112272592904) (lf 918817891967852568) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772813337) (lf 9297996766251510611992) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 9396019212) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 129754720993336) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 1116991671687995444) (lf 13745439023113) (lf 13745439023113)) (node (lf 13758963909) (lf 7600977378459460927516) (lf 13758963909) (lf 13758963909)) (node (lf 1925351) (lf 13959422032) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 8707809069770579001418) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 8634004080183119200394) (lf 918844287226576948) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 1062972121565462608) (lf 16846250187) (lf 16846250187)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3490127) (lf 155655) (lf 155655)) (node (lf 15100813469) (lf 963853888912556048) (lf 15100813469) (lf 15100813469)) (node (lf 114912724082829) (lf 7527109351664846848054) (lf 114912724082829) (lf 114912724082829)) (node (lf 909391) (lf 91268592222216) (lf 909391) (lf 909391))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 1135043453861691408) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134419) (lf 8265123242996786741326) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 127553281785876) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 810737553593761820) (lf 14161436819) (lf 14161436819)) (node (lf 1116994424628740248) (lf 9298122867041077215256) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16980336797) (lf 1004393986301149204) (lf 16980336797) (lf 16980336797)) (node (lf 2105591) (lf 127556905664586) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635278472) (lf 918841538850160698) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 127008023060679) (lf 918833285130780718) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1004417077253636134) (lf 16443613413) (lf 16443613413)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 100059182383120) (lf 15503646887) (lf 15503646887)) (node (lf 15906480269) (lf 1008916280176803898) (lf 15906480269) (lf 15906480269)) (node (lf 7986896947) (lf 8560226073697495678984) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944059559947) (lf 107214463729680) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025301) (lf 109961363701784) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154513055892) (lf 630578720997998600) (lf 134154513055892) (lf 134154513055892)) (node (lf 66527500640313) (lf 127554489745446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339658901) (lf 1008892084880695324) (lf 99516339658901) (lf 99516339658901)) (node (lf 483357) (lf 6715425576528734748700) (lf 483357) (lf 483357)) (node (lf 778319) (lf 105013293285396) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 134156257230956) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627467) (lf 136352864952440) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147913) (lf 117661166649390) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 936856481008582724) (lf 16577781927) (lf 16577781927)) (lf 3440943))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 1008906378532012048) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 981896882375311436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867061) (lf 7453313345080875483148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 138549404860432) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 6863008534118911098904) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 945830694914506760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 114361155321906) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838921751) (lf 119859854393390) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 7527109337371195686940) (lf 614467) (lf 614467)) (node (lf 827459) (lf 12348809272) (lf 827459) (lf 827459)) (node (lf 3383707) (lf 7453376426261984362564) (lf 3383707) (lf 3383707))) (node (node (lf 270363) (lf 1008919577168183374) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 6863008549512073887796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255283307) (lf 945866978798223434) (lf 8255283307) (lf 8255283307)) (lf 3326269))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 963882476215304208) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085573321) (lf 7896134317226884448332) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114405) (lf 8560226075896518934540) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035389081661512712200) (lf 927848735823216664) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524279136281) (lf 981894680130830360) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696389844703002650) (lf 909832137485139980) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615733) (lf 114362363281476) (lf 8389615733) (lf 8389615733))) (node (node (lf 31337759285257) (lf 1135014320561684532) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490495621) (lf 9150503880653881835548) (lf 13490495621) (lf 13490495621)) (node (lf 1990891) (lf 14966997074) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1098992666073038928) (lf 3457297) (lf 3457297))) (node (node (lf 1564823) (lf 1135026963804553306) (lf 1564823) (lf 1564823)) (node (lf 44535388921925) (lf 1135017069340753972) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1044950569250971730) (lf 1941613) (lf 1941613)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 1134990677302771728) (lf 352291) (lf 352291)) (node (lf 15906480331) (lf 1008916279908368438) (lf 15906480331) (lf 15906480331)) (node (lf 16040911055) (lf 107761266884616) (lf 16040911055) (lf 16040911055))) (node (node (lf 80396297311661228071944203) (lf 3408255) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339638579221) (lf 6862891440528599253016) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 9298276019115222040654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 828743701202665492) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 878301993364799516) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8254873643) (lf 9298167903037351002136) (lf 8254873643) (lf 8254873643)) (node (lf 16980385997) (lf 828743701672427540) (lf 16980385997) (lf 16980385997)) (node (lf 2056439) (lf 13959364688) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 981886984287633466) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 837769590141796398) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 1004417078058942514) (lf 1892455) (lf 1892455)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 123151745138704) (lf 1368201) (lf 1368201)) (node (lf 43435743043599) (lf 8265060181606887161914) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 97865930522636) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143965709) (lf 13423108112) (lf 42333143965709) (lf 42333143965709)) (node (lf 134152566751380) (lf 1008889885857529880) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106587159) (lf 12818907144) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543862660726840) (lf 101166478721066) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12147957909) (lf 1116999920441557020) (lf 12147957909) (lf 12147957909)) (node (lf 8389091357) (lf 7600869292068403839004) (lf 8389091357) (lf 8389091357)) (node (lf 1827023) (lf 1044916484390510612) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 828760193877082162) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 138551887888451) (lf 1286173) (lf 1286173)) (node (lf 128107132035209) (lf 1008918473160097838) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032807) (lf 1044942872669577284) (lf 8121032807) (lf 8121032807)) (lf 3162419))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 918836583665713168) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412365) (lf 963883583377424462) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724918087124272316468) (lf 7453367388276404027404) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154239495) (lf 107212584632344) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418967) (lf 8043600154838469885976) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348761) (lf 122604674023432) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255332443) (lf 134152364916786) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429659287) (lf 138551552344110) (lf 14429659287) (lf 14429659287)) (node (lf 1663171) (lf 9297996768450533867548) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 14966882372) (lf 876611) (lf 876611)) (node (lf 3260681) (lf 909834882774548548) (lf 3260681) (lf 3260681))) (node (node (lf 188431) (lf 1135020368882270286) (lf 188431) (lf 188431)) (node (lf 129206509478091) (lf 9150404814656219037748) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255266859) (lf 1062960575552520266) (lf 8255266859) (lf 8255266859)) (lf 3440961))) (node (node (node (lf 1188959098322862084) (lf 3228021) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100617462112403) (lf 963883575726948368) (lf 100617462112403) (lf 100617462112403)) (node (lf 123159329751244) (lf 9298086866831360507980) (lf 123159329751244) (lf 123159329751244)) (node (lf 139104664461493) (lf 1062926485121859596) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570224147) (lf 1008889885857439768) (lf 5570224147) (lf 5570224147)) (node (lf 8120639513) (lf 7600977376260437671960) (lf 8120639513) (lf 8120639513)) (node (lf 16846119115) (lf 945832893937762316) (lf 16846119115) (lf 16846119115)) (node (lf 16980599029) (lf 129755526299716) (lf 16980599029) (lf 16980599029))) (node (node (lf 48932092846089) (lf 918841538581725238) (lf 48932092846089) (lf 48932092846089)) (node (lf 15369543813) (lf 8265069172313467502620) (lf 15369543813) (lf 15369543813)) (node (lf 1990819) (lf 15570821224) (lf 1990819) (lf 1990819)) (lf 3178773)) (node (node (lf 1318945) (lf 1135030262339436640) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 9298077846437966217268) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 127556167467096) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 109961631989776) (lf 1466531) (lf 1466531)) (node (lf 130306155323589) (lf 9150503894947532996662) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522370664) (lf 115457848393736) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 13624254603) (lf 107214463729699) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 7895909108658213191704) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728661) (lf 9150593984532266614870) (lf 1728661) (lf 1728661)) (node (lf 2039929) (lf 1062930883168370708) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331460) (lf 918820090991108124) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 102816351084699) (lf 837755296490569756) (lf 102816351084699) (lf 102816351084699)) (node (lf 1679517) (lf 1004411578487455764) (lf 1679517) (lf 1679517)) (node (lf 2023663) (lf 14093582418) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 1116999922454822970) (lf 6107389979) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 1135007169977434158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 945857083193573432) (lf 6912794663) (lf 6912794663)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 15637733513) (lf 837768490630152208) (lf 15637733513) (lf 15637733513)) (node (lf 131405666967755) (lf 9298086856935755857978) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 111060070252556) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472331) (lf 113262784528400) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 6862999526919656341528) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 860285394489851912) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956283577) (lf 11409227818) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147925125) (lf 107214463729710) (lf 12147925125) (lf 12147925125)) (node (lf 8389042205) (lf 9150395794262824747036) (lf 8389042205) (lf 8389042205)) (node (lf 1585320401457250336) (lf 1099000914557960212) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260675) (lf 8707746009480191049784) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 981896882039767116) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044949476249747592) (lf 1117005965339246638) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016103) (lf 945864779774967878) (lf 16712016103) (lf 16712016103)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 1941645) (lf 112163608428560) (lf 1941645) (lf 1941645)) (node (lf 53331750412305) (lf 1117010368754810966) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114419) (lf 8707745985290935238668) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706439) (lf 878304192119652376) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 900822190256504856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346977304) (lf 1062924286098661384) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980598971) (lf 114361557975096) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 918841538447507508) (lf 14429642887) (lf 14429642887)) (node (lf 1459208065340948484) (lf 981894680399265820) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1925349) (lf 13557555274) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 8707809066472044118084) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 1008923977362178134) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 7896044232040197341236) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726091) (lf 1004418179583852624) (lf 15906726091) (lf 15906726091)) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (node (lf 133602810945683) (lf 981902372551442448) (lf 133602810945683) (lf 133602810945683)) (node (lf 50033618214931) (lf 9298122895628379537484) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 97866467393556) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 1116976278524944408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136901614297269) (lf 9150503878454858579992) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 1044912086343999500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050861) (lf 115462009143366) (lf 17249050861) (lf 17249050861))) (node (node (lf 101715094462613) (lf 1008913531129298998) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027736550504854511682) (lf 9150548916650155622428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852597349) (lf 15838576735) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 6509830173) (lf 702645106632753168) (lf 6509830173) (lf 6509830173)) (node (lf 59928820162573) (lf 8265105214304626065460) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 134153237332056) (lf 139104127590605) (lf 139104127590605)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 286725) (lf 286725)) (node (lf 6509830161) (lf 109961363521552) (lf 6509830161) (lf 6509830161)) (node (lf 114912724082885) (lf 9298167918430513791028) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 76974940848136) (lf 1957999) (lf 1957999))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 6863008549520194945170) (lf 1135026961187029008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512453668770955282) (lf 9298276018015710412876) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 114359142055956) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 89620667023388) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 9298086838244058185752) (lf 16711622837) (lf 16711622837)) (node (lf 2072795) (lf 9932890132) (lf 2072795) (lf 2072795)) (node (lf 974959) (lf 114362765934666) (lf 974959) (lf 974959))) (node (node (lf 720660063086346376) (lf 109963646361658) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 118211393167559) (lf 819754091852234798) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906709733) (lf 882796792805621798) (lf 15906709733) (lf 15906709733)) (lf 3473693))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1116978477548142608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480325) (lf 9150593966940080570422) (lf 15906480325) (lf 15906480325)) (node (lf 7852679251) (lf 747672310840082440) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 107212852920336) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 810731499300438040) (lf 101716973740181) (lf 101716973740181)) (node (lf 1613973) (lf 9298276025712291807322) (lf 1613973) (lf 1613973)) (node (lf 66528306077785) (lf 114360350015526) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312403) (lf 963859940924637212) (lf 10537312403) (lf 10537312403)) (node (lf 1126004372998013082) (lf 1008892084880785436) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 945860935041040404) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 16375513176) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 119860190797914) (lf 14698127515) (lf 14698127515)) (node (lf 110514274869385) (lf 1135009369000722478) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1098983324787834936) (lf 16040911047) (lf 16040911047)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 127555698213000) (lf 1116991671687872528) (lf 127555698213000) (lf 127555698213000)) (node (lf 113813078204559) (lf 9298276008120105762874) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 129751768203276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 123158389325840) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 8264952076524132401176) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 909801897895477256) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 107764085456946) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691192343) (lf 112163272884270) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 9150404801462079504412) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 12819251250) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8707800052675719594040) (lf 3350935) (lf 3350935))) (node (node (lf 10805813389) (lf 1135019269370642508) (lf 10805813389) (lf 10805813389)) (node (lf 50033081278475) (lf 1117015860944044078) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016073) (lf 1099000917913403462) (lf 16712016073) (lf 16712016073)) (lf 3178809))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (node (lf 1360147563759878158) (lf 136352864600080) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 6510223377) (lf 1117015866312949856) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028069) (lf 909804096448970764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389073414974177288) (lf 918823944382414872) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136309) (lf 918844285347528728) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694811) (lf 14966423564) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846119099) (lf 134152767569976) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759301641) (lf 1135006070465789987) (lf 31337759301641) (lf 31337759301641)) (node (lf 125907840344261) (lf 7896125283639350624284) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 14966980688) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1062960569982320714) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 1008926174237950042) (lf 1564827) (lf 1564827)) (node (lf 8634058123378647646346) (lf 927851486481334324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 1099000918584492112) (lf 16846250155) (lf 16846250155)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3539279) (lf 155659) (lf 155659)) (node (lf 15100813465) (lf 981868287690473488) (lf 15100813465) (lf 15100813465)) (node (lf 13758980293) (lf 9150422830154240180278) (lf 13758980293) (lf 13758980293)) (node (lf 909359) (lf 93467615510536) (lf 909359) (lf 909359))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 702645107840745496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309248211) (lf 9298140911126400680014) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 129752305074196) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 810733699330375708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 8265123213309972791320) (lf 1531963) (lf 1531963)) (node (lf 1843405) (lf 1004396185324437524) (lf 1843405) (lf 1843405)) (node (lf 2105583) (lf 129755928952906) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635262088) (lf 927843788759089210) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 118210990497927) (lf 1008905279020367918) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 945847187588923430) (lf 15906676933) (lf 15906676933)) (lf 3473695))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 102258474074128) (lf 15503515783) (lf 15503515783)) (node (lf 8707800064226900869260) (lf 1117002671233892410) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8255332435) (lf 9002947931467330224136) (lf 8255332435) (lf 8255332435))) (node (node (lf 42332338626571) (lf 100066497314832) (lf 42332338626571) (lf 42332338626571)) (node (lf 101167217918100) (lf 918817891967942680) (lf 101167217918100) (lf 101167217918100)) (node (lf 1761367) (lf 860268901815189512) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 129753513033766) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10537345173) (lf 1008895937198424092) (lf 10537345173) (lf 10537345173)) (node (lf 1024059) (lf 6862999529118679597084) (lf 1024059) (lf 1024059)) (node (lf 1843423) (lf 81370236518420) (lf 1843423) (lf 1843423)) (node (lf 141304157634784) (lf 7231952430489609371686) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14698111115) (lf 136352865214584) (lf 14698111115) (lf 14698111115)) (node (lf 128107132035269) (lf 123158724870190) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1004417079266902084) (lf 15503777959) (lf 15503777959)) (lf 3457327))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380117200906) (lf 1116992771199516688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 1008918480139583564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250681444) (lf 7674674273965792755724) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 138551552344080) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 900819991233216536) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 1004418174752014344) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 115460666966066) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 123158389325870) (lf 10268893331) (lf 10268893331)) (node (lf 680003) (lf 7896044218846057807900) (lf 680003) (lf 680003)) (node (lf 876647) (lf 14966784056) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 8707755023276515573828) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 1008919579315667022) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 900819993112264756) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 111057050468426) (lf 7315742795) (lf 7315742795)) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 13745036271623) (lf 13745036271623)) (node (lf 92487031301390908245950482) (lf 1008918473160097808) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556937) (lf 8043708269816829296716) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205941) (lf 8707800028486463782924) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1204243) (lf 963859940656201752) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 1008916277895102488) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844702937114) (lf 909804096918732812) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389566573) (lf 115461874925636) (lf 8389566573) (lf 8389566573))) (node (node (lf 48929945329673) (lf 837769597188259894) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907571875973) (lf 9298077833243826683932) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 1564760) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 9003056057440805912656) (lf 3490065) (lf 3490065))) (node (node (lf 1826967) (lf 1135026965952036954) (lf 1826967) (lf 1826967)) (node (lf 59928820162635) (lf 7896125296833490157620) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501035) (lf 1062964968028889170) (lf 8389501035) (lf 8389501035)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 85764994203664) (lf 417827) (lf 417827)) (node (lf 13758980237) (lf 1117002670965456950) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877774) (lf 108860778528776) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 900805697581842456) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056095482002) (lf 8265123247394833252438) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 936830092259754004) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331474) (lf 837759151358033948) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 32439015923739) (lf 9298275989428408090648) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101173917) (lf 882786897200971796) (lf 15101173917) (lf 15101173917)) (node (lf 2056431) (lf 127557308317776) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 127007486173319) (lf 109963377033262) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 1004418177570586674) (lf 7047274567) (lf 7047274567)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 1908903) (lf 136347495284752) (lf 1908903) (lf 1908903)) (node (lf 100949364644900102929465358) (lf 9150503897146556252218) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 101164465455116) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797105876965343236) (lf 13423370256) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134152768102548) (lf 1116976278525034520) (lf 134152768102548) (lf 134152768102548)) (node (lf 48934106488855) (lf 9127583752) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554793) (lf 107763548586026) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99516339626117) (lf 1134996726765027356) (lf 99516339626117) (lf 99516339626117)) (node (lf 434205) (lf 7896017197248293535772) (lf 434205) (lf 434205)) (node (lf 1843297) (lf 1062930883168428052) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 7453367412465659838520) (lf 3219847) (lf 3219847))) (node (node (lf 1946378253) (lf 138551888470140) (lf 1946378253) (lf 1946378253)) (node (lf 1044949476249747652) (lf 1117004865827602478) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032805) (lf 1062957271447494724) (lf 8121032805) (lf 8121032805)) (lf 3227955))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 963872580610506768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465229) (lf 1008919579651211342) (lf 5436465229) (lf 5436465229)) (node (lf 13724936101522781798452) (lf 7674728317161321299980) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301723143) (lf 878300893584719896) (lf 5301723143) (lf 5301723143)) (node (lf 7010591510958326464662) (lf 8264961083723387158552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 1044940126038065160) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 107764488110136) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 837768497676632116) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 918844285615964188) (lf 1728707) (lf 1728707)) (node (lf 876579) (lf 13289119814) (lf 876579) (lf 876579)) (node (lf 3293449) (lf 8707773037675025088580) (lf 3293449) (lf 3293449))) (node (node (lf 10551960966120767406094) (lf 981902377450422358) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 113813212455051) (lf 9297978767246163886132) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 1062960569982378058) (lf 7181262891) (lf 7181262891)) (lf 3473729))) (node (node (node (lf 1188963496369373188) (lf 3277173) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 133602945179827) (lf 1008919572671741968) (lf 133602945179827) (lf 133602945179827)) (node (lf 123159329751240) (lf 8043744298613848326220) (lf 123159329751240) (lf 123159329751240)) (node (lf 16980549813) (lf 9003056020057410568204) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422773267) (lf 1008895936929988632) (lf 3422773267) (lf 3422773267)) (node (lf 11511308765289750364184) (lf 7896125281440327368728) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14698504347) (lf 1004418175020449804) (lf 14698504347) (lf 14698504347)) (node (lf 16980599021) (lf 134153572876356) (lf 16980599021) (lf 16980599021))) (node (node (lf 84628054252200188107210772) (lf 927841589735833654) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8412634141899923931268) (lf 9150512887853136592924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 15570108511) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195157)) (node (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710733) (lf 7896134304032744914996) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 127550328922200) (lf 139104127639757) (lf 139104127639757)) (lf 3162443)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 918820090991050768) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 9298077847537477845046) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370640) (lf 9127526408) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11476787339) (lf 13423370275) (lf 11476787339) (lf 11476787339)) (node (lf 3825639445) (lf 8043483061248158040088) (lf 3825639445) (lf 3825639445)) (node (lf 16443400389) (lf 9298167937122211463254) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393817) (lf 97867675353126) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86321931657363) (lf 918823944650850332) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109995) (lf 109961632137244) (lf 138001260109995) (lf 138001260109995)) (node (lf 2072733) (lf 909808494965243924) (lf 2072733) (lf 2072733)) (node (lf 2023647) (lf 127557442535506) (lf 2023647) (lf 2023647))) (node (node (lf 85232590957988797898440714) (lf 1135009371618508858) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8486466154191170060422) (lf 109963645501486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 105015709204536) (lf 16040927463) (lf 16040927463)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 1515657) (lf 109963242799120) (lf 1515657) (lf 1515657)) (node (lf 114912858300559) (lf 8265105217603160948794) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 114358605185036) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 117658683621392) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508519) (lf 900818891721572376) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 828737104602660872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238713) (lf 127554758180906) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6641530511650192507012) (lf 107214597963822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1423205655862738972) (lf 9297969746852769595420) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 12986944728738332016672) (lf 12819152934) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3285391) (lf 7674755362948341383224) (lf 3285391) (lf 3285391))) (node (node (lf 10537361557) (lf 1008918477656555596) (lf 10537361557) (lf 10537361557)) (node (lf 1044949476249731208) (lf 1135020364117164078) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 108858027212870) (lf 15638257865) (lf 15638257865)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 15839084684) (lf 113263120072720) (lf 15839084684) (lf 15839084684)) (node (lf 5436465169) (lf 1135024767264325718) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320629) (lf 7453376395475658784780) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113259295359110) (lf 109961363611672) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653868811560468630) (lf 7527109335172172431384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498008) (lf 1098983321566609416) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846315739) (lf 115461069619256) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 963877534721294388) (lf 14429905047) (lf 14429905047)) (node (lf 11953940561512599404548) (lf 1008916278163537948) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 13556768842) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 8707773038774536716358) (lf 3195149) (lf 3195149))) (node (node (lf 1564833) (lf 1117010366271782998) (lf 1564833) (lf 1564833)) (node (lf 129207314768011) (lf 8264979113515059462196) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 114355585351760) (lf 15906726059) (lf 15906726059)) (lf 3178821))) (node (node (node (lf 13490004103) (lf 3408249) (lf 13490004103) (lf 13490004103)) (node (lf 102816619585683) (lf 1008923970718318608) (lf 102816619585683) (lf 102816619585683)) (node (lf 63228026183699) (lf 8265123241897275113548) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 101165002326036) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1116982327987077144) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 9298077831044803428376) (lf 12416639129) (lf 12416639129)) (node (lf 1843419) (lf 1062954524816015372) (lf 1843419) (lf 1843419)) (node (lf 16980549869) (lf 13288276038) (lf 16980549869) (lf 16980549869))) (node (node (lf 88520954912905) (lf 1116992774085738550) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027664488512300269574) (lf 9298122869240100470812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258181) (lf 15839518828) (lf 7047258181) (lf 7047258181)) (lf 3375385)) (node (node (lf 2214797329) (lf 83565970915344) (lf 2214797329) (lf 2214797329)) (node (lf 59928551661581) (lf 9298122882434240004148) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484325) (lf 134155384815704) (lf 16980484325) (lf 16980484325)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p34460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c1048fd10a7a3f4e3ec8843908a210a7e8c20906893f3e29883410dce1c9a7e6c04906ed3f2e322810d05153ede2ac8fb70be93f2614e80f102353f1e2ce805707051d4644487508d9b00fc06246c98d9a1c34364477f903e224c3bf4fc3808a3f060e480c49f7b1ccc3ef435b86920d6a7dcc6ef0be93ede42d888710910d8e1a483629f5b082c0c44f8986be17d43f1885d90f621724a1c6ef0cad1cfe39f88770cad219e34c815f05b5205e04c88168fef1fdc44387de902f007c00b8097011205fc0bd81f28fdb161401e83628f3f190c373828c8f3b03cc08d47978d32057c2664795869e189c07984868ef3218c3bc478783ae20c4446878c8e771fdc443875c8e6f1adc35d87268ba7011c1bb45458a5e1512113c355044d09361268181027d093607f81f302fa04fa113c5e9014e0f92112c6e50645001e00380050f3903fe08080ff03e500260048fb5044a097401a84a71d1d08967da80371f8503862dc824d0f29002611280cd01c201c40678035006200240028fb5044e174c1a889431d0e107c3cf8259017639ec7de87a10f461cdc39d87970fda205c3c38fb71cf23a0c10c8069074616bc0178377073e164424684af1d223a2431384848f3f00d412c8e7b10ce3ef43cf8e829287089c25385d28f3f1e7c7db486787462c7a113c943006210a411388671f723eb47c44f75837a070c05d81f301fe3dd2113c03106a2089c43383771f823c5c1d28efa9f833eb41d18f009f1308dc7534943806e3bb477989431f113dd610c80c5005e06f47ba4943806e00d4740806d0062089c7748353075209044a18b1f155a070c05d8f8f03193e2611b8ea29eeb070c7ba4ec1843a0aac7c447498012000c3a4479d8c5209ba226c53508991d1e3a3879c844f002400380010b3a089c1c088038f361fce41c87f28fff224c43247eb910e1fda3cfc24b0f411cce39987ea8f0f001c0008599044d1d0e3f5824d910e214a112c0cd01c2033c0e881cf006e00cc01a80310012001c00181b51f6a3f041128fc7018a026c04e879f1d82175c12687a70e861ffc1e681bb080a1e1c43588029f8f10ac20f8f189d830974787479f84ba3b02328c25d1e4908961128fb508523f02112cfb5036a00c4062809b003e19447e08351044a03340708071019e00d47e38e871cf639e47de879f0f421ccc39b88270fda3edc74183a30b5e0e7c23c84af0a6e13747454eb98ba2173c75c4fc7894e3f027e2c8870f3d3f067da80371f823f0e12e8ef49f8303343288fb50ba700dc01a8e810ba63ef43cf873310a621c47e084a91ded3f062bd86ef1d7e1a9c7784fbf84961fe27dec007000617441264fbb82aa07ca40cc73f10313ede00480011f63165c1c04f9b8b72215639b88549d7f16e42a8864e8ca3038475f86509d87162c7d64ebf9f6a00d401888671f723eb42538e8690cf00d42c58fb68ca3089401b8ea3046e3bca125c7370fd908960da80cd01c200dc01a8031000e0004112824b0b32089c3ca873310a63ed42e98651083e031404d8e7b04ba3b042bd84ab0b72107c062809b1d861a9c75e47498b9e0f32125c03700623ed412585d30b163eb4328c2591d75174e12c8eb68497096475f4225819a03840e881cf006600d40038003000208942cc82270f2e1cdc3d0824d0ba2174c30f88670e921e140dd4225819a038406780370062002400380030002092c7da82251f7219441a88fad04ba3c642e8824d0f421e9c39b87430f2e1ffc113859d1df60e941bb83eb08263e6a328c037006a001c00180011d8e3bb4740825d1dea1744126879f0f421ccc39b88710f2e089c2a385510b2a167477483a90b921a7419b833b0ca22e2c1558ef6844b00dc01a8007000600042af85630af23ee42c585871f623b1c7408ef502061744377824d0f3e1e84399873710e21e5c1128227057215441458f8d05223b5c17586509f7300dc01a8ef31f6f129c7464fb5806e00cc01a8e31094e38e27d9c5f51f5f1fdc443885a9f5322243cb424b819a03840678007000600047d482270f2e1cdc3d0831104953ea601b80350062001c00280030002153c2a8859d049a1e843d187a70e6e1cec3a187970f6e1ffc11282bb1f520c44138829b1f5e3ec47d98fad1d0e12ac78d4fad86a20ebc7d64fb384823b5a7d8c5890b163bda7d7cef31d1a12ac7954fad883e0dda7d4c037006600c400480031f5238e471f8e451c763eb41a883a90ba20ddc1f58407079a38f27cdc3cd1f353eb67d48e391c7e391471d8e4706a20ea420e83769f571d0c3ff4fa99c72162c7224fa7910e1e527d2c795110e1f1a7d1c85d0e7621d432b4fa18f6e3e7e43d87a29f3b16642dc4f9b9e0e107c7754f9981da3e5e4208f9590d61db27c9c15902ba00ba7c8c15b02ae00ba7c7c151029e00ba3a6c0cd01d51d2e30784610a520334103853d107621043a6874b105e1db443484ef01d20fdc30f4f8d854e040c1454ad985e20b8c1778ad89f170e7c23583a09f13040c31d828a9f0f2bf464184d518f53e1610c80250ad208c27c1c2190ace0a041184f819dba0a4c7664f7f8e261c2c12883269ef73dec15082931da93df6389870b034a0c927bdcee705363b127bccc4f08ce29727bbc0611eeb01940f94f7385fe054c0c5435d86920d727b8cf711ee600cc7184f739c123dc601a80391c0d) (ReplayFast.packedGroup 6 0x414e421886ca0a3201c3b347718ee21882827c8190fc9411e1fa8eeca07307ac0c64fff9fe63fa67cb80ea9fc71f9c3c14fdd805e3f6609181889f931d1441d4fb180b2016c0f94f998e821e0a7c5c4671f323fca7c4c1d710913dd6074861f0ee31dc44374f638b0a40e275fc49d0f2d2b26105904691370e1c26748998da221a244bc0cf01d52256431861e91270434322828c8edb0d043b64891808a3dd2141c343050522361a48f88911715f475f488983fa3f72443c0351fd1220e22d8f6290f70ffc7ff4877806e2b221afc34906bd21ae1a48fe290d314a47ec484586963ec241cc03d1f91093e10a824e87a30d341e84835840a1d3229ec5270a790df61a5837c87070d2c1c14229842608a21e6c34d079909c610b82708fbb0d4c7c54485869e12121bfc34b06fd0e061a58380870b0d2c1c24481869e1202241c34f090513ae29484ea89df14a427744378a5a10da274c52909d11d6e3ee875a812b1f7404a47db8fba1f6a3e2c7dd0f891ece3ee87b28ee31f743b841d7908a075a3c4c8450f1120164228804901b211440647cf908a20d23b7c8450edd004e3e780128f9b1f3c3e647658f9e1d923acc7cf0eb11eee3e787ba8e8320e43a0476390721d8a40dc8391035218e4358868901721ac40547af90d61eba410c883104103f644680fc90a322344454831911a20c2400c88d10011e4644987908e8b224c3a2482f912620ba40fc893103d201e44988068f7b224c3de484f90c621da415c86310551f2e43187ca833f21ec0cf47fb90f61fea3b0c87b0ec120a6444882890232224408478f910e1e3a398c8870e61204e44388128e13226c384484b912a1c22424c8990e111e4e44b87088f2322443844559909615623c7c8490ab11e2e42885588f07213c2ac41d78f22075a3b9c78f03ad1d6e3c981d68e8b1e2c0eb419f8f06067a07ec77301f902563ad809480271d1400947418e82004a39ec73d00251ce639c80128e6b1cd400947318e62004a276c52909d912fe29584be897b14ac25e44c18a56130221cc52d08710f2e1a683ca879f0d341e743c9869a0f22243c34f090d14e62938538a09b082429d5029868240a2800c5332001407610d901ca02f0d0480b4ff3840e3fca7fcc5d71ff13f861aa8fe09fcf19147f34fd786aa3f5a3f6c3490fd91e7e10e879e9cc70d547314fc786963f1a7e6c3511f99174e1a885d2844b0d0411244518a6a11421bbc35106ed0fa61aa83e887c70d541f143e186aa0f827c6c21d1f19112e29a844a889314d4224444f8a6a113a16cc34305b10b761a182dc85bf0d0c16f432986820ca2191c34106450c861a08320846308641184287843a0a1a145c21d0515125e1ab8496873f0d4c1cf44d18a661342267c533099d133629984cc85af0d0c16b42db86860b6a147c21d051d0a2610e8288851b087414642578436095a1d0c35307410e761a9839c87330d4c1cc439b86a60e6a1f2c35507c90f9e1aa83e6899314cc26444cb8a66132a27ec53109f940b61a9902ca0570c0c81547978a661e5a7e5c21d1f95219e1a188669d87011c761504b8b1219ea824c177107e1e064418780a08f04bc0c3478d8f1a075a822c03d06c1410e08d9041909a0d8281fc0f3204940f62b3867a9047211441147bf91061efa81dc1a5039540e632a903786c21f9c43c503581e24092819c77b10f140c6107818ca05f017403483baa05b01a42d783a08db3087436e86d9051d0d861a48360a0570d0c347815305b514ee293853a94d711845354f7f835a3dfa80fc155203d40a636e83228a7f149c29f50278686054c16b488191062202812c349007a04644268360a0470d5c1a884aca043068c05d81caa03f14cc34a838d099d40761aa85e90aed0c961a08324a03707640f181848f531f3c3d445ad8b5a16a4393426f842e09ba80cc20b0309405e36e8324a02b2db41968c36a027165c02a85b900ee1ffe42c875790721d5a3d5c7ff0f5540460668268864f0d04193500f86821b74193500d8afe16e2270c4b109c1402e10a808d049d40261df83bb08820e82803c3bf1f160eea802c4d709aa319a564c57f06c12aee56c8abb05d20bd45ea4abb95b22b241758abaa0071c5438586caa00305542664fff80760d7a7fec1d903c6061a7fdc3410c6e18ec1914ff9842a024c12747e790721f9a7fbc1d903c606323bdc8390ef521363f4877d8f9e1df23d1c5650ace1ba23b6c467040e149c30780cd061e20ec420889310d61e2c3d588910eda21a47fa826901d203ac30f862104921664029808d006617442bd824f0f4e1e8c41c887b0e8221343cc80130ab208a40a5868303ae1c240c886cf064d3fd630780cd04cd3fce29384670a793dd606180bb1eea01840174ff186920fe41afc58306bd3ee62c08fb89fdf1ed43ba4fed8db61ca43934feb86a614d429983a09fd305bc08c47b5910e1ed20c7cef50b023bda0c5c18b03b6063a7f3c10d092d3f963a887e09fc700dc1af4283805e3e4414182da9fc302741f14a6b88ce116c5354fdf91261eaa7eec5270a7a06ec41e8785911a1e127edc15503193d8e293860d08723d6e3108f518ffe201a36dc6db0db215da737c5e10c2d398e04e83e49caf398c7ad8e571ea1398e73183f507e639ba731cf6307fe398a7ecc19709dd395e1fb83f31cad3f5e04e83e69fab)) (q (ReplayFast.packedGroup 6 0x133c6ab8d9f0e261c843618c5d096212646b4410b999631e40858af69a6708dc69f4d2d8ef6046a693c5d70799307657e82e91839337e148828899a300d46824ccb895e3e1c26984d715f532f62b283e4995f34fc6fe8377046a45e41d784a722f6349c6578cd719a232f42528cde997b165c2be86a70b72214c42b8813109e34b465e915d199612c40798627090934b62be829d1c05349e6fe8377046a45e41d784a700aa12948ba8d331a5a34ec2cb857d0d4e16e44298733070612c424c8d26a2eb35bc6ba803502de45d46c04d9f8466367a8bfc48522fb20643f8517b9a7e369c6ab51799b4e08dc1de517789ae136453f4a819502284c26a8a88a2eb15f43539012a2e70a1c6a351718a5a03640eb50fb85d6280a6fec343002a0124021836d046216946828dfd1969380e314915e9bfb07b438981df0e4212940c386c31aea35bc6c0816f0d4e2bc26fad0fb18ae11645324da7868636862d780690461367e6cf8da11bfa1aa46fa4da18d5a1aac7014d9f9b3e36843538da6a2df17747eb516d811245ae00f80c4a2d305d403b51678b2e0df28b2c4f11fad458e02f839ea2c3023c05c515f8d4e19528aec3410686456e0868645051d45662ee8604a2af0ecc8aac04306ed454e21180c4a2a318ec144514f865a2f8a8a6c08d0171402e2e8900a965f2cbc1978b3ea2971a7418651498b2e01541c151478e261c8436551458b2e40328a1c7e706c1450631980fb090944fe0b88118a27b2f3c1748abea277183c30f44bf89ae12fa89cc6d30f2143560ee81e521a944de19c832f17b144d63ed870894bf297c62b845f14c9297e233845b14bd429e32190a6a26716442e950c18b6643041dd513183c613f2855c0d9215544be0aa8186839b210c3e7853d039a13ba896c053006e01dc7f2835ca2571ca433486c6a2531cb43635063a0c60d12893c72d0a8a143c2395097840e117484b44bf829219fc25f512584d6192415a512389b2135465051219f2200bc13a82daa23f09e4192511d8d020bb43584c5988b6316288dcaef2233401462d51178c1a1e4288ac15f09a1444e8888c5d09b22baa888c4d309aa2bc2887c1a10395042e26c8f86820f042c08381f2a21b1244291510b89a62a72884c4890991441e094802ea20b04ec0e54c1b828e052460d5103a2062a2422a8a78a207118c22c8c90a2030d040d281f2a17306941934f839f0642e287fd0ff08ce117c64850ff9512116c53c506d81b641b2866c14d219943f614890d31ef52fce5f98362a1f711542318a5ea1ef43dc544846114e143e60d29016a1ef119c2328c82a1eb0b8c52750f3840a3fd47ef90f18fa20d12877c1f9016a430a85ac791216943b605a81f921d7118c85850e9819e07e422e90b0a1cf053434381d70f860b22872c123026600ba85bd0b701d1438e2c6867aa1c3014c11450df88c214f286ec0410111436e0ab82d6a1b3202c42050d785ae1a4c14650d58186072a869c103050d43460af84cea19f033c0668bbca19b1a1c16450cb907614f27eecfdd031a062c0998f8e9fbb01ec0408f8f1fb94326010813ea18f1d6c40750c5829a1a1c7c450c180da03aa828d05101d5310e36986d1188522564208703112942a642a8558a13f12243cb509b84961d7a7ddc0b70eca1fa2602c24f00a61d043d34bf38b72291e42a87e08a1b291c7dd8bf30a1a11842898c049f7714745234c098dca3006129832697c30d048544bd5864e036412490a497231e043ea8344948f2e44523850d17aa2fcc231909a97ab143428a846718092e468628c08967b1f3c0cb86d103ae12d4276496582a606223a5c2512181166e1c383b68a4314f47cb90988a1b2cf4523859b0a422fcc28c8c050a1a3fcc600883b1fbe1d2c5f081a51f76403a3a5c6d7033a1d2c5c84963906220f22cdcc09167a427c602851717e6140c60086d10a5217cc523820512ca258c5c880cd0c1e430c30f80b3015e21b4432886f0ede3f7c3c887db106a09a433e859b068a014c10f82e1057e2f5411482dd0f3605043a0819b0e89425e06780e8967b4314604909717e62cf484dc51118092cf6523909b1679425e8628c09167a2e4428a8c05148e25944b1832d212e2f82862c33b1679430e2f9909ca18309fc01750bf8c7e1a6a85ec8430a7942ee0d081a3005d42e6168828aa16f3e543b950b590ca187a859c20b025e0622858c0e91f2a21047f948618bea1d94430509f948e2e444b289631fe61db484f50af8d221c9a856c3c32157184421b50a98dc20c94853c63f0e4d42963088266a14700ec05c50a18dca0c9a84fc32f17c14276066860f1ee9426e05a81f91fe621047ca80e9019a2e4284cc0cd01d1425e3b68ff29f7709247fa8b90825714cc7dd411f8256047c017509586ca0efa849c80d10914246097818aa0af415c30f508f9fbe1d9a846c1eb0309422e36b83c309dd42267c882dca10f036421c50858dce13f2841c15305b54176306905ca1030114062507fa0b2187a83ec365085d41ee0ee81eb030d41e60a982dca0ef05240bc50758b461122839c60d086d41c62d7839ea0df1b44277482d8efa20b2836c3d7015141ae1c3844aa0d30e1c22790678e3a133a832c1fd0a79418e3b787d8a0c31cc43ba8118a0bf3f4c29e505d819e10da82dc8630c4141663ed886ea0af414c29f50558a7a) (q (ReplayFast.packedGroup 6 0x35ec7fc8d5d1f0a139427884871ad121d66a3811110ea0ad23ddc41722c91e2e13887bb0f1534b63598c0d910a2f8e3ed834490eb45e414880f10fc6350c188803d04e21eec43a91748fc7380c69f91851aba35ec2e583f30b061f8a43ac7e9103a121424384e51a5a0d7c1f583f907e6358c6ae8fe1087635bc2588d568f0710ec04e84f107c51c6e5a1832d181909be6a3842b0576338c38d854b0b0616146bd8d8105261e0c17a826f09523412137c0f1007a04647f7826e8f0734fc6a1831106820d0c5e68671181d1c6e6a3871b1a0a0a4c2548d810f06217e24e8d688f0718a421582bb01f609bc3da88710caa1aac6b7471b9a8e10ac15d80f1007a0a5438d8d69235a04643ba87b504de18a424d8d808e370a5401e80f108560aec319826f22861ee22a6c341068615346a88ce30e360a443c18d81055618ec682828f1be20064013825d1a0a09646a1803d1af617443f183eb2082046c0da80c48fc700f41b187e90fc61df442e811b067617d23c1cce31a5a45746b4854d19c61c6c1488d510f0637f46828943007a40da3c1cd2d0ada46146a1855f0ace45746b486270ba2217c00286ef22861e0a42fc56d230a350c2e8855f0ace45746b4862705221bbc32b878310ea206c42e84871f7213941f58be28e3745741a08343050e434c14480ef0c761c6a3c1c3490856084c42f88790f0617d4327859d0b320fe434e8d571aea358c8d2c3a90b912f8e1f98fd71ab91c6e6c08d691aa2341438d8be31a5b09746bd471b8e361c4c12e870097c700f41a082a50dde250c5f18879065a34b22a6c54d0b0a35422a6d15d06820d0c6a88d810c760a3c14482ab01de35a4682803d0afe160c2a5854d0856084c1a083430c764694147828900420a446ba8ce31af6352c69f8d43235e1dd44098485090e12bc2728f851aba024c398805300ae32d46ab85a3075a0e7a8d7c119235b05c46b751ab8ace157c2e4516d807e45b26f8c0ef1be146a62958484a34f161c2e451a586820d0c31d82a90511250e3138942a3430bac17a8aa8a30b0d048c2518d884611e28c0c019004202228b7c019004e03127c2c41922dd34fe1a085df230934ce2cb805500ea117c1c0462d8d5a16e2215cd3f046a10ac8c68cb50066338a215cf8508564634699862d1aea466c6a8841f0c32358a215d18d0c5a34fc8c0842b046a466a8c0d18d1a7e338c0199180a31b18b48c691a1234a10ae6a8842b1af546868d08d7b234b34cc6ba918d1aa218b430c841b1ac546868d0825b1a85468e3ae87eb079946868c68d330c5a0fac69f8da71aea355c6a88ce3083a10440468d631aba10cc2eb83cd0ff2092c422805523011d8e3d3876322994636699918d1ae9467e0dc914ca31b15fc31683eb1a7e369c1b187e110aa08cc6ab8d4b231a45128cec0f3023118b669f82370c59466e01b8cb4a33315b412b4df181e60d041a1915d051e18ec6f8519781e203cc8cacd4722ba35a28c9c03706c23f9403a51918e661f7c1b04caf8e7e1fc2316ccaf0c5a46266ba857f1aa118b6657862d1a7d460e2b286049f0f0adc6fe82b09f0b08d469f4dfd86820d0c42cc103051d1eae89d87ab202118b66fe862d1aa221646ba4e638bba398a42ccda71aae165c1a483431f0e32d402e82390462352c2ad85652312214c42c87330fce0d84000803b19c6460c6ae8f85007a34127c2c34300ba08c42b38f8504320d040208129005e0a3c6a382170136350c2eb878f231f18a48c5c4a91b0146268a286a91b0219dc3024f878b2e01541a488770fbe1ccc1c187e110aa1fa43ac8037228a01dc26b8d6e9bfb3e1c3898721231646248c786cb1aa207b40ef82391bfa061a8c7cf871aa2462c6d3918f047237f465a8d051ade0eec0b78abea31f3e1c8c5914723130d0c8c48abb061a352a8c4cf870a1a35446ba91891a8e058c81a8d051bfa352c8c6c6ad1add462e6ba8d81231614343538d6ea3171c4c39082330d8945ee02a8076a29715b433d4f879aa20a448c48d471f0e0a6c6c04fe382c6452a7c3c2912312351c1498d4b1bfa0a646824dfd9ade369c6ab8239196a015401b8d750b2e0d843ef84a30e6635a425883828c5b35448bd8da71bfa355c6bd8d750c5208d465a8cab0b2e085c1a4862d1aba380c6a185d11f0e1e0a6fed17b1aea369c6ab8d471af645742cb834906820d0c6b486271bfa08c42b28567051e009c08182571a0a350c01e82150ba23f8c1b04dfd86920d041a1804d003e008402e828f196a15b443b82570fbe350c10a8dfca2f70d041a1917b1a8e462c010828f0c7636028c5d18b1a8e35441a083430462159c147810301de0a446c08d05055240946a5816d2301462e6a3918986820d0c8c3c289050e159c0108230a2f745ec6ba51858136095a8c1c5650b2a398c2188380a2f745ec8c0c235196945ee6d38d811aae35446558d7b0c5a45ec6ae462d806e165c02a834b042e0fcc2e783630fbe1fa43f087330f1e1d64316517b8b2e0d2c10b8e031a8617447c3878322f318cc8bac49b1ad142a62b282309f0f00dc8a14e03868234ee2f480a704ad18b642a8845070618cc318862d00ee16e430684bf10462122657ccaf06d634ea6fec597069637f269dcd3f195e162c2c88d3b1add37f6399878f108a175c2e8843107ca37526cfd0a90b7134ee6d3872103da) (ReplayFast.packedGroup 6 0x71c062524980ce0e6a923c5d90b0e15da922c5a70739490e03181f2a48308ac16e523f9d160a647684ccba14e0a32478c20102ed23be47788f10aed2bde0fd8205040227f24f8c69d199631e426c8af693bf277c26a89f0a47b0cac1968b3aa4770cac1968b36a473184c2bb52378e2e113291ac0cd08ce42c2919c0cf08be183421c5231814a13dc1f3522f8e521b0a916c6710d91444630691b6a1970bac1748b129bd7211c3ed8fd09a670a746a444bb894a12ea66ac8130909333e2589140897712ec90548dfa41e4032317c2a9051518ae07980f11b2d12ee6a08235093612ec90083790b660eec6aa857f007a0d843f487590fbe204c399852f0a6618bc0b78ccf096203cc3158c5a8c5f1ccc01e920119aa47f46998de08c57080c901852502de1354667837d090a183422d862b0c5e1e4486544bb822207840f7818724020de42d983bb1aaa15fc01e83610fd21d643be87df1a821c4429785330e3e14c429a8aeb15da2ba457788df093612ec07780f301e237ac6cb91110c761b2c3388df089770dec1a58525022a472c39881fd032e0f1c9168cd51bd601cc25d845d015a42da916c525096e12c43c384eaa45718ec33d487d903e21f2914cb6506ca2d62913c00106c1489629785352447108c23a52018a6614d4900513f81e644fa910c4970959487e2538d08a43b1d443bb521b810e0632906cfa70e9d477612e91dca40714cc29a9202a3bb343467351b38a6614d48c74fe78eb21fd2562cac523662b1a562c4d309b22b127c5c52f0a6a108c2384d3d8e663f1a698c2071f15344e07d86330f1534368ee91af1a19343e512845b1441343690d8d7f23ba35e490691d11a1e174410a8d0d0af60d5468984991a560d3c6984d138a6614c468c84ad069221ec7f387df1a7a344a906d1dd243635e46bf91d11a1e1744046857b094a346401d83ff111a1bac90686190812349290dcd7f23ba35e48e88d450ba202342bd84a71aaa00ec1ff888d0dd6483420492198c32359a90bc027027d48560c1813ea427040c09f5211886647ba3dbc3310f6d483e5238360a41b14bc2988523036a48268fb8362a3bb34246bc91dd1afe15ec9048d610b9e0fdc90584a71b0a3554377888ca41712a468452098076481e2538d54a40b15fc1b051dd9a12129c6bc920523ba15fc6aa5205807635528eecd09240a47743f2884f1af212a424e8d491b0a35b43198d730d4e0a6c32a5205894e0d846aa51dd894e35e48e384a904b614cc29a8d551b0a35b46b08d45069215fc01d862723ba08542eb87df0f1e480e2cc8597240335048168d5aa09b08241a28fd3209934f610b878f0c6618a4695849b1a7947fe398847f0f1d34c668684a51a7a34c431386a71b3d343629985350b32165c686902d1a39431e863843688fb11f41bd873090e73e6c43951fd8a5e14d423b51fb82060a328fcc63b02060aac14651f78fd21d9405c51f5807e02228f9c73310261214241855107860df28f8c52f0a6210b437f8522a3df015c2ce8380a3db189c819879ca3d70ec423851e989b2322a39ec8190e79479e20d852f0a6a11c28f2c7390ff637f2824c14904061354824853a9fd7017c7f551e387e60d6a8efc5330a6a477a8f0c29102311cfe39f87e4a3bf017c1d3839aa3bb0fd41b151db876245528ecc5330a6214d41f183e1004e15b424b51d78a6214d48eac4171fc1474e2548700a3a314c429a80a70bd20fa28e7c63b051946be20a91ae98b3316463351cda08204528e5c0d301ae1cc28e4c84f0c9d471e2998531236140ce8198656a38b0b6c16e8277045a15da852c0d92149470e0fe91c1a36a14f28dfc4dd237b20a43f04f9981e6189c7cc51bb8a5e14cc29a91bb14fe29b422a8a74a37714cc29a91bb08ba118c63651bb8a5e14cc29a8c8908b231e28dcc60d040a117c82dd05b068946de2338ff3236b414c310505ba0b61f5a88cc69d0a5e14cc26c9118a367135c5fe51b186ae3f9a8d7c5310a6a46b62ee83e0a31f017c1cd518b8dce06c419351858a8e0d82838c06920e145e617f82dca2ef15fc3164a81a2ee2a028bac57d22bd45962d1839ca2871a9c26d51158be6193a81bc5e907cd3fbe04783f7016d37f604785cf1bf93ee62cb805507013ece1528943037221e43bd879c9f4716648704f858b2e16e26fec3f7079937c6165828a9a7f20743be811899ff0ffc1b14cab8e2a1c3433a8700979b1a6488a48758aba156c21d839d003e0f9242fc3990742017c1df481b811e173c1fb8fb307991f8e12881ad06411ee612281888f6f0cd432b454d8cd20c32272c3f319fd09be1f985cf0be909860b780768447003c13840f78a9a351c6a88ce304de352c27280f71a0a0a640788d51069210ac1a0834304c2350c1888b89179a088c120823f231235d465a8877204a1f840b18855061a1a742dc4261853203c43f140f78a9a351c07b829b231503de2a68d47231e0d042a68d471aa2338c1378d4b09ca09646a18311048208fc5ec918906920efc215834117120d0c5e682c3044609846718cab0426114c12e8d7b147a174410290b701ee1e2a272cd4b1a8e0a4443a8d05055a36042c2862909ca350c7018d3f230a35746bd85cb07e61bbc7d18fb889cb352c1568d810b0a0a4427280fb10bd1396188862904e21ee43db87b510363e7c43886570dde)))) (q (q (ReplayFast.packedGroup 6 0x4e2e745816d1dc139be2228e6e80f321ac01b8078a71300f47b153878b06063a9c2c6750b254e0e17a8afaa19739441f88f40968f432c5a3533d84020bd41a250cb85ea4cf2623d0cb188e0bd456b533b840207ec54b4b85a6762e129c0c97d139e27044cd89e90d02212a9bfc4cf22254df617582f515a14cee17a933aa0a7414c311537b82760ada9bcc66b0d894dde33586c6a38b0be496991c4a6eb1364573537396be136454b537186a60d441dd536f86a60d441dc536d841208040fd8aa0a6d74dac197833b16a14dae622832d17054da608684ac968f2d1c1748aa2a6730a3c15a4c47a196309a607cae305d2303a248c1ab09212e1699c890096a72e14197833b16a52e165c2832d188d4d9e58b82e9185149d61079274a6cb1634915536387ea3cfa94dc5a725354b2e95a92caa6c3078c0f580a91f1d4d7e24c83baa6bb015c114453b89b214ea7b6c11102ed286e19b832b14353da6197833b14353d26107846f0a893d167a286a71e913d0e7a18f6d0d523da29adc5d90c094d662ff8576a6af214437840e581ca14f29a9d35326ab0bbc1788a12a6a7143417a8a00a6a30bc41758b86a69f0b8c5cd50f5a1ea0bc41758a3aa1eb43d4286534d9bea2972979c12d20314a6613992f306494a469488544a1f7015c94c4a4f949e0bd487d4a4f94260ba45275349a6920ce49a5c33b14314d26514833714914d1e1ca806aa68b08342a24fb78b9e3eda910c50524414b3e38e92cf24712f0e26a8bc2a687136426b8bc09503058c5405319871601aa8b5c01522d538ae71593191e854d062338a68a67f04940e552ad8e2e1c74956533d85d62a4a566c2eb15994cee17588daa6730ba44c0533784e61f8a99ac66304ee0ac2999c25101514cc68e7889309594cbe26c89a8a65b0cbc5a64c3d865a30f2995c32f16954ca67d38fa28923124427e53278c760a2a992c45716e94c8e230932188b631ca799c05500a63cca246c48d09994c7e9209120a63b148c98dc49909f94b7e29592dea63305b474b5317a1a2444a98ac58b25a14c1e2ad9306a6273c94940d2811e15008e011801f002a08ac7c8806aa6231c5c38786610e01446e57782f518cd444e889911a982705240a38c128507490414152b9a5864ae25aac32b066e0ce45aa530f85ea0bc455f52f18c764bc24d2c9af1356134c4d2530d85e2305a804d0090b4e0eea985c4d317594c262c392d0a60f157430b53058b0649aa981c33706722e12980c7170e3a15cc3238493005d4bfe58c833b17254be619b833916551c8e39287170e461c3c97c52fd8132025c0f952fb84da433297cc5ad04614bde04392e6a5eb09cc80b92f383c60b6a978d2c109594bbe0af92c105bd4bb60cb81d6a5d70bb45c3482390461f62974c2e105b14a1e0a38681250d217e42f83b6a5cf04d4182818aa117159c2b68616909714b484586d710954b96177850ca5c719ec7bd5139a2721f4296dc7170e3a0a0496d82dea5c3122c26652df8cfe44e296ec3070ce244a2689c2171a254b6e0f18328a5b30e1c26452d7808a04fa96ac1a504e60c92969c219043a0b62425c83110954b462cf85c8a59f0e1c95952398c2a48e2966c27b06494b2e9618576a23b0c1c32f912890ff21fc88e52c98e1e1c74183865f0d894b1e24592c5899a13240ae839ca5870d5c1a984c8a58308741ab86450aed4afe2e386ca809f013c03a526d85d649b295ec2a51e4d4aee32284aca5733e4c26752b79d023a141f98e8ea56b122c80052b389161322958c48b0f2d4abe06f81f2a55b13f40f184d0a55709cc43352a982be0b7a738c0b51ce14a9e7f380749cdb39b43548e70a54b017c22552a3853a3b4a3bfc77f02f14a860f182dea49b051c92647358ea21cd294fc67f098121fe428887ea53b0dac33c8592a5370e1c30b52998b3a0e1294bc3f306bd4a560798484a527057c16e40e59f2e0392948c1db099d4a3e0ed8544948f4034523835aa51b4a349478a0105ce280a947c2ed05e628ea946ca4f0a1a0b9450952639dea391c1fa8f0e9fcb498c77a83fb1c8d01e67f280788e73014c935419f833e1ce2944c20309b21a040a39288a5170f0c73452898a7e20fc943c7810f7e22049268177053a1aca942c64d0d654a0e34081471f114a061f98ef0a4ff080c26c853ea4fb3c6c14b8ecca4f70fcc43547f38f361fcc7e3527987ee10da83bc4d720ed498600b9260a4ef00d470a527588da151236ac6d5079d49ce081828aa4e303fc09f526f826a0ada936c6810d6949ae01b926aa2cb0eb402f9164a4d701d4934cfe510d5499e42088630c3549969328eeb07ee38e2932c3ff07e638f2931c3f907fa38e2930c01f0111497e082828aa4bb017c1ce489184322242689c34f1a252fce2bf8bf2a1cf14ac87342838ae60a0a446c5831119250e15289429f6716047d947ab8c1e1eaa7c1c0651f0543be23290eea3c7160c8f152478b3e491a91ac2072469496e2bf9044a2ef16648bb426f8b0609ba856c0d92159422e0ce908aa133081484c524182b649028bcc15322f149661078fda90f70d2443d4877869221da49bd259133e0cb449b5259865e0cec48b52578afe21aa92ac58506c1494e1eb80db0895434634c90d0a4a3167c2d08726a2af162c8ab524f8b16174a926c6810591436629e90d90871492e21180270032) (ReplayFast.packedGroup 6 0x26a42bb444783ca111c27e49e78a5a14a4295852708a6279c5b98c97191a5134a35c4cb099207ac38e844ea8d33f3402483d71f252dce5b994618a1e14ac2948c7708ca29f25b9c5110a5a14a4289946916e6143c4f384c90a5251825b9c9e708a61c342a281db09964d1428885290a1e2dcca30c38728bd2dce296852928d1279e294852b13ce2dcca308511193551865b989e70a5614a4289833b16f12dcea30845313ce51ac29683870a52144c5b9851128dd51ae29685290a2651b42a285110e1a1c3c26781eb28d551be19d8c8ea8db144c296852903b60774267871d0a2251ae2279469991e519e19d8b72a8cb17cc6d25461a8c2279aa31c52918ca0cec5ae54618a1e14a4a2fcc4d08ca298a4f3c5290a4e3184293852913ce14b4646852b192e0d5c234845322864b3c22781eb28be2a142328c7ea8bf502c44d871d0d2211241ea857689a31124225871d03d61342a2ec1e509f942160d89084a8b713f40f2844aa8b3374c1f68db4a8af12746e652ada55a112236fc6df0dc615daa2ac46514fd514e02a943322fb45f41bf543b8b0a50eaa28d2d10b92168c227544f8a52149c630544da2863182a25c3fb00760d8aa24c5a10d2215da7f8c6191fe1000e2968529000550a68b394290af150aea1594329fe33fc46c194490af235c2a24c8271026511ea1984991ad551162ee8576a88712246374ff19aa635f47f883fb286f09746724ff19b0615f47f84811807620443fb8362a28714b4294852b0a4e325c1c38c8c88d311a4a1b9142a883011c062543f8e66459c6df543d9bde127469b54378b1e18646be5421894e34d28dec50907cd450e234858b1aed11a62348d528af314ac293914288d311a46c18579237a0fec7f851bd9b0615e467291bd287650cc01b803d10321f941ad83eb07da32dc6838d5f039250d28decd8308d233942ae85791ad61eec6af83ed1fe33fc46b840038fde1ccc3fd87df0796000c1b14ff18a56149c353835b237a136a408c52d0a525082234cd83287a3fc465b87e110221f7c3f5855d0af214b42938037287650dc1fc942508d2038c6728d6b0f76357aa1cc49d19e93fc62bc8cb7006e21aca1d8ff1287150f6a1b85ed0486164a827d04f06c150dea1b8d76a8730fec1f69438a8770d848279432a8731574a1c858719fa374c3dd8deca87334046eb87bb1bdd50de2c38d7ca86b00fca0a54338c4e14a42958480a8630274017435f8a5214ac313835f209e1202a17c819283950b6295852702de1374a0e942b9026209aa14c82b0fe1509e04b809d0899509629685290b9e0f228b3c52d0a56459aa11c82b09b9508604783caa83f00f41ae904f283b14a429580f30905506e2138376a83301541bf54178392505604e80c483333f14048824f03321cc2a09c58f083a0dda9f2c5cf079d4d3606c93e49beb4d346fa8c4f08ba3122a08c65b0cce48e2a07c3430d1e1c9a81bc0a7206d5036034940c9eef3ddc118540d8b5e0e72a05c695099d190685382888c7b190431e8726a8131a44393864109a1501e2c78376a80b07dc0fc8a088c6f18dc31a8726a8071a2c3448576a6b317e49ac54018c1a117c30f53f7840a4fda35ac67f09ae1ad29ffc30320f14ff634693fb870e226c9fcc1eb089d4fde83180eaa53f052426b929ea7eb0e1c1de45bb8b76170436d46af88ce4fcc41f88411102218c35787070c414fce10384670a7d4fc617a8fd0a7df1a3426753ed8b561c9a9f5d2510b914f9e89b93e6975718343078baaa7d328fc22f8be6a7cf0cac61853e58c2242ac9e68268a7c7418c07453e182a606129efc243048206129eec5a30b914f6e11f8188a7b30e649ebc39f00c611329eac5e507c14f4e2678a80a7a319a436253cf8cd248ba9e6c80d0f6112ee25d8d788c37083c08ec72d0a89045e08e8005022d13be1e1860d0be61b4430d886d0f9e203427793cb83a210da9e4c58f083a18129e3c58f084e181272bc3531cad447e0538d3b223e00ba9e2cc6906762d7a9e1c03506c1250e2c089429f6700e47d94f83820a3e0a9dbc251276d4e1e2f69386a5c31a44970524d85da4932959c6912565421e3089086a78300dc92a52b58d224ad2949c6992525430630c90c0a3ff0d3c8ff4b3d8a522cf2863c52d218d11f61a5847c8f17085c3c550c388ca430a803d371200d40269b89008a77f19dc15b5245a36a14fa7abc441248939a637f82b69cbb0ff41f78e4c9caf169c2bb4e559cae394672e83f907fa0fbc72a49df93be39441fc83fd1c95394672783ff1e71277e7a38f3d07f6394247fc3ef1e6d23de47b89df11fd23de73488f709ae276a734c4d909a623ba72ece5d07e20fec7ab4e5d9cba0fb473452efa5de1e5a9dec0a3063a04240d94f599cd63d841fa8f58a7770e1c8684d3d9a7a1f7a9dcce3f07da38f29dbc1ad064d4ed601e8e86a7672d6422b8b56a7630cb461a53a1a7420d1282ad0550c3d41fe83f8344a75f187c5f1c20117c621ba9d6c27320514eae09e804aa4cf499c29e53a9826a062a9d3c3fd07de399a9d2c45719214e8e2d384410c2d4e8682c861c9a4f024c69351ed837247b29cfc5851e554e7602980551d494e6e2c1857f1e514e6678c83f31e0d4e5e01b8f62a72b189c7b1539387f24c129c8c6270cad4e3e09a8186a6eb4dd46284ad385d62b4a9c6c57b1e45)) (q (ReplayFast.packedGroup 6 0x14cc8575453a14e0a3aa26c55f0c0903b626383a081cf039c0e780eca88b051c3ad543183be07b40c3542183c60c92828c0cf20a248ca966c6e125994fee23390531fe54fe62108604a7a719ac36453a78d1e1b2a8dac60f27e6119c8da48eb91d6239c017539f846a4a4a9b1d36325ca2bf29b1c2f105ea2b02823d363208e3c1a9b1c3f107f63baa980d30726b54ab62ee83e69e6f16f42e185769c9b1c54192478b86221e2a725cf371c96393c1f68e4c9e6f4ab479c83f11e6d4ab61fd93629ed715fc9cf4f6787f60ffc78c4e759cea4e9c7b083f71cd539d67b58e7507e23d9a91bc56f0ac21812898c55b073d441e2b2855d0b9142de13a82d6a0d342ec0e55061810e062a7f8c21300a605b48304fd3807206e405c4fbb86820d0c15382869cc708041028a109bef136417a89e78412279a6d1d3590e010f9633583e49b2317442fa4c918a6614d41d2827c90d73eec4354c8f896245225b9c58f22b1104e209944095ab083c0c449e7a7e63f4c1a249db819a42da4d4c68d09911346336865d0aed09f62d18398835706ac252827c88d318e4800427d935209f4296852913b611a4647851328cd11a64d4827d035614b429485150dfe31bc2348fe109a1276e27f89a889a313444f38db6935309f429685290a4e323453b850508ca31c2360c1af192118d601f943089a30ff41fc8ce8891f082c0c3427d84fa18d422983df09a2149c4ed8505091d18d624785050a56149c2688c7909a214ac29394548b371be46cc44d189fe123e13e85290a56149c229848f192e0f7c630448f891e518224ac23f077d123e287827d0a52114c1ef945e888f0bd41758ad487a71124223844c84fb06ac2298d91091e09f431c863507a613441c3944f16e6133213ecda3091e36440d5852708a609f42c8858907a612542cd8505189d0f4e2298da3091e364429384f107a651ac1c389da84fb114c2478da30d823644292852704fa1224a35838713511b061ab835506a64ab213ed23904fa44c436f857707b211340f886c10e4d368e2478d91035614a42938453093651ac1c38c609b331634302448f9b2214ac2938529091e325a6c8cd9109fe51826c8c4530a8a4d140ed81dd20d213fc2889462995b06c43738324987f1a3444d49e787f634024edcc4f139b119453246c18e2a130c223464d86aa1634a224495835616342c8846988d2375c1f68db688d30fbc1fc8da887bf1c3c38693fa84fb159c2b58393226106ae0d584ff13cd06ae0d583df0d82279c2348d830a56149c13e849506a60e1c1c5838913b61b7c25685070a12327c5bd89cd07b20f6c2bb8c3f0c8e500c64e864d17fa04f48834c3f8a4e14ac4ed8103005e04f419e8bfc939b14ac2939085066a30fa24ac27d13ce114c1ef85270a5651ac247c50528aa31e213ec3df13ce11a4295852708a60d5c13e848913b6123c91c84f1089109f61ab83df0d82279c234852b0a4e114c1c38bc1092a141c2828509193e31e48778b7a835712643608ff11b0614b429589cd246e0e940d58cd31bd2514c6df41ab8a56149c3608ff11b06273491b83a50a5a06ac40a9433199a36f402a837f0fe220ac26e816f094e34a20d5c52b0a4e114c1ef86c108d23fc44f38d83139a48dc1d2946b06ca31e4125882909b6137434e86ab035618542d0844f03d611949e941ab8a56149c4ed83a506a21b7ca2d836d0a56149c4ed83a506a214b41ec83db0aee06ac026837f048236620d5c52b0a4e276c1a8802f0356141c2538c9f0c9a2ff413e930127f2043a4e6c52b0a4e0e9c1d98df71b8637b4a198815049620a47e384db1b221aac11c8da2892b14ac29388c514fe0e1c24a913087bf0f7c731852d0a4e273c4e6852b19121b044f38ff108d212241b68cad074a48de6fb8cd91bda50b4a104c91835600ba1efce630a56149c2968c890d82279c2348d8308a60efc1dc85a3071e0f7a1f2c72906121b1a1efc5270a5a14ac6448489095a14242838b7519260f7c842923687bf14b42938507192627344e786df0a5632242848b750a0a427c244822709ee0f7c1f2856d1922006409e828b065248da648c52d0a4e273c4e6852b19123e4c01784cd02521a345fc864d19210f7e293852d139a273c36f852b191214245ba8489002e009c1ef857728924ad4323813f04f648de19a8c3a9cc714b429389cf139a14ac64486c113ce3fc42349237091212b4282804118e232b41d68db528b20fe41fd8e011cc633f291bc52d0a4e273c4e6852b19120e9c0218cad89124acc88484cb0e2a1a540f18f930aee0f7c27e46c18a5a149c62b89e70d8212246565131a472112422783d903d6502c2bb4cf9848a1b1a656c52b0a4e316a360c52b0a4e1b0462d4b7383c607ac91b84fc8d83279c229946b0d821c7438b844522621332360c45313ce2dcc0f5844d09ea279c2298b7303d611341ed83d302b251ac1ca83531fe211a46c186c11bda50cc40c87e519f20ddc00d8cac99f33fc46c185271b6a26a42c28361006200ba360c45328d62dcc263852503da1c9c4f381eb089a0f4c0aa839306a61e5c2348527289a2bbc60a8c4f0b923fb43608c6922b20ba4a324cad87a6149c627815515de51a42e991550a122d7c53280b519f233840b78caca89b149c4d44b7388a651ac1c9835313ce11a429384cd0e2a1a44223844d07b2) (q (ReplayFast.packedGroup 6 0x25d44c290ef127d3cce06788c69d9f0d441ab867b09593b2619c89e49ccf0d4c1ab8efc9cb70d5c72d84b11d9d396e1a98ec896ab07a439349a38d1e0b624adc0fb062209c47d08ff8913f04d4256489d834a0c823d3c183011119467338f591eaa0fc472d45d780560074062447da29e2d52049c95b0ca2024c75e85d706a63bfc1ab8f1d06aa3c2c1a88ef1113e00b42b7801d0f4e390c04789a31fa602e47998e8b036a3b8409f84a902f60d7479384cb0fbe0a8412d87eb113a257c7928dfd08fa4f924d1c75d0eca1fac3f483630a92023c1e6843313463c52799c3551e16023c44f802d003a3f4c05c8e8b036a48523d3c09304b23af22ebc3511de200ec12c8e42812719441aa8f0b12b615cc01680930f4e3fe4187828d06223b42049c3551e16175c04983531dfe0d44778856f0fce3eac1e684331e2a0d6c4d1c58513463c9a4adc65112b63ccc72194bd22a600f47e08e8aa2a7256c7998e4322a63f06015801d08463f028a9c95b1e66390c1ab8f1d297a0a44015801d1d1603cc1ae87e90efa046c0da91529e670d5478594bd00760fd40478f331d160d743f487651fa53cce1aa8f0b011e52f41fa803b12b60d743f48765017200ec1aa8f0b07ea0d743f2884f0fbe0d5c78e8291113e15a42548f270b0a189c32b86550d3a3ccc76882a71dc2520c37783b5234e3c92799c6270f6a03ec3db82709347160c2bf8f251e46108437f945892b70d441a983551e163bfc78a843312b60edc4d18449089622dc38781dd08ce15144d5495b8486227ea5e895b113e0ae470f803705f20d4c3288eff1dc20d7402a80370fbe1fa43f08fa70eb2215403b82f5228a3c8c11b935d1d55262613982d905ae1c54a10489f9c3e4dbc4ad94bd12e652dc44f8573005a0d4c1aa8357006e532411b8f330ca226847858f1d1dfe3aac770859d05763b44147830f1312532c79285830b9e49ec3ef8733299a47faa65c421085a3c5472180e3116d53269b7897312b652dc01285690462091aa5bc2e1060e0c144d788e30d0208040a383450faa1e0444088f10d660444a5b54bd86a23bc24adc3511de24dbc1a98eff1c3e532c4ad94cf05de53241788237297a3c8aa67d04d1356143c32889a0a99b0f1c8f754cb806e387aa64c2ef05c60bc4471897327fe26baa63c60f128d53163078950a4d349a403b54c38e2a1c2c36353778e524dda9b7d36f06a60d441dd94c308de531ca6282e12062054c2e394c90ca225d2a64c2eb0ca2270aa63c35306a20eec2e3936f298611bc016802500560074a62865111d60bd44e1465186a20d547788f0b07ea0fcc3288e42a98b0d4c1a883bb04823b82a61c35306a20eec9b785b32986231c10284530b8e27cc4a7860f0c4221bc3ed834505ea0bc447d92e712c1530e9b784530a724dbc1a98351077616cc22988411f2a218c31086230c0e183c30694c308a60d441a9835508ea11444a388a9018e17c42f9820701d2206c1ff8f54a9874dbc229835306a20eec2d9884110c61884306860f08d625229aec59d26b9530636294bf8e2a1c02a5ec57f202552ee05a80e8a9730334276c20701d112ce25984eca163081c85854b78c92408a3c3c20708ce415225cc849096612e43c384eca96b116c82a54b39f2a210429e54b1840e41529b8c5c726e127261a983570a5614b447694a5139152be237842e93130d541ab8989210a269aa56c4d511a552ae34692c2a95309cc15854a786a60d5ca52c1550995528e0c186c8a9430c0c4b2526588c217cc82a5263a4ca498a8a7c33b165d2d565978b55229d527ea4f8e91053639f2a4fc299054a3b52a4ec6fd0dee1c9aa4dcbeb09b22afaa4cc4150899525e33786c8a92b16ac34c9162a66706b49994dd587fe0fd46ea53d18e524f4271ece3d00763baa43ac40710e917662ec85db0e4d4abe97e92aea9270e34977c69925dd524630085fb0aed523e347912aa91b523477a83ed1e1d52361fc83ef1dd5452e2ae914aa917049415a5489821a1e5aa43c3f31e7d4d163969344a90b0564a35448d8d1a12329cdc71d0e1e1b2a1eec0db07b9199e9cd8ef50af63bca32dc65b0cce15daa41cf230d523c9a172c2e5173552062788522a8ff1244291547d9d1a0a64769547b86a60e349588576a8f3083c2a25477807a0d8aa3ace3707f63b72a39c58306b53d8677186a71dcd399e73383ed07ea39aa733cf6107f6399a111c3110446093a1eec3dd089951c620a9158a8df1bfc6cc546d9126219a3bfc4d702921dfc94f546b8d1a1332a34c19712c5519e230905489df115c2775465905e0744276546388ca44ea820d041022d4aa634c92a88ec71d8c805542384a61b9419453d58b3218b28b4c05322d14bb62d7823310ce08c288ad4230fe132f6050843f07c517be27a93d4870703f43c640118962165c1a586a70c4e4454008800d07061fc4125884f0ab217bc327487590ea10ec1bb8015002e32f41ce51158c4e160425886a7090a204c4389114a2fb0154258917d090502b606781fb0a5a0d148dc87d925da02b290dc20f02a60bfc90d53ff8d1e4ffa056c7d710c61f64406876f040a500430680cf0af610dc07485cf015a17d47d793e4a8c307e405a909ca8bf0ba483f496383fa14f44b184ec965f2d54597545b894a129c15b54598b0e1812a0bc045282d51562139156a15f) (ReplayFast.packedGroup 6 0x4e0cb821710d213ac38180fb2282431c40e80d301ae004a22ac217068e0d441aa88fb11e623b44e481fd032e11541e190651c7a20ec417874509d6034c06b80fb0e7a45020e6c35325861c741aa8357099607ac22881e30e2a13f433e94a70f8223ec46988f311da272428f84550786241436881cd1092184446a47c186a60d5c26581e325861c5446d826b0f82136449888d712c209b4192899a91af076c0f191048f830d4c961871d06aa0d5c26581eb08a2078c38a84fd295627cc49a89eb13a21f0422a83c31076201c8558950913f144c48d479386a20d4c2378520896f1e4c25b89288f27147c28989e511ae27944ee85730ac215bc2b4891486f715cc2b0856f0ad21e4c1bd889f1252147c4f2851313ba242448ac9e109b223bc105812f0396069419789929213147c480c9e511af265c19c895e913f0dec46b889f1202147428f89c69203248c28d8938913f0dec48a88d712022424498889f09a624d2484c37b122a235c48086eb02c6147409789812046270c33889cb12b92406016802500560074480851d138213544754901a95a24c246bc37b122a242448c89811376135446b890113f604bc10581cb034a0cbc4ce48d792320dec48a8909132e272c46b896d025e082c0e581a5065e25624e5c9970ae600b472d828b06722414097820b294126ee4f989f7132e0ce44b04997827619c4811498189ae134c47d89f7025e082c0e581a5065e266a48cc37b122a244628f890986a20d5c49884d309aa24d4469889f127208243948669095a04d4488832b12321b7438085ed106224224a5c35306aa0d5c4a5491586a60d541ab850f0a26144427f8923125624e448a88d309ae24d448d893f08da48dc49285f30786252e7b284b11ebd245649c86d1124614ac1a88355113e24d433f891b246e3954728846d114e2494067860d078623068499072913f0d441ab83391222155e338889e8a43021c1dc437b86f6148428883eb06a20d5491b92628a43143c288833b138d0dee1bd852109a6155c1c1878d816a231a2abc4d31382146c3c645218f2612de29084b71376146c48a44b793ba06d41aa835707d612dc4f28523210a0cd44c944b79182141c4ec819706a20d5405a84631112044481186ff24c50dee3c9837b096e14862878511137627944a590ef118112de1bd850f0a220cec4e38383016a233a1bdc79306aa0d5c290837b13b242142838993066a27921bdc52113020dec1c1c357070612c4720438386a638ea1bdc37b07050f3e7a984b11e990e0e1aa8357070612c4784438386a60d5477c437b83720d4c1bd84b1070612a4741438389620d441a98ee9011e0d4c01d83f506ba1f7c3f287eb109e0f3c2a485531e0a3d8c19e864e86f70d4c1ab8efd037206dc0fe84b706a20d5c777808f0a560d1c01d83f506ba1f7c3f583cf0796155c1bd843507061cc24c0c35506ae27a4842850713360cd44fb45218a4226044f94985929e23ec0a481f71356231c49f80cd08a611ac3a289c10ece52ea4c0c94f06760cb44fb899b0a3619a439486dd13821c042f688c7127b1194a3045218f2607f429089e112960cec19689e51326146c33487290dba26ec38085ed1063183ca33452189aa14844c0835106ae0cdc4188669095a235409a893c930313541a8835713020cdc4188669095a228c09a88ac930303340fe81970a5226043a2883b1fe5260625a84b71ccd14860fe88cb12a20cec4fd851b138602d4231852092ab02d491a493f86a20d4c2e383b6922b0cec4f2483186760cdc4fd890512da2026338813506120ada3c6c33b13ed12ce29481d70f1a212441884b28f87065c0fd8457129e0f0c856861101b220248638831096a13aa3c9c35306aa0d5c5e692c3099652aca53867d0e2a1c740a081e303d613f42288b8511b60b243e18793120227ac4e88915126a07dc0cb917112a12456a55835306ae132c0f5835525861c7422889d103c61c5427e89eb294e240433e814111b60b243e1880d1086076c38687c113e6151428b8453138642b44a847c1840614744e184550a791e4e1a98357179a52aca5392c30996076c5c281eb06aa1c7422881e30e2a13f42b9802d004a00ac00e879309b223cc476891511a6147488287c111d52456a5384d906a60d5c26581eb06aa4b0c38e845111da078c38a84fd11e619f40a088db05921f0c0fe819722e223523c9c793258619f41a98357179a52aca5384cb03b62e140a088db05921f0c0f583550e3a11440f1871509fa23ec4f489cf122a24c40fb819722e2253a48ac573005a0d5428e910513821f0614583c31d951e4e961867d06a60d5c5e694ab294e132c5c2814111b60b243df81eb06aa1c7422881e30e2a13f428887c10a2624ac49289390a521b4430687929133143c28989228f834b0c1a98357099619f45e694ab294e2e140a088db05921f0c0f183550e2a13f40f5871d0f82143c1a9835508a200b4012802b003a23ac4de89b903ee065c8b889468f834b0c386835306ae132c0ed854508a619f45e694ab294e2e140a088db05921f043d787c3101a1f3c3df81eb0e3a078c38a835306aa11441ab84fd1132245419a893f13962f544cb493f8a521b443078792922b275485689ee913325544a4894d0786226246dc35306ae529ca558bcd11b6260426c897d0a26143c28888b1122a))))) (q (q (q (ReplayFast.packedGroup 6 0x26ea0e6c51304d9034e1e78513039a0d4c1ab84cb25861c740f580d306a60d5422ac45108e9034e069835306a211520e6c3cf036a529ca55851703990f3e1a983570996076c961870d00260d441e784230a8a034c22ac3b704860ee21e7c5d70025034ea5394ab105e238a016c02d01a6240428f80d381a62794009802b003a146c062426d802600ac00e850f018900b62b785690ac215cc01688ef13c213641e789dc805b004c136895f005a1154181c5730ac2072428f8ece805b09b44af8573005a12cc181828b06560cdc4c990f912510c0e181948e89673b244af4455866e24a2136c26d079f144428980d313c909b613692f713490e0e319895a86f7082c0e5834783c60622075c4a90d91035e043937081a70cec494402586164182009c0d301ae0d5c1a88347095a004c07589f309ae23ec09a8961025e24c4012837b05361e3472440eb86ae0d441a384ad01ae004c01280d30706147c283893113d203ac49881970a5626143e189ce8707004c01283cf07d648da1a3c013004a0f3c1f586ff246d09b61a883570aad03ae09a833712c1035e0098025079e0fac06985610ade1814488802500260f3c2b0856f07d6181437f84d506a20d5c25680d7016a0e0a06bc8a3026a0cdc456402581a6009425a80d709d6034c19d845481af034c009837b04d60d441a984b70972035c1dd806d04da081c7f988411f2a03ac06780cd0965035e26a852b095e2694471902b0a3614742828973136e246c4d3868720ca07f4368883b01ae0d1c3c844b986a20d4c1db851b0a3a26dc19d891a896f119c13644b58b66009406984b5129e12e42298421096e21947ef88c70f273fd430ec24904bd12de25b86208973034c25a894f004a004c1bd826b06a20d5425c842e89d7146c4fb44b98bda12dc2d9835106a60d5446380cd13560ee403684b908be273c225844903ca07ac38e871709d6219430e44eb86aa0d5c27e89e9019a12dc2958fdf1fea09a4124821f06520b7c4cd897d0dae1a1c3c844b98c4621b43b780eb03f2115225bc60f129d12d62d9802500260dec135835106aa09b49fd85ed085e46dc3079111096725242358944868f183c30387030a560d4c1aa819712c612d43a280c708a22522136c4d509a614ac1a98355114622dc465902b0a36147428288b1119e229c461814d0d0e07f4368819701ae22f4235844b0892031c30384b281af116c1a3402581a6004c1bd802d004a00ac1a8801d06ae270426984d5138623ac4d080d70cd212b413685b3298e46dc45c426d86a20d4ca5183ba81af271c135902b12ea035c2918997025e082c4ae826d2076263206bc35506ae4214284898d066a248a069c5110026034c06b8793246e0f3c4e388b9298e13fc4de86d1096e14ac289892303f2065c59e84b8896f03344a343cf86a20d4c1ab84b709d60f3c1fb880b1cb112de1a98357096e252c1fa8e7309623982405c4b11ca50f3e1a8835306aa0d5c1e744eb87fe0fcc41944b786a20d4c1ab8f5d09623d3a069c0d301af144428789a1136e227c4a290ef116d034e06b80d3127e11bc23684b70292144c28884ff246e13ac4e38923117250144de89b90da2065ca6380cf096513ae40584eb1249202e40588c3119e0f0c2f9894a9017202c1e1894b106602d42f9893890670d4c1aa83571cbe12c4732480b9256202c4f744b781ae034c49f846d08de228c4768025003a00b401588eb06aa144c28884ff11a6241491b88f3016a17cc94540d7805a00940158351003a0d5426b88e30a22143c27f890511d623cc91b8e550be611b44a583c311d9034e4d785110a1e13fc4f589c313f60d441aa92371caa17cc236894b07862742009c4b72956529c00980d7113200b4012802b003a073406988ea839b0734419851d11a520ce26c84558a3a24c20e6c51d1269035e1a992c30e3a0d541ab84cb03d611440f1871509fa236c33e94a7295606d406b81cd0a46115441989f313d627444fd94c50a4e1b4422d884910864192419c1f706a60d5422884d913d2273c4fb8529032e18343688f33250520be4d584d9135d11561a8835306aa23ec47988ed1392241447181fd0da211541db842f0b6617b43e0c45b0c1a499a22ac453068f419488b883a839b529c0168025005600740e6850f11d5073646d850f03ee0d4c961871d06aa0d5c26581eb08a2078c38a84fd2956270c4de89b9138e14a40cb86d11172531c067928281af1444a53802d004a00ac00e80d70a3623aa06bd4ab0a36034e4e084d91385004e1a984b725861c741aa8357099607ac22881e30e2a13f40a094a729562f341bd834706a2034c0e6845503ee035c4f989eb13a2118483283c3107638f4417801281af0fac1aa835709fa09ac26c89cf0c1a0c949c040d3896e034c28892c30e1a0d4c1ab84cb03b61514229871d06aa07ac22881e30e2a13f433e85131256249449c88a70a520f0c30686d1019e2302069c511096e0dec13580d725861c341a983570996076c2a281e306aa1c5427e81410f82034c4f788c3101743bc4a647c186a64b0c38e835506ae132c0f5845109d7275445e90ef1291034e0fb845301a5035e1a992c30e3a0d541ab84cb03d611440f1871509fa19f4a5388f311da1834425832511b9034e1a88355078638f40cb8529068e004c419883710161d6c85580cf1151) (ReplayFast.packedGroup 6 0x42da208c41116e50f7630983dc90eb0e8c43a48a582063eea0d5c1ab1a4522860d58dac913f06ac66448998356362a43ec1ab1b3521a60d58d64906306ac6f146d783563722369c1ab1bb51a1e0d58dde81cb081c07245d78ace4bc22b8c2e7250d0a0e34982828ac7159c96341a183424cfa280c0dd26310f96344911c862f0bcc94441d3840a418a0a0c1410a3e074a163c3070561074e0a08511062e074c10e821b028240a443488b10a4e0824163825f0bda180c2808917123e0c54195860f08c2243485a945f0cfa1a0446883e512651406434832d1062262a163c21d043605048148869116202ac163431783a6087410d8141205221a410c88b10a4e082418b891712260c54195860f121a15c4280853f1076211c3c887db0cfa4ba47e8450188ce22b218bc21d0436050481488b1041221a4196833712de255c3078571062e17b4301905708c2262a18bc21d0436050481488b104be02ac43482c7a46a22b2161c3170585074e0e982c7065a24ba163c1d310d2086c104832d114a03343078ff508ce1ec47ef876f10ca03a4461861e83a7087410d8141205221a44cc88b31fea1ec44218ff2828321a410e821b0ac60b8411f824103a623343078205068a175c0d5845f08ce26cc4e989f511ae05044cf83230642233c367819111c6260a0a0c1d30ac608fc12088cd10d2183c1708205068a175c22f89d308ce27d44d988d713c611944e2850113da06ac066819d0dae43140a082ff1305074e2b181d303f6081410088a51142226418288b3066622aa0e9c56305c2087410d834503a61b3c38186d10da60c8c4ca88b30bae1194233898b0a0226620e9c56303a60c1443e41d38ac60b841a287d1048208fc43481d3058e1a1c307814190d2033417083450fb2175c44f81ab08be0c040eb88d912e225dc0a08149187e25e244fc869019a1f443ec821d0432175c0d5845f08ce1e440eb867d02820b7c4bf897112ee25ec33f88d712f11a1e434821d043222bc30792a9119e227c45f88b325be2322163c56305c20d140e987d50fb2090411f88690d0e0b1c450814722e222ec43e8307119205dc45a84d709b222fc46b88c4858f0d143e888690bae06ac16387908d0f183c43441d390d2183c10e821b03220c840e987d10ac6090411f87911196234c343832f10fa0be44b748d3843a086c0c88321065e2642465c21d0436064419088cb065e22ca465c21d0436064419085d708be119c465832f130e235c4c748cb843a086c0c88321065e26622ebc7d710c61f643b788690436187c46190988ac7234c2eb88cb10d2087410c821b12d223344f18563019a081429589a313060b8c0a683450faa1f643df81d725f60644190899e8baf232c10e821b0bae236c0c8832111a625a4195899e8baf21f4294852713ea27b428985d7126d236e10e82192552232c434821b11a625a446689830c1e081417183450fa20b1c3c8832b0d9e0c8c4cf48d3919621f619c887c9197236c10e82b1055e21a410d813b126e175c1918321119e128c38a86cf0322078c3078671026a2bdc26688cb11ba0cec4698869114a249c06682052189238e3e888690c1e1e441638687117d0b1e3e88fdf0fb203341029011058e075a46ec52b0a52275a465c869119a267c48189f9019a233c465898291b70874157830f027624da46bc46d27e9158e2ba821d0ac60a44971487d90fa226419c833b1219227e10e8219113d235601d914c91a70cec48948cf843a086410d832306421c5495048cb90d2183c10e821b0bae0c8c19089ed0d9e06442949282918f17b412f48c38bda2306055825e8ae315d410e85630ae208642b592a911820bec17e88f69183087410c92a90aea158c2b8856b204e268c47b48bd82aa4fba3b8c6690d910c663068771212d0b162d9824685870c6416182c51f1122e6102905a916f3b3476e82951d0d22c6497832d133122b6459832d114922a610494b4914f033c9fb48a3840a0d1243ec969065e255a434c21d10fa228c3598941114e241c19588691275229e45186b3065a250243ec87d1147254c19d832f120e22644a0489f8602268a44cc21d0436227243ec21d043640a44a0832b0cee24ea434c13b0569175e0d885d68d67087410d902882ef1a040a387810f7e22040bb924d0d660444892484ba642320a2ddc0130cd21c542dd922e906f1ad443e929e90670274840482f807a4732405c71d0e1e1b0a3e1c68b0b611e367ea8bea8e870314840803f225d1cd619c8b6e8dcf00dc44645d7843a086c373832883fb07f423180b501c915ce23284571415024e1008b9111e1004e00980928adf114423b42698c1e09a22b4c72926f1158641a908f2021155e2e3922c8a7304ec06945218d1e4b72275c72d257d09a610f82688973183c13444b78d1e0b7225ac03724d112ce34082eb0d650f3e39a807686af08041a243558c1a212a1a9c7431f090d4633b926e8607204c8a0426d9bd614e20e6c57d195e211206bc2071fd1034e13982ae805b20343e7845707864f2c837402b83b20c9a00ed3571079004e00e8013015600ac45b9235128900ae0e689ab003b004c01680d704da108c015801d01a60312136c35106a61482069d2f7060500b6069802d002609b426a80ab114648d446a426d81a600b40e680130056007447d84d713e624fc21180c50a3e)) (q (ReplayFast.packedGroup 6 0x16143ef87e50d4e1ed4409884f04e2333c8a087b7106e134c550477b92e225d432484ad12c634246b6803502de03cc4c987750ef6204c43c848522ea12c46ad8c911af1271e4e38d4892e3127424c8971138f34246aa816f13311afe18386be930b12741538d96930735b424e8d088d7f1a744c186bf12c636144ba89851a1227169cb9206930b25d44b181ef0a5e078429a811102de4e240c38ac3158e355422d83af1acd260e388871f0d86482c0b7849b1af2258c2528d551ada482c2bf903e8613258c0f7871103c21c7c18489c50d8612a4338818712af271c55f43099a9e27144ab830912c614bc7ea830717d50c264b1852f0a66038c5328a61147e13541848a0692af353c4e28957130a14bc29a89c9130610cc4e78ceb19e2103c6fa498393a2272c4c149d199d6479c67949cf8a6214d44e591d51b55255e4b1852f0a6614d45f38c570612255a4e5c429249d27266a789c50d7e1a744b180371b0a25d47b149c792c614bc2998be909aa2faa4e2c96303de14bc29981e12226061c09a89bb97d226e65f584d30a1926164c28d5a936f10a42e949998b0a26624d9c9630a6214d40ba9169225a1d3c3aa87590e661de43f4897d227e0d8468e8583130a0ea469c8d25117e0fb46904995869a3eda4b2cfe712f9258e4ca8963136635e425d89650a6614c429a8d6d241635cc2528d55007a15fc1b087df0fd21ccc3b2897d1ab6463c1d58d67136e35fc45f8d6107da097412d8ce7233e35124dbc99512c635cc4d984bb12ca35b46bc84a51aaa15fc905803d06c21f7c399897d1ab614d4299918f075648624b1ccb91ae626cc6bc899512c612a42528d0904c21d643f488771aa926564ca8d84936709044db49959372189c4db89b305220a946a48d09020626ec6aa8585132a35e46868ce703924b5c6b981830d4e32e48ee93c11afe1f9437791c8932b26ec6aa82a51a1226dc4e387df0e6626544e249c78b0a26cc6a489b705224f0465c80410306484c0e48ce7138700ec1b049959ae626e429a89c7132a45944e149c7802a26444e1c97d1ab5265665c89b9137635541528d09136635244b289b7132a0a446b993c10fbe1fa439987591382484c0e4851d1386271611d8d409387339c65c80370a5e25f44de8d5b130a0ea46b380e307f646ec8248a6e938332e49e087e510561fa43ac87df10261ccc01b81ef02c62b24039897d137a356c673899122d60fac20b842d04b235fc292ceb901eb1bbc44640738c4e149490089a100aa12141bf84dd00e603d407c80cf08ba081c7e4853c937b014c4be80731ab6038c4c283a91acd26ee152921e937335b44b2c47b093612744b249b7932a353a4d9c29b0532482c6c249af894a35524d5ca11141a134c50949a7802a43224d2c2e3140526866b684b1240126564ca82a11b09267e02080872425267611e818c932b12a44ca499b9f8a402a4ccc29d2069265e4cb803d006e32ca4cbcd19006a330a4cac29f1a11264e6b6919d1a1126462998535131f168c1d0498d8ce21b1a4c5c041027d261e634896d15e52616299853504f9260e8fe8dae930315fc523497f807a41024bec4b11f8d25ee6a08d7f1ab635546738d6d1ae621ec2588d3c92f3038c43549658a6214cc4b291b11ad925de299897709a6317a4bbc52f18d125d6313862912e235b24b9c5cf0ba235848e88d4492e3471c6a4496fa6562d8a4b6c4d518bd25a60f781e10d7e06224b2cd091a6636124b1c05300aa48024b0c3410a5e1cac36e891092bf1c7438786150c26256c363495d86760cbc54a45fd8bee17f4479495b8cde197c2bb495992b22c142698b0092b313548f4495798aa135457449538a36042a111c6290b021bbc2e8865710e23f143da822292a3036c06e88d0929f462c14746918d220564265488b8fca1f844278855111524de2338936929b087410c82ff204d252e2f994628ebb1d748a649498d1a1b1a4a3cf611dc12516396844d128307742a2493f9fea42f43d8493b8912132a49cc0cd122d24de103905e926b135c499c67f05e64a12498c85504520ae42dc8fe300ed24be307905a925723240c3492980ce490a45cc2f11171249e105901b0395249642387db27e1248e06e802e83ab07540bc491b85f6259248cc90704a632ac2bb491788ce081c7ff469189924344348828a922b00040068118890f03cc24349138ad616942d1806b005d00b6306802c8fe71fcc9ae4261806a0982488c5a727d92436249863b021d004e009911e8cb7004c32d490980265242483c01326b124160098f3689a3004c2684635802618d2481c0131b451b7e00986de9203004ca2446c180261b0247dc01320d123de00990ba91e7004ca0148f180264222477c013282123b6009936091d7004c8e2474b80261d2a471c013259d008e009802291bb004c98f48db802648e246cc013248d234e0099120823f004c08f48d180264392467c0131fb922460098890919b004c7f646db80261b6a465c0131f2123260098f8e918b004c7c9402f802600ba2bbc0130aed230e562850c917f10548d648bb80261cdc2f384d0916b087410c82fd134522ce10e821905f6409a458c3650a4522be0f38b548baf157c2eb48118c1e1882344c06925d915d61fa8810850715d414145638d12158a076c5ab01d922b61048e628827027420948ab82ae) (q (ReplayFast.packedGroup 6 0x1cc2988535117e35849088309847a3502181c7e110aa04640398d792406403435481ef847e353a0f0c1190b0a01cc7f5805f132216546bc85b90d4e35ca072cd7300e61c4438f830901ca12c418183c70786126c67c849d00e60ed40f7852f0a66078431543c3878601cc1da811919ee00ec21a8d2b023201cc4b187110e3e12a46f984bb0d3a1b1c7b181830c52261435f44bb92c614bc2999113026a26e221ac073076a07bc297853303c2044421a84bb0c571ee488944bb8ce225a435f443582320d6408884ac878f0c2407284b11bba0c24072811912c6126c24e91c71bce365469286291332135c9c443c380e60ed47c54303878648941e3849d1a121c4438f849b0d8604646bc857f061203941bc83590a5e0c0a1e3c30901ca12c46b643c38612039425883c31a12343424e8cf68787046418480e509620f0c6bc89631b0a1a9c1e343c3893635b2181c3b7200a0c0a184c0731ab646cc1d58d6681cb01cc29785330612039421a8c5b078614bc08c853318b60de41ac87110e3e35e41db862b23ae10248ec84bb0d8612b464e81110d4e343468144bb9af212ec08c462b9af2046431584bb89763f1c39987df24b6482a315cd790e2214bc299871f0d8637643538c9c886b0c240728d6102320d641bc85330a5e10d431591130e320edc03991af23ae10248ec823512f51c66299852f086a18ac889807307870ed411e83c28c5707840f7862b0e620622315c9630a661c6409a8be8886b01cc4b187110a661c7c39886c70d9608f41e183b50ce22fa21e1c119061203946e58d8d235e475c7e38de519e61ccc3ef887a8613258c388852f0a661c7c29a8bf71912315418486710e621b1a184c073010e18aa072c52f0a6610d407283c30612042c4a9851d0ef61edc19d8b7d09b22a723dbcca109b22c323bdc52f0a66327c19d8b7a86130c24039806d03de14cc0f0877b14da04d40c482e127ed1dee299871918ba147428d897706762d6a38cc08700e50c264b1852f0a660c221e1c43501ca0f0a184cbfd0612290a1e1c9630a660f0c5f7851d0a362cdc19d8bfe878701cc388871f0ce21c620f4cfbd06b5039608c83f5078614cc298852f192e01cc03680e514f9046603987110a661c7c2988535135e35548ef877b023222fc2139455093235e436181e91bce36ec6e58de11bba1a9c2588c7b19320f0c645462b8a5e14cc29a862b191107a60f48711135e1c7c6aa8073023251543618d79084e14bc29a91bb10963554039849923be26bc4428dc683d307a412e811883d33554039811928aa477c6e085350a6222fc6e884331af226bc6ff84270e221c7c361852f19f607a46388c730d52413208ccd7300e6090c44781190f6e35544d787110a5e1c7c29a8d790d861a9c1b28c58911f223c08c8d550f6e103c03991df135e14cc29a8dc71c0a3764258843318aa0ecc30c8d78911f355424c8d6c823335543db877b135e379c6f28de10b02046424c8ddc823326bc6aa877b1bce189c2148cf300e6477c6dd84b1094e34940798039023212123dbcd550ef601cc8ef89af0e2214cc38f91571af21b0c3db888f1bce36ec6f288b11bba23d6353857d0962004463d48b189323552447c7b71aaa01cc8ab8711135e1c7c3618d790a5e14d430c8e0510971a9c4259323274922162588df28f6f355403991571af21dec6fd86191bc11dee039852f0a6a106c8f5473185c23f5238cc6c7048a1b0a35fc96312ad18ae299853512b10c26039806d019e245a04ac59d0f1d01ce0398d09095201cc6848cb91ae602544b18d8512ea1aac4e24073997235cc08880730612126c8e389c71b090c2665c80951ae605d403983091af2355401a811112c635b44c980f3207e26cc3ba854b13423352039ccb9006a35cc04a817512c612646b6913f0eea1ddc39988130ea220a48b4807313810f1e4ba93888613258c6aa857f207e35b424d91c71b0a26646a4430392c640fc6ee849b238e379c4cc8d9484e31f7c3f58d2704b2351204ac0951ae507a6298853507fa0fc46fd88bf1ba1067620d8474812b025465c411981e6189c4b1852f0a622074409877d10e204643ce8655272206d488c86eb116102561848d4f0d7e09c43bd830312e21afc3bd87b70a660254585816f1a11025635f877b0f6e258c38c81e90a6214d44e089971b0a34246aa849b0cee0aa40b7862b069235b44d08993162e0c946a48b05162223f481280530eea1ddc6218ae3062215fc2c187310e66472c3a8819d1af21bc41e389bd012a223a181c2711382353c13883090d7e1dec18184d712e214bc3db84d311ea14c45878535160623e433f89630e3207a44cb8d851a12355424d82a90c5635b44d08993064a352481280530eea1ddc57083110afe1cc439991cb0ea206746bc86b1078e26f404a888486071afc3bd87b70a5e14cc1818b0902de25c4684430389b20c0c4e0c4a51b090c0e35f877b12c625c44cb8d8509360aa46b689931a920c0c3ba4971855a36123dbc1ef03c24e3a3bdc96303de14bc29981e10a1a2b140c384a91b0909c66a783090d7e258c0f7852f0a660784138850d158a061c2538d4f06121afc4b182710a1a1a9c6bc85330a5e2b140f781e1030e1274088898313823552138c77b026a353c3bd82a7022225d44b1852f094e04ec4c18d491aaa03ec01b93c11ec6) (ReplayFast.packedGroup 6 0x363663582f515e526b6171930c91c326b499788e095b70bd41758ada95af363456382e315ad363617482ef17a5362e89e8d8585c60bbc5674c15982a0ba4577465b8cb61b1a142c141050a0c9a6bfc10903c109ee13d83229af304840c44b5196a248f419b8bde96a348f45a84d499a922cc26b9c1a9064135b613c832089f313e44574d6796be0cb46164d659c860fdc7854d6197922e3c1998ba2850b094c142832489f313e42914d5b96b6134c5b04d559a764b3480e4d4f918a1332618c32d186135265a5833316c53516598833b17d9350619d8b40803b007429e4a47948e07ba69ec8f3279d34e67668f131e0e0e0c75d4d3391e62e4437981ee96e702941f141a7834e2dca695c1fb0689349e0928137005d2dce0f388af034a2dca480c715120104c60988121005d0d76215835c9a4b159c68e84f9005e06a43d14d2383c602a44654d21864e06a44b183229a3b06bc0d686e885bf0d0c465802f03c2042416f4d19894a0eda67cd04719f238e2686c2b520760a3a54ec273153934260aa858f1f9a061a681c3bd262d33ce6258cf318a118b6316940b0aed0256314809499f71a542d84a038d2a280a67cd047277133de2c7915499e7134c6274cf186820782675c4a1030d339e03381550741041e07f8107095933561b2810a999f3c54665c16f1d0d3326464802f01fe0622661ce4707e23c3a65ccf191c7e0fdc7834cb39cba432a657c50d158213645f84ca18b220dda64ec15f0d3209cc16f4c998b421a6a648c95d1549305e60b8af105d62b3a60bc2e905ea305a645caf318f70cec54b4c1da6fa30724cbc9f521050b9e2ed86e885cb265c17382f305c90b9e1738ab698b3077c0f6818498af2ad49a18bc698ab16149c38f2c86530ca437089f898871624298867a987f0bac5cb4c238e3a1c3c3634bfd8dc21b944824bf7a912219a5f0c5a328152f5639081ed099d24062f58900973704a40174b7d8e2a2df25c8c8f30d852e1639081ed26fe35ba173c2e715512df62f589f496e717643744b558d1608c259ec53121c527b600f89ec962301cc1d04b0b87ae1132584d02d160351b43cb4ae380e60e7a570c9f503dd2b2617e895b0d892a7617d9082952b3f2c3484a4b8bb61b842bb431798d20c5c6354a47a15e1a542bb4a3b958e0bb45e9431797da2bcc18b8c18942728041748a3a941b0fd47864a03871a16c24fdd20d00ed27e6372857693ef1c641ce49f58d2e1a4c2bb49ab950226aa2f2c5e503dd27ce25286c893df1ae435e81ee93db009c0b049eb832e439a4f4c6430dd1279604f80de93c7082c0e549e197360ba455b411ba066046a4eec8f30d8927567368e4e8ad3275438a856893b30a84286416d82ea05b474e49d7843e10ac21982d30bb215da4eac66b13a71ca438049d1838e07040f042a385463a1a4e7c279005d27262c7841d22a90a161428576938f23cc18149c584f60ac2445c6a711164f022e9c41f0ba5270684588d8937b23dc0f049b9820600ba4d9c059254926be8e7828902ae25ea4d0c34104f214d4017499d91923eb24ccca4b05d6299a4cbc50d25d62a9a4c9d49b0a192646054802e930b094c2f542a385463c6a4c1c2e9184525ee25b82dd0b4217224bcc2eb182925de46284ca92eb20ac26d49738e421c4c363497189a204624b4c31d04bd258e219828a92b312c4079862722fe25f24abc1ad12a706a401748bb808a05ec0bf8535117603140de83c2925302941f349258b0e51c2488c1dd211923f61a1815303c11e7e01381af0f3e13f247cc92524fd2376185872d041e1a3c0a993ff133a1b2a466c90125711b8e1ec86e328ba114245dc1410a6a011408f80c4916307bc0398f569123083c447c1550311221621d902c80cb019403081e090f7116c5084873806e0fec4bc484d8afa3e72425c585208920e641c884d24a9205e05181e08f730c2c0c547b785f223723bdc68d0d951c9e1d584ce8e3f1c7c39381750e6f05bc73f47279c2605c4704471fa716387a039c07312511c6603989108e2301cc45d464180e6190235fc073255d176603985d88c7b01cca4e463780e6514a316c073281118ae0398cca8b5b01cc9f5453580e64bf2299c0730c7914c603986368a5f01cc7bb44bb80e6503a21ac07324a110ce03990a6879b01cc880410780e6041a1e3c07317c10f0e0398fb086bb01cc2d6430980e62242181c073119909c60398736849b01cc40b41f380e6093207fc07301fd07be039872683c301cc0f9411991e61b1a072c073037a49c204ac57d10e61952039c53500e604641ac809503c202ac686916501ca17b4684849d03dd03966bf853500e602540f08d0d22ca046407283fb007614c445f8d5b1ae6260c6b0835d0962023c21987df0e661fac1be854f079907866738095023207842c185851a1207246bf91f11b09078608c82711af202540f0835b0fca213c4c18d0912c635cc2548d850c4e457a138c53500e645948eb80e5023207846ad8d6106b610cc13841ef847a25ea04ac095023200f41ae81e181ca04641f683f90a6214d46bf88bf1ac1025604a81e10fc2215408c80731af2480c2bf8d730c5a07ba0f0c7df0e66361424d8d6d1ae614d403991651ab625f4184409586061f8442a81e11ab604642c287df069201cc4ba83c31afe25cc11e8d41042602521e1c73301ca)))) (q (q (ReplayFast.packedGroup 6 0x3dac4e151218d4e391288fc42108f13c1675891ef1e09200e401935ca23b1c644834d2587ea3c42279d10d09e600bc06d81e09883050419183211a4a292a198c33d06623102784c6b91e1144662568fcb293d445e01d8e3e9d933b2478d51119e4e0a6c7685105944a117c5ba51038e2a1c743908a469253177449451019c863bc41fa8f0aa1f33edc73250e79e360a9474350e5814e0c7c12b50cb84e62a7438a8322a0334ec45b54dd18dca3742493d019124d432636f84fca18f00dc029926892f325e463350c596820bac5b04fff984e14341758bd2878f0f1c79f8ffea1771b6c3804c2785c60bc461350b798220bac62850af94e60cec50f50ad93ea41e2489c7e306420794489491192a2244280cc0bf0176232480c49ad935a42b240bc09f102d42b628682eb179d3ffe1e38ffea157040c31541b3873e2b8c00f81b2934b269450950a794e20bd45045097887e0782849c44d1f6203741cf508d881a20ca844caf305d230622f3c31f0bcd05760ae9088a11707ac9d58d229b2b4c3c6ca850ca11303749a34d459f3a3512842c1eb1a4541be05081e0a0d341a4589c2ef1625320e9c18c82a0d3143417a8ac696270bc45895067824e06f4039802ea0bf00dc709505d961a2c542698b16a0933f5457d49cfa76e273c1915047a76e0c8c13c8327005e078c0f2806aa08b45bc96b50438cc219cc2bb48f1817e02ec47850418a6a031281ecf6914e5356e4dd8d5b17053cfe129857690b30ac442c82b69e7b04941844f3983d651aa13ed3d704f923fe593832d17450fb61f68f3d11fe3ce2439c58310e532469b5895d09b22d4a4aec95d19220cb457244c3894e062a244c48909860f82749c3f71e7d38a6714816f1d251ba6504845f15e9179e2f386e8873350341cc446982aa291c316871d08d2395a7ebcfd71dc1339e67383baa0732b8c228471184361c4281ac1df03da0632819c1dd207140962d18ae2a04710d42bb500593ea0b721ccd293073249242d582dc9fff42842bb4ff1a6ea313a22cc45902153fb60f787190d35019600f81b300c93fae4fa82d88bc7178c2f38270995335fc14749758fca1a9c4ba46599952135c64f46538cb2152c3294fe9a43a045a7a8cf5124652e6e09e8b9a9fcf0db40174fe5a05a0eea7f1c60f20ad3f7608483269faf0a847934fc99afe0a327e3d18b1fad3f061458fcb29093eee5f8891714813ede232846114893ec646d84489f5b18dc147855f26b530f661e922898832b9462284d518812f7e5ef832f180d30e6195833918712dfe629833b16ad2d3e5a7832f16fd3eae61c832d16dd3e868268c4e9f3b0ce419b8b629ecb3d941cf496d92da31a27c9d13727ce2fb23f9c4b10fe53e4661a832f1909116622c89aa9f1f1764a2c4c93a6d6119c7b4445b88b62a2c22f8c9288b7116c2338a7a96e32d4c61e8c9109ae2dc261ec33b18793e2e307860d16451cd639a8b3306762fd2536ca0914de13545364f77854e175a775cef705363b1a699c5f91a653ade7638eef1d6e0e0c7754735866e1cd20d3c1a703953be67f28ef89ecf3b4c8a08f1e9ecb1e8c38c4f5f9b321cbc2ec4f5d87120f542bb4dcb83c6372a7aac46710f53d4e39087130d852df638e8b7c9e9f398466a4f4d8ab640f27a0c03d20853cde0178d7f820a35fa501ca030db53cce39693a689df2ce459f8b3509de2cca739ce7309a13c3e5228a0109aa290a784c5d90bc90f862f083e09e0f09b45f54cf1a64e18ec084810519e20a221f3c5e107cd3bf6a3786ff22953be67768f671c7d1b1639486c48bcb19a46cc45e18bc21792723ca6b1c8d3b3e8a58d989d930a6c7664eb985ea4b925f3cbe711522faa74ec10326d121ee43d8a0a9ce7179c2f189ee9cdb2e0c23393489cd728242338afa9ccf0d0c34785d89ccb29042338bf09cc7156c8c1462da0ce18b2730c465135527762ff89dc9cbf1ca44ee4e5da75e2bc272dc3ab08a92f565ea8a4695c30d0c5704d338bfe34ca72cd1b10959394e18e9199051d394695d92209c8f29bc22f8c709c831c5438586c29c7b40dc6568d3a9c773a5c0dc8e6a9c0b1c7438b864711b537fe7de91ee968b2d145508dad164d34ce3948d329bf7077c0e5485f889a217a6f9c8db089d37ae38a87170b61379e5b2845b16d53796643833b16d9378e2b6944c9bc3282453884d714d9377e25684ff092d377676382991d01376e25682b5021a253c24b4dd99db638dc1fa8ed69ba309cc1914dcb83b6072a111c29b04450c6622d83189b5b08046d648fb828223ea41cc03d1071372631d894e8baf15b42eb427b8dc209ea371c6130dc518be31d862e9b8f105ca0b49c988be4172246c3b1139105660ac848c81db019c0764dc1810a01fc6ddc141005d0d7610f835c815b117c0564daf806a3fc2435c03710d536b6307945e802315f40084199842a0662454c60d11513226a4990d08e9708743a548d3a5a6234a22ecc8908ba31cc26c8af49913282426c8a7088b3116423191031606135c64443f997722c8419a8ba087db0fb41fc948687db3d041f68f46850b06a41424daba31646c2151c2a31db90fa6217850507d12e0e5c1833906762cea6adc3371ab50b6e16d92d31195368e0a0811f13c5366ea3a8ed697072e0c19b8c0689e7148c27984ac9b2f127427e48f1a5a623c26cac2ef15e1) (ReplayFast.packedGroup 6 0x270c7568dff1e01244e48987330fbe273477886a71ded27364e188771c0d244e78286a71c3e3ee477f4879861e0cd44b743558d020d523f3c60d0c1e3e2c19d8bbe89df02842878453014207cc12e85ed05c21f9c286919f08da144c27f8735269222fc88086b90d4e391405a84ee8fcf07cc050825d0a2613fc6a2873508da22fc98186bd8d7a39145068ef28d7b440435386b99a4a3bda0d3c46d1fc9028611f80a10482069c1df8301060e07cc12d8d451f260d0444e90b90e161c5c2ed89630a3a51bc74e41af86560ce457241a7a23e028418381f304ba06bc35e86b90cba1f9c0ef8725068211f425481a68fcf02840d786bd08423c220d7c241047e0eec050830b06020c1c0f9825b04ba390421084530bda0b846f18475035e44643e7cfd517a506be1c581411f1a06bc191847c8d9f0a64743456f8a02471a274d47b205906be09c812711ee2642050c1f304b60b840d780a1048213a428e8233060a18040a085ed278a15bc52f86cf04f6242446d8cfb22264132367d3c519264d022b7d36d0add13a605081af0a3a07cc6a240a181420a440f98e631bc6244c0d7814104b613a46cc82a90c9a089424d89cd1a7113a643c80a103e6244c0d7825b04ba0b846f185ed0fce04ec28481a1056a12b40fa81dd08f6456c85c86cf0e2e15bc6fa8f79089a0d141e087d90f9e13a4630846314c515be7ea856f175d1f9e291918b0fce2736529832f23ad21e617c80a183e6244c0d7825b04ba0b8443c830d01422cba4c9d0e723d1028628483431bc6438c170899323d23e844e6911121ce33e416681c501424ab24c9cde321c6444c4c98797093a439c19c91d6965f148c8c5909f22263ada43cc1f31bc6438c48981af04b609741708879025e278c10581e503ce06947e4949f23d121e6291918b16fe2cbc43c913c965f475c19d8d489247191c2284913884211e40d7c1af10f708fc8e8484990f6117c58144f98642078c48944f388ca28440bb8a4c8707119422b8a768663183c42441af884207cc120823f04b6097423a81af05f2378c731872f02820eec1c3869b0662012c6ed849b05523d7c0f381ed021e2642198c441025204f409d84f9132106be0f98de3048208fc12d825d0bda438c23a845302820b841dd844308760e2c1c381af061a0d0c198804b095a348c1c1850911f646c40fa949f1186481a1c1c21109e50cc61c3843b0882050424e8331037e04e4093899086631cbc291918b21560cc488883828663230c1988b2e835f05040d7804b1ffa12b44f1910d132106be1c58123025e23440998991035e148a0d0c1a11a19191e06d89228c5b17649d181ee83e709040a085f90bfe34f437f81f2892b0cac5a541f38a22090411985f90c0617fc0a082e103e60c1424a862d1bea1bdc37e89cd2226440c323890711b633ea50dc141068209ec88e90468c5b12540f982f904b60b8428f86f70dfa18b43f346479eee122c323462d8bf217fc0a0834104f640a48078907054e078c38c862d1bb51f9e7ea8d66892b09043f384948c2f39945a88467143507ce12082330fce17e430185ff047e096c12e85ed05c24744283851f0dee1bf430b830d1a0607cc45f8be719f23e825f3c14117ce446467c849d02fa30b46794d038a3e050417091d5139a446424e817d185a33cc67c9231201e11846b341f39e2a358c0a081f3256a47c20f9c14113764464091813312a207cc9188cf919e5185e37e86f702820d0c4fa917915c236ac52f8617117e340c7ac8fa09b57050446d8dab25b63ade4e68b449b57444c98b839325dd21e687391fb1d911f9e2fc8603047e05043f382410a2221e4821488b91b611ca43cd15f08f11f9e28884530c0608fc0a0825b04ba0b8428f86fd048211e423a83bb22be110421d89070fce175c45284328fcf18943759029111621e43f38d510a663ada445cfd5203121e68888eeb1a4a0a6c769888b1c211f9e7b58d250cae21e43f389c32782381a449cdab112548366bf8636a4170cdc5ab5207a09a15bc5c75063a6521f7a5a2c26d16a1296652c8b4513ce40625a2d36d20c603a405a8b4494b309b452c8a24a4071c3c2d8520191da061a8ffc1b91d1947f657b907e99f70e4c67d51f191b6291a8f5c35d120d47a65f58a3f23cf119c7ea5097a462425a8cfcb8b233e28fa616d1030999294e52984671859477e51f846717d52f3e8ea8bcea3bb3f545a841c5838a06fc0f051d98672314a8ebd18318a5475651f846517c9185e37b863d0e32185a8e8c241077d321e2d0863c986f30dc5b68335190d473605488c4a393398c8ac90c8a38f41b40174e5d9762183c72e51c5962e0cec55149cd9f4241344e651bb88ea26461c5844308762642692cd251c9146ce0718cb4a35f1cbc8a7519f840a15ba5e7cabf171636b45e7519d8c8642e25e9cbd3171e36b45635199816a3da28c1c46514d131165d98c191b5a2bca501c71714052d168268b4494b341341968a5897bf2f7c19c832b1889416682c8344a2ff055426691758e1a45928b8cabd065e2b2a2b7c60f20fd102e205856ea2bf0efc8af83baa2cb1c5438e8a46a2bf0e2423a51539f1a0a2c0a78186a29f17ec1c6929b086624228a6ce25053638428a0c0b501cd44f65988a3f17da43bc5c55059a0b2188a896ce8d054a3caa1c1cf1d1d7a3c2c1c18ed09387)) (q (ReplayFast.packedGroup 6 0x6824a7c1f10e4a11320d0c02b007229445c890e703420b848f444f3848234f20d0c02b00720684248c42719e50686183802b03422e4415a825b0e5e104421393c70a46378c2ed86410922253a0d0c307005600e452884990dfa17e40a0858f0bda0b841828a1b26da440c61681ed0c7a181c83f403984ba00ac2c785ed09e6104401c8a5903420d949ad8a531722290c226838321ce0c2c5704b91894e00aa570c2e106021f3a529c02b09e60d9452c825b0a46462c23e41a1807200ac279841104ba163c20e83af0746294c9ad8e4108a2129c0d04a59860e00e2529c41d08e9280e1c48615089122be0d180a88c2f176c1a082250c82348201cc4f30056104412e858f084e129c9e3935b0bb6068452b844d070600e20d0c1e514864c7201cc4f30056109c9e385db1bc6163c9ad841104b60b8401c81a1217218467ea8bde83431cbc2918617195a11f201cc4f30056109c12093c70bb6378c2c7935b094e1cbc208825b04ba17b41708291056a185c52190b914ae113432081a122b607d401c8fd5065e41fc5d18611187519061a182cf0bb1185e291861726360b3c4574617a8fe2e7a279c2410bf20504015858f0dfa2e4437b86fd0056129c120823f0bf2180c12d825d0282163c2f68641077a13cc5018383070e0e242bb8a531ffa403c4f1861694a708cc0a082e1061a2b8496d8f4f0a3e294a501c23f05c2439c5018ffd13c62f52501c23305c20c346448a1a89e708fc1208641077a00ac25382330bf2180c12d81410b1e17b417082f9060a0ad45018e57253609ec50d8f4f0a3e413487b936d068a4db43ea84f32031286e78a851f1fd1280e37e85f90c060504015858f140637d450d863d21ee35bc73089f09407280c0f6915d1859286e2f682e11bea18f428f8fe91add190637b86fd0056129c11f85f90c06096c12e81410b1e17b4170845308ea286c52c943105fe3ff480789e30c82181c21e836d240207d483f464188a61904a4f8bd59faa2f9a52cc47508a608cc0a082e1061a3c2457088db25b6147c7f48a52943700ac22984a7046608fc12d85ed05c20be418282b51436181c28f936d20fd286e01583a308a61bdc37e85f90c0605042c785ed05c22f541b6851f143608447f48d6f241a031c52c4fe99566183c8fe4a87889a112c30a839e950719140868f7894a3107423c49eb9452294454389eb15053f964d980889f432d7c5ad84d5152d295e52b84789f17083c6bf4f798c8e3dae46d844c80c3112422580610e4529e6232845714f129d6232845714e90b7e850822503b207940d682cf00d60b7a7acc4991eaf1324265870d251d0196010821f085613fc2a18064807300e478d857d1e2d00e67ab8e3f00723a1a7abce3f1d0e3c4c8f68f1a9e7b083c0c34bdda4762f72784c3a321a1248e0a083a3124611d252bc3a308a9288e78484d714460cb452b4f09940a0cb44fe4e519d3a394275bc72b28f11e9e02087a69d5b165c5f94e658c8e113a723c341050d38be36090c89bff017c1d58f56961700bc3238b0a9beb16ac85f4ddb9cc2042a6d5c25104f237023eec70d22ca16ac3ee4ccb8c8e18d42254b41968211f2370c3270dc20a2a62bcccb1c352f0e0e190669567315c5e18ab3156d2f0e62b93431785359e2868a4509b228026a4cde319323e3a69cc2870c860c9a692c06301bd111622283b89a471bcc37c85ac8a6710cc2998ec91a712fbe456907e814302845f74d0d8fb6228a681cfe900ed0d565288a7b14b60d545434cf98e064152679cf7908ca11845324c939da60a6c7954c31821a522a199cc3506663212501ca03148d307e7f18b8c9567134c26c8ab297cf2e3c59d8bf1127a29125f1c46f077d2f662a085d927f1069e0d383be97a700dc01e8e0889d313a46d04b9f929e148a5bbc0bb017e00ba5a2c0bb017e2d125a5c21f08563cf25a2c20b023e24aa5a0c04525ae484c0808320965f2f641968b3094d741c43cb8da08707391c535838295cb0be46d04a53968a185e5a884610c2d290e0f281dd039528361df8443077527369b28fcb095925be95a8908880310041df462d92a20e2c21d933311a113be3538e2e880318b41dd41f39ff6438a050cb37016a290a015c241014207cc11f825b08020efc2898d450d7a00ac15482250a1e51ba015c0a10802144c11f83bf03e61af412d850f09de0474720802a8d7b25bc19d8c3089df07cc11f8401077e02842898d4504b609742f68b7f05f20c1427786bd23ae119419d8a1c8d7b0efc2f682e11cba38fc35e85dd24620c841538e8703722c7c54b88799b5a2d02277cb7f09de25bc71f9199188913be8eb84651ed1100605081f308021cb428984ef0ce21b0c784846f1a891b0e1a0847c89df028420081f304b60c1c39686c30d1e202c7208f530a26348423e44018142143c12e823f0802096c0f980a109de0ab402582a90a2616340a085ed1b32456411285432402114c170895d17c6187c30782f90fce11b46228879173d13be8718de31ff611bc7c944018142143c05085ed047e07cc277825d0a2613fc22982e104660be41828401117e27344e1ca0d13860cec5bb4a0d98522f2c6d68b16939b114c35e8805900a244c4e1c60d23f9244e19d8b64900b2ee457f8dad183d100622985ed086211b45bf8e5d0d7a0f0421d89130c4621b440284010806) (q (ReplayFast.packedGroup 6 0x9740118085046a4a4c0d680ff076210449e3908505ba1c342a281d9214211f20d6ca5921b6370207fc4ff1cb1008e288802d02020adc011806504b6398c123822b01fe219c0d382df278d03fe0328023005a091c115851101fe040415b825d0686050416981ad278e176423e827f1efe3f9a0d6ce630bda0efc0d3846d213e46b435c402384861444a2c85df124a01940168101056e050412e823700460b6416b870d03b642142a283af0095008e94994590bbe050423e827f2316428472c81e5035a0db41d28023005d01960168101056e1444032825b0ed229646e08d7308f91da66f1828b051206a44e690a1278d019601682b71bc6398c3b4824704b6368411883bd077600849e4828b044a01923b4c02d056e378c73185c528b2176c2ef82df050b0a2c1428288834f0eec1df846d074104063b481a701fe14444cf898b0202096c190847c8ed3129c0d3807f010a01b4088802d01fe14440a082b102062e6c24e824304ba08d43b482b904e61e5c350c06d05f62d4c4ae82010f0a0edc1bc880514ea0fe47708ee310fa1dfc30788a30d4231f489c8c32900b119478a8e3f09ae02d45a74785875629d43f9476981fe00b427f82b10a22378c2f6828f276e1da42f7846d0f0a30747708f611bc91e166cd8447949e119422347699efe050499981dd0c8e151422988051bb2111e5278b470ca2039c0fc87690f0a06ec0cb84470676329a0d3c0ff034e269c01685111bc6398c253849d14b60eec1df846d07421e5c9398689048d296e288892501fe069c2539045005a17b435cc7351bb24d4c48982a10d71201660e88048ca3293c05a8b46834f069c386802d01fe14446f18e630bda05042a084a7077e0ee4a2c89250bbe19449208a2307420f745cd4a23846e4a4a328c70f0e1a21647bf90a1210212740f181e5099a113451191c51bca392c3288a7902ea386a511ca23183a0fc61f888049447392c3288a4f168e1aac2328e70834f00b42538a23048e0eec0d38ebf1b41288e01682b1020614446f18f8701fe398c0a085c51f1e23644928a5b03b207742a183c7089a3eb434c8b530b6629d47708b712372288a52dc5110282378c46c802d0b8a0ac407f8e630a8a0ea424e813d14b60ae413989d70fe62ac653a8b528fe73b7c7508ee10fe63b6253ac2f512b9296ea2c85db1bc63e1c42c8d49276e25da34dc20f077e11b434d4a598fc611f234dcce7031903fe90d8087041e14446f1802d031640cc81a8ff701fe4bdc145869b0e160c9423e469b9bc6486c731808724b21a6c107818d206a176493a8d49278e339a529cf4b054a3a52528c22d05b928a62df89d5845a091a489c50d10f224f446bc2f5154d21e617a8a908fcf119412389d5043e02d43d58b188dd335fc1434617a57a3a2a279d29b09910e361c684c8805b00e4289802c8923109c01542fd84f609e47bc42fb9ed2296c1968a28805b00ac213802b005a163c1bb801922aa3f3401c85ed05f61cb417e841126b618147318de31cce0c1c145949f179e083c6848ffd286241ec81c912685fb00ac2c781410bf213ca17dc039005a0bec2888d4485f700ac016858f06ee45547e680390a2218146f185db05fa0bec7fe849085fb0be401c802b0b1e00b47e683770a22104430285db0bda096c8aa935b1cc6378c17e80150dd242840f2861708a63d64226839c8c2f17b46228c7b067621e458f42fd802a0e7c30b824105c211cc17e93b30676475a17ec2fd1cb9185e22882f903ca124660086e8805b00ac1b2802c86ab07e423280b51ee90b7e112847c805b097412d802d028200ac248841106da23b401c823f094e3cf2016c4910056163c302935b06aa00e412d802d0e5a185c23e402d80560d54186802d09321e5a016c25b06aa0c3412e814100561244208803904660db4842823f0b1e129c27f82df0fce378c302814105c211f49a48735044a09fc7bc846521ce143446b8af7068a0cec3ec8b39005a2cd246bcbff09ae2b2a3f3d3490e6a19062328f1485bf163c302814107460b7c23e4355860a0d52277c4650c810d56015836509de114c0158491082200e412d825d0282163c9ad86050bb60d5485093b703b2079408e8545089a1c341b684991a9e0fc61f884650c82117c48943f193d642bc53c8a7509ae3c2c1f88e4286ab0c1c17c8491048213bc229823f077a00ac01c82e10fce13fc46b83548c83117c63a43558c820d5422f846518790d5681e8f6906a91f9e2c78de31cc64d6c2298411094e13fc15a826b051e00841d0844d018e25745a982010fce11941a28a1b8e361f544c9c7bf249913be18284ee8dd30064024933889df00ac1b284ef047e00e4248824111ae17b417086e889df00ac1b6858f092218142ed803904b605044c989cf060e13ba4f5ca1513870cec4fe44ef8c0a089485081e31bc637447c683411cc617b41708241046608fc34d850117b2270c17ec4ef15ee0bf24c9c30717221244120823f00720b842f6895d16a613bc23686e889df264c78a816f09de38b24c9ce971d361a9c74c47e79ed227aa374c7e723f915ce2b986e88c8329e480a44918a2200e217ed07f034318343078ab0807300ac01c8491005600e40d0825b05fa29441708b9113250bf62c7813b0a3a147c15a83770c0a378c00c85db21720a3c17e872f0c81068601580390922) (ReplayFast.packedGroup 6 0xef2529c587149716fc2bb4a2994a62c2a035c3a900d513d64fa84f4824b3de422681251485235e3bf92131ef517663bf92731ef50bf6011850f005a235c15b829104b6008c30085fb0c0610b42138421082a050428e8a29010a090c11a849d0bb20bf452d8c91133d0bf6158814113120bf44cf89471ec243fa514c02d0562008c3018427084205041df8a290b7e267c484827b1921267e78a89471dc1235e011850f005a096c0118603084e10842f681410e5e235c5258243076e14744cf8c9094b74214802499f810a01fc30085fb0c06109c1a08c41133e453c7284a4b8bda008c213802d11ae096c3018421077e16cc2df851d0d8632440a080230c0217b428e936d1212180c3978a4b064610cc140860715764e8246bcfd711ae3b8252cca4b2171294e1c58e64945328a413b8908939b078c0f591cc932344142338d0e928f311c2338a4e924f005c90b49138272049c01748eb85163f7414448d7a0d24d4c41c82070c1e119c82b489b841a23ea060c0c1009521f621080228fcf50c43f3480582e205d470547e79ffa0eec8978b108f9f087c1234769925241bc9564023805a008a2ecc0a11e363bb471f8f1300764e5227ad08511d5008e2ec84f50276008a2ecc2b709eb00b427a4309843e10ac18444f580461da40118513100a14343f385d909ea378c01185ed21f221f48fd889b10ce1f3a44dcac5115a481a43ec25b0a1a378c44e9273093a1e5c5628ee0900b13d46f185d91ef6008c93987e70bda144c402849d0f2e376c7eb4805893a1e5c7eb8ab30c1e2fba3f3c4f5004620142f685130fcd20e646b850c900b008c27a8de30bb217b428993531ef649cc8348691040e127429e879710823f5c431913b1565176601185130bb11e165fa832f17b517663bf850d09ea17b42ec85870fce251a3bfc77f05420a7c748477f9dce0a9473f45d98046097452184f50bda45649ad877f14ae11341c185d90fce3b723bfc02304b613d430285db21724d6c8ac825d1486398c0da85ed0e5e1dfc28690f90fce3b7472d87848fcf43e4286906926a6081c9fd94b10d521c0c307801d17251e1687c81411dba11d40d68451048e0e1c6d089d7158a3cd474a8f4b10723cea3bfcde31ef63a74146476982820974097820b124e408488786c1810601f401746b98e1a440a348d06926a6118c9b14623807647da2d8c087212113d628f802285bf3b741508f1a85ab255455141ad88ea06361d4845081433d0c7a286ab0d5a3dba01cc9f50aee236c2df822d071216c2011c18d0142008c01c82d5035a17b47bd8fd70c4617649dd8ab3021626ac307846504b6224c9b684f505bd188e16a8023007206b40508f7b133e28a40c68fd70c46378c8fd825b09e5188e9b685ed0282241c9588ab3021626ac30784651fd213d682a9068831b0b540438f730142008c01c8f7b0206097412d8ff7031a17142c781330d71063616a80871ee6028401180391ef6040c514825d04b63fdc0a081ad031a17e485682370d2106366f1872f26b60f1c8fd40a1804600e416a81ad0bda097405084f517ce43e4136850d195e230c6b393bb252611d411a82370fcd02860118039010e062c16a80230072096c2f681ad17ce1434050818d1dc1177e5258326831b021c7fb814109a6177c7b040a185aa008c2f681ad17ce14340a98087007206340fa90f904b60974050853f1082218c7fb862302461a4609984a70d71188e2f685b30c4502860438ff702821aac35684d3024604cc05085df8b8a08dc2ef40a1a1f21ae47b78e771e1202822efd293215a42845ee44f5a6c6244c9a94401816a426216ac1ad004600e42f6825b04ba0b547bd8fcb09ea2aec20085d905bf294c16f83870d2110067bd84f5157617b487e9213080249cc8c580170092078c0f2863f255a177c229838320d6392c0858ee08bbf3b7423a889b1fd23b8227ac08703163fdc20042d5835a008c2f690f917ce0b5455d8fd485ab06b401190f904b600e4043818b1fee100419091dd035a008c01c80870316096c7fb8401064217b45f3850d02820b542698bdd09ea11f22ecc47507060a8a27ad01f256a241a200d27321a6403c6f142d597ce43e428690f5040e0bac7f18b86835b008c01c82b7094e008c0d6872f04ba096c01c8de31f0e0adc15881030282177c97b8211027a100403f82351b82148c24e86c1239213d438a82d520de13f227ac2dd210a13d41ed930703dd1006158827325ee04f46f18f870e5e398c20082470b8a51647c791590bb60b540a08523093a365c71781e500d614041d4838319223c52200c13d1bc6040c0a08237205e0b4c35c8b9b0bb2347420046b982820eec8dd83be8bbf008c0d6825b0072378c15b82b102062e7a279d18b0a450e4611b902f046106b60118039056e129c2ff85f9004600e415b814104b6097409e81ad06864cd44fa88eb120e4214283863d0c2a46b20d6c02300720adc09e825d04b64bdc2ff85f90562040c08885ed02821b640d684f322b64b0480789cf03c6079403f8391045e01aa279c2110bda050437e8ee105be30b488181e303d607b4279900f24190b7e6ed8fe8835b05046238c1d149e2d1c328846327f634c471f88890b6601b423a819113220eea080c15301ff27d4475406586860efc0d3869917b1008e0168101056e14440a0806504b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114209bc13700950f7e5ec83de89cf444c468907a863724aca52411b97fa22d2078c62901e2046a0cfc20109ae19fc17a8d2c82f30bd433f84d70c1e03340ff81490a564cf487987d50fb21f443c0882103ae1e440bc84bf0122139c07c831b00de01c40cf43df88da0e1c1ef8941089d2f9e06781ff08ae0bd499e8bdda0fe1f643b7880d24f203a25ecc46d070e1c3c38e9290850b0a141df4bd58ba2093a5e8c03b2411196e104820115f517de39485fd0bee196a272cdd509ca33b25e7c2e905de2f425cfc07b1fed2e4652e845f1891037e02c80de8f4f017c3d3410f83ca043a5c3c39316e12d660249412837707e405a81ba81b32d6406c8b1e96e74dcc5b04b5ba10e4f348524b2f9026120a550d13106ed2a5e78882a51d092a56710816f1d19169e2d38e6e94df019c0b045e796c22d6c26b8a96892f05bc7474107895a041c28489d1118a125a219c4330bce07ba0a6cc1315d605345674a538b3208a250dc25504bd27765f685f317c9275e38787170e01274e0a78d78938f3c8c30c8f24933f351480b899e93831c641cf499f965e125619b849493234e6477649638dfe275a43cd20b17c91e5663582eb1831063e62a818e8dd334fc3ca4069843201a401745df8282177a18ec31d0dd10896112887889ef13dc5b945bb8b76274a4a9c70d0e2a474a39fc5850e7d24ae8c7925d0d2a400247dc8fb1e52160479548fb8afa15ec79648af971e4d345fc487984f615da42fcd3922a51b3e3678ecc821f07ac0878646906f3f3c1678cac8447088c75e47f3a09a29ba27dc4fb07c51dde12587768d43434454a46239d3a14ca2b7d1211c9114ce723896289eb146c01144e9812e037a22ecbff09aa301a22dc07d1255111e3568bf287f31c3490143f186722f220fec1fd03a22222190c3210fc6254a1c8caa122162a8a184c0a105be1432093c12706110e3643c850c850b263c1dc41ada8960fec31141258bf2271a026c04d00cb00ac252802c809b01341b2804d00ca0e9c1d88243024a48b468c8022824b049477e8022824b013403283a704860ec468c87dc80cb01340328557094a008a032c14100ca008c76785f9208627742df824680cb013425287dc809b01342fd86030ade0a14299858d04ba096c0a08421082a4bdc332851d0936143c5298577071a13a4501806d010a13d44cf89ab1566033448b8c471dba264419d845a809b15bc299867700ca090c11b85b30a6636642ed856f050a4bdc2c691591bc6398c12e825b0bda0504254849b055e012c0268125183a3b840d689cf14b2411c0338501071e0fc20d6cc1d051e0414223851307f240f44ae860f03fe4e82092c5b302820ae4949908b131222ac0928ee1088e1fcc6f0851306f20ea45a991b912ba3de441b8c6c824b429c55893fb0a26320a026c25d00ca090c29982850952012c2b7849b046e36642ed92f70b1a45649ad8e6304b617b40a0804d024a296482383a91c96293c32884651c7d04966ec85b3149e4fec62385131561013614882b9252626244559101009a2ac472583a90fe501360258f71028206d42898a43072226ac0d6802f08ca3a1c62b804d1a06386a032c5331b32176c2b782850b1a45649ad8de31cc6097412d85ed0282019411a807f010a273c042807f25ee0504254849b055e38bc13581250d4230741478ee1020a111c2898c3712ba40f450d88a2888f042c7c884cb1faa0e1c22e4125855e021497b91010d420a3c6ec806d024a144c223817112b90496527806d028251fc6238a4327f6245c72d86ad024a433a350c2b9252622ac6e086a10723290c45740659cc6091c1c883bb1b4e40bc731858d0952019415782d31ebd18b6254818a8adf14cc142856f0c06096c0f9c51d03e513a612383bf077611ac274456f8a663bf4142c5330ce215bc042807f046a171c8a38141273634cc80185330b1a097412d82850bf6197420a8a5b11d61474620847c850b15bc042807f046a171c8a38141273634cc80185330b1a097412d8e631b32378c8ac869b050a0894316851308f918b69cd862c8d37421425b462d8b1a45647318141093612a471785231486372c72d946b10bd15be29986710b8e091c1dd85af0a6605042b785fb09a115be2e3939b048e0eec6d08f330b5e40bc10f83bf228e0504699853304ba096c23a856f2056009431691f88adf0efc23a83bb070e114c2c691590bda050424d84a9009638bc2918a5911f607d44e0856f0d36307c5f849c1895244042b7c56f0d371c7c0d7456f9e1e1eac5c9832f171114ce3ee82fd0046021c30192e704ba1f7417e80871fee008c30085fb206a062c12d81410d36091c52993f9026614742878123082a1cbc011814111da15bc4e08e6d0a651f762e386c88d37050410f8237046a10ac81786c9077e0eec17e80230b5e368434d85fb0c021f7480391af2105277633086f30df247aa0f9c1f308f9275e2fc86fd13b922d645a89d693070bd44c140e583ce03925b8c6b925952d3e87e877e8147028c729438d8d2a0e32588c61519f52b262f490e493731cb43bd49af843a26e2176c63b135d05de17681768027086c00949018e3a24024ebc68f1591268610e89a0923308744eb40e583b20392359c6b31231240e0a0890295c333548894ac58c12182c3c74283850608b44844a2988d628a253ac2471b42) (ReplayFast.packedGroup 6 0x168c13e478598721e12401c80323dd22a6180948e8ad30c1c2b448798e5a1b2c7998b54904b0be406948238da2298a33dc461264917062e28a4a8b5740cc228439d809a0e72248c51119e50e7628f887900ca304c5d4825b00ca05042ff85ed0e3609ec807918b275a241c0f289290922236c1ce4491982211cc6248b911dba22a46d690b7189e186c573439d889a11444b08478872f133426585ab07390e4e33685c10d910c9608f8615089a07ac0ee84490726168c5018187064a0e5c08e8491060e19ec1708beb17d22afc26a8f068cf715ac2b2855b1e2a34f419c89868923185422681dd072e0474192811f08920e4c2d585a3140612444e3830723be07740f581870bce33cc9e7896d0a3a0cf47d044918c2a280c2268325072e077408e849119e5179e5778467140d0e5e501861508920de41c9844d018e077408f81eb030e0c9417083970bce19ec8268c6715de4a7c41287db17cd19ee30a844d03ba031c224837914061514395850f0cf6299c50387a7a53e208c1ab467b8aca156c3028205068a1f543ec88210ede19ec73a80ab08ca03a233dcc51253e2b9a2f3cc5d175a2bac53085e70a1e279c62d45e783fe312c2f38c5b08c623e22f3cc4b0a8a1cac30784651a3a41fa1cbd1130a22144c28784ff0bce0e5c5d68c4b14c2347449e43978a562bdc1a287d50fa220841cb819706761d140a48af2872f318c94f8aec864b047c30a84490b4616bc123411f8c2a113406d81eb03ba11241cb8a030ad6047c021802f011208fc7ec411f8cf6253c30a84490b4600ac364867b0c2a11340ee811d129e19ec2ad85650c2a1124226811f00561e9c50185af0b4607ac2b5900503ba01b40f280c70ace19c4254818920064604145832505f6245c9b547a78c2a11242d585a327a1047e30a8449072e280c33d844d01b615ac3d391f5007e311408f899c9a7f3c5c2bf8eec8f4f185422483971406113406d81dd03ca1e9a4a7c615089a036c0f581dd08920e5c501823f129e34fc8fa494f8c2a11241cb844d03ba08fc0f580db129e34fe0c4856b11a1253e501855b0c2a11241cb844d03ba036c11f894f22aa39542d785a30aca07ac2b590050cf601b4063856721ba460408e8cf3245a0a2c45b8fba988b0c2c8fa494f8ad6253c21747a79b4643740e5467b8cf6185422680db03d607740f2844907260e5c2d78a03047e1e9c2d7825d0aca156c2b59005119e437488981cb1dc2251c71d8b468f4f15942ad856b200a1e9c8fa856b119d1e9e3d3894f8086233c04447a7885e395467990b71db91b3636682b68cf7143c33d46cd8262437233dc615089216ac4a7867b0c7a398a33dc55b140618542248d3f089a07ac2d7856b0ace15946a486cd1caa19ec62287a7200a17645f24c458c2a11340ee8d49140611242d785a30d9a156c69f8e550aca159c0f5856b047e40145f28c4505164f6c8c0467b8ace156c288867a988b22dc4d68c448d9b185422483971406113406d894f23ea00fc36688bb047e15ac4ce4d498c2a11241cb844d01b6280c4a7856b1a9247d401f86cd060a22ec4ce4d498ab634fc72a81dd0a8a1cac2898b7e9a7f143c8aa4d398ba20662696c43b24b921762bf885c9a47514452f4d1d989617cc62f412b8282107c021805f154221ac2218155041e04ac47b90409a334f543ff91689a1f013467b4c878b0e4c242e48c871cc534260d791709a0747d48b6805900b6274248cc86712324a4a67dd2ab20e20b6216bc15b05ad24c63ef87e90fc23e9c3ac893099db02ac25380f681c303847d14ce78a1a0bac5eb4cd58aee32ce11690ac995f16346914b4582822d12360c20b0282278c88786c11ff9329e0978ca69957082c097830b0312329e10581412076408405f88c8991304bc2478151041605045a2903a8caf161432b456f8ade390a641cee30c323b7263ec21d1c06029c79b4c75856e1dfc2864c459dca310630c8ee2987b0abc25582b0985732cc6154c3592ae403a615cf471d26393a52accab13e914ce38682cf0a651c6e62b832d18561c6c63a8ade8e37315c196871b188a0c1c80a82e114aa310480c84d913cd1c6e62b832d187a3eac38d901505ea295445187d910863fcc2888c348e3730f47d58c450cd615a462b832d0e362e8263bc2eb0d0244d44514c57987a3eac6228c7718ae14445b54c778cd60c1c2b48307028217fc2fc88f326ed15a65f785688e37080461e8fab188a19ac0a085ed0bfe17e472f860f0b664e84174871b266a241262bd01516ae315c54c8c75a5ee311262bc2f509b231564f38a1e988b31145a6832b16653116196833717b5310661e85111f551876055861c987b0cec9964c3ba2ea132261bc1dd03d60622619c3ff260930b6344907090d7017c1d380888d8b1a3c362485da4d6002c43547cb884e33da072c9a700b2005407281c307851d860468f9f0ec2217480580b9066a36423d2c7a50f960cfa60fc3bb08760efa41cc83905e20bbc55b4c13827639a2600ca1121e62ad25f7c1410e5216f42e190ba831b06342264be7915a0d125ecc70d297d079e0f38dfa958b1bec37a853120451e3e76d83f31dc9121e295852918ed10de3068be6878b03cc01a85970e66204c562878f1f72121c1e291cb086d2ef6306860f177925067b086ad0d563caa495c3431ea60c3245ac71d292a)) (q (ReplayFast.packedGroup 6 0x2fc2331c6630cea15da337cac105c62b4232fc6cb0b8625c22b5c095041626f222cc09503160204664442d841e233a098c825266e04c213fc01904fe0b6a017c39f0ad600ba10cc58d043218ec9b285770de61be41ae43b381de0eca215c2fb08ca1c6a207cf5d1ed50ece0da882e8697025437f858907660d2ca3743b3846e090c25286ff00560504492858909521084216850f009617ec026825b14b60ecc1fec65d12090ece0c585890b920c9452f8c171db90d2e026935b1cc6176c13891a686871a9c74843418ce24dea18dc1410d1e0a564c494a9253208b4337865f13f10a3e149829f1cf9061603d818483db07b419b833b17ad07b659683391691079e04a8f8b2301077e4a094831dc103862cc80e080c7018c7944189812a011c20f9040830f01ec040895680d70ed403540f79f8e097a07ad0d125562b9464e406997ee01a204ac0f7030e10ac10f8247110e061c07b809501ea07b41a0871303be0d0c39086cb093212942668d6f0312444c40e850f0a22476c8c0855f051e221c0f3818706820acc23e41e781ea129c0c380f7228e061c04a80f503da077c39084990a2613346b781892225061e3aa823f1b0232d407b8d75085603d42538d0509c635ba07bc0f7012a03d40f681df06861c840c381e719c6358c6bd841d16b211e4682851327be090418d81b90d86352c96e8b4683cf114c0c3824301ee025407a834119c635ec3dd831b05f6129c0f34187830e090c07b80f50b160254215821306820d0c40e82411a96338c65a8fb500a6143c1bb8fcd08e600646828431232e0ecc6ae8d3b10ea350c6ab808d069636bc148829522e50ece1a6808f23c9061e1218187012a03d46b181f1883611e20c3c1f10e4a114c438844d01ee114c07a81ed03be1c8467187bb07fa129c24c840f1ade061c2668a6c81ef03d42c589b7012b03dc12080951ac635d445288c081ef224c6768779012a03d40f6872503e21c4c0ef872101ee0e9c1d986cb1ade062422784cf06ca11646b140f7912633b407a842b0d8e0e946b7871f196a355c0298cd100ee1d3c3998fa712fa4d746b4915d01ed24ae4c18ad31609229612e889399c601344498241114a35d4460c6191af5224e449806d012a1de407a81ed0e4223041d285c7099e35bc81a87bb13552306449806d0d8d224e44988a5812a358a449c0f511260e941d38cd7009a186466d489383e21c9404a844f0ef221c62f280f48ef3207404ac04d01291d5625280f4812b224c07a83a3075e0ec4215821f048e35bc21583431aea35ec65a8d570af6014c04a8d0519a205bc130919720261d5434e877923c20c3204acd75085616646b780f5114a12ac6a3892b1b0221c41488094912703d41d881df03da061c443c4a701e921c63538d80903b1c4c0ef85448cd701ec040802e81ef10ac6a382bb1a9503d607a80f70056352a07bc66b1aea19ac8c48d5101ee10ac01d8d6f0fff483c8bb46c78f9e10aa272c57f289503d63358d750d8e19ac215821f048e354407a86c701ee02ac1a0825f1a7613942bf842b06861ffc40e82ad061a058c8638cb4903b32d492b87e91a0a35743b2808f1fa51ffe6a8919b0856166434e8bf28d8f08fc3358d751aa203dc055834104be34ec272803b085616646b784471a9503d607b8341118234ec6bd8d510156139401d8d5d1b02173c07a466b8482354421583431a96090c65a866b0d8e35bc81a88b30e9e305c3998fa70752355c9ae897d05764652363c66b0856090c65a80530482352c07b8d510686358c3dd9393133201346bd466b8482352c1a185c70ffe362c3ff85c7048632d41208d4b0e261c8436383410cd635bc0ba8add065e2bca3ffc243048240d23ddd1b31ac51cfe21a86ca8dd31a8444945e594be0d941c144f98c8e112a271c05304c21a9c3ff884c820f071c04e84f10f7632f42b68106896303cc3744485821213e21f7c73f24a90c6e2fc860302820c6c1f78c87028217e42c3824111e644aa1f7c6030b0e3f3467b872103da144424c84cd286235bc889802d12e50c6e2c38fcd19ee1794821831b0482168c62c851117090c6e2f28cae82573f3415b411588a6143430d91de80cf14dc0b884e280c73c341f98ef31e1a0fbc78b8f0d07ee0fac72280630932129c2528e8d1c423cac6ba8f231e3e476c1d880f30c4e156c03391631e0212c4242881310e2250a033c3b11a061264a52831b1bfe04ac2218a5680c7129c7868e8d00da0fdc72284a507d629842af8f2b1aea3c8c54a8a4b1e02126478f80f300ce4a8c443877500c6204c2578f6680cf129479584991e3e189c0798f231aea00d403184af0f2e121440e877d110e045414881b522de0a2a031c3a3008e2a84033806313a245aa525ca4b09323c7a525c03501e601b47918a950962292a530c03500da0fdc72285d309320e8c7918f1f1e022a5425880f3149747cc3a7917a8e87055429a87428ca71bbc32940e5a1ba45b409d80e48ad319ac2b448bb828230d2072cced01c922ce01b9168820322cc080486b99da22ea126cced04990e76301839c8a671c7429944fb875634b20d4c04310d504260d48d6c814b029427d40a38212028a501c2912231273e46d909285db1624176496d807e332a4b0c0451785253e2049096878f05041e349298282273a48bc3411a41087610e8a8284fb) (q (ReplayFast.packedGroup 6 0x37a2262c49f0da5121e5418a6d1b0e08f46604471895600aa203c4a300550ea61d48ce107c312a401543db8c6603ec8d443a986ea33a401e802b093633d4a0e88190fca481467e834b1a02160c1b043778afe413ca0e4375894a00aa08bc37724b503ce2ed8270805703cc672802b0932045a1afc52b0a4e05bc88a8a6c822f00ac4348ec31aee35c46c18579104e204ca198d6a820f03140be81810a6900ae6a9837506be21a46c18107022e334c01b802b1a5e0f84a1d884b1bd21f7c27887331fc229b421d8dbe8057334c01b802b1bf20ea46e38dce847700dc01e8cb0822f041c1ba835f08e20f6c6638dc71962360c01e811719b221a42958527109650ec3ef87e5199a1ccc41584f109b63f84355843b197e3314541823b19750f6e4348d83006e4f041ed87df28761ccc5368407090e347c3c18d28890f371ca2b44719b0600ac65b803707b60ea4a1d943c880f36e46e38d1a87c300ac6fc8d2f1b9e00f41d441079ae221a41ba835f1b06041c0e4886b22da0ed41d58d59285235da083c3e1005634dc0838d1f14c21fdc8f1410790d20dd40a0803f06be50d408384ac87c3360c4348375028200fc1af802b0a56149c088803d109650ec08b87e5105613740b189f7076a38046f683a91ba6041ca1a43db8a56149c9e0816f237d0ea653087f7252d0dd60798ce486bf21a4079802b1b060fac21184091a0233a46778a610ffa1fac40c87df0fda3384a19943881e703cc4344239893a06aa079cd83075225d42c080f300760ffc1af857504723734204837509fe11e21bac529189908e66c1897501e61bbc1ff85290a4e08e420484f11902144463f42398b0215d46af40f381e612646a940f3958a357c6a989750752360c2958527080e21d4262823909fe11c41ed80f318f214ac293850707c103ce23886e31352529424380f3094e34bc47089c106ea25da243c9a91b7a2a0c6c784871bda162c2d285c8890f50a46f44239880e14a42958239090e29f42f980b51936147c5bc4239880e21d411c8529080e21d4a2794a515f2283c28980b5153d08e611c84a71a0e03ce296852901e635c46ac917d285232dc8ab8d76847336f42538a831a5237a46c7816f02e2333411c8d9c898b2a843f843e18be6327a052c0a507c213140f04ac59b0625d46a9852d1bfa1ff4550c819288d2a0e296852b21f525d60158d7c848b09146d243a980560ea44ba8db700762b146e28df90056360c08b92551c021f7c1da873315c525d60158d8307460ebc6e28e01285237e21d4cd8307520e8c1d783b11ae21264296852b15061fc455089751b852a8629585270d4e459c26d942b1b792a0e2958527103220aca1984db0d4e37b21d4cd5315ca0ea46c185810a52149c55083ff0aea2a0c5738db8950700ec54187df0e66360c2c0857507fe2a8457283b50a5a14ac1bf837d14da002c2a78cc717a222340da86eb15ba2b4c236948095cb360c2c085290a4e2b946da8aa107fe15d46e98ae789e21024569846d18fd2b966c18d5300762b145418117287e1f7a571ca6d19b92b7629685290a4e11bc235850519192b4e29685290a56510c6364ac59542360c2c28575005614b429483a915a638045628dd295a7360c2c28575007600ac2968529022e37e46e78ac587fe10ec278840918dd2a866c1803b287600ac6f78a830fbe1ccc5508dbd075237b408b8de89543459c5368ded076a33324bac37f00aa3362416c52d0a561fe43f5824b0fbe489c1bf41178a56149c08b44df8b0a49547b187e10aa23e6a258c6b922110dde7de9166822f25d492a402ba86e360c0268aa106ee14ac293802b1ae2353415086ab022e341c26d8827102650cc24e8d6a822f14ac29381b902e2137c416811686ef14a42c7915506ee3f3424c8031196e341c6b88d6b054a05bc2584aa1884221a24a4c72d12911cf6a0e80f30e792a0e2c18cfe94db14b4295941894c30fcca124a5b88c249124f1c04d04a6097a360ced707fe3b922b5d48d1321116e00a801f08b5123e10293e28347278c0d186c083970504040807b0ad504b6096848f02a23ff41058b4503951c9e0aa87271fb51f9e93a83a907561f9a52bc58d27f1292e7dc8055254d291e50f845f16c91d0e8ff8e44812b02543a1473f812a1cfa083c095020d27e604a8ca893ef025468149ef812a321a40bc095102d274604a8ac49383025461d49bd812a270218ec095063910ce04a8432936f02547394125812a04923b4c0950ed1260e04a904092c302544b041c5812a07124b9c09522fd253e04a894e9287025469941b3812a06ca492c09513a1230604a8f6488d3025423448b1812a3fb2244c0950911229604a8fc8912702547d64887812a4092388c0950e21178e04a85e287cf02541f34871812a35fa2f0c0950bc10f8604a83e0905f0254523481d812a3322402c09515c51eee04a8c428ef3025459e4755812a27da392c09513dd1c8604a88b080e702540394719812a1c6235fc0950d7d18f604a863c8c6f025431b462b812a18aa2d6c0950b5914d604a85348a630254298452f812a14ba21ac09508690f0e04a83c2860702541814271812a09c20f7c09503dd078604a81e08e27013412f46f9812a205c12b46c7840a18340678bdd11451b0e096837a8407201471541f7840607dc5b54675a49a449425943338666) (ReplayFast.packedGroup 6 0xf2e7188e8f07ee3a121e4c78f1dad041e02281072089039643580e4875302fc025439791ee1afa1c2c0450456057c4338535135d0dfe10788fc86fb005c00f8027102e22ec8e743778cf6379a1bace6115c10d8e55182f115210d7e0e592f286633e5c9f9400180020cc2199c00118ed0b6e00089da8587000416142cb80023e22122c001216908f60009444847700043b941d78002075a11cc0010e8906ae000875a822f000438440ef80021e42057c9af05b5016e0298599126100ae02d90dc800b0e5c1cd40039f2622746a240019ae21fb4001803d000214ac293816f09ba20ac3f283610b0602bc12e8d7c800332dc4348243015e000408b81631aee000c3f6803d0a56149c8df9204800300046ac4003800202bc0158003000a06ac68b8d1b0b220e8c2e94005800611c46a940038006126c0154003800202bc294852b0a4e0f840d58d291a3603bc08b8163000613740028b2f104d03be1f08d29047632c40778d35000605d41208d1481df0f84658823b1a52000c07781751a29045e1d5805f23e903be01585290a5621dc3ef8fa71026120c1ed80ef1a2218bc15c82cb075102262c485a3234900360a088d0800714ac29384dd0a5214ac413882b10261f941998480800300346b580010056128c68340018006000408b8d76800702246a940018112091411c800106ea1fe41258384800302bc1228239081a0d7c1f580010e661f7c11e87ef0ff614b429480030a920f2211ed4731bad00060578245047210341f5852d0a5214ac5368a8306fe0df400580010a8e0d8c3ef87eb0796331c11e8d88847309141af83eb01122284418858304720d6c3ef8733150608f444c435f87d60224057852d0a5214ac212841911421b5c1af85490a8e0f247df837c86bf14b4294852b000620b41bf800b0795091601583d906ee18e41228831009a03ca122c02b06ee18e4243824501e7050446c80f30aca1684731859b0de607ba079c8d90b12469c0798576848b0f646fc83770a56149c1af8cdd047a364c54187f11056101c69b84dd02e209121afc3d91bf20d7c1bb448786ee0f641da804d1bf233741afc40706be34da1bbc3d9001a0dda1ecc2430112003401583d91b6236cc66084a306be345a1ecc583001a00ac1f0823b06c21f7c3998a6d0936333211cc089001a2284369889f0b0629b439987df278608e21bbc0af04ba37ba1bac0af07d610942068db7284a36a2044c00d011200ac2c880af0ba61312044c02b001a02241d884c4811300ac00684ab093e34a46f4835f19990036057802b08f6003404485910d0e12ac20f8d2f23b615d4669408986ee354a006c377015e14ac293800d102a092c4148a8307b20dd44508d171b0e0d7c66084dd22ce00fc02e81631b6a0ed404443d9902a092c1bb802b09560e168b384871b6900361bb852d0a5214aca0e83db0906120400680ef0aa218941c287f50fe21d1c41580af005614ac29384db07c2345c0d58d110b223b0c20f8d3523b61ab46588d150c5e0aa46f882b907533e8c68543778a5a14a429583770906120400284b086ef14b429588151032092c3f2837d06fe151c91343338a960d82057c333015e0ddc1d487ed007614b4294852b07b2120c24084b1801a152c8c8837e87b31fb40578377075200ec296852b102a206412587e5230a0df2199c0af06ee00ac434849b07c21fb46948de906be045c6668ded076a1602057c02b10d20f640578543093610242a083e10fda0d641d4852d087613dc2f780730e321d5427d87e7009a0ccc6948de9199a37bc0b783ff15e90cce43480af07b210ec20485ef0a82150c27b80730eaa01341f087ed07520ccc6978df907fe507a199c869015e0f6421d84090bde15042a184f700e61d5402683e10fda0ea42588d3707fe13fc19944b190d202bc1ec843b081217bc2a0854309ee01cc3aa8719009a13ec3f683a9283e50b41ff8cdc86ef00ac24d83e107521fb401d8d1b1b7e12c46de83771b8512c63f683e11a360f644348409015e0ea42c0846d076a01346628dc5285a0ffc5698dbc87b302bc27f83a90fda0ccc1fa83ff1bae02bc02685130f050cce19980af10d20ea4296852918de144c23687828667143c057c33310d202bc38283a908121fda199c5290a4e02bc63085290a4e14b405788e1191902be282802b015e0f6424d852b0a4e31e42968c71070e2f3437189bf0056141c95984b1127619e492f8cad06650f6623c8868815f0ea405780b50fda0ffc38283e110d200ac295852702821cec53f8479009a0e1c3fe8d371b8a0f6408b8e010b1212c2057c7050a4e28941d487ed0a4e1c145b583ff0a5a2dd4496852b16f60f84434803b069202bc23c87fd009a0e1c2788d371bde371439e811700aa38041da8cdc8e7714b4293873b16e91c1628e8705009a21fa382c70510ff1424a27470587c21fb41d485290a4e142463f914307fe34dc6e2851f2286149c294852b192e00ac3248705194a126c3cb89a9294a1bc408b8c25194621fc58748e190d211ac63f87fd8fda0ea41fa83ff009a375a3fbc5290a4e31fc5c080b515091fb61ba8d528e7731c405a8a768b0316041d4873b0f0714a428784ff16ba313405a8a628e7716041d485290a4e2d7c6308505189e02d453245818a52149c289850918c115e639d91608aeb29b41af87f1285e)))) (q (q (ReplayFast.packedGroup 6 0xf8e883851128b1006e3178049008a013477c8045009218bc0268017003611b427f83e324c5006e099813d008a012402082e10c5e013431c935310722aec09c906908ea4eec9318c1f003616cc8da462f827a04cc17093630c5e18e62e380ea8c5f04cc09e93630c5e04e44548b7e8c5f2f3c33742d585de2a8a00dd06911860bc417782d4802b006c00b8015122518ae12983228c4b0c1c91645fda22e3bb219fc7cd067d05f60be818103c10dde1bb8e15006638e22f7d01d04bd174e1508ef68b371ca42fe81ee805705ec0154591809a11e2268c80b0c2618542684581874e458a138c65d11b609c2034d29300d24ae22bad1131dc1156e8d5904a8aa3089c2f4894e8893112427c81031c09152e3bf82b723bd0aee15d88ed089a2a1c97088da821f3ec422586390c76043a2a4c81704bd151e9cd87c2892312449e0445188ee11e41eb84508a77183c066874d211e099a296c18b02820dec01f899c8577254461b400782ea1aac15d82f70f8e1f243da8757000e45a227ac6c913b112463f48759116510d6831887685fb08ec3d782668407113479c89ce820338ac1018e288107102c227407d80fa020c4ab40238bfe17e4203802302821bf437f8119182d008e011851b0dfa1bdc37f810105fa27bc21a8491048e4cd41ae8902892310d401186ff02020bf40a086fd0dee4984366933524821a5c481443580461bfc08082fd1b2a101a080c6fd0dee1bfc61184ba80471bfc01186c5046e4ffa011c5ff004617e408040238a3617fc01189ef02a6050437f85f9215a08d421a84f509220b7a27ac52d0a1910d6818911e8047146c37f80230b8e1b12203c40709ea147c026839d086a05044b186030dfe09742888ee119e62dcc0508e4f016a299a203c4350282258c37f840689eb10d40a089630dfe101c27a452d9d6e33cc05044f5809a10d40a089630c061bfc75b8cf324de0c2221ac4350a5a1bfc27a452d8b8e10d637e86f7086a161c2e481410dfe308c092452b8eda4fca238c70d0e2a1c7485c862a84fb09f42384529895239fa293cf5510910a1623a828489f7171c79944f7807a49da275c49b0f2d1376107912e89b71e8c21a44d58e22097a221c4a5056d0986289934880af015c4b28260800b110c00244cf850e467414544c5854a3a3a258c4350e320eea257c0871fed0a5614a8c0e890f4b3485085c089032df416c447b88ca115c510427d8892113413e81590c8d11c62c5931520ea1722008c0111c6e090c1d8841f22661b240ef8c74802312640558243091a11c41f591db0b223b9c76f8ee51dc610e443a8ed900223b82238c4a50836090c36483b103be314221ccee51db60fdc71b44258a2211e2079c0f30cc2378a20cc1410ab6159465943c5809a1f2a1a9c353191d0dde01d80371c0d0b5e949822d12310a5617a8acc84db1bd437d81ee849708ac16b41f7a3422782067c24b019e2d9c0fb826d16d6134c62a426d84da2a645ab851125ee1cd2136c1f70a220f145b7424b83ee0bac17a82f116862a64599824b16d610e45ab424b943e033c5b381f709a64fcc38d883b21963f7c1248ff51641033e5ab81f7143e033c5b584191bee2a62067c41915ee07dc54c82f5068a1f5c43187d9101a287c1ef8b65019e12bc48e8921148e11c4306940120e646e4919848f0b9e16d42db83792292023c86887ef04962d0c3fd85590daa0cca0fbc42503ee0b848f38a1e83ef10942408a9904da2d0c17483570fb2210c0fb93f3143d07de2408a99084a09b45a182e906ae1f644218b570a6e07dc5b6891f09aa2d9c1c9853d08a60ddc47193fc84db10941368467143d09b623d8b6d0d1e120454c8425123e09b4177871b052a2cca241cbfd200511ee212853709022a640fb8b6d09aa2d9c5ab90d10f2e427c9dd948f06f211ec5b48b6506ee2dbc368860d0a7a4364a32883a89032db45ab85c725ee1dc439a4471943e2d9452388a6884b2dac2888b6d16d610941838734884b2db450f8b570b8e109454c82010e5a247c27587dd0ef63ccc3458b6718362d0c17483570faa1f443df90cd04d648b42688b3325f62d34a118191047203345904425884a03b6185861b08e6021c27580250b8e1f7481884ab01da0eea21cc2eb24362d0a1e2c69d078a080417a83450fb2210c29d8b6a878b2d5c1008b6d05ea0d143ec880d0faa22044108781123a248421c85b30b6e11c45b3907709ae067c0a4929f097e01b4499864b01260de41de80350f3a114c1e2877488e308041a287d9101a1dbc25783df16ca287c5239233019e272407488a7011e01c48a4909b017110e610082f5068a1f5444086b516ce0f7c5b291b9143d106620c843916d9106620c82eb05e22d0c5998699153a315a20cca1f040a0d143ec8843090211c4448841905e204d4599441988e249640368a1f0832120c5b2447188e2120e1ef8b5688e3287c17088a30fae218c3ec880d0ede083c102815516ca033c9198419237250041bc806d16ae430467594a48873287c34688bd06f2120c107861b08a62c84212860f019a2d9423984710871120e5b58483143e1c6c48e89210eda2c82241ca1f09033fcc5b544718e4e203c1708d0c884b1cb493a8b568833229c2188a46868f07641a344078a2221f488f43e18e1e1c744c6414f829e2dda1edc44f03d6133a1ecc4d71895) (ReplayFast.packedGroup 6 0x12a433481410b8e09042c4810108e611e4138851317fa11f2181c62b08f9086e2de86b70d76090410d85e30cbd068630985370b8e1b142f3861302820c0c33886070ed608dc2e3824103420bb426a476b8d8a16cc8db860f154d068610386c50b1216cc0d046078b8e1b1450341a197fa09c40d044d5895222da181c6130a6e114c3628303115a16cc362876b13fd0c0e2e386130a6e11dc2c486b70b7a0504181847908a60d2c36285b3040e1e6455c833b151e030c8e0860709a91e66103876b8c1e4702181c8ef0605184e3098671028209043b58799046e171c36283fd0bc61e843d79345023a076485091511f022a441968abc8f5f0ff42b685bd0b8e1adc36285890f5e144c3e68a9106762b2a3e6c3fd0b121adc2e385bd0ada1ebc28982370f421dac17181ec8f5f0504181851511150ff60a083fc8f43178c120858912f6268c0f190a105d91e662de82370b8e1adc35d86c504821624229811d03b625ec229811d03ba281c229845f1b162ba44ad895f0bc211323b5c5c70d8a1dac2299345140e11940a585151915187606688a3091e18743e8476b8b8e1b142d98a07155a081449746138b8e1b14577418d8c2606320d0c1a123811cde70987371dc11b1612182410c591ac634085f08d0b0aac915440f88d6103a2f8cc0d0d61170e50a8a8b09b22a322aac555160516e636290f48b173fac55d45558c1a188227bc4f71d01130653c82f50ae512f633b9362812b083c04a43a588a642621cfc5c3292d068e09781a283fb319c5338b6118a207f40dc8d30821f010c2c68cf7095605044d9811f0f86043c4b7839e86f73c5470d8e871e363c5c2718ea68587255c193423b8b160e949ee4215825e0dea07cc72917de5302059c2c305d203e40a48205019a08ec18980b281f303342328f950f5e218c41a84b928c620442f880e081670b0c17785b901f2207c3b580b281f30b0c41080b30ede21b43d040b3840a03340a482ef0b7208e40488fdf0972201c10a82e908ca426441a80b302ea01bc26090e10f361e647cf824f1ff215544e48741100603e425e44c18d0a167426047a58be61e945ea47a1840a03340a482c305de16e411c80911fbe12e42329463102217c45ea85991f361e822dcc4650ece219484c9463129602d43d2900a85871194066860f040a228c83f90f3091e4fdc82d87d50fa217c43df8fdf0972166407085b9219a214c161899a8f930cdc0bc47c7a3561d547d847c380863f923c5d1631fee2012319c8db081637ca296ce7f1c1239e44598e8a869f04bc3dc4293825e082c810852c81f70d3c149863301f61e2a3dac90116fa32623d1c04d13dd1e4e02689de8f230b1484c478f88ce033416286c688b30504096812f041601ec61b902108b107e60fc80b50d0d18767ef861d04cd1e0e19d8b608ef729a46fb8c688eeb4e7c60e477388ca4d4a12bc56d0502095a0c0c18104211d6e527845f1255003ea3b87e90eca06e47e9800f1e810a2642c82888eaf0c9c6f585de8eab168c8d346578b42469a27ac6490d5613d214dc62905361bbc32b411b931209cc96a822d1efa1b9408d440f881e37ca3a3d4b322811c061208a22880f101c3804745a4fa3b7239fca3b0a190dfe7fb903306fd1cf68088c0504cd0e5e0a08396804b04bc012466f8c1e1ebc4318ff50cde187a39dc273104a4cdc125804512ae3934469472788ea4eec23c47198676325222dc14108b51c4686b90788cf719ec16e47098a5e2e7c118470599ce0b8c1788c288dfb3b8487a8fff236a18e21ebc3d708d610ba0fec46303f915a62af85688aa310242a846f78dca26121afc30506bd1bce37f8a568d8f119ca5c418588ae1b1a0a8c15103091b8e345873e8d2f253434b462b8dca18aa13fc02704fd0c760f2831c88330bfc20c46b3924611e2184c6c9061107f605a81fc8d4b050452a469785fe3352349c27319f5196e2c489d0844b050411245d982822962190c141064104962ff81248bab0a442ec431d83b20c722ddc21b136d15a62b6863b132d15866418ee48a57252c861886501563f7c3c943cfa5ea4eb434b86930d650f1e1e3807d80fa3fda199c60f0ac1052e199814b15fe0cbc56f8aaf0442196c57d88e511d214f43b68a08866739ac110c513019e052c19d8afe82970ccc1e7814b044215a20a5c5111cd62bec504851f11ca23a438d8aaf029614aa1e7c51f019e0cdc56043338a2239ac1709048844319a41ce88e70b75052e307820515fa052c15c86e3102222e482d886515820b843528fdf01de3fd48088315043e262456f414b8c1e03341028afd11ca23a460e8ad1114643cc9fb848f06661f643e8808d0baa00cc7ef9011044201dc1e7874f029606640eb46e38c1e033435685b511464fdc24787d100663f7c808805313f643821ecc3d918a10c9673582f521ed080e46d832504050b5e16b8da0805b163c0268fcd094a00b415b877f17c91b5e75c8b1705e22b2a36ac57f0ffd1b4e19b8b608d8b119c7ff468d819a09a68da93f30b6620ec7ef8269048d0b1630787670ede3f7c43684b90c42087c162468788ca0334074876f10da204233dd0270d2647ea337c249118d198612f8713234d18e69a8934f0a1918be52781f7183a2d1c4aa8c468ad3008c2b4401b826604f409c801b0c5e362c4548d448c5f006c09e81331b29)) (q (ReplayFast.packedGroup 6 0x73e5e9877d0eb245a4296829f227e126c7544173802e026c1d7804d048609047708ef11e4a160c254871f1d160a7c81f809d89363c7204dc4a9048206842c492d1220e050400b82370cb6156c04d897b13121af4289918d1b95026e0d0824101363b8436285b3149e07dc8da8c470a26143c5a381f91839026e04e81a10d8a305c04d8513034208dc12085110ab603ce4c486bc813b026c28981a10b1217242d086c5048608dc120809d05b214442ad8685131213544ae409d84821b1400b82431c26068422986490b6602740b980f320b6183c5d840f38482005c1218e1302e6114c32485b30be21c1c82d409d95e22b3c99d86b0813706842c4910702821b1400b8089013501d63608e36804f05048214017802e146c12186c50482009c7708e1300ea02740a540758486162400b86f503421bec2d68027048212941dc834b0d8a19242d983ed0b4e07bc33e85111dba22b42f890f6804f129436280170a3e162437a81a10df616b4121824107720de401384bd00ea19dc9a984650a2212a44618101066e0e4203ac6c50342005c25e80750c824d4a03ac677002d009e0a08243034208dc36282410b664a4c10d8270803f075c3d884b8802f12940138243003e050400b81a10482162403a80f3039e441c2e491ab0ab651442d18fb1027643548de41cf82820ee44b0871e81e7009c28986c501e62c54508834b0d8a14740a584650be63c62079c141094a01d410d80270a26068436281cf13563c5423080f2839f0504252821b004e068436285b3039e2c5c28e80b70295086e0d0858904360ee488392d10d720f6a10dc5a3070e17220e7c6490d5e134c2898b0d0a3a27c405bc5f327f501d60138513094a007c05586c50b66090c1a580750a4e02dc1dc8379039e2c0c5088f510aa9073e10d8a0b0c1a220c0e791c084370c645838f190be603ce28e814a816f1b142d98ae915de0c645034075804e090c28981a1048201d42ad8a5f0276040203ac4a5004e090c289801f0282005c12083b912c2040428e8382804f009c00f814103421b141208589046e01d433280b70b82305c39d86bc816f1b1400f84a5016e162412081a10282009c11b80750cca090c1a580ab0b66441c1dc837901e6374455840f395ee05045a38271149e07dc46d8687183a0f5437b832d052902de12c801e80eb48ac8a5858a804f007c12c81a1094a009c00f82430772156c2c485c90d8a1af464584d5008a1a142424027848206842c485a30b920eb47098ee10d8a009c2548e7f1dba05bc23289ea80530cec50a4027803e09640d085a30b1217241d681410d8a090476e80271ff6412c11284870d0a079438f814b081e143c29340279dc21c6c2878c90803f12941a58029004e007c12186c50482052c03a8ee11c2602760b7852880eb1b1400f81a104824d8c60e82371312144c38d402984be009c00f8e5509fe40da013c027003e05040d086c5048216242d980290b92013411b825f00ea48ac8a58feb1c7a2aec37e8c2b021501d603a8e551aaa17a4918407582163b841928f148053090c0d086c50b460ee48898cf31e29009e0d0801f0486050400b8589004e15942d18f4d27562332013c24303421b1412085890b6617241dc83870e020de41c182711db9007e2528243069616240d0801f24561a1431d8141002e012c287842f0a0a1cbc01391070b924b442d683e913d2168c13c8e64804f0d2c2c485bf0bdd007e01383650956007a013c34b03420904287872f0952007c157842f002e06848a587bb048611141f4401f83420904157855a802f005c12180750342009c288855b0a2600a42c48237220e007c3628241182e3fac13986bc804f0684013872f0342009c2ad80290b1208dc2e49107003e1b141208c171fd609cc26d85090d79009e01380290b1206848d58237220e007c36282410cee02742d686dd051a162a04ec6c5003e19dc0d08589046e441c014824115763fac7bf82ec803f090c00b801f00eb12941dc401f803e144c28886c5048601d426a8c8a80eb128c00f850f002e007c7ab82410d8a090c77081a1094a0ee4079807507b2052a00fc2411dc2005c01481a10d8a007c1f5809d15c20d942c49107093e270204ec6c50486005c01481a10b120ee4883809ba226126c4e0401f802e090412184a5077233cc76e401783421b1412085890b4608ec2e4834b003e0e1c04d8ee100ea005c04e810a802f09040d0823b0b460d2c04d80750486384c0148589003e0f742bb85c90d8a005c04ec0bd07ad005e7708027002e0884289866502de04fc73f409b834216242d1801f0d8a090401483dd046e15dc31d8feb043501d61f6809d13bd007e0d085a3003e263c3808237069616242e4823b04860de436282410c9216cc1388ee11c263b7403a90ff0a4e22b426c83450be21f64340880d184248cc52640759dba3b8403a8e7f02de143c2b9407587fa3b740458ec101360ddc71b80e3016e1d7c3a8807500a63cbc4398f30813700a404d809903920ca4288850f08550ff63c9809d07d909c6495875b149e18347ad92328437199455d41a1895219c42e382430342135436283fd1b161aec35b85e10ada050410d84530b7a08dc2e382410b121c044bd89cf03b6449c52f421b8ce2086c0d082430696090413884a90202108c12f44d584821cda138c1a10486) (q (ReplayFast.packedGroup 6 0x11260a088ce8823050436d44078282232a1fdc14111910fd60a088c4873b05042bb437382de381a1a5c25906450c0e1b980c085930b244a4410d8282043432286470c650bce9108ddf08e90b5e5648e3c859731ac3bd8af28593015c4dc42c380ca008a06cc5ed01b207ec5d59057278903660328a1d163e03641348b5e857b019412340ef828e1a0c077863105910ace2bd80331a310a667f783f70b9e218214bc46714390a3e0a0803f04b20b0a141c8f11b9509f6040820f00f6207213cd18b2172148a112c4ab1dd9053e395840682631af44c4822b028204c208fc999021e047c23389790a2a119485b411f821e047c28f90c4823f043c60b8999040a26b4170822512f214f419688410a5a047c0a7878f015619ba112c1b5021e305c4cc89ad05c2145485b8297065a14b408f8089029d043e3ca810f0676431210ec06d0315053e61f8bb0821f305c0878c1705c2082c0978151028226b410e814f06bd08762898979018e266410380ab21d6030c85b4145819a045c16587b3057a4042092c5ed127a0e7208fc141030e09e480b410f85c2085205cc82314d1018605a809a8093159c1169272802f005c288804d0c0633ca00bc04d0b1e019405c804906e6181400b89f300c212942074061a2961dfc8ea40178b1e02e41b9935b009a0124030841108a6019400b82f3056e1dfc4a293e88173163c026941a80c3080c2fd8373009a297c208814108a6163c0328061021e1f0c4d9811f0172051410e8581150e112461b40618b1e10440268225040609f41b98a5f0282114c0328061024a3ec427c865d092611242a541258b1e1044026822504060dcc13e806102820a0c101841100ca091c1a58c2302490a0e03285af1b4241c4616890904ee0a04580406188a6297c101814100ca1f1c123872f00c241c461682d714be050446d8da104ee18ec46b91de80c3494c141806084fb080c2fd8a5f0282114c0328911089a112c387861511b62e1c83889712356091a112c04d084e144c6794203809a33ca092c14108a60d941b9827d0bc902e62538203024a019425282b301721dc40ef850c824b080c03284a502820894a618c230e521b8c0924225809a080c98486570c79080e03284a5056602e42c785ed082201340a084270f9612646f1818b044a0a3c8ef82a5020216cc4f78a01158e080c10387c115850a3e03293c7094a144c1598302844b01940268427278e129415984790a260c0a05cc0b900ca06b205cc4ab017106b61478e7f05323b1205cc0651ef500ee026803b017201940d6403b8076015c76940b980763b4c02b803b1da602e40a0858700ca180c02685f908f21cac08c87a281733b3403280b905623dec7db839c817300ec7698065009a14543d1861b004500ee01d860300ca02e402681ad84b60ac400140b98ab602e42548e7c817300ec20a81b91d96023c05c8ecd044a3b1c2bf81ac844b109c01d40b9884200ee1fa8065005a3b1c1fd825b02823acc026847304ba10c471a803b011a12346f18e6309ca0ac42c68d990c9a08942e58ecb234602e2272c785113a1cd2246c3f507390fee026855b07ea00b47638ecd09ca1fa43b2839d07ea00b47638c5304b63acc19d88d487eb0fd476683eb00ca3b1412e8e3507f63b1c25382af051e01348ea43f58ab601341f585b300ca3b142468ec707ea3b2c2ee8ed128de3b5415884f4891b01942468b5903161c7c157828f157d156e12e8e348aaf0c2c253818b048627ca1b8c9cb13e505161b88b708287050c0a287408aab0c1410a452d985e0bac60545299f5e1d22292cf1b1e2e3b7477d86a91d59136e7768f191e36264429244d599f20072269c96903c1131e97c92fe897b0c045284485859a33c222ec03706c111165848da08507019414143cd800635147c98f83079910be1838556881f019415b43fd8b7a1b221f6d05d224619621f4cfd519090f8e53584c90f2e132c34a81e30a5d0f66799868f00ae44a21ebc05f135d0f562bd8f188773129c77643af88ba2b2a1c8c0a1056e143212bc2571e7e0a3205cc0b9036a1c6a1c6c41728690d8e04687a50ec50ca610081471eda19d2192d069013620e44aa9352863305cc7d08ee085e701341f140058a1e00141d5805f0a361414179849b0632525434987970e5e230218ccee100da311c527893903ed001628783ab05e619948898141046a090c002847716222422002c3ab222608d4949824305e619dc332867900be43746ff81410a3a102424d8319098e1ae400286f7055e08444fc4319a226050426681e303b611dc58885770e5e1c8437286bc85e70eac02f90dd056d0bb61fb8f1084f309e436e93b70cd50b565278465183907f628d81fc854b1b2405087450a1907f60c182430d9204bc036851108f233cc05081fc852f266405a90c484e3013488f423b83924b5a110ce09054a38920d0ced1052e3c9a0b9c17315220ba4596417385de0b8c549409b871a0d8c17982d4811303343c840578952090400b824300ae384c73f803502e6026c1d7804d0342022411b8ed71d423b9476c858306c21f7c39981cf92fa126c76f405782e6005c04d83af009a090c0d08089046e09040e78e151d023ba4751805709363bba0e7c71f039e3824711829f0b0640fc10dc49b1c39073e5e981cf0fd20d842c18e8f1d5e3c0c02b849b1e41) (ReplayFast.packedGroup 6 0x3fdc040c25b0bbd00b655d8574802f0194011802d0102008411891870e46159c2d2825b0c0623ac38584830ef2005c3114081805a08dc020802d0042008c0328879009a0064a0380212152086474e402d8032013401683eb280e0202016c0a9084e00b2054c04d0103040c0328105010213dc74e408180ca00bc56a918080470134032808101e60dfc05480df045a04ac0118de282571594090c5131a8903ce11a80a981be020403280a9252603cc0908de302b204ac38682dd20f2056c082824721ba33dc6ef415981be04846f18065010202a40ec81db03ba0b7438a824703ce0a3412d83268257019404080a9048e019406f81211bc603cc949808119ee04ac082802b1bbd04ae06f8cf701021514239806501e64a4c16e851309fe3a7472c8769131615fc45a41218a220202079c08100ca02a4799863b0dfe438a06fc50f010102a603283d90a1e1e8a040c0810082019412d85fb0c02180c2c480a9046e25ec949907903c6076c0f5888701be308ca61808308160c9c52f854d1e2a44dc1d740df8082180403285ed0aea444c32f9069107222b47f140a98082180c054822d0ae60a047c9401780ca005c20e8308815301940178246810300bc020806500ae18ec4ea8572805f447c0798065010201ec11a812b008200bc080805727360a4c301825b0152196406f81591d820484190847c82b301040328c372931037e1fd806501be162c0ec817f121a15cc2a38159073502a612e80f30082040412d84a900ca30dc1a38415015104ae01780f3046a4ffa017c06501e6010430085fb005e08d42e4402f80ca00bc08f8ee0805f00bc52f845301e6020403d80650082180412e825b082a0aea017c0f300ca0a4c02086030256356c03280f3026a0d1c61b81010cca0204095807b0082180c397860104ba096c0f9863320da26f4017850502120b9a0f9c06508ee047c76e412b81e6010408086010bf6126c2f440f38082180c095851d01e604645b9833b059504660328c171dc103ce08c80410c06019428e823501e504ae08080650232015c91641198082147408091810082096c30181f300ae0194801847d0c0217ec2728ffb06460c9c2b9828b03c612f2080c065020249bc020841504e2180412e825b048601ec04083090576297a080c041082a09c4213825d07d6019412192610202297c2a589b321b904060328eed0bfa0c24292805f0c61035e23380d727e50166301804180ca0e5408c804d0406096c23c82df0082530c36485b3048601640809091115a2fac2f690530a79040613c847c80b304641ca806500821b242c39159046e530c12d8de304ba103c163813d0c2a09e414440418232080c12e8101009a11e42fe825b1cc60e5403286610612028420781fd00821c5c02c404182320e54101804d08f20194731825d04b61984184840f014207f4020802b046a1cbc158810302561c7498082dd1126462c9db892907ce26ca0fec0650bda07f2095c11900ca013410184791cc6097412d8661072a0c2420781010bfa016602c813521b9016603280a11dda016402f807b0a4a113c45682cb18ce2ef493241198b220e5403285f90bfe04ac394811882571e8c0268cf3072a01942f680a1025607f6123821f14ce1eac5d8412b809a33cc032839506120adc0fe8022820316442c78017072a01942f6804d1a1e15340958fcd031604041848ac7140216cc9fd43958dfe0f74026847919e6163412d805700ca0974731935b0c0a456476785db093612a478a82af07321b0c1ca8dcb0996444a1ccc52328fe0f4c27e8dc9068e0e6498b43dd80ae01949cd804d0bc2400c338825b04f23e4a1cad3d9072a4974a0682bc872b11341ee83950c7a290a293d0ff05ea149a331c88903a242c20f0c211277a078232fc4531a45196e50982ef1349153603282de89ef015c12340c186d20302275d2cd18120e721c8c55707750dc611f82430c9204441518371072108ee76490e7020608ea0d5c0cd03550fe61c483f8834f069c03983ba88d3081451243838c1e18721a5cbd309ed025633b809484fb114c67993f50705025604a827d0a3e45bc31d84eb051509f636e834a812b147c13e809522de473c11992a90a9909f633486730a3e45bc8e7810700ca0b8437a86fb0a0e126c3cb830d04b2400423494a50e3a17ac7f08387087633cc367878c822f1f1408b4141828209f212bc14104ad19660a0866a8c9b05043da407d828201f2319c1410c65046e0a0811a8ad305042b446478282198a322c1410e7501a60a080688b3705042cd42bb82820aea268c14109a10f1e0a083c689070504241411982820462240c1410901121e0a084868c8305045bb463d8282349a216c1410859061e0a081868b8305042e046358282255a318c1410d9918ae0a089c089cf050427345f7828217da30dc141139918560a0869a8073050401c4613828228a2306c1411fd503fe0a080fe8c0f05044b645f182822c2a2f7c1410c8d17a60a089728bc7050435c45e18282250a2e5c141173517260a090ac88d3050423445ad828225da2d3c141105d16860a08b7c8b17050440e4589828227d22c0c141119915fe0a089508aef0504a3d4573828224222b2c141120d156e0a089048a5b050431a44f982821b7a27ac14111ed13960a088f28927050495c448d82821eda225c14111b5))))) (q (q (q (ReplayFast.packedGroup 6 0x8e40cb806e811b29a40798c6900d220d2037c51316c501060208a6901e631a40ea8069a306143c6294041976629a403789b51362228c3ea88211102023414880e118d601a462f819f01ba05240bc84bf0d6a189c02081cc80d30384635808d1766183c53488a30fa23f7c808821f0faa22043df80cd00e207fc0798c6909fe03bc6328c190966051c926926d012608e42be819700d103be17c929281c30434046cbb30c1e29a445187d11fbe40443ea87bf21e607fc4da89b104de416c83f857b0b321744046869d01c203bc6cf408d94d22ecc87981ff0c1e09bc83f85d111461f447ef901120b616642bd80cd0fb21dbc074808d17da087c3e987d500de01c40798c69136a26c463585710f9230647d18c5f0f363ea427f92a90e82050c2ac8c6504d6044c0cd847f01f909be8c18c53023303cc2878c68821b0c1c77040f381e62bcc534810d05c2422408c806d02ea1a345d9411981e629a423385370232261c06b80cd176504665349293043e0ccc5d940f394d203cc0368939176503ce53484670e6242445348467040e26d44d886bd01e62eca086d1e714d102c623390651082218c7ca883b1fbe211c0cb82070c1e255406681ab09723fd43638939227646dc028808d016215ec08c810c83ab08041a287d50f0207549fb4269852e2d7a12dc5cf04de14a4446423d9c421864711422f96320cb45c4422d877640244584219a622112a101c4110bd60e720fec5f3180d07ee206941483e73bdc3778ef483bb04840c541b3859e10ca0d0c91500ed066621484132639065670383f71c31018603093528047008c84888ac832710ec4428797081212242a08474830f0a4496b401180223b5a095c5e3092500460088edd1c2604ac1218c4082b30d9487b414f85224c9a095ce13078a3b92008ce13094e0042090c511026a0482092c5bd0d161b2a08dc5c70721043e30780cd040e14fc06b8fe3236a00ec41d884700de01c47ef8ff52022174404681190332043c3ae4119847a08e47d181430f35043e066819503261cf2086c03300ee1d843a941079c8a39247188e0709c638ca07cc0f90cd201945ec8bef245d03e633480f9000e013428a8949058603b4107800327a6308c1fe83e50ab6090c3c585dd0b5504061778fd481e71db429e40f1897607bc48b825309c9037e0a9871081bb0bd43d340db860213ea06cc30508b1031e180811a815b019412f40a985f21912041c1c9020d01a614e80f080b30a4446b4041830a02b2017c385252500b6180831a803f1a640344017857e0b0400f4007800600b4020825b04ba01342fd8601005e178c06380170ae6122c97080072589005e026802f04ba000c00b82bd0082031c01685fb0c02178c12d85af2816442430d8007117d005e0208003009a00bc06386010bf6097412d8059005a019402b8237002e4a4c04185670b3e168c5f082890c56160408681e303d60c9c2288a5f2986043c76e4083809a15cc33092e1000e158a016c02d000500ee233833109d900b6032803b00ae0adc00b8103008217ec026825b005a1474937821101061d542d181b304f6156a041c0650076015c15b801702060104026802f018e147405485ef0c0218cc04183e1235502a6026823700ae00bc02c806514be11dc1dc8edd1c363c6c753849101b100ee026802f00820164032824720e2147406380a9084e013423b825d14be38fc148804107d63bb469f86bd001e00ec74340c7827a0c0a054c065009a00bc12380410c0217ec12d8059005a02a40f580db01ba17bc07f85cb021208c415b82af13d219c4397835c81530134032802f048e41c402086010c66020c33292c9002e49bc8898277023100ee032804d005e091c12d804104f615cc2d4822f04b60424026802f04ba0ddc02083eb00ca0c842f882ab14be1494776402383f6008a016c5050081008e1048468802f01941588002800f078c83683f48007013400180410152161c016801700ca00bc11b8023234e4b443aa865705b2001c20580c703d640cca05937f0aea037c39f928d04d20b92003c0a90046195c3aa858725a2005c0018041046e00bc0168065000e297c32f91df07b6494c06e84e701bd001e03287451dba00ec78a8f1b1c36001c7534023800600b403294c30082308c2cd8022800700b4026801700ca3dec12d80028153013405440df83423b82054c0a9002e00b403280df0082477c21082a481bf02a412d801700072e2c51f8003024a146459840a980ca00b400b8f7a810312c4013402d8dfe0134011c01704b6000a00bc023002e0a2c14380a9009a00b412d808103ca07641e6402d805a02a401180170516159c03280f3041e1c22016c04d0046005c9938065051602a411b86c9005e0a1c06f802d1fee02062af85670101037e05480231b421a82054c023015201346c580650046005c14585670abe040406f80410bee096c14385d9015201347e5863f0bbe078c26683191dc20cec4c3410181be008c00b828b0ace4c9c032804d0202469c12340df8152008c00b828b0c7e190c993806522522aec28780de81e7008c00b828b264e190c032863f22522aec28d80df80ca053c6f140a98046005c145863f0abe15b42b39327050e3f2c03285e901520134894820f234e1e2c12381870abe096c3ab40a98046005c1458287009a157c2b38065005e) (ReplayFast.packedGroup 6 0x43c0a3c1311faa0052087c015040e04c4170810f0e06183c41c8b93163214745c685f3003a19243ee8b8a821f0054103814716322cfc5489265021e05d449c4147802a081c0a38b9324ca14745c64147802a081c0988000821f04c400a890f1216043c58c40d5a006015ca6140178c1e20ec42088471fbe3e5443187db202220d4408861f05660d12000c53d10763f7c42188470c1e41548e0923512723fd4808803306c60c4c18a81ab0002005c0b386a305ee3e947d140d18c1e20447f185b70d4600042e685f510b63f147d380d5049e002c0688a5309710356133826501aa08a203ec5b50c16470a00dc155216500565f5817902e60b8400a80f91ffe41a4257829320c22d4400d817b00fa403c115874a802b05e45f881fd17062f7c0b982e1000e0a4c563906915ae051c241868f02da42e4920801504a202ba0bcc17305c205e4563906915ae2fac0a3868f0b8e01b492080f90d962e0c5ef8f7f04fe36ec00a80c082f32fac0b981791ffe054c17090b302622e3c307850d148a021c830903302f6087c11590111fbe21944088b51170616cc356807d031211ac78a4189948a2e3c098860f20221ec43b79099015620345fc88af078248cc1bc933307760da44d7417ba0c2021c0a984190cf645e4386871d048e17141e3417981f22e0c6558bde82e72e3c52288a30fb21dbc0b9813121e6426412480ab015905ce0b98131171e183c522820520b616cc45187d11fbe1f3c808417380ce2faa0a3ca4502c6050c83481470ede21b407c8c0717062e3c4a5851d17e1051e5228131106a2e3a0a1c0671c2504c60988143028b144452485132695050e87c851b026243e428e93488263119c09890f90a3a146c5c141318a1e04c209fc51124361c12098c51308ca144439a40b38a2202cc2298465268a4d22059c51104c2183c10280b30be643bc83f80db0a2605ca059c5110d3a2b2c06d8bd705d236b4879818501660f7c5fd41158d3a045410280cd0c1e11e4185813f0262187c84e835510da02ac42182150a7a2cea09fcbf506760cbc0678cab17b504c606681fd0aae3bb41ff90b0816717cc0598bfe824345ac8b78161031101f603e9016823310d47574113835621ba086c1eb0909005e30780cd002e0512079c2950a2e0cb45a340899576047c2378089023e2aec2e285bf01e5041605581b70e26092417e40fb95b64d9a079c4eb182e02240d28b47149e07dc2d981f90a1e3072044c089149e144c57b804d077e4a741db806d010a01fc1bc863509d60e243ad9051125502262898b47149e0b841b5836506da0b5460e86511c7e031404c81f703f216cc044832d074e08d414a93b71bd613aa072c6191e5903867928f230c323c52046c4991e39019e036801100ce39fc01e8ee1009a3b942c183610fbe1f843998855046a090c7508ee30b3218648068edd12820eac0e78ed880cf01b400880670b063b84026808d07560ed476c8ee30b2e02841ad89810fbe250439984a31dbe25f411a8ea081430d6403a8dc70791023602682430ac1019e0268ee480bf12dc3a5810523f64cc202ec6911156251a009c2d7002500fe12380319e2a00c41218e871e2e019c356810c806300fc112803106b2017443d8edc80bb00c40268f1500ba017c78b86ad0119017e02b803e80bb00fc02e80571e2d01761ac8031009a16cc05083b6806300fc02e823f00ae08d476e8f171d4e166407080e507d63c54223805f0061038611a8ea7007e015c78b823f1dba01749da86d51e29017602e8eec80630d6401893b5006e386c77d8ea70b3a00fc12680e50186096402b825d047e3aec69f8f191dba17440709181094604fc78982ab01f63b32070c0371c364ed40bf844881434ed405080371c36017e02f80e1049a003486e40e19e2a0eb478b823f1dba1ab408c408d82260232050c359024102361ea88de80cf044402e8eed276a48143f287e110562154033808d228a3bea033c065000e019c76e408d811a05c4086408d80be017477685b31a7e02342b58118811b0e341d9852c80bb129401fc03f04863c5c78d805d1dda3c54353825d1e3215f404683a71df603847c2408d80ba3bb401f8f1b06e23a1a02ec05d048608fc050405d807e3a1c78d884b0fca213c1218f1700ba023478c405da76a019415184de807f3c6c1dc83591e2a00fc02e90dd009a03cc1d68f170d4e0464090cdc70ad504664c081138b3208d475340f386b2090c1db405d877212747898f151e361614010805d00be03cc7538efb22d625f41f581e8807f12747898f15077200fc0b1818302fe05ec435853507d63c6c76e86ab0c4e16141ad87e5109e20ac32a84e10e8a0f5c77d410d847e3b72079c1c3037a0f0c32040e190ae213c046d0e70ca5013e25c9011009d01be17a814a80d303cc634804115e6144c107806f00d2023446e8c1905c62fb44e980e10cb21af407ec483276d03860208af301e631a403781dc811b03cc634804115e601a4037851318d6047c178813117d901a60798c6900d203cc634850f14d2228c3ec876f00de03cc634804115e6144c5b1812118a608748a0406f976629a417088a30fb21dbc0798c690a262d8c08c8c5323061002020c04102c603cc6348d8d21120bbc34792dd17d9010602080f318d213fc6328a6911461f443ec876f03fe2ecc066808d02d2)) (q (ReplayFast.packedGroup 6 0x3f5408082e90002031c5cb419f8a3a2ed203ec07d004a2eba03ec50f00fa00945d440d9860e1cb409283e5073e0e742b984eb04a6097c0ec8423023901f603e8025146101f60d5833b033e2c9c06c807c833f06ac19d8465040a17cc012819f0a2606dc0bc84c70c4a14842d98b1b05d241620dbc513004a067c40484c683570094034819f8a222eba0a4c50f177100962e380f90c4a00940cf8bc90a26131a012c14908ce3f5407c80090b8e189400082e105de1f741c9865d004a069419c8ab8834b12bc6048696804b171c312800105de0b8c07c8aa9173a009419d8b1a833f171c312807c829303e42178149000100260658009033e0cb4595832b01b200020cfc32f001103661838340819703640cf400980122e9406580d9034a2e8a065c009174a28bc2888ba308ce054408a80ca8013002407c8ba6801306ac5d081a5174628bc19c8001060e00241a08b1c835703e45d3851d06762c720d2c511174e0cec2898b1c833f006c5e5419b8336147c594419b82a20cdc000830506a105460a8851f1652066c05b82e103ee0f3c1968ba4816f02dc7ea419b82a2147c5948153866e00020a8c51f016e23e4547815110723f520a8c0b711f23f5419682e123420f3c55540b788ce02da08ac115060a49ba08ac67701b3006c05b846711f22ae403492f7019700041788fd4816f02dc00080cb066e285a065c01b0a3e28e205bca37003628e405b84d914624bdc00a40b78a3e285c0658a2d05f20f3c1968a2e8037006c10480b714660cec28e8a16816f006c05b80c98676285a05bc01b146e0ce400090df108e1f6c1978a2f016e4fc400a820b025e15546538151012602fc4d040b785c20d1200dc0c90036036403e401b8036119c1038537016e2acc5d88115176e49947ea8bbd277607da08ac51d019102de00d8ab70192279c1708eb903ee0cbc29c8ba48037119c00d80c9040e23e428e814b0be602dc7ea86a909a9006e0648207025e045400d8c3727e6211c3ed8153068a0cbc1758639172a329c1af419781b200020a9c12f0416054c0e593e0822b0b848f340cb85d6413200dc5b100364c2a064c33b16522c7c375846711f22a3c97b84c68013118c08a90ed0012032c06480b521d2198c19e82070a7a20f4400883f104217cc05b878709aa101420187030c12212c3ef87e909be1ccc3f588130eb2192c42283d100ee4a7c94a9468831348b4000417b964a0f7c591417995720cec5474175976203e40344173894e41820b6d36300c21dcc71f416788f6033a0abc05702ad056e2f9806882af129c1208028826713bc09940379dda386c01b84da82333bd408c8f2882ab097c267847111e1052619c8a38828f00e423a4145837215e46fe413fa752000209ac135000104ce539845714f504c60ab815b0c82372a091c5b306f201b40874115840e1d1a087c3bb08360ef2039c073074103b654480f915150376182800081b719c400040d185623dec00040b382760002058c5cb0001024e15781ad000100a63bf801d856e000200ac01d142a00544fe80930052052c50884611faa0cb405882e1064a18bc1e78a048163007407c8a14812714440494029802a27f428d80288127285400ec9c3002b007400a807d8672000200ac51d002a007628f8a14802b052c2898a1108c2005409d86711faa0b8415b4015829617cc09d85131422005400e8461112900762f98a11115a00542308847003a0cbc3ed8649140a0ad41398a4f1fa1005650888ad21bd000600080150a1e02ca00ac07d0126005405880010a22228c75c82e901b607b2059c0b30a1a1f643b780010a22005403e813101261cd421b80d1016a426426340d181263ae4286807d002a02c40008071022902ce0008511002a024c0b180b10e6a02cc26340938162000428880930a1a1cb406e80d115950376049850d002a037405880010e5a034693a8f4901d9024e068869d002a043c06e8015000214442878735002a02c4000833b0126045659b83df1669043e058807d000214445658bff027e0f7c2878bfb030a2fd2068c69d002a02c403e80010a2204c40688acb167e04fc695850f0fb22fd43b780b521322e4a06ec33b1521034609880010cfe0054288850f0676033c2f984ff16721b44122860f098d024e00a80b100fa00040c282eb24362cb2038c205068a1f5444088210f02135c0a490770d6a037425f809300aa01c42da83810eee1e72058c0010a2201a4000851306762cc203ec1450001005628980018002082400a4001800202c450c8a2b0c1e147c524807d002902c600a800102620cec52480b10a1a23e45008fd5065a0b8487a8a3d0dba28fc83084af02f604cc0918327045609446dd40b180020cec07c8a4880fb499428e8a40800302c428f8000802f183c06686c7091e00ec3b786ad10da1882000c131002a034428688f900fa02c47ea82e10002005c91a822f1a62198c55386dd00da044480d832720c211e412c8e3e802f0344286807d01621bac0988015016a005c5c640d181f202c203ec51b0161005e1038ff3246a01f47ea883b1082210c00b832d05d63f7c43180d081630054087833b172625ac4b3895517ea02c42828c02821f000408a810e800300541038131163224dc00088a2822b00541038131041604bc0a382e10b6214744478b8b022a26ec4ee8fe2821f) (q (ReplayFast.packedGroup 6 0x132a007c2e101ba003c046812b0306065421189c701490656004816102ce146c03e41838a36322a095c08d001e03740048001060e0b8412f82490306146c09541839e463c947458e430c3206e40b3c383143904ae004850f16e60cec87985c2811b003c06e800905c204ac0a2808d0399058654a8619092e08f20a2caf702cd04ae00780dd00120b8412f8249013a073c046c45308f214440dd808d03063c92046c08d0306388a046c16f03063a3a007c0dd00020c1c046800f02660304211814481832bdc17090950012005406680ab08a64f8a007c08d0a36000406e8233011a1c4c12482e1060e04cc0b081b7014a1c4c1248009001e3aac7928e1f1c86014c1b281951de1003e389824901820fac64889e304a204ac0de86671c12381c0078e14837b05bc7478e311cf2014c7408195a1e630ca095c3eb06ce0e8c0958ae082c3002417080ce82670d945f1408d81ba002400082f904662bdc0468211026609648b5916f02ce06541df80a5008e09f40b08982832b45bc00082f908ea065433b82b517b2275c36c81ef07f206642c98c1f1eee080a0ccd16f008e104c359419588ea114c000830722de0b840ca8f250376067c023841328821acc04c87170331067e60f9280832b13cc6484167802a052c23280ab05c20742099c08d01ba000418382e10e260924099809d028b06dc05241338e26092406e82e1013a04cc72183731c6104ce00082e101ba02343898249013a11d421883070466051454a81330dd6059c711857b1036386471e9037055213c40cf8e2482cf2a54218816f1d1e39e42bd881b1d0a307c43a8e3d1d060aa48f781851d221ccc429884c8267084411982e10e5e04ca0a2c43100023aac7918f251d16070c2cc81b9183e21d471e8d3b1dfe0aa418780551e4e1fd4377833e82671c4c1248453013a11d42188f7100122bdc648817713c605741c383bb026606f47118e091c3206540a2413385ae10f471e843f18fa0dbc2d3409d819e0022046c0dd0012000411982e10a2202d4055825922d602341df804728820274052842b12521c5ca138167067604ca052cccf1c35027657b8015029611940e8408da2d602ac288800900020c1c57b82e108a611b427481d1011a388c7108e1f1c1e38342e8857b0b32027471282a91c220c44689821a813b1a9c0ea408d8002144418382e103d23aac7918f251d163af410980530b324e342e88035011a0aa476883111a260272046ce8b1e4a114c8b78511056a3c9c37781ed011a3bc41f985d70a86377c27f84ad1e161504052408d9d7a174420994411e16022c1a68f99011907b61c18a7283d3114c00082e1152a05bc7478e791cf617442bd859903d20aa473e83111a26126c74441e982de3a3c0c28e9103ab1bbc1c18a8c83a3005406693e2816b1c4c12480b5039f033c0e6c1cd1c46388430c8e1a839b03840e5ca9502de3a3c30c8e86816b1c4c124851108a611b411380b51c86381c0de80cfa1e6005205ac0b5038606f47118e09032a033a0e1cf251d163594067c1b9019d06f60b783cb0377033c1c1833b14e506de03889c6830b2a540b78342816b00540a580b5030a2a6a0d5cef30e8625fc746419f9c123ecc70e419b81c60052080c231017a04020c1c3eb084a056a0bfcda10776047a0bdc66f001105de0bb810a82430e8c2a184c9024101568f7838100aa389a0bcd0f314b905de1f6852b135502262888a4f15ee022407d852b1839013e307804e82eb0aac081839f07fa308c39681bf09d618da07fc2d305a2123407f80bb1435054e08f8af70689054612a85ca82930bec346936a82470b4c2464115819a0b140744111a3f21d2c760402b82fe00ac001811102fe060c2244111849a1522087c06f1bc904062d0848c819730f400040c99fbe12e2063c2491fea002205bc3bd021e11d2038c453077e0ef41ba83870bc9009633b8000803718940004009818e006c00480b7004a045497b8bae804b031c0388009004a2ad2063c071018e03242898a8e819301c40638511036a05e2063c51100364bdc2898b1f00fb0cec034407180e201f4288814900e201f42888a3900122f2c5d98465086e2efc23683df178a135c78a407d80e200240b18025018e01f428f8b2680fb00240b18025146a01f45da8465016e4cf43ec876f0f121f5444087bf0f02006c17a81b5016a450424781d1037623fc088816f104a0ca45cc407d801201c428d80c680e300240b1802500fa01c419d8b2680e300240b1802500fa067c0048163004a01f451a80b7267a1f5c43187d310a21f545d7801b05ea08041488465067610dc2f98bbb00e2416430f8bc10e064eec5cc81770d4e1bc203ec33b001201f42898b2880fb01f4287851305ea006c1488b1f019e10dc038817a80fb144c064401b8012006c75c820100020d5c3ea87d911021dbc406815300fa14440658a1716522cac49a8b1f164a0f7c591845f086e48cc44b91b90246033a065c51300fb002400d8163004a054c59380010a3e0fc200dc01b00fa1444263407d801201f405bcbc70336032a03ec00100120bc405b800100360cdc593401b801201f4289801b0a3e031e0658bc88037144c00486eb00362ebc0438c891ac101f600480250a262ad2012c15101950026012869d00122c7c19d81748013009403e851f001232ac5568a3108ce) (ReplayFast.packedGroup 6 0xfdc30c814b06720e0c7ea818501d9016e4018efe80ab0084097820b08b62d140d180208073131479640218042003c148803901060d94211887a80834d245c180cd216100e6010800f052200e402d851101f2060402a8041134e0c3428d8507093a0b343cb80ad050a28340f04041801e0a44081853307760bfc8a98fcb0ace4004056831d008205f202dc039077621ec2298021001e0a441708055020614cc056847d063e278c9d181ef0a82026202ac03906ee199c0108233001e0a442548eeb229a324c1b087e500b6213c7578e9f05363ac2020ca0d00e500e625380218466003c14882e100e221ec1dd8453004202ac020851101f200e418680550a220a4407c830d059e21ec0409223088209b2040c5110846141c25687272361015691f92a91356123c066800880730104010807110f6003c1488f7320f63ff402a8259201e00e4925828680ab0104010807110f603e47b9800f293e14441dd842324461bec37a916b012a1104298822c80830084038887b001e002422982e101560a449a480cd091d00e6438885e804301c4119803900421444020821101f214441dd800f052202b4004824900aa18ec086837d01022834692408189a6229202ac29100aa48fa020cf73004200e4038800f052202b402091510dba278c37d808080833ff480b8d3b24c6146c38d4021807201c41dd887b001e0a44170808d015a0104004809d042202d41808021063e454205ac10d22960c3439793a30df220dc0d9404180e2003c6ee947d247e023401c887b06960eec119829105c202b40048249013a015434e866d0b7601042ca83eb17e50156170830d2552015204ecbe30169023601c807110f6003c17087b905223d34046845301333f545c1408d9ffa137410781a6807301c41dd837910f6114c3338233001e0a442c98091293e088401c86eb0a2203e40468211061a0ae41668119015a09242a88a9710362d6c004408d9ee6280a01cd49f052211f44f18a030bae3a742bb803905e5008631d830d264e3f043928021201101c6252800f0c2e527c04682330522027412c809906f610a405b851101f201c205bd34908ca1cd204cc413008e0e8c20f86e922de0314299879f06d6026405b81990432148a04cc047083e031404c916b024211b42a182cd0d7d027600782210c2e02341198091013a0dec0e5819a813b02b41248009001e44b430b949f11f60234119829105c2114c1d186a1083602d404e80dd0d3a0c047e580a481bb0e0c54040a5814a38947068e091c2e256470e40a582de3a241a98e828123041c721408d894a3ff47b98233001e0a44a4f808d04b210a48b786e1050d02367b98291293e3f2c896907b0f72058c7b880ad014a023404890e6814b1444107847d08b621c4128836d1b75023604689c681230d9414883a3033a1a8421880911c46387c7128e1711ea3872048d39d00ee1d3c3998fb91e0a3bfc75284e31d05023605281588083148c23a84d1071213e4392403387e6096a007c23f0002003c15682a700663c947688f27011a3c9479386ef1da218a410b8f2311f6097c1198eab0b3218640208f15081238f2046c259044501066b289951e1500ce000800f054e0b840468163060e00cc020813b16e60cec04880dd0a3601a206ed4171fe211e4253856a8123002412f824921e6170c28d84a71fe238f4931404180120be418381630082072404880dd0a36324206ec04504b20a9c19181090e2e0d94309922310f502460e48181008a0ab4153908101ba260c5ec84a713da0efc24e92d92445010609d825f04920c1c0b18009054e0b8409e81290082146c1b28c9107761f8c6dd838f00ab43cc4d5404184be38f4253887b24c60eec23a8387021500ce000800f055a02340048307054e0b8428880910066143c06e403382761444287825f0492002471e8033008205e402a878281231444000800f011a002418382ad054e0b84048813301bb072417090810fc610ac1c182fa8123000409d8090818343cc53840918266097c28880091c7a00cc04880a51bca186466140a58d4e0392048c0090a2200cc100825f049206ec65c846d00aa0d143e887d71fbe02448528718812305ec51340558ade1a9c1768f2c806723ec7228f291c4201540318f0d00660a6407181ec811b0b84048808d060a00542f38383001102360488511011a07241828c8a812302340e48009060a03040e48144811b0b8412f824900120c1406740559e521bbc795400f80020b840078233001203740468259018604b428981830156271c01ace1f1d1605940b580351d7a3aac1318f230b323c949c680a508ea10c402a8eff0746067c778861d0e71015602a8a4b0fea0b6c3d4809106262f52096c00f0002037404680c3025a0584052851308f104b6007800101ba0234061812d00120c1c1198195115a01c405284750a3e02ec05f80c3025a05dc0ae83870b5a19041dd849f18610656289800e811b0c1c170851d0a2600240468f2504be09240ca8d650a1240da0cad0f30fe5023628f8513011a060e6798479014902366e58009025a144c45681b702ee029423a838701190376000800f025a002418382e1002a037405580c3029611940e88205002904ae00a8453040a074206ec25f049204b42898c0101ba179c7ea40dd84be09240968513180206dc7ea408da6be)))) (q (q (ReplayFast.packedGroup 6 0x40058af7001e091c004821f001a4d5406684b90f62210c3b780e900c202a4237853d16250036026800f00160004123821f0012114c57b800d045600cc0558259002a1c7c02280e301ba254c0574033809a002c007800904be09247098e371dc600cc1d18ed70d8200d2006c04d001e3b8c772857b001600041238da100960eec20f8047001a45bc02c814f0359012e026800f0016091c0048da104be0924019c3bb094e00ca000c04b00010106020800080330064000413388860002098c175000100ae148802a80070a4400140138026000206cc0d9000104b6404800082530a440aa4123852205b2077c0ef0001017e148805e82430e7c00040618522018208cc4eb000103c614880f080930a4402441158522095a002c0050001043e14885b8821b271400040df8522037a084c2910dad041e1488d5a81370a4404d4105890e000207ac0f5000100b6016800082030d0400040ff858e0002079d4a9000103b6148899e81cf0a4435040e585222b5a071c291124d03761488b4081a72d2c00040cf90b20002064c2911b2903166aa8000816f0a4445240b585220c5a056c2910cb502a61489362814b246c000409f81a6000204ec291229502664c48000812b22ac0004091852243d2046c2912455020e246800081030f940004079852247ea03ac277000101be139800080c704f4000405585560002028c453149e03ec02880ab0186039c60e876f10da252a028ca4f08a61c4c124820500dd012e020807f046a003c03380090016012c02889891156370402a803f0a5a02f438d856b098206a43034055808208d4007800b0012019c025805111563704077871304aa015428886a505b24efc15584a70a36077c77c90f702163c5202ac041046a003c005800900ce012c02888ab1b821c4c12a8055253a1834155807480ab0104007800b0012019c025805100aa003c11a89890e2634ec83e842a80ab3c5478b80551d0d014657b806d00a200c403782490e2501464a382d5011203ca025c041046a003c00583ab0096018c12c908d00a222ac6e0929d012e02f424082ab00ea14444eb845480a3019c02885110a3618ba031c3b108a62bdc033806d00121c4c12480630a224e1403788ab266a370428d8255028d01be29d8a4e80c701442548074809701041d88667001e002c049804b277e02140fd83b100ce014413a8dc1017a043c95b8063262601560b886ad238901465a3833b01f5012e04983b10e2636ac69d9263277e024c1d8807f00ce043c235846f13ca08444388dc1011632447788e8b1c8606e45e840418032003c12380090016014412482590096147c02083bf077605fc817845306f216bc5ad80550c7a027c12880a724c601e4037900702be0712037c72702163e44037868d14e101e628b846d00de31ca02ac1370a3e1c7c049889b01fe0b4c0c9872f0aba498c9d1814b0a1610ca025c00f00a2096400c8247001601541dd817f205e16bc0258079270a4cd40a8839c80f3003c12383bb0b5e0efc817817f00ea0aac3449007110a498c087404b848e01541dd85af02fe096415b80930096034c16881231a76095440b92630c8e08445f1810e80ab129c02a407583be52a45a940558e3e4efc004895d104a02241b2862e80a30064007824700161c4c02883bf077605fc81785af00aa2d2c05f80bb0246024a02ac0a908a602ac0078247043e002457b80550e3e011484680730a224e1499a81010406086423a4073822a0bea02acaf7002b005406680e901921d9a028c00f28b5010609d84428033003c005801904b238dc1248ee31c26002401984a71dae01d401ad0f310b900ce38f80ce8033091c0048713015600645a580bf01761c7c0498015024629d40e983a480333b9475a85d10e263b8470982470ac200641dd8ed71b4202a401980a10dce1c6c3758be3192100ce38f93bf12b90066771857b088600361d184ab03be128400c400b80a2003c149800b010e41842578247077e0eec004817f08a60dfc01192f7000200340558259211a0a8402086eb201e11145a884310c1e18b482a85d300663c42006c001010e091c0bf83bb0b5e0de41df8453205e0024830866705261c4c1248b5b0542015401a800d04aa009a01ac6eb1c92064c01a405588fa09440064051801e05ca005c00f00aa019c1df84530776062c0048e1302c63b8c12386671dae3684050807924ae12d41bf80cd0fd2183c005805100460b143b280e9020a428a02ac00f00ce130a00cce131dc63b8476c83531dbd003e00c8055001e147c038c33900d1015600c800f05c23e742888009066e00e61348166806b3c4440d8f2c80430fac23c8ef8803308fc01080710186003c148802100aa01c40e480350a260eec1df845305c211d45068389070e0e2c28f81c7124a00e41808a6f140633c400c85bb0642184201cc29102620c3201ac02100e2072402a800f052200d41d184a5225a00e430c823a806b01c41b2804704b208cc01081c901560154007829105c20ef422985130012147c05d8499094a07042d688fb0c2e44b401a869d1c8202941938d08806b22b40e88177006901c6010851d001e01c403983bf08a600841708475183e498c28f833907d101ce289802080e3015401083650466129c00785090a2612940488617001e00e4110912d05c2097c81b8009152e) (ReplayFast.packedGroup 6 0x6c8898ff10a3602cc64880f502a5006e45680071dc2271c29f911a802f001c333800100260014004800d00161c7c50385e715de2bc400b868d070602ac35681aa8027000407c80710016004c00ac1570311004e005810100120004307800d115a03e4034800b0036015c002800703e6004c00a8c1524ca034461185bd02421af45bf810d0232156c4b484170ded0056005800101f200b408086bc800b001c004800d001600040368243046a0054002801d1dca15d47718ee125260ce419b8619016a147c5b9401d96264d5456c80cd2526444c06b4005802a08d4000800d0486001c004800b000a047c2b084790a3a146c03e8038800b001c15c80ef22263aac4e38f1508f211dc002843100b50056000800d046a090c8c0800b01f21b2400780eb0126053c7ce868f050612da007c2430035003600a8001001a003c1a780f91f390056121800d001e002c000877105263e72006c001001e003428885131f3900360008015001e000c005807b003a0a4c7ce84950da61b74178828f0019007600a80010056003a00ac0010016077400e8001046e015c8d5800b001e005409780030baa3f5c8bc929317b2041a00ec0010016091c00780151fee04bc7ce849501da1b4c6048049004e077a007c135001d006608f801e801f04b4005801d004a002c00e80570002065c00786bd013e001c0058001023e15848c6800c801f002c00e8015068e30dc0cb807b001e024c31d8001041e079c0a080a513f209446048f7f28f21bcc229825f0a5a02f400580090002047c1e481ba802b002c0c5400f801604ca006c0090016000473f8e37037200e2005c0650482003a000c00b04860002005c019001a002c000804d00ae008c06882370206005412c8129030d005600c800d0002002c2e3804d02ae015c01182370012005456c80d1020617142df825f022a029c07192630a3a02a200ac0d104d6063c0a18ee51dae3a84773801501421ce437793c1019a1b9c3ef87e50c1e153c2a985d11f4e213c133864f21c2264c3d640238002015c0058028803300cc12c800b0002003402b8023009a055c068803100ea170407780f3001200640598035006e4204419916b050a025c0c64037808a01d400085c50b8e013405e80831b8e193201acaf70156144428788330e3652340394033801600042e3800d00ae01340ab80d1006201d42e080090032097c12a80f31a76498c05980630106254c38d94af19220522018c03104b20064022800b0002171c0068057004601340ab801f0012183c2d980b3168e00cc08286350112078c0f2850100d6149c6e380368067293c14a91b7066a311c28880fa8063002c00085c7001a015c0268157003e00243078a4f0b8a16fc06885b304be028c0629263183a52bc8db8c46804708dc000401f9dae004e82f80128033000402b800b003900360058001001a3fdc0c5816302ae013402b818f01a2040c2e28237002a006406f8c090b91006600580d10002171c2ea8b4f0122190c1938251018e112421687b103ea043c85e8c26802b050c76b8ea10142431a009cee51dce007437780a1111a154c1f7400d827e002e12080018002013400780eb0026013400780670002003411a808500fe00249cd86c901aa01b4005809313e618ec1c98015096e017c0f181db03d60c9c05b40158c7602b466f80f112721cb407240138002013400780eb001a013400780290126091c00080f90016035438f8013035e42e425283bb205e0ea43a58da080270ce419b8aa4801b013400781890001002e000800b009a003c3648087023613dc6d0902b0ad247e433681a480170134007906080030064000800d009a003c005851f00262b649aa80330a262c4c23382df1f020a7c04e863b011a3a1c28e813900f20dac08880a901ee15aa009c01900020034026800b001e010403f8235002a004c01880c300ba1902009c015000200340268041046a021403f80190012002c00780e109ea147c28e825f115a05dc00987752526251c65c401980020034004804d001e002c28f80190156030c05f80bb00462b649aa801f080e03340198035115a2c4c0bb803a806b08342368396806708ac03f82468047000400c80bb001a0024026800f0016147c020806d046a370404a80508033114c0068009009a002c12f8249002a22b400c9355127e2c4a00cc015009a097c000800d0012003c005851f036a010403683ab076208d402890d10cce026404a8d3b1b82498c04580191c862f4477840198a3a042a00ac51300010036026800f0ac201340078067001a008c77080190016000428f80090a3a013423a8177070e039c1dd8f7b095606b2006c04d001e019c005800108de003405582470012049c38f812a801b01340078ee11dca3b8c2bd8067001600040da825f1c6e140c1248009206e3b6c21c808f029603045e8871f128212ac76b4001809a0004005800f001a0054036806726aa002411a8035007e11942338033015100d69aa8af704be048c1248ff50f621dbc3a684670067143c5894015801a0134000800b15ee003c1238009043e15849aa80cd09721ec43b78015015603a423290950151005684a8122801b0134000800b15ee003c229800d00da019c9aa809b001203343a6860f0ece3f7c133824904be02ac9aa84231a6202a458990ef0a220422006c453009a)) (q (ReplayFast.packedGroup 4 0x1af43f180b0802f047c07986bc801f004c002800b0e5a0f64092800f002e04c410681bf01fe14bc27b4017801a2bdc06d800d001600141ec80010592053439681250242020400985110012183c06880cf225203f406c81190cfa3f0c0c881d912d206c408e85ed08a6091430f81130171004e005802900ae004c76b8e7f1dc600f490287e90efa1d6400b871f0342384a00bc00b1cfe00f401480571dc648143f08855012609ac00282351d4216648068513000200142888069001a002c57b86bd18f6027c6a0924d0f7a43c2009c00b0052001400080db023e027c00085110a261af2003c00101961444014811f1942147403786bc800b00340058001000e004c00b80c9000a055c0f88560800b002c009800d0002005c06480051c26001c77288ad00123b5c1a4858320be11743ef87e90eb23b841a287d90fa23f7c027805300ee464c0b480cd21e634e40eb40178016005c2538132802f004c0028007001200340058001002e16cc02b8237031e006c88987010031006e30788ad1dc2387c7788eab2236014c3468a5b24d5005e000800b001a00140098007048e005c00d80d304220074889802f07c6047c251801e803b001c000918d01c1006e00b80050016091c10f8001001a00243078013000e097c010824904ca1ec47ef88430fa2) (q (ReplayFast.packedGroup 2 0x34005800902ae005400384ab03be02cc3c140078002144403480070e3e144c63d400786b201b4021800700210026004860f000a1444006800b0026003c00b80b31dc2000403486bd18f61e0c25480d101e63b9c1358d410dda1a7c08b924c802f004c0598001001e047c00980050a22002c00b80550496) (ReplayFast.packedGroup 1 0xd001600040028511000e000c00780c90011003e000800700060014288800d00160f646c280099dca056c28791d8800f0004002851100d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34460 : (runProg 6 (evenMask 217) (s34460,get4 s34460 0) p34460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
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
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h30 h32 h36 h56 h82 h84 h86 h88 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4737 u72 72),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1945 u46 46),Z5579,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u86 Z2798 86),Z6703,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u84 Z181 84),Z3860,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1274,(R Z4892 u72 72),Z1274,Z1274⟩,⟨(R Z2104 u42 42),Z5810,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1429 84),Z5030,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u110 Z2376 110),Z6095,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3225 u94 94),(R (R Z7262 u18 18) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z603,Z4464,Z603,Z603⟩,⟨(R Z1788 u36 36),Z5183,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2546 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z4760 u72 72),Z934,Z934⟩,⟨(R u110 Z1964 110),Z5628,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R (R u56 (R Z2884 u24 24) 56) u64 64),(R (R Z6761 u18 18) u82 82),(R (R u56 (R Z2884 u24 24) 56) u64 64),(R (R u56 (R Z2884 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3974 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1301 30),Z4917,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u106 Z2171 106),Z5862,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3079,(R (R Z7176 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨Z488,Z4155,Z488,Z488⟩,⟨(R Z1494 u94 94),(R Z5093 u87 87),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u110 Z2394 110),Z6140,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3259 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4556 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1817,(R Z5445 u87 87),Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z6482,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4817 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2009,Z5697,Z2009,Z2009⟩,⟨(R u113 Z2955 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4028 u72 72),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1351,Z4970,Z1351,Z1351⟩,⟨Z2214,Z5991,Z2214,Z2214⟩,⟨Z3115,(R (R Z7200 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨Z512,(R Z4322 u87 87),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5117 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u110 Z2494 110),(R (R Z6172 u18 18) u82 82),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3325,Z7665,Z3325,Z3325⟩⟩,⟨⟨(R u110 Z706 110),Z4608,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1871,(R Z5495 u87 87),Z1871,Z1871⟩,⟨Z2687,(R Z6584 u108 108),Z2687,Z2687⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R (R Z4862 u36 36) u72 72),Z1141,Z1141⟩,⟨(R u56 Z2044 56),(R Z5779 u36 36),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u106 Z2997 106),Z7007,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z360,(R Z4082 u36 36),Z360,Z360⟩,⟨Z1394,Z4998,Z1394,Z1394⟩,⟨(R (R Z2266 u36 36) u42 42),Z6031,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z562,Z4408,Z562,Z562⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5155 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2528 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7798 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),Z4688,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1918,Z5530,Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R Z6636 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4742 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u110 Z1952 110),Z5586,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R (R Z6731 u18 18) u82 82),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨(R Z189 u72 72),Z3868,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1283,(R Z4899 u72 72),Z1283,Z1283⟩,⟨(R u106 Z2110 106),Z5824,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4132 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1436,Z5043,Z1436,Z1436⟩,⟨(R u110 (R u106 Z2381 106) 110),(R (R Z6104 u18 18) u82 82),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R Z7266 u18 18) u82 82),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4476 u36 36),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1797,(R Z5419 u87 87),Z1797,Z1797⟩,⟨(R u113 Z2569 113),Z6263,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z4767 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u110 Z1968 110),Z5652,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u49 Z2921 49),Z6822,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,(R (R Z3992 u72 72) u87 87),Z244,Z244⟩,⟨Z1318,(R Z4953 u87 87),Z1318,Z1318⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5871,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3086,(R (R Z7182 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z495 106),Z4168,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1499,(R Z5100 u87 87),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6147,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4574 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1850,(R (R Z5464 u36 36) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2633 113),Z6539,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z4825 u72 72),Z1023,Z1023⟩,⟨Z2024,(R Z5753 u36 36),Z2024,Z2024⟩,⟨Z2965,(R (R Z6916 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z302 15),(R Z4042 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1364 u31 31),Z4977,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2236 u108 108),Z6003,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7218 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4340 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5126,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3331,Z7672,Z3331,Z3331⟩⟩,⟨⟨(R u110 Z715 110),Z4628,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1892,(R Z5505 u87 87),Z1892,Z1892⟩,⟨(R Z2694 u120 120),Z6603,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z4867 u36 36) u72 72),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2052 u36 36),(R Z5785 u36 36),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u106 Z3003 106),Z7014,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z377 u24 24),Z4087,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u32 Z1400 32),(R Z5013 u36 36),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2316 u46 46),Z6063,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3175,(R (R Z7248 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z574,Z4418,Z574,Z574⟩,⟨Z1751,Z5160,Z1751,Z1751⟩,⟨(R u113 Z2532 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R Z7824 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),Z4696,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R Z5545 u36 36),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6655 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4747 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1956,(R Z5608 u36 36),Z1956,Z1956⟩,⟨(R u63 Z2826 63),(R (R Z6751 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1288,Z4907,Z1288,Z1288⟩,⟨(R u106 Z2116 106),Z5833,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,⟨(R u30 Z1452 30),Z5049,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6119,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3251 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨Z1801,(R Z5429 u87 87),Z1801,Z1801⟩,⟨(R u113 Z2575 113),Z6283,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z969 u87 87),(R (R (R Z4803 u36 36) u72 72) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1977,(R Z5671 u36 36),Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z258,(R Z4000 u72 72),Z258,Z258⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4958 u87 87),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2191,Z5959,Z2191,Z2191⟩,⟨(R Z3093 u64 64),(R (R Z7187 u18 18) u82 82),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨Z499,Z4176,Z499,Z499⟩,⟨(R u30 Z1506 30),(R Z5105 u36 36),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z7341,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R Z4585 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1857,(R (R Z5471 u36 36) u87 87),Z1857,Z1857⟩,⟨Z2645,Z6547,Z2645,Z2645⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1057 86),(R Z4837 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,(R Z5759 u36 36),Z2029,Z2029⟩,⟨Z2987,Z6980,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z314 15),Z4050,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1381,Z4982,Z1381,Z1381⟩,⟨Z2241,(R Z6010 u108 108),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4364 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),(R (R Z6194 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z7741,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4644,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z5512,Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R Z6612 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩⟩,⟨⟨⟨Z152,Z3842,Z152,Z152⟩,⟨Z1260,(R Z4874 u72 72),Z1260,Z1260⟩,⟨(R Z2078 u72 72),Z5792,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u106 Z3007 106),Z7021,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4100,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1407 32),(R Z5019 u36 36),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u110 Z2326 110),Z6072,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R (R Z3198 u46 46) u64 64),(R (R (R Z7252 u18 18) u82 82) u108 108),(R (R Z3198 u46 46) u64 64),(R (R Z3198 u46 46) u64 64)⟩⟩,⟨⟨Z581,(R Z4430 u36 36),Z581,Z581⟩,⟨(R u106 Z1755 106),Z5166,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2536 113),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3399⟩,⟨⟨(R u79 Z754 79),Z4714,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1928,Z5555,Z1928,Z1928⟩,⟨(R u56 Z2765 56),Z6670,(R u56 Z2765 56),(R u56 Z2765 56)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4754 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1960,(R Z5616 u36 36),Z1960,Z1960⟩,⟨(R u56 Z2871 56),(R (R Z6756 u18 18) u82 82),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1294 30),Z4912,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5855,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3063 127),Z7155,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4144,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1465,(R Z5088 u87 87),Z1465,Z1465⟩,⟨(R u110 Z2390 110),Z6132,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3255 127),(R (R Z7276 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1812,(R Z5439 u87 87),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6459,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R (R Z4812 u72 72) u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2002,Z5679,Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4016 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1341,(R Z4965 u87 87),Z1341,Z1341⟩,⟨Z2199,(R (R Z5964 u18 18) u82 82),Z2199,Z2199⟩,⟨Z3101,(R (R Z7194 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u106 Z503 106),Z4188,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5110,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6164,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3321,Z7645,Z3321,Z3321⟩⟩,⟨⟨(R u30 Z688 30),Z4592,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1866 u108 108),(R Z5480 u87 87),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6571,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4845 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2034,(R Z5766 u36 36),Z2034,Z2034⟩,⟨(R Z2991 u42 42),Z6995,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4070,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,Z4989,Z1389,Z1389⟩,⟨Z2261,Z6019,Z2261,Z2261⟩,⟨(R u127 Z3151 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4376,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,(R Z5149 u36 36),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z6199 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7749 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R Z5522 u36 36),Z1911,Z1911⟩,⟨(R u113 Z2727 113),Z6628,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3848,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1267,(R Z4881 u72 72),Z1267,Z1267⟩,⟨(R (R Z2082 u72 72) u120 120),Z5803,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u106 Z3011 106),(R (R Z7037 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4107,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1422 84),Z5024,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 Z2331 110),(R Z6083 u108 108),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3214,(R (R Z7257 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z590,Z4446,Z590,Z590⟩,⟨Z1765,Z5178,Z1765,Z1765⟩,⟨Z2541,(R (R Z6224 u18 18) u82 82),Z2541,Z2541⟩,Z3417⟩,⟨⟨(R u15 Z760 15),Z4730,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1936,Z5562,Z1936,Z1936⟩,⟨(R u86 Z2788 86),(R Z6683 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z4738 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1948 u46 46),Z5580,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u86 Z2799 86),Z6706,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z1277,(R Z4893 u72 72),Z1277,Z1277⟩,⟨(R Z2105 u42 42),Z5812,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3031 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,Z5032,Z1430,Z1430⟩,⟨(R u110 Z2378 110),Z6100,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3238 63),(R (R Z7263 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z605,Z4466,Z605,Z605⟩,⟨(R Z1789 u36 36),Z5189,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2547 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z4762 u72 72),Z935,Z935⟩,⟨(R u110 Z1965 110),Z5630,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R u56 (R Z2885 u24 24) 56) u64 64),(R (R Z6762 u18 18) u82 82),(R (R u56 (R Z2885 u24 24) 56) u64 64),(R (R u56 (R Z2885 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3976 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,Z4919,Z1304,Z1304⟩,⟨(R u106 Z2172 106),Z5864,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3080,(R (R Z7178 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u106 Z489 106),Z4156,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1495 u94 94),(R Z5094 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u110 Z2398 110),Z6143,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u127 Z3260 127),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4560 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1845,(R Z5450 u87 87),Z1845,Z1845⟩,⟨(R u113 Z2623 113),Z6483,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4820 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2010,Z5700,Z2010,Z2010⟩,⟨(R u113 Z2956 113),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4032 u72 72),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1355,Z4971,Z1355,Z1355⟩,⟨Z2229,Z5992,Z2229,Z2229⟩,⟨(R Z3118 u108 108),(R (R Z7201 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4330 u36 36) u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5118,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u110 Z2495 110),(R (R Z6174 u18 18) u82 82),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3326,(R Z7668 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z708,Z4616,Z708,Z708⟩,⟨Z1873,(R Z5497 u87 87),Z1873,Z1873⟩,⟨(R u84 Z2688 84),Z6591,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R (R Z4863 u36 36) u72 72),Z1142,Z1142⟩,⟨Z2045,(R Z5781 u36 36),Z2045,Z2045⟩,⟨Z2998,Z7009,Z2998,Z2998⟩⟩,⟨⟨Z366,(R Z4084 u36 36),Z366,Z366⟩,⟨(R u32 Z1395 32),Z5000,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z6034 u18 18) u82 82),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z565,Z4413,Z565,Z565⟩,⟨(R Z1737 u42 42),(R Z5156 u36 36),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2529 113),(R (R Z6206 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z7801,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),Z4690,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1919,Z5531,Z1919,Z1919⟩,⟨(R u113 Z2739 113),Z6647,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R Z4743 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1953,(R Z5588 u36 36),Z1953,Z1953⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6741,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1285,(R Z4900 u72 72),Z1285,Z1285⟩,⟨(R u106 Z2112 106),Z5826,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1440 84),Z5045,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u110 Z2383 110),Z6107,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3248 127),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4478,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1798,(R (R Z5421 u36 36) u87 87),Z1798,Z1798⟩,⟨(R u113 Z2570 113),Z6267,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z951 84),(R (R Z4799 u72 72) u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1969,(R Z5663 u36 36),Z1969,Z1969⟩,⟨(R u49 Z2926 49),(R Z6864 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z247,(R Z3994 u72 72),Z247,Z247⟩,⟨Z1324,(R Z4954 u87 87),Z1324,Z1324⟩,⟨(R u106 Z2182 106),(R (R Z5887 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3087,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z496,Z4172,Z496,Z496⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5101 u87 87),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6148,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4576 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1851,(R (R Z5465 u36 36) u87 87),Z1851,Z1851⟩,⟨(R u113 Z2634 113),Z6540,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3536⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3767,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1044 u22 22),(R (R Z4828 u36 36) u72 72),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2025,(R Z5755 u36 36),Z2025,Z2025⟩,⟨Z2966,Z6972,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z305 15),(R Z4044 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,Z4978,Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6006,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7219 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4348 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5128 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3335,(R Z7681 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z718 u94 94),Z4632,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1893,(R Z5508 u87 87),Z1893,Z1893⟩,⟨Z2700,Z6604,Z2700,Z2700⟩,Z3602⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1235,(R Z4868 u72 72),Z1235,Z1235⟩,⟨Z2057,(R Z5788 u36 36),Z2057,Z2057⟩,⟨Z3004,(R Z7017 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R Z378 u24 24),Z4088,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u32 Z1401 32),(R Z5015 u36 36),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2317 u46 46),Z6064,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3177,(R (R Z7249 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z576,Z4419,Z576,Z576⟩,⟨(R u106 Z1752 106),Z5161,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2533 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,(R Z7825 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1924,(R Z5547 u36 36),Z1924,Z1924⟩,⟨Z2750,(R Z6656 u108 108),Z2750,Z2750⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4749 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1957,(R Z5611 u36 36),Z1957,Z1957⟩,⟨(R u127 Z2846 127),(R (R Z6752 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1289 30),Z4908,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u106 Z2119 106),Z5834,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),Z7111,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z462,Z4138,Z462,Z462⟩,⟨(R u30 Z1455 30),Z5052,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6120,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3252 127),(R (R Z7272 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4492,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1808,(R Z5430 u87 87),Z1808,Z1808⟩,⟨(R Z2593 u82 82),Z6287,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4804 u72 72) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1978,Z5674,Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R (R Z6901 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z260,(R Z4002 u72 72),Z260,Z260⟩,⟨(R Z1338 u82 82),(R Z4960 u87 87),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2192,Z5960,Z2192,Z2192⟩,⟨(R Z3094 u64 64),(R (R Z7189 u18 18) u82 82),(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R u106 Z500 106),Z4182,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u30 Z1507 30),Z5106,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6158,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7365 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z669,(R Z4586 u36 36),Z669,Z669⟩,⟨Z1860,(R (R Z5472 u36 36) u87 87),Z1860,Z1860⟩,⟨Z2647,(R Z6551 u108 108),Z2647,Z2647⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R (R Z4839 u36 36) u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2030,(R Z5760 u36 36),Z2030,Z2030⟩,⟨(R Z2988 u42 42),Z6992,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),Z4052,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,Z4983,Z1382,Z1382⟩,⟨Z2248,(R Z6011 u108 108),Z2248,Z2248⟩,⟨(R u63 Z3128 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4366 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,Z7742,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z734 15),Z4646,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1899,Z5517,Z1899,Z1899⟩,⟨(R u49 Z2713 49),Z6619,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3615⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3843,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1262,(R Z4875 u72 72),Z1262,Z1262⟩,⟨(R (R Z2079 u72 72) u120 120),Z5794,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u106 Z3008 106),Z7025,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4104,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R Z5020 u36 36),Z1410,Z1410⟩,⟨(R u110 Z2328 110),Z6076,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3208,(R (R Z7254 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z583,(R Z4432 u36 36),Z583,Z583⟩,⟨(R u106 Z1756 106),Z5167,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2537 113),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3403⟩,⟨⟨(R u79 Z757 79),Z4716,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,Z5557,Z1930,Z1930⟩,⟨(R u56 Z2767 56),Z6672,(R u56 Z2767 56),(R u56 Z2767 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4756 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 Z1961 110),Z5619,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z6757 u18 18) u82 82),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1295 30),Z4913,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5856,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3068,Z7157,Z3068,Z3068⟩⟩,⟨⟨(R Z484 u42 42),(R Z4152 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1467,(R Z5089 u87 87),Z1467,Z1467⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6135,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3256 127),(R (R Z7277 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4500,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1813,(R Z5441 u87 87),Z1813,Z1813⟩,⟨(R u49 Z2609 49),Z6467,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1005 84),(R Z4813 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2004,Z5683,Z2004,Z2004⟩,⟨(R u113 Z2947 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4018 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1343,Z4966,Z1343,Z1343⟩,⟨Z2204,Z5967,Z2204,Z2204⟩,⟨Z3108,(R (R Z7195 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z504 106),(R Z4314 u87 87),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5111,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6166,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3322,(R Z7647 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z693 u46 46),Z4600,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1868 u108 108),(R Z5484 u87 87),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,Z6576,Z2681,Z2681⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4848 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u56 Z2038 56),(R Z5775 u36 36),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2992,(R Z6996 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z4072,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,Z4990,Z1390,Z1390⟩,⟨(R (R Z2263 u36 36) u42 42),Z6022,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4384 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5151 u36 36),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2525 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3370,Z7752,Z3370,Z3370⟩⟩,⟨⟨(R u79 Z743 79),Z4678,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,Z5523,Z1912,Z1912⟩,⟨(R u113 Z2731 113),Z6631,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3854,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1268,(R Z4882 u72 72),Z1268,Z1268⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨Z3013,(R (R Z7038 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z426 1),Z4108,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1423,Z5025,Z1423,Z1423⟩,⟨Z2339,(R Z6084 u108 108),Z2339,Z2339⟩,⟨(R u110 Z3215 110),(R (R Z7258 u18 18) u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z593,Z4454,Z593,Z593⟩,⟨Z1783,Z5179,Z1783,Z1783⟩,⟨(R u49 Z2542 49),(R (R Z6226 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3418⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4732,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1937,Z5565,Z1937,Z1937⟩,⟨(R u86 Z2789 86),(R Z6684 u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4739 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1950 u46 46),Z5582,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2800 u120 120),Z6712,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z3864,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1280,(R Z4894 u72 72),Z1280,Z1280⟩,⟨(R Z2107 u42 42),Z5813,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3035 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1434 84),Z5034,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z6102 u18 18) u82 82),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u63 Z3239 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z612,Z4468,Z612,Z612⟩,⟨Z1791,Z5192,Z1791,Z1791⟩,⟨(R u49 Z2549 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z4764 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1966,Z5643,Z1966,Z1966⟩,⟨Z2912,(R (R Z6763 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),(R Z3978 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u30 Z1307 30),Z4920,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5865,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3081,(R (R Z7179 u18 18) u82 82),Z3081,Z3081⟩⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,⟨(R Z1496 u94 94),(R Z5096 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4568 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1847,(R Z5452 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2624 113),Z6487,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1016 84),(R Z4822 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2015,Z5704,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4034 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1356,Z4973,Z1356,Z1356⟩,⟨Z2231,Z5995,Z2231,Z2231⟩,⟨Z3119,(R (R Z7215 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4332 u36 36) u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z5123,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨(R Z2505 u108 108),(R (R Z6176 u18 18) u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3327,Z7670,Z3327,Z3327⟩⟩,⟨⟨(R u110 Z710 110),Z4618,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1885,(R Z5498 u87 87),Z1885,Z1885⟩,⟨(R u84 Z2689 84),Z6595,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z4864 u36 36) u72 72),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u56 Z2046 56),(R Z5782 u36 36),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u106 Z3001 106),Z7010,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z375,Z4085,Z375,Z375⟩,⟨Z1397,Z5001,Z1397,Z1397⟩,⟨Z2295,(R (R Z6035 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4415,Z567,Z567⟩,⟨(R u106 Z1749 106),Z5157,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2530 113),(R (R Z6207 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7806,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1920,(R Z5542 u36 36),Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z6648,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R Z4745 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1954,Z5589,Z1954,Z1954⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6748 u18 18) u82 82),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,(R Z4903 u72 72),Z1286,Z1286⟩,⟨(R u106 Z2113 106),Z5828,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4134,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1443 u96 96),Z5046,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u110 Z2384 110),Z6108,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3249 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4480,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1799,(R Z5422 u87 87),Z1799,Z1799⟩,⟨(R u113 Z2572 113),Z6268,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R (R Z4800 u72 72) u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u110 Z1970 110),(R Z5668 u36 36),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u49 Z2927 49),Z6866,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z249,(R Z3996 u72 72),Z249,Z249⟩,⟨Z1330,(R (R Z4956 u36 36) u87 87),Z1330,Z1330⟩,⟨(R (R u106 Z2186 106) u108 108),Z5955,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3091,(R (R Z7185 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z497,Z4173,Z497,Z497⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5102,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6150 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4582 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1854,(R (R Z5467 u36 36) u87 87),Z1854,Z1854⟩,⟨(R u113 Z2635 113),Z6543,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3539⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,⟨(R Z1046 u22 22),(R Z4834 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2027,(R Z5756 u36 36),Z2027,Z2027⟩,⟨Z2978,Z6974,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),(R Z4046 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,Z4979,Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6007,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7220 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4352 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5129,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2512 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3341,Z7733,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z726 15),Z4634,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,Z5509,Z1894,Z1894⟩,⟨(R u49 Z2705 49),Z6607,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3604⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨Z1236,(R Z4870 u72 72),Z1236,Z1236⟩,⟨Z2061,Z5790,Z2061,Z2061⟩,⟨(R u106 Z3005 106),Z7019,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z379 u24 24),Z4092,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1404,(R Z5016 u36 36),Z1404,Z1404⟩,⟨(R Z2318 u46 46),Z6070,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u30 Z3184 30),(R (R Z7250 u18 18) u82 82),(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨Z579,Z4420,Z579,Z579⟩,⟨(R u106 Z1753 106),Z5163,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2534 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7826 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z752 79),Z4706,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1925,(R Z5550 u36 36),Z1925,Z1925⟩,⟨Z2753,Z6663,Z2753,Z2753⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4750 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 Z1958 110),(R Z5613 u36 36),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u127 Z2849 127),(R (R Z6754 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z218,Z3882,Z218,Z218⟩,⟨Z1291,Z4909,Z1291,Z1291⟩,⟨Z2121,Z5837,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z7113 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4140,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u30 Z1456 30),Z5053,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u110 Z2388 110),Z6123,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3253 127),(R (R (R Z7273 u18 18) u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4494,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,(R Z5431 u87 87),Z1809,Z1809⟩,⟨Z2594,Z6424,Z2594,Z2594⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4809 u72 72) u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1990,Z5676,Z1990,Z1990⟩,⟨(R u113 Z2940 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z262,(R (R Z4010 u36 36) u72 72),Z262,Z262⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4962 u87 87),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2193,(R (R Z5962 u18 18) u82 82),Z2193,Z2193⟩,⟨(R Z3096 u64 64),(R (R Z7190 u18 18) u82 82),(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨(R u106 Z501 106),Z4184,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u30 Z1510 30),Z5107,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6159,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R Z7573 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4587 u36 36),Z671,Z671⟩,⟨Z1863,(R Z5477 u87 87),Z1863,Z1863⟩,⟨(R u56 Z2652 56),Z6559,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R Z4840 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2032,(R Z5762 u36 36),Z2032,Z2032⟩,⟨(R Z2989 u42 42),Z6993,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4064 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1383,Z4986,Z1383,Z1383⟩,⟨Z2249,(R Z6012 u108 108),Z2249,Z2249⟩,⟨(R u63 Z3136 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4368 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5137,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2519 49),(R (R Z6196 u18 18) u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3355,(R Z7743 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z735 15),Z4648,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1900,Z5519,Z1900,Z1900⟩,⟨(R u49 Z2718 49),Z6622,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3845,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1264,(R Z4877 u72 72),Z1264,Z1264⟩,⟨(R (R Z2080 u72 72) u120 120),Z5795,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3009,(R Z7029 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z421 1),Z4105,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1413 32),Z5021,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u110 Z2329 110),Z6079,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u110 Z3209 110),(R (R Z7255 u18 18) u82 82),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z585,Z4436,Z585,Z585⟩,⟨(R u106 Z1758 106),Z5168,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2538 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3412⟩,⟨⟨Z758,Z4718,Z758,Z758⟩,⟨Z1931,Z5558,Z1931,Z1931⟩,⟨(R Z2778 u22 22),(R Z6678 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4758 u36 36) u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1962,Z5623,Z1962,Z1962⟩,⟨(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R Z6758 u18 18) u82 82),(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3918,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1298,Z4915,Z1298,Z1298⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5858,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3071,(R Z7165 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z485 u42 42),Z4153,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1490,(R Z5090 u87 87),Z1490,Z1490⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6136,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3257 127),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4508,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1814,(R Z5442 u87 87),Z1814,Z1814⟩,⟨(R u49 Z2610 49),Z6471,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1006 84),(R Z4814 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2006,Z5686,Z2006,Z2006⟩,⟨(R u113 Z2952 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4020 u72 72),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1349,Z4967,Z1349,Z1349⟩,⟨Z2211,Z5978,Z2211,Z2211⟩,⟨Z3110,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u106 Z505 106),(R Z4316 u87 87),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u30 Z1519 30),Z5113,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6168,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3323,Z7650,Z3323,Z3323⟩⟩,⟨⟨Z702,Z4604,Z702,Z702⟩,⟨(R Z1869 u108 108),(R Z5486 u87 87),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2682 84),Z6579,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4859 u36 36) u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2039,(R Z5777 u36 36),Z2039,Z2039⟩,⟨(R u106 Z2994 106),Z6999,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4076,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,(R Z4992 u36 36),Z1392,Z1392⟩,⟨(R (R Z2264 u36 36) u42 42),Z6023,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7231 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4388,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5152 u36 36),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2526 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7757,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),Z4680,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,Z5526,Z1913,Z1913⟩,⟨(R u113 Z2732 113),Z6632,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,⟨Z1271,(R Z4889 u72 72),Z1271,Z1271⟩,⟨Z2096,Z5806,Z2096,Z2096⟩,⟨Z3018,(R (R Z7040 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z429,Z4113,Z429,Z429⟩,⟨Z1424,Z5027,Z1424,Z1424⟩,⟨Z2347,Z6091,Z2347,Z2347⟩,⟨(R u110 Z3217 110),(R (R Z7259 u18 18) u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z594,Z4456,Z594,Z594⟩,⟨(R Z1786 u36 36),Z5181,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2543 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R u15 Z762 15),(R Z4733 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1940,Z5573,Z1940,Z1940⟩,⟨Z2796,(R Z6686 u108 108),Z2796,Z2796⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R (R Z4741 u36 36) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1951,Z5583,Z1951,Z1951⟩,⟨Z2806,(R (R Z6714 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u84 Z187 84),Z3866,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1282,(R Z4897 u72 72),Z1282,Z1282⟩,⟨(R Z2108 u42 42),Z5816,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z7046 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4130 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1435 84),Z5035,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z6103 u18 18) u82 82),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3241 63),(R (R Z7265 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4474 u36 36),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1796,(R Z5418 u87 87),Z1796,Z1796⟩,⟨(R u113 Z2568 113),Z6255,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4766 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u110 Z1967 110),Z5648,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u49 Z2920 49),(R Z6774 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3980 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,(R Z4952 u87 87),Z1317,Z1317⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5868,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3085,(R (R Z7181 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z492 106),Z4166,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1497 u94 94),(R Z5098 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6146,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4572 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1848,(R Z5453 u87 87),Z1848,Z1848⟩,⟨(R u113 Z2632 113),Z6490,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4824 u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2016,Z5707,Z2016,Z2016⟩,⟨Z2961,(R (R Z6915 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z300,(R Z4036 u72 72),Z300,Z300⟩,⟨Z1361,Z4975,Z1361,Z1361⟩,⟨Z2235,Z5999,Z2235,Z2235⟩,⟨(R Z3120 u108 108),(R (R Z7217 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4336 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1659,Z5125,Z1659,Z1659⟩,⟨(R u49 Z2509 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z7671,Z3328,Z3328⟩⟩,⟨⟨(R u110 Z712 110),Z4620,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1886,(R Z5504 u87 87),Z1886,Z1886⟩,⟨(R u84 Z2693 84),Z6600,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z4866 u36 36) u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u56 Z2050 56),(R Z5784 u36 36),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3002,(R Z7011 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z376 u24 24),Z4086,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1398,(R Z5012 u36 36),Z1398,Z1398⟩,⟨Z2314,(R (R Z6036 u18 18) u82 82),Z2314,Z2314⟩,⟨(R u127 Z3166 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z573,Z4417,Z573,Z573⟩,⟨Z1750,Z5159,Z1750,Z1750⟩,⟨(R u113 Z2531 113),(R (R Z6208 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7810 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),Z4694,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1922,(R Z5543 u36 36),Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z6652,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z791 79),(R Z4746 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u110 Z1955 110),Z5596,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6749 u18 18) u82 82),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z4906 u87 87),Z1287,Z1287⟩,⟨(R u106 Z2115 106),Z5831,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,⟨Z1447,Z5047,Z1447,Z1447⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6112,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3250 127),(R (R Z7270 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4482,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1800,(R Z5427 u87 87),Z1800,Z1800⟩,⟨(R u113 Z2573 113),Z6271,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z953 84),(R (R Z4801 u72 72) u87 87),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1973,(R Z5670 u36 36),Z1973,Z1973⟩,⟨(R u49 Z2929 49),Z6868,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z251,(R Z3998 u72 72),Z251,Z251⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4957 u87 87),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨(R Z3092 u64 64),(R (R Z7186 u18 18) u82 82),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u106 Z498 106),Z4174,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5103,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6151 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7333,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4584 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1856,(R (R Z5469 u36 36) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2636 113),Z6544,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1048 u22 22),(R Z4836 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2028,(R Z5757 u36 36),Z2028,Z2028⟩,⟨(R Z2986 u42 42),Z6975,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4048 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R Z4981 u36 36),Z1371,Z1371⟩,⟨(R Z2240 u108 108),Z6008,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R (R Z7221 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),(R Z4356 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,Z7739,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),Z4636,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R Z5511 u36 36),Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R Z6611 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩⟩,⟨⟨⟨Z146,Z3832,Z146,Z146⟩,⟨Z1259,(R Z4872 u72 72),Z1259,Z1259⟩,⟨Z2067,Z5791,Z2067,Z2067⟩,⟨Z3006,Z7020,Z3006,Z3006⟩⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,⟨(R u32 Z1406 32),(R Z5017 u36 36),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2319 u46 46),Z6071,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u30 Z3195 30),(R (R Z7251 u18 18) u82 82),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z580,Z4422,Z580,Z580⟩,⟨Z1754,Z5164,Z1754,Z1754⟩,⟨(R u113 Z2535 113),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z7831,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z753 79),Z4708,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1927,Z5553,Z1927,Z1927⟩,⟨(R u56 Z2755 56),Z6667,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4753 u72 72) u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 Z1959 110),(R Z5615 u36 36),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6755 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,(R Z4911 u36 36),Z1292,Z1292⟩,⟨Z2135,Z5853,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z7153 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4142,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1464,Z5056,Z1464,Z1464⟩,⟨(R u110 Z2389 110),Z6131,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3254 127),(R (R Z7275 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1810,(R (R Z5433 u36 36) u87 87),Z1810,Z1810⟩,⟨(R u49 Z2597 49),Z6428,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2001,Z5678,Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4012 u36 36) u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4964 u87 87),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2198,(R (R Z5963 u18 18) u82 82),Z2198,Z2198⟩,⟨Z3099,(R (R Z7192 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z502,Z4186,Z502,Z502⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5109,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2454,Z6163,Z2454,Z2454⟩,⟨Z3320,Z7644,Z3320,Z3320⟩⟩,⟨⟨(R u30 Z679 30),(R Z4588 u36 36),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1865 u108 108),(R Z5479 u87 87),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2658 56),Z6563,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1075 u87 87),(R Z4843 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u56 Z2033 56),(R Z5764 u36 36),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z2990 u42 42),Z6994,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z4068,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1388,Z4987,Z1388,Z1388⟩,⟨Z2252,Z6018,Z2252,Z2252⟩,⟨(R u63 Z3140 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4374,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5148 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2520 49),(R (R Z6198 u18 18) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3357,Z7746,Z3357,Z3357⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4674,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1901,Z5520,Z1901,Z1901⟩,⟨(R u49 Z2719 49),Z6623,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3847,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1265,(R Z4879 u72 72),Z1265,Z1265⟩,⟨(R (R Z2081 u72 72) u120 120),Z5802,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u106 Z3010 106),Z7035,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4106,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1418 u20 20),Z5023,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u110 Z2330 110),Z6080,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u110 Z3211 110),(R (R Z7256 u18 18) u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z588,Z4438,Z588,Z588⟩,⟨Z1761,Z5170,Z1761,Z1761⟩,⟨(R u113 Z2540 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3413⟩,⟨⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1934,Z5560,Z1934,Z1934⟩,⟨Z2787,(R Z6679 u108 108),Z2787,Z2787⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z4759 u72 72),Z917,Z917⟩,⟨Z1963,Z5624,Z1963,Z1963⟩,⟨(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R (R Z6759 u18 18) u82 82) u108 108),(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3934 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1300 30),Z4916,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u106 Z2170 106),Z5859,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3074,(R (R Z7175 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,⟨Z1491,(R (R Z5092 u36 36) u87 87),Z1491,Z1491⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6139,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3258 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z643,Z4510,Z643,Z643⟩,⟨Z1815,(R (R Z5444 u36 36) u87 87),Z1815,Z1815⟩,⟨(R u113 Z2621 113),(R Z6474 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4816 u36 36) u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2007,Z5694,Z2007,Z2007⟩,⟨(R u113 Z2953 113),(R (R Z6910 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4026 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1350,(R Z4969 u36 36),Z1350,Z1350⟩,⟨Z2212,Z5983,Z2212,Z2212⟩,⟨Z3112,(R (R Z7199 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨Z506,(R Z4320 u87 87),Z506,Z506⟩,⟨(R u30 (R Z1525 u22 22) 30),Z5114,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R Z2479 u64 64),(R (R Z6170 u18 18) u82 82),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3324,Z7660,Z3324,Z3324⟩⟩,⟨⟨(R u110 Z704 110),Z4606,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1870 u108 108),(R Z5487 u87 87),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2683 84),(R Z6583 u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4860 u36 36) u72 72),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u56 Z2040 56),(R Z5778 u36 36),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2995,Z7001,Z2995,Z2995⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4081 u36 36),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1393,Z4993,Z1393,Z1393⟩,⟨(R Z2265 u42 42),Z6026,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4400,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1735 u36 36),(R Z5153 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2527 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,Z7774,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),Z4686,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1917,Z5528,Z1917,Z1917⟩,⟨(R u113 Z2733 113),(R Z6635 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3859,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1273,(R Z4890 u72 72),Z1273,Z1273⟩,⟨Z2102,Z5807,Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1428 84),Z5028,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6094,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u110 Z3220 110),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z602,Z4462,Z602,Z602⟩,⟨(R Z1787 u36 36),Z5182,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2544 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3432⟩,⟨⟨(R u15 Z763 15),(R (R Z4736 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1943,Z5576,Z1943,Z1943⟩,⟨(R u86 Z2797 86),(R Z6688 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34460 ok34460)

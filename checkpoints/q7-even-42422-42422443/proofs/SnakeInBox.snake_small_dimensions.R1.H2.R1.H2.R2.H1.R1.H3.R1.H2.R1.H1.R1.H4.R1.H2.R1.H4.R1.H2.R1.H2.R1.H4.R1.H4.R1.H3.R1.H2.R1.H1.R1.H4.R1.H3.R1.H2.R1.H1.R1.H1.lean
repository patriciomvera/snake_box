import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s35183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1098999263142838320) (lf 57349)) (node (lf 4362346521) (lf 9298275991627431346204) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 891817739512496148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1098993765584617480) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3449251) (lf 9003056064037875679324) (lf 11476885643)) (node (lf 57728185999369) (lf 8855401021365870575662) (lf 57728185999369) (lf 57728185999369)) (node (lf 2040023) (lf 1004418177033715754) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 738671705970737172) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 105562780467216) (lf 5570256915) (lf 5570256915)) (node (lf 133603213631667) (lf 105565599039546) (lf 133603213631667) (lf 133603213631667)) (node (lf 17248821457) (lf 1044957722250641476) (lf 17248821457) (lf 17248821457)) (node (lf 139104664527069) (lf 882795691481890852) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361555) (lf 7084387477402337886232) (lf 10537361555) (lf 10537361555)) (node (lf 16845856947) (lf 122605478772744) (lf 16845856947) (lf 16845856947)) (node (lf 16175145191) (lf 828743699054886920) (lf 16175145191) (lf 16175145191)) (node (lf 3178765) (lf 9002956955159259398182) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 7748569360841078079544) (lf 4630585349)) (node (lf 1351717) (lf 8264961092519480180776) (lf 1351717) (lf 1351717)) (node (lf 1513271053890756624) (lf 860278799299035172) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507057856721) (lf 9002677717688710758412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731940485) (lf 3539327) (lf 9731940485) (lf 9731940485)) (node (lf 15772016811) (lf 1523770) (lf 15772016811) (lf 15772016811)) (node (lf 120410684874907) (lf 111063492804656) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130793) (lf 8707628896098669903892) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677893637) (lf 8855364976076177129488) (lf 1677893637) (lf 1677893637)) (node (lf 101717107957911) (lf 9150512907644345892928) (lf 101717107957911) (lf 101717107957911)) (node (lf 133056612319460) (lf 1098987173548294214) (lf 133056612319460) (lf 133056612319460)) (node (lf 2056439) (lf 9002839860469435924516) (lf 2056439) (lf 2056439))) (node (node (lf 10478164980977407000588) (lf 8265123213309972791320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516143) (lf 120959097602056) (lf 516143) (lf 516143)) (node (lf 7449976939) (lf 1062939679260966920) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 8560172049193664806954) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 8560181070686570725444) (lf 4764803079)) (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953375891) (lf 990896932388569124) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 882782497342357516) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 6420223621556246741008) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 1753174) (lf 1433647) (lf 1433647)) (node (lf 6510321693) (lf 909832140035276850) (lf 6510321693) (lf 6510321693)) (node (lf 8389615723) (lf 9002839851673342902292) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282175639) (lf 8043483061248158040088) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 136353267253326) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443613413) (lf 1004423677276291154) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 8560235096289913225252) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832345237) (lf 7895990175650529263644) (lf 14832345237) (lf 14832345237)) (node (lf 15302434948) (lf 122604942131212) (lf 15302434948) (lf 15302434948)) (node (lf 1941613) (lf 114354578391048) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 936849882931986480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061028098951421958) (lf 3195245) (lf 8117504250012521594950) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 131953073193006) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852302357) (lf 1004418176765280294) (lf 7852302357) (lf 7852302357)) (node (lf 1135043461982863588) (lf 9002893890470824935436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82209907429028706310520840) (lf 9297942718657935556624) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62126769446959) (lf 102266795671606) (lf 62126769446959) (lf 62126769446959)) (node (lf 778327) (lf 990896933730746424) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 8560280123490093989908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598984) (lf 8264925054926368129048) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136902151184553) (lf 9150593980134220103758) (lf 136902151184553) (lf 136902151184553)) (node (lf 16577798375) (lf 1099008064269221996) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 1044926379994775590) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 105563585773596) (lf 1269911) (lf 1269911)) (node (lf 1908933) (lf 1062972117002059788) (lf 1908933) (lf 1908933)) (node (lf 7584211047) (lf 1098979471933243400) (lf 7584211047) (lf 7584211047)) (node (lf 3309875) (lf 1044943972181000240) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1161938600137375748) (lf 3293509) (lf 8707746006181656166450) (lf 1161938600137375748)) (node (lf 6510092321) (lf 8264925063722461151272) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125297862) (lf 936853735786283028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 1062977062656868360) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 128105521160357) (lf 9298167915131978907694) (lf 128105521160357) (lf 128105521160357)) (node (lf 1843353) (lf 1044957720505810986) (lf 1843353) (lf 1843353)) (node (lf 2039929) (lf 7453223277486374420500) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 9150449830861283524624) (lf 12013707411) (lf 12013707411)) (node (lf 133053390700723) (lf 113262180548666) (lf 133053390700723) (lf 133053390700723)) (node (lf 876645) (lf 1099000917779185732) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 945846087204601892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 8265006119719660945432) (lf 12550627475) (lf 12550627475)) (node (lf 1581243) (lf 105014769303560) (lf 1581243) (lf 1581243)) (node (lf 15638257833) (lf 990873288056143880) (lf 15638257833) (lf 15638257833)) (node (lf 3326221) (lf 9003056034351061729318) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 9002947957855609290808) (lf 2483200005)) (node (lf 1315106069458231300) (lf 8264979106917989695528) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 132506252353743) (lf 90164181729316) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 7674584201973245181964) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 6715299469142098378768) (lf 1171471) (lf 1171471)) (node (lf 1053944579064422538) (lf 123157785346106) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8191345281055680184474) (lf 120959097602096) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018101) (lf 891794094777827348) (lf 17249018101) (lf 17249018101))) (node (node (lf 702645114753925252) (lf 8855419019271705673744) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 100617327796375) (lf 9150566950839874437184) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258181) (lf 1044946177043005514) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 8560172045895129923620) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 9298167903037351002136) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 129755190755336) (lf 1564847) (lf 1564847)) (node (lf 8255266891) (lf 882796790993436680) (lf 8255266891) (lf 8255266891)) (node (lf 3440927) (lf 8707755008982864412714) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 9002947964452679057476) (lf 11208417415)) (node (lf 127005875314855) (lf 8265123222106065813544) (lf 127005875314855) (lf 127005875314855)) (node (lf 133055269986450) (lf 1062954526426628132) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577880275) (lf 1044912086343614476) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 2031736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709890977949) (lf 1044940128856637490) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 8707745989688981749780) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 92369177608216) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 131955757547606) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443547813) (lf 1098993770618060882) (lf 16443547813) (lf 16443547813)) (node (lf 8657969217) (lf 8707854084876131860516) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 105563585773596) (lf 270359) (lf 270359)) (node (lf 12027736550504854511622) (lf 1004403881369075724) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1639378441600868458) (lf 129749620228104) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244331) (lf 1062950674377408560) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885787659) (lf 3285391) (lf 9003056051943247773766) (lf 2885787659)) (node (lf 31338833174537) (lf 7896071250339426730030) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761367) (lf 1062954526560845862) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 9002920912068589207564) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 114908697059469) (lf 1179664) (lf 114908697059469) (lf 114908697059469)) (node (lf 62125695639569) (lf 8855301946572114755638) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827031) (lf 1062954527768805432) (lf 1827031) (lf 1827031)) (node (lf 14020102025498824900700) (lf 9003056024455457079316) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12416393367) (lf 105563317338136) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120780456) (lf 9298239996915272777818) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040911015) (lf 76969035268104) (lf 16040911015) (lf 16040911015)) (node (lf 3227907) (lf 7305739406784581795878) (lf 3227907) (lf 3227907))) (node (node (lf 1237135) (lf 113260167282716) (lf 1237135) (lf 1237135)) (node (lf 1486246156383641610) (lf 1004392886789505044) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7449927727) (lf 1044942872669356040) (lf 7449927727) (lf 7449927727)) (node (lf 3522871) (lf 1044946171204288560) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 7748515317645549535288) (lf 1138823)) (node (lf 15100813469) (lf 105564391079976) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 990896931314827284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 666609713886167052) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1206973497100812292) (lf 3441021) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 127555698237606) (lf 105565330604086) (lf 127555698237606) (lf 127555698237606)) (node (lf 51133398278219) (lf 1099000916034355242) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 8707601874500905631764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013756563) (lf 119856431841296) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 945864786217418822) (lf 942187) (lf 942187)) (node (lf 909407) (lf 1098968476816900132) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 113259898847256) (lf 14698373275) (lf 14698373275)) (node (lf 2072769) (lf 105015708942344) (lf 2072769) (lf 2072769)) (node (lf 16712016101) (lf 747687700647411720) (lf 16712016101) (lf 16712016101)) (node (lf 3293461) (lf 936842186350526506) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 8560280143281303289912) (lf 11074117765)) (node (lf 15369281669) (lf 9150449844055423057960) (lf 15369281669) (lf 15369281669)) (node (lf 16174948497) (lf 882810541331480612) (lf 16174948497) (lf 16174948497)) (node (lf 1990771) (lf 8707601870102859120652) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 8855121781696298680336) (lf 5301739535) (lf 5301739535)) (node (lf 1400973) (lf 113262583201856) (lf 1400973) (lf 1400973)) (node (lf 1810525) (lf 129749620351024) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 1044916484390125588) (lf 16712114361) (lf 16712114361))) (node (node (lf 85771907383428) (lf 9298167898639304491024) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 9298167925027583557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693605) (lf 1099000918181838922) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 8707755005684329529380) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 6862945485923151052828) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 1004384090159480844) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 1098969576328445960) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 9003074050948594499626) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 8560280149878373056580) (lf 13745036271623)) (node (lf 1035927981531660455) (lf 9150666016837537234984) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7852499027) (lf 860288695038050342) (lf 7852499027) (lf 7852499027)) (node (lf 16309182643) (lf 7674674273965792755724) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 9297915697060171284496) (lf 44531361898505) (lf 44531361898505)) (node (lf 855780147877691534) (lf 138552290541646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123160135155868) (lf 882810542673657912) (lf 123160135155868) (lf 123160135155868)) (node (lf 16846315707) (lf 9002902902068126203924) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 8043537104443686584344) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511308769138242289688) (lf 131956025983066) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7449944167) (lf 1062970471157170268) (lf 7449944167) (lf 7449944167)) (node (lf 17249050849) (lf 9003074047650059616292) (lf 17249050849) (lf 17249050849))) (node (node (lf 516123) (lf 123155772080156) (lf 516123) (lf 516123)) (node (lf 1035945575865442438) (lf 1004411577950584844) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175177963) (lf 882806686598234120) (lf 16175177963) (lf 16175177963)) (node (lf 3506479) (lf 936856480001851440) (lf 3506479) (lf 3506479)))) (node (node (node (lf 5033385995) (lf 3482023) (lf 9002956978249003581520) (lf 5033385995)) (node (lf 26940786647049) (lf 9298023799943902789678) (lf 26940786647049) (lf 26940786647049)) (node (lf 12618104422856248573974) (lf 105014769352746) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 8560235083095773691916) (lf 8121147447) (lf 8121147447))) (node (node (lf 114358941237388) (lf 123154966773776) (lf 114358941237388) (lf 114358941237388)) (node (lf 11216124826914795094032) (lf 131953610063926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12986944728738600452128) (lf 1004413780731969604) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980599021) (lf 7231871364596804927524) (lf 16980599021) (lf 16980599021))) (node (node (lf 12416458905) (lf 136349643374616) (lf 12416458905) (lf 12416458905)) (node (lf 1116998273120665752) (lf 105014367084580) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1908841) (lf 945832893064773640) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 8707691956389057855526) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 131951865233436) (lf 1826959) (lf 1826959)) (node (lf 128657491869899) (lf 1004396185324437524) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175194319) (lf 945870276460675080) (lf 16175194319) (lf 16175194319)) (node (lf 3522875) (lf 1062963868517138480) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1089541) (lf 3293515) (lf 7674737348549831868472) (lf 1089541)) (node (lf 12953329809) (lf 131952670539816) (lf 12953329809) (lf 12953329809)) (node (lf 62127843434513) (lf 1062954525352886292) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107241) (lf 7748299120674179547148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321394720907) (lf 3383707) (lf 86321394720907) (lf 86321394720907)) (node (lf 1342130966160039946) (lf 131953610063926) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 138003542139091) (lf 107764957872176) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710125199416) (lf 7748380189865518874644) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 123158187999296) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 1044943978019749958) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 7748461263454904713252) (lf 2105591) (lf 2105591))) (node (node (lf 10477894764999764770828) (lf 136349643374616) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 122608834625544) (lf 1564735) (lf 1564735)) (node (lf 16175145129) (lf 936838887815544840) (lf 16175145129) (lf 16175145129)) (node (lf 3522841) (lf 1098971775351783466) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 7453376426261984362564) (lf 13221798021)) (node (lf 10846928735012546469894) (lf 119858042454056) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6107619411) (lf 909832139095752740) (lf 6107619411) (lf 6107619411)) (node (lf 7852679219) (lf 6789167508031340363788) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 85771570872336) (lf 11745239183) (lf 11745239183)) (node (lf 1941669) (lf 131954281152576) (lf 1941669) (lf 1941669)) (node (lf 8389369947) (lf 882810542271004722) (lf 8389369947) (lf 8389369947)) (node (lf 16712016057) (lf 7674674278363839266836) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838675991) (lf 6420169582758764707864) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 117661569302606) (lf 1515577) (lf 1515577)) (node (lf 15906709733) (lf 1044949475577888848) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 8560226089090658467876) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682637) (lf 8043537106642709839900) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559289) (lf 1004393985764278284) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 101158828245000) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 1044932977064558640) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 9003056050843736145988) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1425454) (lf 1384489) (lf 1384489)) (node (lf 7852417045) (lf 1004411579695415334) (lf 7852417045) (lf 7852417045)) (node (lf 8389599349) (lf 7748515293456293724172) (lf 8389599349) (lf 8389599349))) (node (node (lf 44533509398541) (lf 7895990169053459496976) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622121) (lf 123159932829786) (lf 35737416622121) (lf 35737416622121)) (node (lf 138553499295900) (lf 909832140437930040) (lf 138553499295900) (lf 138553499295900)) (node (lf 9298289549712696230074) (lf 9002947938064399990804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84626873552489231146975240) (lf 95667712540696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717107875993) (lf 138553498501216) (lf 101717107875993) (lf 101717107875993)) (node (lf 7449927719) (lf 1062977068226936936) (lf 7449927719) (lf 7449927719)) (node (lf 17248952545) (lf 891803990382477350) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 100066027552796) (lf 1319063) (lf 1319063)) (node (lf 1712327) (lf 990896930777956364) (lf 1712327) (lf 1712327)) (node (lf 16980517101) (lf 945857082320945160) (lf 16980517101) (lf 16980517101)) (node (lf 3162419) (lf 1062957271447273520) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11476770955) (lf 3252619) (lf 9003074071839315427408) (lf 11476770955)) (node (lf 57727112224777) (lf 136351119769646) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798001593970114710) (lf 1004410480452206634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 8707908114877520871436) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 100065222246416) (lf 1204243) (lf 1204243)) (node (lf 63225878437907) (lf 8265105215404137693238) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101305041) (lf 1004418178778546244) (lf 15101305041) (lf 15101305041)) (node (lf 17249050869) (lf 6789167521225479897124) (lf 17249050869) (lf 17249050869))) (node (node (lf 3959660571) (lf 7600878297068635340824) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 127558314950719) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13282196222757368004648) (lf 1098955282677071880) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211529) (lf 8707745999584586399782) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 8265123215508996046876) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212746) (lf 1004400583371014164) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911055) (lf 1098992666072973320) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 1062964968028782640) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 1062977062656868400) (lf 90117)) (node (lf 6509830169) (lf 95668786282536) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300615) (lf 1004411578487455764) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946281) (lf 1044956066809085960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 3506553) (lf 9003074078436385194076) (lf 13624369291)) (node (lf 101716168335525) (lf 9298140893534214635566) (lf 101716168335525) (lf 101716168335525)) (node (lf 1761433) (lf 990896932791222314) (lf 1761433) (lf 1761433)) (node (lf 16577781943) (lf 6789140490831622602772) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 7896071233846752313360) (lf 5570453523) (lf 5570453523)) (node (lf 133602945163411) (lf 7600923351756606799930) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101206689) (lf 1062957277017636932) (lf 15101206689) (lf 15101206689)) (node (lf 16980549869) (lf 891802890870849572) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537361547) (lf 102264782405656) (lf 10537361547) (lf 10537361547)) (node (lf 16845856939) (lf 105014366601224) (lf 16845856939) (lf 16845856939)) (node (lf 132506789404841) (lf 882786895388639240) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244301) (lf 8560280133385698639910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 8117504242315940200504) (lf 1409392645)) (node (lf 160531382312964) (lf 9150404808059149271080) (lf 160531382312964) (lf 160531382312964)) (node (lf 15101206735) (lf 1004393987374891044) (lf 15101206735) (lf 15101206735)) (node (lf 141303419347153) (lf 738667307924226060) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537279629) (lf 5756068777307456864272) (lf 10537279629) (lf 10537279629)) (node (lf 12550758539) (lf 113262180548666) (lf 12550758539) (lf 12550758539)) (node (lf 138003407855771) (lf 114354578513968) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 9002776801278559600660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182728842672787832836) (lf 9150512881256066826256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 8265105220901695832128) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (node (lf 2056431) (lf 7674728330355460833316) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875768844) (lf 9298140881439586730008) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581247) (lf 122610311200776) (lf 1581247) (lf 1581247)) (node (lf 8255283307) (lf 1098968476816801800) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 8707746001783609655338) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 8707755023276515573828) (lf 4765048839)) (node (lf 96218610196615) (lf 8265069178910537269288) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361344659) (lf 1004423674189283364) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 891789696731316236) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 92368640737296) (lf 13892706439) (lf 13892706439)) (node (lf 26941189349415) (lf 1785946) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057693) (lf 936853737799548978) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 7748515297854340235284) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 8264843990133075312664) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136297) (lf 138552290541646) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906676933) (lf 1044950575089516626) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 8707809048879858073636) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832345229) (lf 8264925057125391384604) (lf 14832345229) (lf 14832345229)) (node (lf 1630279) (lf 860285394758287372) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 115454224236552) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309863) (lf 945857082320945200) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098951421956) (lf 3244397) (lf 8117513257211776352326) (lf 9740061028098951421956)) (node (lf 31339370061863) (lf 138550143057966) (lf 31339370061863) (lf 31339370061863)) (node (lf 1531287651155066948) (lf 990896932522786854) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 1135043461982863588) (lf 8707754992490189996044) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82209907429036952849072140) (lf 100065222246416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 105565330604086) (lf 62125695688721) (lf 62125695688721)) (node (lf 778319) (lf 1004423675531460664) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 8707854076080038838292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345582600) (lf 8855220865286147522584) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136902151184537) (lf 9150666037728258162766) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638257863) (lf 1099008066416705644) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 1062940778772693030) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 8265006121918684200988) (lf 1269903) (lf 1269903)) (node (lf 1908945) (lf 1098983321835044876) (lf 1908945) (lf 1908945)) (node (lf 7584211023) (lf 936856480001851400) (lf 7584211023) (lf 7584211023)) (node (lf 3359031) (lf 1062958370958917680) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 8707854092572713254962) (lf 1106053)) (node (lf 10805813401) (lf 8855220874082240544808) (lf 10805813401) (lf 10805813401)) (node (lf 8191291231262545068174) (lf 1004417076045676564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 1099005860212703240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 101166412513444) (lf 9150666020136072118318) (lf 101166412513444) (lf 101166412513444)) (node (lf 2039961) (lf 1062954526829281322) (lf 2039961) (lf 2039961)) (node (lf 66528440393833) (lf 7748371182666264117268) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161191059) (lf 9298023783451228373008) (lf 14161191059) (lf 14161191059)) (node (lf 133053122240658) (lf 123157785346106) (lf 133053122240658) (lf 133053122240658)) (node (lf 942181) (lf 909835989198389318) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 990882084149395492) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 8855301930079440338968) (lf 14698111123) (lf 14698111123)) (node (lf 1532061) (lf 12818186248) (lf 1532061) (lf 1532061)) (node (lf 136905372803301) (lf 1044916484389896200) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 9003074048749571244070) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 8117513249515194957880) (lf 4630683653)) (node (lf 160535408844804) (lf 105564391079976) (lf 160535408844804) (lf 160535408844804)) (node (lf 132505178595473) (lf 105014366699556) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837136) (lf 7748371178268217606156) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973579) (lf 7084234350616960499728) (lf 1140973579) (lf 1140973579)) (node (lf 1400997) (lf 131953878499386) (lf 1400997) (lf 1400997)) (node (lf 9224371956933029675162) (lf 122610311200816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 936830091722620948) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 702645114753925252) (lf 9298140877041540218896) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968418983) (lf 9298140903429819285568) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258149) (lf 1044957722653294666) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 8707745998485074772004) (lf 2023647) (lf 2023647))) (node (node (lf 10537361549) (lf 9298239960631389061144) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 134153237331976) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 945847186716147720) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 9002920928561263624234) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 8117513256112264724548) (lf 13355901063)) (node (lf 100617059360903) (lf 8855446054063609479208) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055538421906) (lf 1098983323445657636) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577880243) (lf 1062926485121531916) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 7600815242275805528080) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218744414351) (lf 2064508) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103053766813) (lf 1062954527366152242) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 9002893894868871446548) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 6715371531134182948888) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 136353804124246) (lf 66524816023577) (lf 66524816023577)) (node (lf 15369543845) (lf 1099000918718709842) (lf 15369543845) (lf 15369543845)) (node (lf 8657838145) (lf 9003001990056021557284) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 1277980) (lf 270351) (lf 270351)) (node (lf 14430101703) (lf 882810539720867852) (lf 14430101703) (lf 14430101703)) (node (lf 1639378441399517284) (lf 134148203610120) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 1098979471933243440) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033271307) (lf 3375473) (lf 9003074066341757288518) (lf 5033271307)) (node (lf 57728185999399) (lf 8265006131814288850990) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426781003847) (lf 1062972118746890278) (lf 65426781003847) (lf 65426781003847)) (node (lf 138555110105316) (lf 8117504218126684389388) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 114909770817677) (lf 113259361976336) (lf 114909770817677) (lf 114909770817677)) (node (lf 62126769446929) (lf 9150449851752004452406) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827023) (lf 891820491177246788) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 9003074038853966594068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715631349909) (lf 1245208) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116998273120780440) (lf 9150666047623862812768) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577781927) (lf 828739301008310280) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 7453313359374526644262) (lf 3252619) (lf 3252619))) (node (node (lf 1564823) (lf 117658213859356) (lf 1564823) (lf 1564823)) (node (lf 1486246157188947978) (lf 860278798225293332) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7449731119) (lf 1062957271447273480) (lf 7449731119) (lf 7449731119)) (node (lf 3277113) (lf 945870276460675120) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 8117450199120411656248) (lf 1204359)) (node (lf 10805780625) (lf 1376296) (lf 10805780625) (lf 10805780625)) (node (lf 1712209) (lf 1004423673115541524) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991999184944) (lf 7231790286609372577804) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1206980094371930122) (lf 3506557) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 127555698237604) (lf 1490998) (lf 127555698237604) (lf 127555698237604)) (node (lf 67626072694859) (lf 105015306240048) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515448) (lf 9002749779680795328532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 113262583201856) (lf 31339772796967) (lf 31339772796967)) (node (lf 1594336947366314084) (lf 1004418178912763974) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 909375) (lf 7231952429390097743908) (lf 909375) (lf 909375))) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 16980123805) (lf 107764957872136) (lf 16980123805) (lf 16980123805)) (node (lf 15638241449) (lf 90163174998024) (lf 15638241449) (lf 15638241449)) (node (lf 3375385) (lf 990885382684278826) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 8707854095871248138296) (lf 13221601413)) (node (lf 125355601207428) (lf 9298023796645367906344) (lf 125355601207428) (lf 125355601207428)) (node (lf 132506252353681) (lf 1004410480049553444) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986913395) (lf 6789149493632830849036) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301985295) (lf 9150269686876188377104) (lf 5301985295) (lf 5301985295)) (node (lf 1941675) (lf 117660629778496) (lf 1941675) (lf 1941675)) (node (lf 6510321755) (lf 129755190755376) (lf 6510321755) (lf 6510321755)) (node (lf 17249018089) (lf 1062930883168043028) (lf 17249018089) (lf 17249018089))) (node (node (lf 85772108734596) (lf 9150666003643397701648) (lf 85772108734596) (lf 85772108734596)) (node (lf 9076653869361651925142) (lf 9150666030031676768320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564549) (lf 945870283775557712) (lf 7852564549) (lf 7852564549)) (node (lf 1827007) (lf 8117477209723059650596) (lf 1827007) (lf 1827007))) (node (node (lf 10805813397) (lf 7084306414808068325404) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705503264) (lf 860277698176778252) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15906726059) (lf 828755793682972680) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 828760191729549360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541129293831) (lf 3309923) (lf 8707854102468317904964) (lf 22541129293831)) (node (lf 1035923583082487942) (lf 100067235512366) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6241804309) (lf 1004403883113906214) (lf 6241804309) (lf 6241804309)) (node (lf 9224480056519836713138) (lf 8560117989505461846028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143082815497) (lf 95667175669776) (lf 18143082815497) (lf 18143082815497)) (node (lf 1071961176664260774) (lf 123159664394326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1135030266232520860) (lf 1004410481391730744) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250203) (lf 8117504222524730900500) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143619751945) (lf 8264898033328603856920) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719529) (lf 138553095848026) (lf 106115288719529) (lf 106115288719529)) (node (lf 7986815079) (lf 1062972122370768988) (lf 7986815079) (lf 7986815079)) (node (lf 17249050817) (lf 6789167522324991524902) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 131951865233436) (lf 188431) (lf 188431)) (node (lf 14027382981) (lf 909832137485139980) (lf 14027382981) (lf 14027382981)) (node (lf 16980484331) (lf 891813885987192840) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 945863679390810160) (lf 3522863) (lf 3522863)))) (node (node (node (lf 5033517067) (lf 3506545) (lf 8560280156475442823248) (lf 5033517067)) (node (lf 57727649128485) (lf 113261375242286) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134471) (lf 860285396771553322) (lf 14430134471) (lf 14430134471)) (node (lf 7986798647) (lf 9002956940865608237068) (lf 7986798647) (lf 7986798647))) (node (node (lf 936836693155233932) (lf 131951059927056) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 936856487451033668) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599005) (lf 8117315080136474017828) (lf 16980599005) (lf 16980599005))) (node (node (lf 828750302635278484) (lf 138548666662936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 107764958093380) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 990868890009567240) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 7674728331454972461094) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 136349911810076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119860593516682) (lf 105013292957716) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194287) (lf 990906273405468680) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 1098992666072973360) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3342667) (lf 8117459206319666413624) (lf 872488965)) (node (lf 15100813457) (lf 138549740404776) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192721) (lf 1062972117538930708) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107217) (lf 8117234002149041668108) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940491) (lf 3408255) (lf 9731940491) (lf 9731940491)) (node (lf 1342130966965346314) (lf 136351656640566) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121510733439131) (lf 122608700391472) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 8560036929110215540756) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944596496403) (lf 7896134284241535614992) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 1044957722384859206) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 8117396144929766834212) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 138548666662936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 111063492804616) (lf 532543) (lf 532543)) (node (lf 16712016041) (lf 945846087204503560) (lf 16712016041) (lf 16712016041)) (node (lf 3326235) (lf 7231952432688632627242) (lf 3326235) (lf 3326235)))) (node (node (node (lf 882795696851353733) (lf 3490139) (lf 7674737355146901635140) (lf 882795696851353733)) (node (lf 10847144912193109426215) (lf 123156577386536) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7718232147) (lf 936853736860024868) (lf 7718232147) (lf 7718232147)) (node (lf 7986896947) (lf 7674611223571009454092) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 7084252365015470014480) (lf 13892722831) (lf 13892722831)) (node (lf 15906152589) (lf 136352327729216) (lf 15906152589) (lf 15906152589)) (node (lf 6241869853) (lf 1004410480989077554) (lf 6241869853) (lf 6241869853)) (node (lf 9445854497302812360888) (lf 7748461254658811691028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 85772107743256) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 119860592590926) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443580645) (lf 1044957723055947856) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 8707800041680603316260) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832378013) (lf 8264898035527627112476) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231119008) (lf 860280996711710732) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 107756703318024) (lf 16846250155) (lf 16846250155)) (node (lf 3326245) (lf 882806686598234160) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9003074065242245660740) (lf 9739988966106397196292)) (node (lf 26940786663461) (lf 113261375242286) (lf 26940786663461) (lf 26940786663461)) (node (lf 7852499013) (lf 909832139229970470) (lf 7852499013) (lf 7852499013)) (node (lf 13724936103172250681444) (lf 8117450174931155845132) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44532435656713) (lf 8264925050528321617936) (lf 44532435656713) (lf 44532435656713)) (node (lf 26941189333009) (lf 131956428636256) (lf 26941189333009) (lf 26941189333009)) (node (lf 1826911) (lf 936853738202202168) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 8117513229723985657876) (lf 2072701) (lf 2072701))) (node (node (lf 10330320810210796666888) (lf 6715398552731947221016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136901614297257) (lf 136355548954736) (lf 136901614297257) (lf 136901614297257)) (node (lf 7986798631) (lf 1062977070374420584) (lf 7986798631) (lf 7986798631)) (node (lf 17248952513) (lf 936839987327270950) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319055) (lf 8264961085922410414108) (lf 1319055) (lf 1319055)) (node (lf 1908935) (lf 1004423672578670604) (lf 1908935) (lf 1908935)) (node (lf 16980484325) (lf 990893079265738760) (lf 16980484325) (lf 16980484325)) (node (lf 3195187) (lf 1098986069003108400) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13624254603) (lf 3375481) (lf 8560280157574954451026) (lf 13624254603)) (node (lf 31339370061833) (lf 138550143057966) (lf 31339370061833) (lf 31339370061833)) (node (lf 1843415) (lf 891817740988891178) (lf 1843415) (lf 1843415)) (node (lf 16712130775) (lf 9003056020057410568204) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 9150404794865009737744) (lf 3422724115) (lf 3422724115)) (node (lf 1378164161762451474) (lf 8855401025763917086774) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 17248821469) (lf 990899682979577924) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653533) (lf 8117333094534983532580) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107144219) (lf 8264961083723387158552) (lf 6107144219) (lf 6107144219)) (node (lf 11585104751532957843482) (lf 105012755791880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13282196226605860044840) (lf 738671705165299720) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227913) (lf 9002893904764476096550) (lf 3227913) (lf 3227913))) (node (node (lf 4362346525) (lf 8855446047466539712540) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 860288693830090772) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 990907372917112840) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 1098993765584617520) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 1099005860212703280) (lf 90119)) (node (lf 4362346513) (lf 7084333443002902364200) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967755) (lf 909832138022010900) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946225) (lf 1062970465587003400) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624500363) (lf 3539321) (lf 9003074085033454960744) (lf 13624500363)) (node (lf 128104447402149) (lf 8855446057362144362542) (lf 128104447402149) (lf 128104447402149)) (node (lf 16711868569) (lf 1004423674591936554) (lf 16711868569) (lf 16711868569)) (node (lf 16577650871) (lf 7231862348601457147924) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 8265006115321614434320) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 7896071256936496496698) (lf 133603213598867) (lf 133603213598867)) (node (lf 9445746397716005126304) (lf 1062972120760156228) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 16980549853) (lf 909817289648767012) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550643867) (lf 105563317338136) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 105014500835336) (lf 138001260109995) (lf 138001260109995)) (node (lf 16712016103) (lf 936830091722391560) (lf 16712016103) (lf 16712016103)) (node (lf 3260685) (lf 8707854085975643488294) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 8560226100085774745656) (lf 2483134469)) (node (lf 160535408869413) (lf 102265856147496) (lf 160535408869413) (lf 160535408869413)) (node (lf 16174948559) (lf 860280998322323492) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014928) (lf 6789140486433576091660) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537246853) (lf 6420151563962208682000) (lf 10537246853) (lf 10537246853)) (node (lf 15772115115) (lf 117660227125306) (lf 15772115115) (lf 15772115115)) (node (lf 138003407790235) (lf 114362027737136) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130745) (lf 828743699055116308) (lf 16712130745) (lf 16712130745))) (node (node (lf 86321931657363) (lf 8855401004873196158992) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 8855401031261475225664) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315726437) (lf 1004418179181199434) (lf 7315726437) (lf 7315726437)) (node (lf 2056415) (lf 7748515306650433257508) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 8855446045267516456984) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 127556167467016) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 91262686642184) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 9002893906963499352106) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 8117504248913009967172) (lf 11208351879)) (node (lf 127005338443943) (lf 8855364989270316662824) (lf 127005338443943) (lf 127005338443943)) (node (lf 133055538446547) (lf 1044940127917113380) (lf 133055538446547) (lf 133055538446547)) (node (lf 16443662547) (lf 936825693676109836) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 6862945479326081286160) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943850287122169870) (lf 1835104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8389369885) (lf 945860937054306354) (lf 8389369885) (lf 8389369885)) (node (lf 8389615675) (lf 8117450179329202356244) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 8855139800492854706200) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 119861129461846) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676901) (lf 1044957723190165586) (lf 15906676901) (lf 15906676901)) (node (lf 8658034753) (lf 9002956954059747770404) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 100066027552796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229558850871302) (lf 1004400582834143244) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 13429788193594314408036) (lf 120952453464072) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 990893079265738800) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3309933) (lf 8707854103567829532742) (lf 1138699)) (node (lf 26940786663433) (lf 100067235512366) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531287651155066900) (lf 1004423674323501094) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 138555110105330) (lf 9002902897670079692812) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 82209907429036952849072136) (lf 102264245534736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737416572945) (lf 7600923349557583544374) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843423) (lf 1044940129259290680) (lf 1843423) (lf 1843423)) (node (lf 14020102025499227619420) (lf 9003001981259928535060) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 101715094462613) (lf 100065759117336) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614182553) (lf 8855446081551400173658) (lf 136901614182553) (lf 136901614182553)) (node (lf 15638257831) (lf 666609712007053320) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 1098969576328527910) (lf 3195139) (lf 3195139))) (node (node (lf 1564827) (lf 9150449837458353291292) (lf 1564827) (lf 1564827)) (node (lf 127557309087940) (lf 1099000914021089292) (lf 127557309087940) (lf 127557309087940)) (node (lf 7584210991) (lf 945863679390810120) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 1098987168514752560) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 7305793459875714990136) (lf 1138821)) (node (lf 10805813393) (lf 100066832859176) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297806) (lf 945860935041040404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186161) (lf 1099008059235991560) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9887580933094851559428) (lf 3391869) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044936279962468516) (lf 9298239972726016966702) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 136354475983000) (lf 1062972119015325738) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926621122665) (lf 8117306064141126238228) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013723795) (lf 113259361976336) (lf 12013723795) (lf 12013723795)) (node (lf 133053390676114) (lf 136351925076026) (lf 133053390676114) (lf 133053390676114)) (node (lf 876647) (lf 936857586962661446) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 1044925280483147812) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 9150449835259330035736) (lf 12550627467) (lf 12550627467)) (node (lf 2072763) (lf 14965669896) (lf 2072763) (lf 2072763)) (node (lf 16175145189) (lf 1062930883167813640) (lf 16175145189) (lf 16175145189)) (node (lf 3490065) (lf 828755793683021866) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 8707809059874974351416) (lf 4630814725)) (node (lf 11342749829) (lf 8265006128515753967656) (lf 11342749829) (lf 11342749829)) (node (lf 16175079633) (lf 860285396368900132) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731804368) (lf 8117306059743079727116) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140973575) (lf 83572547584016) (lf 1140973575) (lf 1140973575)) (node (lf 11476967565) (lf 138550948364346) (lf 11476967565) (lf 11476967565)) (node (lf 9224371956933029609626) (lf 127556167467056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114409) (lf 945837291111579668) (lf 16712114409) (lf 16712114409))) (node (node (lf 85772108734610) (lf 8855446040869469945872) (lf 85772108734610) (lf 85772108734610)) (node (lf 135801968320663) (lf 8855446067257749012544) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852630117) (lf 1062960575552520266) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 9002893903664964468772) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230797) (lf 92369446043676) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238511067168) (lf 134155384815624) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040960235) (lf 990883183660941320) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 8117504234619358806058) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 8560235113882099269700) (lf 13356032135)) (node (lf 127005875364007) (lf 9150593959243499175976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113170) (lf 860280998456541222) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846315731) (lf 1098955282677366796) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854093) (lf 8264898028930557345808) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971431) (lf 123159127523406) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103322218653) (lf 1062972119552196658) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 8560181044298291658772) (lf 16980599003) (lf 16980599003))) (node (node (lf 7896026202252887867526) (lf 7084306412609045069848) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279021593) (lf 138552827412566) (lf 66524279021593) (lf 66524279021593)) (node (lf 9003074085041038983332) (lf 1044956072647655516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050873) (lf 8707908128071660404772) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 113260167282716) (lf 221207) (lf 221207)) (node (lf 13893165191) (lf 1004410478438940684) (lf 13893165191) (lf 13893165191)) (node (lf 1639378441600868452) (lf 945853783786012680) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326251) (lf 891820483057057840) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885804043) (lf 3441009) (lf 8117504252211544850506) (lf 2885804043)) (node (lf 57727112241161) (lf 8855301942174068244526) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834326425623) (lf 1098983323579875366) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 8707800028486463782924) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170764) (lf 117657408552976) (lf 87970662170764) (lf 87970662170764)) (node (lf 11215908654132681310224) (lf 117659958689846) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843297) (lf 1004411581708681284) (lf 1843297) (lf 1843297)) (node (lf 16980599029) (lf 747687701318516772) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805780629) (lf 123155503644696) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628641944) (lf 9298240000213807661152) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15503777959) (lf 882782497342062600) (lf 15503777959) (lf 15503777959)) (node (lf 3260675) (lf 7674674288259443916838) (lf 3260675) (lf 3260675))) (node (node (lf 1826967) (lf 119857237147676) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 1004393986301149204) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 1098986069003108360) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 990906273405468720) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 8707746009480191049784) (lf 1204363)) (node (lf 12953329817) (lf 117659019165736) (lf 12953329817) (lf 12953329817)) (node (lf 62128917192783) (lf 1044940126843371540) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991998988336) (lf 7305577262904345001996) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1206980094170578948) (lf 3539325) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 105015708942384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 747678905225494548) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796951) (lf 117660629778496) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892581) (lf 990900782491205702) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 7305739405685070168100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 123155503644696) (lf 15944730714125) (lf 15944730714125)) (node (lf 2072733) (lf 122608700391432) (lf 2072733) (lf 2072733)) (node (lf 16712081641) (lf 828752495148040200) (lf 16712081641) (lf 16712081641)) (node (lf 3424537) (lf 1044928579018031146) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 9003002001051137835064) (lf 11074183301)) (node (lf 1368103) (lf 113260972589096) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670224) (lf 891817740586237988) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255348851) (lf 7305658327697637818380) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956875) (lf 9297843639466133225488) (lf 9731956875) (lf 9731956875)) (node (lf 15906201741) (lf 119859653066816) (lf 15906201741) (lf 15906201741)) (node (lf 68725987057755) (lf 134153237332016) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 1098959680723877908) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910023) (lf 9298239956233342550032) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 9298239982621621616704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564517) (lf 1004418179583852624) (lf 7852564517) (lf 7852564517)) (node (lf 9445859000902036996286) (lf 7748569349845961801764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682645) (lf 92369446043676) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268019740704) (lf 1004392886252634124) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943819) (lf 936842186350477320) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 882803388063301680) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3342691) (lf 9003002007648207601732) (lf 13745036271621)) (node (lf 1035927981128999046) (lf 102266258800686) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7852417093) (lf 882810541465698342) (lf 7852417093) (lf 7852417093)) (node (lf 2007157) (lf 9002839847275296391180) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 7084333429808762830864) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664260750) (lf 131955757547606) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1135030266232520860) (lf 891817741928415288) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250171) (lf 8560226080294565445652) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 9150341748868272947224) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047274567) (lf 1098999268176199772) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 828753594659766310) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 138548935098396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630405) (lf 1004413776973873164) (lf 1630405) (lf 1630405)) (node (lf 139104396091621) (lf 909828284765110280) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244337) (lf 990899676335603760) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597722763) (lf 3539313) (lf 8707854109065387671632) (lf 9597722763)) (node (lf 31338833158153) (lf 123156980039726) (lf 31338833158153) (lf 31338833158153)) (node (lf 16577650899) (lf 860288695306485802) (lf 16577650899) (lf 16577650899)) (node (lf 7986667575) (lf 8560280119092047478796) (lf 7986667575) (lf 7986667575))) (node (node (lf 114359947894926) (lf 138548129792016) (lf 114359947894926) (lf 114359947894926)) (node (lf 63225878470707) (lf 138550679928886) (lf 63225878470707) (lf 63225878470707)) (node (lf 106390194929471084095471648) (lf 1004417079266902084) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224719085) (lf 8560036937906308562980) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 122608834625599) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807751488355205487820840) (lf 1044912086343319560) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326211) (lf 7748515307749944885286) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 138548935098396) (lf 1318945) (lf 1318945)) (node (lf 128656686538890) (lf 122605479002132) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040943823) (lf 1044949469739221000) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 990907372917112880) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1409359877) (lf 3359055) (lf 8560181064089500958776) (lf 1409359877)) (node (lf 15101075617) (lf 7084369471799921393704) (lf 15101075617) (lf 15101075617)) (node (lf 1513271053890756686) (lf 1098983322371915796) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192074449) (lf 8559955859918876213260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537246859) (lf 3441023) (lf 10537246859) (lf 10537246859)) (node (lf 12550791339) (lf 138550679928886) (lf 12550791339) (lf 12550791339)) (node (lf 121510733373595) (lf 108864469516336) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130805) (lf 8707610881700160389140) (lf 16712130805) (lf 16712130805))) (node (node (lf 1677893651) (lf 8043708236831480463376) (lf 1677893651) (lf 1677893651)) (node (lf 93696104730989123407757334) (lf 136352327729216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 1062958376529264710) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 8560118002699601379364) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875818004) (lf 9150512885654113337368) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516155) (lf 114362027737096) (lf 516155) (lf 516155)) (node (lf 9150666052579048063144) (lf 990882084149297160) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375389) (lf 8560118005998136262698) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3539291) (lf 7748524331441874059332) (lf 1105927)) (node (lf 10847144907794660253702) (lf 131952670539816) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7718264915) (lf 945860936114782244) (lf 7718264915) (lf 7718264915)) (node (lf 8255332403) (lf 8707628891700623392780) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 85771570872336) (lf 11745222795) (lf 11745222795)) (node (lf 1941645) (lf 138551351017536) (lf 1941645) (lf 1941645)) (node (lf 68725718605853) (lf 891817741525762098) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 8117396136133673811988) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 7084252369413516525592) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 123159127523406) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638241477) (lf 1099000918584492112) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 9002947946860493013028) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537312397) (lf 95667980976156) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 1004396184787566604) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 108856349163528) (lf 15772246187) (lf 15772246187)) (node (lf 3162407) (lf 891813885987192880) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 8560199086184591867974) (lf 9740061023700435124228)) (node (lf 31338833174565) (lf 117659421818926) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241689621) (lf 936853736994242598) (lf 6241689621) (lf 6241689621)) (node (lf 139104933028083) (lf 8560172032700990390284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44533509398537) (lf 8855220860888101011472) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695688745) (lf 138553498501216) (lf 62125695688745) (lf 62125695688745)) (node (lf 794719) (lf 945860937456959544) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 8560235087493820203028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598996) (lf 7084333434206809341976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297241) (lf 138554572243056) (lf 136901614297241) (lf 136901614297241)) (node (lf 6912794663) (lf 1099005865245966440) (lf 6912794663) (lf 6912794663)) (node (lf 17248821441) (lf 945847186716229670) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564833) (lf 9150404801462079504412) (lf 1564833) (lf 1564833)) (node (lf 1712325) (lf 1044940126306500620) (lf 1712325) (lf 1712325)) (node (lf 1135039063399416036) (lf 1044936275599491080) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227955) (lf 936857579513495600) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 9003002015344788996178) (lf 11476787339)) (node (lf 57728186064937) (lf 8265069182209072152622) (lf 57728186064937) (lf 57728186064937)) (node (lf 16711950551) (lf 909832139498405930) (lf 16711950551) (lf 16711950551)) (node (lf 16712130743) (lf 9003074034455920082956) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 7084387473004291375120) (lf 5570207763) (lf 5570207763)) (node (lf 1378164162030886930) (lf 8855446061760190873654) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 15101304993) (lf 1004423676336767044) (lf 15101304993) (lf 15101304993)) (node (lf 17249050861) (lf 801730896981262372) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107389979) (lf 8855256894083166552088) (lf 6107389979) (lf 6107389979)) (node (lf 12550824107) (lf 122604941836296) (lf 12550824107) (lf 12550824107)) (node (lf 13282196226605860028456) (lf 747678904554258440) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293449) (lf 8117504232420335550502) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 9150593952646429409308) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 882810540257738772) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 1044950569250865160) (lf 16040714415) (lf 16040714415)) (node (lf 3506497) (lf 1044956066809086000) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 1099008059235991600) (lf 155655)) (node (lf 6509830161) (lf 95668786282536) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967695) (lf 1004413777510744084) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084186217) (lf 1098999263142838280) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 128105521160359) (lf 9150593962542034059310) (lf 128105521160359) (lf 128105521160359)) (node (lf 2040033) (lf 1044940128319766570) (lf 2040033) (lf 2040033)) (node (lf 9150697582724241866934) (lf 7305649324896429572116) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 8855301925681393827856) (lf 10403094675) (lf 10403094675)) (node (lf 102266796662930) (lf 9150449853951027707962) (lf 102266796662930) (lf 102266796662930)) (node (lf 843877) (lf 1098986074036666436) (lf 843877) (lf 843877)) (node (lf 16980484317) (lf 936838887815643172) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698127515) (lf 7600923333064909127704) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 122606686879752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835915945) (lf 945837291111350280) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 9003001991155533185062) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 8707800052675719594040) (lf 4630618117)) (node (lf 1315106069458231300) (lf 8043618178033072422952) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 14027448465) (lf 1004396186398179364) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731837160) (lf 7231862344203410636812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 702640716170477700) (lf 83572547584016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15771984011) (lf 119859250413626) (lf 15771984011) (lf 15771984011)) (node (lf 9224371956933029675210) (lf 115461539381296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 882786895388868628) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321931657349) (lf 8265123208911926280208) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 9150548936441364922432) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852597349) (lf 1004423676739420234) (lf 7852597349) (lf 7852597349)) (node (lf 2056383) (lf 8117450188125295378468) (lf 2056383) (lf 2056383))) (node (node (lf 10537361557) (lf 9150593950447406153752) (lf 10537361557) (lf 10537361557)) (node (lf 1564855) (lf 127558314950664) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 828753594659684360) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 8560181056392919564330) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 8707800059272789360708) (lf 13355835527)) (node (lf 100616656707719) (lf 8265105207707556298792) (lf 100616656707719) (lf 100616656707719)) (node (lf 119861130453138) (lf 1044957720103157796) (lf 119861130453138) (lf 119861130453138)) (node (lf 16443662515) (lf 990868890009862156) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 7084306408210998558736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122137102) (lf 1966192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 139103322218715) (lf 990896933328093234) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255135803) (lf 8560172037099036901396) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 9297861658262689251352) (lf 14429642899) (lf 14429642899)) (node (lf 35737953443865) (lf 123159664394326) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547845) (lf 1062972121699680338) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 8560280132286187012132) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 102265050841116) (lf 270363) (lf 270363)) (node (lf 1468229559387742214) (lf 860288693293219852) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1639371844329750628) (lf 127550328537096) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195179) (lf 1044936275599491120) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1812045835) (lf 3342701) (lf 9003002008747719229510) (lf 1812045835)) (node (lf 57727649128487) (lf 105564793733166) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531287651154952212) (lf 1044940128051331110) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 136355885498596) (lf 7674755338759085572108) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 82209907429036952849055752) (lf 105562780467216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 62126769446953) (lf 8265006136212335362102) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827035) (lf 1044957721445335096) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227553884) (lf 8707908119275567382548) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10268893333) (lf 102264782405656) (lf 10268893333) (lf 10268893333)) (node (lf 864792845495894168) (lf 9298167939321234718810) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16040911047) (lf 738667307118723080) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 7231952430489609371686) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 9298023790048298139676) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 860277698713649172) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 990899676335603720) (lf 7449960527) (lf 7449960527)) (node (lf 3506487) (lf 936859778536783920) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 7674728341350577111096) (lf 1204357)) (node (lf 12953329821) (lf 102265856147496) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125265038) (lf 1004418175557320724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722499121) (lf 6051198665889813790732) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 127554691580068) (lf 102266795671606) (lf 127554691580068) (lf 127554691580068)) (node (lf 1794139) (lf 1098983323848310826) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 8560027921910960783380) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 117657408552976) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376620322962) (lf 8043744288718243676218) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 942183) (lf 1004417079401119814) (lf 942183) (lf 942183)) (node (lf 974959) (lf 1062939679261065252) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 9298023787849274884120) (lf 14698111115) (lf 14698111115)) (node (lf 1581213) (lf 105015306240008) (lf 1581213) (lf 1581213)) (node (lf 132506789388457) (lf 1098959680723648520) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277077) (lf 882798990016774186) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 9002956965054864048184) (lf 10000375941)) (node (lf 15369314469) (lf 8855301938875533361192) (lf 15369314469) (lf 15369314469)) (node (lf 15101206673) (lf 860288694903832612) (lf 15101206673) (lf 15101206673)) (node (lf 1153054011597586640) (lf 8560027917512914272268) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3154255887) (lf 8264825971336519286800) (lf 3154255887) (lf 3154255887)) (node (lf 15906201765) (lf 1572928) (lf 15906201765) (lf 15906201765)) (node (lf 9224371956382669815962) (lf 127558314950704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 990873288056373268) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83572884127876) (lf 9150593946049359642640) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 9150593972437638709312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693637) (lf 1098989372571549770) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 8117459195324550135844) (lf 1958111) (lf 1958111))) (node (node (lf 14832345243) (lf 6715371533333206204444) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705568816) (lf 860268902083624972) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16846266603) (lf 1044926379994693640) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 8707854088174666743850) (lf 3522847) (lf 3522847)))) (node (node (node (lf 891803995751956615) (lf 3162467) (lf 9002956971651933814852) (lf 891803995751956615)) (node (lf 819750800968704134) (lf 9298167911833444024360) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6241804357) (lf 105014500917286) (lf 6241804357) (lf 6241804357)) (node (lf 16846315699) (lf 7231952416195958210572) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854089) (lf 8855193839290336739344) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384938639) (lf 131955220676686) (lf 131403384938639) (lf 131403384938639)) (node (lf 138553499295962) (lf 1098983324385181746) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846315739) (lf 8707754996888236507156) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (node (lf 11511308765289750265880) (lf 123159932829786) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892455) (lf 1044957723861254236) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 9003056033251550101540) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 117658213859356) (lf 221199) (lf 221199)) (node (lf 14430036103) (lf 891817738975625228) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091627) (lf 1098976173398310920) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 909834881834975280) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885902347) (lf 3457393) (lf 8117513262709334491216) (lf 2885902347)) (node (lf 31339370061861) (lf 9150449847353957941294) (lf 31339370061861) (lf 31339370061861)) (node (lf 12618104422856248672278) (lf 1099000915765919782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 9002947933666353479692) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155233932) (lf 119856431841296) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11216124835161333678120) (lf 123157516910646) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12987084341976450695248) (lf 909834889686761540) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139105067180253) (lf 6789149506826970382372) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12416393365) (lf 131951596797976) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405433495704) (lf 9298276037806919712880) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 9076870068535266164902) (lf 891789696731021320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 8560118003799113007142) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 123155772080156) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 860280997248581652) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 936859778536783880) (lf 16175194343) (lf 16175194343)) (node (lf 3391803) (lf 1044949469739221040) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 80273610948740) (lf 3195211) (lf 9002893914660080746552) (lf 80273610948740)) (node (lf 15100813465) (lf 123156577386536) (lf 15100813465) (lf 15100813465)) (node (lf 53331750412305) (lf 1044957719029415956) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991730552880) (lf 7674512144379207122956) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1206980094371930116) (lf 3359103) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1342130966965370923) (lf 123157516910646) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 121510733439179) (lf 107756703440944) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259417144) (lf 7231871355800711905300) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7748434236364146507923) (lf 136349106503696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 119859653066816) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925349) (lf 1004423676470984774) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 7674674287159932289060) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 131951596797976) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551351525532) (lf 108864469516296) (lf 138551351525532) (lf 138551351525532)) (node (lf 136905372803241) (lf 882795691481792520) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490073) (lf 1062942977795948586) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 9003056044246666379320) (lf 13221666949)) (node (lf 30239724216359) (lf 117659019165736) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1004411579561197604) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 8707610877302113878028) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 6198808649475800924176) (lf 9731956871) (lf 9731956871)) (node (lf 1351821) (lf 123158187999296) (lf 1351821) (lf 1351821)) (node (lf 53332555816989) (lf 860288695843356722) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018041) (lf 7231952420594004721684) (lf 17249018041) (lf 17249018041))) (node (node (lf 3691192343) (lf 6198808653873847435288) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 9298276011418640646208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778560549) (lf 1004423677142073424) (lf 6778560549) (lf 6778560549)) (node (lf 2105473) (lf 8117504231320823922724) (lf 2105473) (lf 2105473))) (node (node (lf 10805813389) (lf 7895963154052764991516) (lf 10805813389) (lf 10805813389)) (node (lf 12953526433) (lf 860278797688422412) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 97859890708488) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 936846584397054000) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 8707908145663846449220) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 105564793733166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5570600981) (lf 1004410480183771174) (lf 5570600981) (lf 5570600981)) (node (lf 68727597867109) (lf 7305793435686459179020) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 138552827412566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553297944732) (lf 1004411580903374904) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846119099) (lf 8707800032884510294036) (lf 16846119099) (lf 16846119099))) (node (node (lf 31338296188937) (lf 9297915701458217795608) (lf 31338296188937) (lf 31338296188937)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274535) (lf 1099000919389798492) (lf 7047274535) (lf 7047274535)) (node (lf 17249018049) (lf 882796790993518630) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319067) (lf 7084369465202851627036) (lf 1319067) (lf 1319067)) (node (lf 15637995717) (lf 1004418175020449804) (lf 15637995717) (lf 15637995717)) (node (lf 16175177957) (lf 936849882931986440) (lf 16175177957) (lf 16175177957)) (node (lf 3309873) (lf 1044942872669356080) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10403029131) (lf 3277173) (lf 9003002014245277368400) (lf 10403029131)) (node (lf 57728185999397) (lf 131953073193006) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134423) (lf 882810541734133802) (lf 14430134423) (lf 14430134423)) (node (lf 16712130803) (lf 9003001976861882023948) (lf 16712130803) (lf 16712130803))) (node (node (lf 114359947894924) (lf 7084369458605781860368) (lf 114359947894924) (lf 114359947894924)) (node (lf 63225610002451) (lf 9150512902146787754038) (lf 63225610002451) (lf 63225610002451)) (node (lf 12987084341976450596896) (lf 945863686705791044) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224719069) (lf 765702099828031524) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378251) (lf 100065759117336) (lf 1946378251) (lf 1946378251)) (node (lf 11585104751532957909034) (lf 122610311200831) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13282160193960349040680) (lf 1062926485121237000) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178761) (lf 8560172046994641551398) (lf 3178761) (lf 3178761))) (node (node (lf 2214830105) (lf 9298122869240100470812) (lf 2214830105) (lf 2214830105)) (node (lf 128657491845258) (lf 860285395295158292) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943791) (lf 1062963868517138440) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 1044950569250865200) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 2483101701) (lf 3457359) (lf 9002902921859335503928) (lf 2483101701)) (node (lf 8265006124671490523280) (lf 100066832859176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1513271052884099088) (lf 1099000914557960212) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 141303419347177) (lf 8707529812508821061644) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452171) (lf 105565599039546) (lf 11745452171) (lf 11745452171)) (node (lf 138003407855819) (lf 122608834625584) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 9002758786880050085908) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946361877) (lf 8265069165716397735952) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 1062972120894373958) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 8707691955289546227748) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875817996) (lf 9298086838244058185752) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516151) (lf 122609640030216) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 1044925280483049480) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 7453367404769078444074) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8117459212916736180292) (lf 2617319431)) (node (lf 10847144912192706764806) (lf 136350717116456) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 133605361377491) (lf 1004418176631062564) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 828739301008605196) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 8043483056850111528976) (lf 13892706443) (lf 13892706443)) (node (lf 129753781928076) (lf 1687630) (lf 129753781928076) (lf 129753781928076)) (node (lf 8389402717) (lf 1004411580500721714) (lf 8389402717) (lf 8389402717)) (node (lf 8389615731) (lf 8707691946493453205524) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893319) (lf 85772107743256) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 131955220676686) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638241445) (lf 990907379560972370) (lf 15638241445) (lf 15638241445)) (node (lf 8658067521) (lf 8117513238520078680100) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572181645) (lf 95667980976156) (lf 121506572181645) (lf 121506572181645)) (node (lf 178127595151364) (lf 105012756086796) (lf 178127595151364) (lf 178127595151364)) (node (lf 9224444023324234301610) (lf 111055640854536) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211559) (lf 909828284765110320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098481635332) (lf 3178861) (lf 8707773038774536716358) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 123156980039726) (lf 22542605918217) (lf 22542605918217)) (node (lf 7852498965) (lf 945860936248999974) (lf 7852498965) (lf 7852498965)) (node (lf 139104933028069) (lf 8707745985290935238668) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82209907356971112272592904) (lf 9150368766067990708240) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737416622097) (lf 138554572243056) (lf 35737416622097) (lf 35737416622097)) (node (lf 778331) (lf 1004418177973239864) (lf 778331) (lf 778331)) (node (lf 68727732019293) (lf 9002956945263654748180) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330428896601853558792) (lf 95667712540696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288604825) (lf 138555109113976) (lf 106115288604825) (lf 106115288604825)) (node (lf 16040927463) (lf 1099005867393450088) (lf 16040927463) (lf 16040927463)) (node (lf 9482761497348356702400) (lf 990883183661023270) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 15638077637) (lf 1044957718492545036) (lf 15638077637) (lf 15638077637)) (node (lf 1957999) (lf 1062950674377408520) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 990900775847247920) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 9003056058540317540434) (lf 13624270987)) (node (lf 57727649128457) (lf 9150512897748741242926) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101255833) (lf 936853737262678058) (lf 15101255833) (lf 15101255833)) (node (lf 16577880279) (lf 6125057704176870785044) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422773267) (lf 102264245534736) (lf 3422773267) (lf 3422773267)) (node (lf 102816619585683) (lf 9150593966940080570422) (lf 102816619585683) (lf 102816619585683)) (node (lf 141302345474257) (lf 1044942878508122180) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050845) (lf 828752495148138532) (lf 17249050845) (lf 17249050845))) (node (node (lf 85232590957988797898440714) (lf 9150404799263056248856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12550824091) (lf 105013292728328) (lf 12550824091) (lf 12550824091)) (node (lf 136905372803303) (lf 81367081844744) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 8560235097389424853030) (lf 3326217) (lf 3326217))) (node (node (lf 2214797329) (lf 9298167905236374257692) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 1004410478975811604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 1062964968028782600) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522881) (lf 1062970465587003440) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p35183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fc8dc51ed834e07ca8f5c53b0b3a147433151e98fce20d642588348fcb22043f251e7808a07ca8f2c5f30c4d478e02b8db8a3c3084c07a4e9f849e0944005851504653a5e74b8e9ea3bf01148ea8252a3bb15ac2b286baa3b7150c1e051d9831e04ca167c735059e07ca8ebc04d0ada0f428eac0c1017a005a7bac3a70cfa05041994e9989ba1d2c2794e979d2e3a642308f749d2f116422a8e96a3a707ec8e8c1790339412e22c904aa39f118422c904ca39b1d0c2608a1d239707f4426819d0f4b20043d251b9841246e28e4c17d0d8e10e424a51c7842605ca27bc4dd09ed47162f785ed0a41470e1d38141065d4706422887f910221fa50ec4dd03fa1304279497592ea28744a6833f129528761a58345143925d61a68343069225d28dec5650b3941f6772905508ae41f27c0c7190e421c22511c6512379255651189549d3f3a7c7c084571ef546fe7ed8eb508ae3fea8dec115089146ee3a79121235e14828dcc4dd0e9613cc89583b2a36f075c0f081729463120c22247cd8fe61f32511ca31068e0cf45114a3194620d04575498d83be07b40b9497f80720f024aac97f12aa0cec4c651b58216112a8d9c4e909ca12328d8c4e709d211128d7c56b0ad21cd28d6c20b02e546ae1718a6ea353042c22451218e9e44828d3c555008215e402f91a590b61df641f877ca347399473483fd1cdd46862b28250a33f02bc16342d787520b5a8cad195053546762948578a3370b4c8ccc5fb0bee148214dc06905350eee3ae83baa32f0a0c1998256a32b42fc3c05193a32636e406b8e3ea327036406e8d6a92e325c454dd19315220d2c54d5193867a0d1455d497192e2259419f8968a32300d4094518f96a22d7425a8b54a31b1cec372518b9eae09b47eb5189874a190c3238386a30f01cc14d4809907e20228c2c54b007208ca8c1c5490cc51e4641f8790a30315043818662a2ff1c143324dfb9bf6381c22a8de6a2fb146c28e86d8a14315b4850517b8bca0e8417180af058945e639f83b0a2ef13743a3841b09e9423e051809d211e011400b51758a5e0efa8b9d0bf0f6145c6364874d0e6945be27584e907a11ad610d91448d471a8c35a87348fb301cc14c40f7910e1f62078c0f703b603c28b6c0350465235616e82e711a945ae05d80eea2d345a429a853120b545a6795852d1e59459e13882651de141e6780825f1ead411e8b390470a6641e28b3c52d0a5e41228b2c11508990c6e1cf831aa2c700841df805b22c31de440251278736449a8afc021077d457602380c507a1456e18f90a0a2b3005c85483030665455e03d83f2a2ab061c0c183f2a2a7106c20a890ca2a31fd43e7c8990f9d453e0ee81ef01dd4536740825f1d29452e4219149911e1e7a364c6cb0d9214828a3c219228b02e407a51438b6a17fa8a0c07b07e944fe1d1875706ae0eea89ec5b907e244ee3678520a2730e8c1dd51378a761abc2ce5135839e038a899c21901ed44c62f282dd0c2d103627580c5081944be03d83f6a25b1374104912709ea44ae3fe884990962122894c21901e9449e10483b4a24b00bc8608016a2470e9436a91218bda1cd288fc4e7074a1b5c39a511d843a0eea88dc651022a0c2a88cc0b9222f086407651158c82148433c8666a1f3144c87c85caa2270d1c1a08ae2845314ac114511184be443e113910d80ba442e3d9877991121de2884c5f30c55441e020814f00bd44163a78708a20743ac3da4793905a22643c9510184f2089a87fc6e10b95218e00d80d701211dae3b588630b8d43f61398226a1f7144c87cc85f110e213a87bc025045543d62d285c6a1e7169c2e350f1877e172c877c80721d721e443147c5a1d61f12876c68502960cca875c8871005205640a88870f6143a628c83c0a1cf187c30c8734a1cb14d411550e383fa075427987a7113221023c7c8690f1d1a6e34d86a70e69438609c866f02c21a5c86fc7971096220a86ec5f10c55436e0ed81d905ae1ca419a50d98be60b5a86bc39f026e19c418e90d58d2e1f8c44c887a82671b34255412d8266003c09650d38d421acc39a50d18aca0a1c317c3250b9b012412a45c98b9a14242e446298c521c6c31750cf8b4a172a866c5bd010a0fd2865c50d0aed4306083810503e51ef686087bc881b17f420642d587520b52864c4eb0bfa1042847c1a5036202740f98105014e005c0d281b1211d431e275840c902320fc40850c58e2a185c44b889910d5203644388148ec71d8c40650c3901a43064438856a17f221c3e250bd901e205a85dc0031f3f169c14c48598b4e16947cf47df8aaa0f123b3c76710b11dbe3b787de901f1d9c40747bf8f7e22243ed50b9902a221c42f50b78b96171c39d8616a16b22243df50b38572392a40cc54707810b461d482d08ee71dcc40c47c78f7e22243e350b18e821a4a857c8870f791f2643c87c8a15b042c09850ab908e1e2e438878aa15305240a28016a14f04fc09e8016a14b1b340c384aaa14718ac29c862ca143013412a509f8fda226444543b387360eca335c1090615199633585190cc94276084909b8c8e0c2a84cc31f06d5425e28e830104ad42560848016a1271c7c38e9091808a423e02481f291bf0b8417588dea11b00cc1e0508b805e04c2844d0892116006c00f8e0ea11742246bd80251ac9422600e80230052359a843c2090761) (ReplayFast.packedGroup 6 0xa8c96652d99072210a96bc3b325ab067c969c7a30ff913363a884cca5a31d3c2ec9108a59f210427b52cd85fe005a965c20d014603b23b6c76f0ed906060c08183002d4b2632291a8a58f0ca418547a98f161ea2435c86b0c2947c627b91f102c54b1604a85cb25871e2443352c18bd60ffa95fc64b0e694af62f582c4a57715e495cc7670f651dce3b987aaa56f16ec15452b58ec21ec411552b383f217a495752b18b324792957c4c30e7a13d2956c84710de1e2c42087cf05d202bc2f29131111a09b4072437b82f21b141bd52ab8eb21412954c0a301e14a9e104874b09ed4a8e39f92a2a54b1d6c31652a387664a8637388770fed4a7e0938125002d4a76120833503d23dd294dc0b901d949063ae927c839f02a40e79240a53313dc8f88160a52f1d9c4305295846a0a3a949c1792523067c8a4884309e14a3e3dd880aa15742ac27b528d842649cc945c1e902e54a262169108a50f02840785285a1520cd2941c0b308014a0636b84aea4ff1664316527d842a0d7c89c527b823e0572934c43124d149e69338628a4ef175c29052758142026c00b508789b212b2339c2b7226517a63628179073a130c39e81fd09ba210442187ed229221dc1bd8379033a067c37386e5210e01a42d3863901f6171c42f90bf01ee1ebc14c82fb0ce617a44275273842603b2938c41b05d648aa937c141066549b601780a6a4d70ecc91a80e2a4d34964933c2bd01e10c163688304a4cb02dc07a430583120c141c3523f8bca0b8491f52638172498614e82d4a47f48fc43a8614a4bf1e843ca815c912b1e9444a525d882603c292dc41324b31664314417d82fa1b1c1bd525785520afa92ac1410669483e90784f4a26b44d40cf52538be61892928c56504a5133610884cd0a09493e0c384aca49b178c1ff524b83c603ba924c0bb01e9491e29890d9248b440c2e55225a44a1852921c1910dae12b241ec3cb08151e6608f819c82b7056c3cc883ca4830dec14a82d4a47f07ec91c523da46248ee3fe884909ed48e63a483b2a46f10bc35a52358f1a1ff2919c0b905a948c63a583b2a45f452c0cf522d8172486a915c74b076644ac27a522990de185a910c74b2441489e36684ac90eb1ffc43a4abb85ce0e4455d5225a43e13da911c7970ff948861a38800892b10e424a521f909221ca90ec0b9053a486e2f982d4a43317f416a52178bd60b1a90acdbb233e372a909c6c309294846418846ea41f1b9c906c8771085482e1368f0c87770e8c1dd52098ffa212474c5207806a481629f8232a393213c420519f88c235fa8cdc7751081465e1079138a2f314e42ce5167842a44e28acc1d510a544b62f8840ea24317c4312511d81620392888c73d21ff130c8ec50fd88aa3a9a872c4310c51438e2f982d2a1b70dec3f8c7f11099435e08a86510619423e00580130261421e372852d0dcd1e7e0fe879ea0f300bc84742cf87520b3a4bad19704a525561d3915891ab137487148a18752466a44fc01f222122768b3907889e71d0c279489b8a5a43fa44cc39b2259225e1a290d689bf137c8e4488f8d964482446c3a1233d22264ba8954910f0ba446a4881873645e23ecc5ab0fb121e63ad862a90e3077486d484b8eb2447241fc02921c920ee29590fc876b0e6c1da42c587420b1227ac4dd09e90c761cf831c858f0e841634377873a0dda164c3a1059120061cd908687630e6c1d843af87360eba1d6c39b07590ffe27183fe8f4f20043d347ff90021ffa3f8c8010fe11fa640087e88fa720043e9479990021e620eac84b03a91e8e42587a29043212c41047f3909620ea3c6c84b0f191e5e425879682ff1fcc0bf40098fe600223ddc7f30f751e263f987888eff1fcc3bf4771907e1dc23c3c83f0f0d21be438886e903f21c440f482b910220aa418c881106121de447888c9073223c41c4829911e20a23f7c88f0fdd213e44c884e8eeb22643ba4837913220da416c8991059207644c881c8fdb22643f647e391321f8a434c86910ed1fae43487ea904f21e441347d590f21f523c1c8790f05209644488248f5f221c3d74761910e1d8238ac8a10e29215644d871490a7227c38a4851913a1c52427c8970e29144e42885128f5f213c28947ad90aa144a3d5c8530a2507563d681d48f531eac0ea47a78f5e07523cdc7a903a91dd63d381d482ff1e6c0bf40098eea00223b8c77100111db63b680088ed31da400447658eca00223b0c7610011480e01b83c086f30e741bc437b873a0dea24ac4df092911be270846e88e31384238440189c610028ecc4dd09e513be26e84ee89e31374278518789ce476274cc2091d3104ce2738132877708741dd515b8ada456a8bbc20722ed449e3a59126a2cb16ac8c350e98ca2459286cc53121ed429601990e89eeb0ea486c44cb89964292169c3a905a510462758410894f139c253440b89d6102a204c4eb0811103e275840e86630e9c1984335874e0cd219bc3a7066d0e1e1d2838688f313a423c432f874e0cba199c3a7066512be27384ae8957139c25544a989ce12a2256c4e709591416272850486bb0d747ba52018a9245b2876c3a721d947fe01b8818a3fb14ec33151fb87ba03c28fcc5f30c5947de07a804504a51e7e26e84f31086223c3cf839d02f2438c0cf80a9010e03b28fac38f025947ce0ae91f1908a1e564408794a3df)) (q (ReplayFast.packedGroup 6 0x4aee29592bb04514e5627180b303a94d46454833f1155330e1ee8cc29a170f746864cc587ba3022660c469089233125e9cc051a1631f45cd8c39198201a402080fb272a4d425ddcbdd175e2f3c5e18bd316f62ecc5dd80fb008201cc11493958ee21ee29c9c3a707524e462b6804d04ad4e3e1f883f30a36004412b538d8a6208ac88190cea71700440535385837a029a8f4d2d3033931b603587b90f0e0252201c403219931a624b912e98cf01ac04a4c638c16171262fc547211931763db88690cb5316e0b7836e989f0e941d381150ca20c3a610c5b10bb92fae29e908c976f1f4c38a4b8597d630845db801b1709308662f82b71841313630585c697d7313462f8c21056e2edc6278beb01aa2e12628cab905be29825f5d38518b631445f581eb03de07745c2817301da05544534c5b976e313c6348c5f184247a439881ef0e3e07741448b8501da319c31380d50c1623ca62ac6470611313662f8c2118c63154636852d18ba0e9462f8c2107460e5c36d8c5b056e31346278bb70b4e01a42e5885f10ca42fc3c3829901220b7c1d18aae98bb317c6108c5d18c70ae46344c5d98aa316c6268c5f1842064c63685a7056e07045db8c6300d2226c961809498b7317c1558c2098ab317462d8c54a70f01a404a4c55a3d204b49c3938518d20e9462f8c21006a04c400a83a90a92199c28f82a9189a169c33286db23fe31549c4c52f21e14e1e1b286ad05214e1662f82b918414e0e27c84d898bb1e244338c5f18420e941d182b9055631a46278c4d0b4e4e0c1cb86db0b961724292852f0c1e319c62a83df18b94e0e1ca866518be30841558c4d057231a42d3878910ce47a49c185c70a4a166c6335383989e182c3568c66a6f71e0c3da4c5b874a0ea40c981bd176e0254032806900d6313462d85bd05514dc61d383a302de4d96358836a98bf4dec9b2937126f60e9c1d186b906d605bc5f5845708c2317c6368645270314ec333537f837e422a9bec7010cc94dee110828f23d14de6344836aa6ef15549bac041078d4dce2aa919ca6e347a4110828aa6df11cc8d4536d821604ba9b4c6db03260e5a9b3c00f04654d7e9b18368a3d347a41d383a907462a44506935f14a54d961f08c54a3d30e9c1d1936906ce053c19c936518424d9c344816f0d7212145f58c67170a00a42958279234e285433a813b268647a42385369874631441a0848b26cd0d069b4833b068225a29b4c949067a28429b2d36703d607741d1936524022fac5c286b126d231429b2d367074e0e8c9b2936b89160d9a9b2d36517d607ac0ee83a318a22e149b4c17302aa252419d8968a6cf0e9c1d18ac906d2314419f834314214d9663683a7074600d4119853f18ce4d8c56483690d1e31429b1c71f074e1cb41d186bb02de0d9a9b0c6b106d14d7e16c8c4ea6bb152411953198bca4c62896c42b22594d6e1ce86c5109d4d663f187f4a4d71d2410282eb24d54d5e3ad927ca6ab1d542cb8626a57f193c95f53538d8a1b9a97ac01723aa4bd29a8c02904454d3e16a82d70542091429052c181664b029a6c7190e52189a988c20701624c4427b534b803e09d429a934980be4d1e8858226a68b064436b84aaa6131cf498452fb816a02dc00b5235a46a0ed21bcc1790d8a0de20cac21d25f5037e0fc8841108e1dd43c5819501bd424e38d909305ad4d0e33a813b06394d0610c933786c24cda0cfc4c3033d4cfe09c866f08dd4cf61589118a677400c70482711e994ce613a8f0ca66f1d5c89c5335a66a4cdc78e82711f8d4cde13f82791dfd4cd66dc8ddd04e636523f4c4f7265e1fa4426512580f24492999c3e305254cc60fe817b096e48be91791d8a64b0d1499250db82f207f495786c521b54cbe1a281370ce20c72996c39d0d8a178c427532b829611e2994c4b5128d05861018160a64f19bc3495325826e4a62991c113021e07ca990c99b098624fa963c13702722bb294cc743212f080c94c4b63874e0d4c4254b6189921412497d097258d248e4918b6b1266105c5b149239246106c20c8b60924724bc20a8922a63f17f4062840ea60304ec98052efa5de0efa918c20924614b7620992dd08261334954919b922e2d5c20d8b5aa26b191c333486b909e21aa855c1f90f1a1e8c89a47a98f52038a3d0c207215603920ccc4dd0272466c27b415982f20e740fc87a10332033406a879b0f2a05623d0c7a10f3a1e543ba80cf02b14c5698a818b060d4c7601f823ea60717f4981531b83d20cda98ad11b262a0c2298cc2e30c29497e92f81a2a62f2d5c26189f2a62b193c255518d897e4632989c145065d4c461ff881f108d4c3e25f820326114c360848306a61712fc362918da31a48348bb5309a3b2483437253078fd21c52907c73d241d4c168ea82d6839f177c0e75303818a0b5a980c67506354bfe009812890471e9c41152fd831607ca97dc75d0a094bce1a991390e321c6c97952f982de04b297bc25306694bd614f82d4a16f090416982d10e5242da3b9c77307d54bce12082d7216f07a419a45e18f021e1c3d788650bc242dc2a9884ea433031490c52f181221e2440552ef8af24bb63b38804a5d708d42b88290a5d30ad488452ab84224aaa973c03323b54b9690691d8a5c7078c07a52e18f2a1fe41da52df8bb218aa915c20924554b762ec9258a5b7145c28f8666a59b) (q (ReplayFast.packedGroup 6 0x153c6888c0104ae042c0b7800b025d21a69c983a707462b243478cd506d605bc2308c008cb70e9c1d483a31a2a2e246ae865b10d2053c69c8259049e0da401e8ba52696339269cc02d044e1ee43be814f26c22e92434c3a7074625c41b58ce48cb72e246ae93a9199218e4016871f0e5a1a2435d8ba500824dac12c8227195a1ee43db877d10d2017432d80dd01aa116c23086db1a722f746a68c15037e4e0a9b5cd5d0c7a30e62308c1497130e9c1d18b8926fa1a2461c825926d530e60168c39044d4df601683a707460dac1b4814f04b2089c3dc877d26c22eac230816f16fd4d86020805e971300b438f872d0d762b245c48bab0d1e2e429afc6bb1a871a3c5644d0ba726342c6758d1599fe4d7c5c94d0b9a8618ec9c98d0b08ba34549be939c9a170e9c1d18d0b174a330412c827726c22e42685c0411a164de4672845d1a9a4df6358937ca6f300a40aa82752691350e31d8d43005a4de49d080411a1630549b88ce504ea089c3dc82bd0efa32b45ee93ab81aa0172685c041005a15041d383a304f2342c11387010f721ecc3be876700be4dcc0a7868906d6199c4b8864519c2113c66e53a1a72630049b8939d8a820e9c1d487030cd20a4c28e8250a6f32e946a18cc104ee2e449b88b7e9a871c0c6a1535f8aaa0e9c1d18279003e010411387b90f661df43b3805f0af2053c344897106d633426a1ccff272633ac5c9801f1a1715542a08279044e1ecc3b385770af218043448c498bba30ee28f8662971f053c9bc4b718016004c097463d874e0e8c9af463ba72618ec6758cff1862340c2aa8b9304f2007c9d782268c7718ec9c98b8f0c7a30ec61a463da73a18f46248b71175130e63d9876726e52dc60168b888c7b4e742aa8639074a0e9c1d48c3b17060104010863d04b2093c12880110a360aa461285a705ee1eac61c88111a160fd231ec02116e215541cc863d1872322c61285a70f5e200c8ba4b8f8c762e3c6648c4f08aa350a5c7cb8f272e09646278cc108aa30f29cbc3a5074e0ea4127825100264e5a31dc63b27564e829d7c7b30ece15dc3058c98a75b01040aa805e971f2e3c65c53aba7464ea45c7cc2d005a2e3c5c4c27917114ea61d283a707524e9e18483070a3a4e960098256a7470e941d38d0718aa32e29d0c3a5074e357462a8cc88c7718ec67f939d974a31140168cad04e22e229cdc1c3014d342e1fd83c48fbf01a4048463b8c761f7c61d8b9299e71d8c665c803077d33060168b9d973a089a639cc7b192930ee016822b173b1ee4570c809077d1f7e5c1863ba7260e941d383a90c76096413c824f04a230c461a8c49007a004428d854f00420aa461282f718720fd41fd87df0ec6200c8af42f78b4e0e941d38073077e200c3d7876105f20bdc570463ba72618ec6758c35005a30ec1df4b89997a089a31dc399173a30c45b88c490c7a18ec61c463d8042155402085a5077e200c40588050ec61ebc3bf8b888c7700845b8855500820e646458c250b4e31cc42d87ab0aee15e431f863d0c761d043018853106a0efc401880b0ec61dfc1e3933f00bd32f63dc8c739012457a5cec55500824e4c393873103de0e640f2801f18e62dcc6818229173a1ec43dc87b318ee1d8c3be876719161f7c1e3805d0aee104467784690192180420c85a519e61ebc21a86310c7e13e467b84ad0889322e1d283a918fb16f404282a898f7182c2bb4c73805a457c61dc80b0f7608a25cec5550082169c11387b10f721ecc3b187af0efa2e263b387df078e18fc31e863b00be15dc2bc85e3267e1d0441a8852861f2e149c983a5074e0ea45ce85150a46145c28c854b0a7a151c2a1825104ae096401e801100260aa41878b89187634846ae8ccf189635846478555003e169c11387b10ec61ebc1e3863f08d211246a44c3b874a0e9c18783a9055230ec65e8c2d199231cc6658555003e169c11387b10ec61ebc1e38637198130ee1d283a905521cc40f78c7b187631146ac8c8707ba007c2d3840f1a72089c1fa87b11a5220341fe807307d130ee31c83a507520aa42aa8c3b0ec61ebc68587df19160fec2d283f518f930ee3d888570aee34b462483dd0c1230ea696c01f0451342e2aa8d2c98f70e941d482a91a32342c61a8d1d18f6182400f85a70452453e3b587b49a5b1d8c3d787df0b56169c1fd83f51a592e265d58ba9172e2e945c18b89171e169c2aa86390f5e1ec41124bbb8b4e1eba5cec3e117762e941ee8b9d0e621c7c1e08033229e2dec5c5862d0c224e6606c89149a6716ac1f44d0d80160f02662c2eb05c6299a661c28322d931fe00783c097a7240446b82e112292eee5c293930e6207bc1d383a907ba103c5dd83c10016003412b851b07e92eee5c2939303de1cc41ee840f07c24e642348727074a07941d383a912fe0f04005800d001e006401b8033049e095c8a782590a3614742a782a9061e11245dd84af17a601ac6868041273a331469c8d33187631fc66180fd001214ac2d5863f0f5934366868d1101ae10e44885399970a4e4c1d2873103de0e9c1d4897f0782002c006800f003200dc01983e107ba093c12b840f229e096428d851d07ea0aa41878bbb273611ec9cc539f8e0a19829cec0d707fa24329ccc7310e3e0ea41d1862d2732235c489891522a624041708ca4a737243c9ccc0d501ae32929cbc51d061d) (ReplayFast.packedGroup 6 0xc4c694823a9907088c1308537005a089c3da90eb0f6242bc85f87bb1905323e0fd92d69907088c2ab82bd1906358465a85a705861eb414b82f50475320e1d283a31d3e0e5c6a88ca90db6169c6314bef85622fbc22e846119063a7c64750bd8a6e00b41154e9f874a0e8c0e18d398e0a0e5a694c2c3195134869ca8852869f0c4c1a74d1d85862fca68ac6b10ccd312e358866498831d1461ec693076a30b63ff8884984b1d141da4bb399b230c46128bb3185d2f9e0de92f897672ecc6168c3d074a0e8c68e8c4103860e5c3828c4b08c22f9c085908a985b115c22a8be726e2312a612cbb3185a088c18983a707520ac45298d151849347622e8be7005e347261dc517187534760de90ac929705544a54d198476143c17d4d15858630aa685d0af047933fe0078015014d33ce01f825f269131561d283a718a933a6111825f04b62e2a66ec25b1931336e1d283a7261933661d283a7261a336462783a5074e336c606845518aa307266dccd908c2313c1d283a708ae31546a44cd9989e33dc17983a5074e4c349d1845917f9335663b8cc98586326265bc49107d51dae2d2876a99171ec43dc87b30ec61df43b38c758aaa01042bb805d08320f12639c555181318242bb4b8980ba46942bb4b858b4e16946438c8b1a512dfe5bf802100362f2a5bfcb93004e2dea4aec5550aed219643287870fbd248631680f30c220364490430fa17a0fa217cc2e305d6257217bc6450891088e5c283a707520c3c17b91a1050a0be41118b7f005a00845c14b7f874e0ea42b282570026002c8d0828516fe2e225cec3e301e92e265c181ef03ba04c40de80ed18e623a25bfc537074e0ea48d082591739088e17c83a70752159412b80130016468412c8285272633ac6188b93003e088c3dc877d26c2053c09742f997120be41d383a90aca095c01e91a104b20a145bf8c3117262ff400f815500be2f3e3bc87b304452dfe1d383a923420a1c2b28257007a09645e78537005a31d45bf8bf3044e1ee43be8c0898eb14dc9bc81eb03ba05cc1d383a317561ab44b84ba18a762e825e7c3a7075246841428be7189614ec22e8457188230f45d0c6ad0c8a4e7a5c4c2f9074e0ea42b28257002200f400591a104b20a145d08bcf171214cc01682270f721df465b8c7502aa2fcc604c05d01ba0f8c6044cb78a6600b411387b90efa017c63ac46116fd2f3e6188b9319322ff429a801f02aa089c3dc87910efa016406480d51796029c0c98459024633dc07d8c4f19712e8617c83a70752159412b91a104b20a145d08c310a6a2e4c00f82270f721df40098011007a002c5e78c7500b203249c24c75837a053c0954bcf8a6a2e4c00f82270f721e1c3be8c99002600f40058bcb01aa01640a78bcf011a064c0954bcf80d201ac63b8c8b19dd2e861d383a90aca095c009803d0016468412c82850a662f3c22d8c41174232a4016822726961ee40a7877d0256017406a81bd17b131ce61580d517652f3e1d383a90aca095c009800b0c752e960a780588c77070409842f9874e0ea48d0828719a20e9c1d491a1050e32545c88285185e00b412c856504ae00f429b82270f721df402e80dd07c6336a17bc30f170a4e4c1d383a90c76342c17b8bcf199209641418cd1172233549d48555008232dc5d28763078e11a417c859f0a36147c3d782570c7e004c63942f9a72633545c880410ec60f1c2348cd100420e9c1d48cdd19aa1d8c1e283fb217e0e941d482a919d20fd463a87af19b201cc8b282f90ec133760328011002a095c28e8761020631ce2248cdc974b00843bb885718e60aec5d24ce9874a0ea41548cd518ea0f142d583fb07ea33625e7c3a707522f3c74f4c9d8502008440588050efe1d9c02f834523391f163e283be979f0bdc5e782b917161cc438f8627175231263058ac6979f4e4c17b873103de1c7c0ee8c49193a0ae43138d1d0c160adc0768bcf01aa23ca624cc491a160bdc12c8021077e155401083a70746202c402877f0ece4d848ce814f0d1225c2624c2f7272633ac5c98041050233246248c9910b61df415b8bcb00364eaa664c3a707523a7a624d39319d6155464c82591a1615dc3058c4898e7335464a8bc700824eaa5d2cce919aa155463942f79a2a342c67f8d21190e4e4c68c8ba5008200841d383a926fa34e412c824f04a24e5c008851b0a9e332417b8d2907ea0fec67983c4a6fb342c67f8ba526d700843bf936390160efa69cd3931a322e94020802100ba34e415b8bdc9a732e9406a8cac9a434e4c68c8ba5008200840f781dd07520e8c6458d29055e35642d283bf1016201c3bf90eb055a171c5ee8cad01da221c9d54d0b9a1633fc2978d1585723562688c77d26c1342e292852918930ae4681463b861e18ec624852b0a5230c2624ccff0a6e311231dc30f0c762e12419c51b0bb9207e40f8832986b1504624486982724c9c330d0df02b9196e2a087010cc118ee31d865b186221a45cb848b0c76196c6188869172e1ac432d8c45185e0e9c1d18b8305020a4c1a0c34114192e5e381866490d331141d383a3189621a4564868f185e0dac0b78b8890d3312c622868910d24d8c5c4c46117cd21a69c98c351706008412c937315c2216a32dd3930e3e0e9c39683a91a16196c68c8ceb1a4200b443486890d762e5c13c82270f661d9c8ce845508c2)))) (q (q (ReplayFast.packedGroup 6 0x2644d8d2b150616942e084e509ce00246af852d01b603f45ef806b099e13445d3801b258903f627284e70386134206dc0db1a8a00246af84511a9d036e27384e901a3111c8d8851918fd00269cb86551506170444d8d2b12d62d145bc872f0e3a139426d84eb174e47fc60b898d01fa007419c86b107ba0f5469d86251a3611b423580411ab6206c3bf805b0192036c068892300121a54038887f0f35356e1ee8d3b113634ac1ea8d1b07fa2a0c1f48c5f17bd311e56289cb096e2b0a541cd5b188e3514994930d182e2a0c6af4c479ab6311c9cf84511abd4e7e6ad8c891a9e114c227939f182d4f162278d44995f035c1fe891c99131c046444c47a1f6353a595c54324052a0e27484e708c211646808d4523b6003c223489b91363514226c4e909ce13ac1f983f1002a147c226489b89ce13ac44d915717bd226e9e1896b168a1ccc39781f103da1c7439584e709d64f1460b91651ab6226c6238d4f27924f2c1c78caf05aa189c54186e11abe152490086650cd20d9428e851f0c8e0fe4148801112e92a0e21c8b2b16d20b8454153cb92d64f0c9e28c1711364f2401a87250e3a079c27384eb0262005408483f9070e145c1cb927d04654f264b593c5182e4594623889b0e4a1c743848395274307c49e1872f05aa48042a480350e6607b439584e709d604c400a801302120fe428d851f12ea199c1b28290988f4f149d18c169137226c62352c58db6356c0c992c49913139427384ce913700949e28c1722ca356c29893c3191201a42d393a10326070404a8d4f0f121e1c43387b90b96226c11386db1abe19943588ce704ea2e9a9d0c02522ca356c29893c3191201a42d393a10f021e243c390bf10ce1ee414c85c7044e0b7465753c389ce13ac04285bd07f14e8601287df278634045d380d727414f0e27284e7089e11549e18d4ea78f191c18653c588ae4edc68053c39abe4f0638284d4a77f139427384d0a77b1b6c26a53bba65235129dcc1c317bd4ede27384eb07e60fc4006851707814ed620a8996a76721fc34b53b18bc602c48ac53af89d2139c87449a3866e0daa4a0c941275e268426189a2a75f12dc25e89a8a57b02cc95e4b4589ca13a49d48b471a9e13a427384b316894ea627284e7099e0e5426853a389ce13940e084d0a7430f7469d539fa3fe34029cec46108ae357c9cbd30d1a894e563c1877aa45348a41da53938e8e106c8bb921fa43e185a3b4c7830ed148a691487faa70b0b0c11e537d89d2139c318863717ae042c226532b8a8a45b25dacbb517bd4ca627484e7230146460849190a61b19148d851818216111a5dad18105722ed41398bc0a5af07042695181a30214a41df880b0f760ae41138bb4a4972f448eb8bb8a30300b415c8bb4a2cb139c27585b18b620fc287dc4e509ce1c1c2674e9f8e7a1ba26b0c21506c644e26aac425081d354626e84bf0cb213cc8e086929283250499489429a930d6419a4d3fa5da15da69cd323089131ee13f8c7a9a5f075c9254d29808608f268ec565180132de0358cb6983343ec60c4d1987c20a4a3e6c5ab00d20fac40d87cd0f121eec14c809105b6089a683c6cd094d33ee2d883f499ef0f743144ceb8a36094a670c5bd07ed31ce2928c732572089a66ec27f1e21335606b809699a301ac04841018202019e0338760999f05c40b481f29993133c0c384d8998f133c26c8c83830e12ba60ec5a5183318242e343e980d616941f44c118aaa01041e24c0d8b4e0a6a600c31f04a92ff62ab931c97f715542bc4be3863e0c2a5ecc68526552f1e012801f1ad92f0e11e82f10f831f543e04baf84b6089a5bdc3a50746070469c450b8e8a0ec46168692863321ec34b42f5976633641118b7b19722f2c5fe82b1005203ec63b82f50a16332418c4bab8a6a18e411387bf85f603dc3d8450b99ba088a18cc3190f62089c285850705f61efc11d4319a15e03dc68c42f597662f2c1588c7719b232e40148b7304460e941cc83a707520e8c189831919a22eac5d78d070d62295452b866506d22b241ba82f50e0609643a28d030d2614c42d3887b044e213c3d885590f5d2ebe11182b118ee116422f8cf719f60af441f8d0319321ec42d3825b217e42bc3ec829919de00146348497047a147c222855d08e633aa5d5c22317960ac466a4b7b97663364111802d0a6e2eac5e18baf01f62f645bd8bc697b311742308bd917de2f8a5fbc7750fe92fbe358917e96f70c4c12e82270f6242bc07b82fb0a1e08fc01f8b7a97572eac5fb845d08c2331c74f8cce97572fbc5fd8bab08ba116c2278c15183a30146064bab97de2fec600845708c22eac6aa8d4d1a7e301629d86450d5a199a5d5c46108ae03ec5f78537005a088c39881ef0386301411387b11d3e35245d5803f0ec201cc697849718d2455c268851f09f21114239840e980b088c12d8e9f196930061118c1518223a7c60e8c0104b62fca600c223180a15741ed8c0097f7088c130855719062fec6088c051d3e3072602c537005a18e422a8227181a1ec43d7859f0b5631a46024bfb8446155c1308537005a116c2278c1d181a191460c8bfb0626089c3d890af1a3a08ea60cc537005a1ac433291810db630642d390f09907088c1308537005a0e9c1d180fb08ba118411387b10f7242bc3c88c830326070c0918d55029e4d94111855719c2) (ReplayFast.packedGroup 6 0x1394273918e87f30adc5e0429b811e0adc5d8408f811e4594047800905360fe422693c317e214949db8bff004e11b2226c3f9011e304c2268c1f08b6206a226c00905360fe404793c317e224845f48c13089a206e9db8bfe8f9b182406b881a889b15242d3880f0a4a009c5c090f10c621b6c33443f98536248404783f90012113462187cd276e30ca3e6d329089e30fa226d3c3184e4edc3e68c3287f3002414d808f276e11341fc47a58f4a1c52226d3292786113448f89290f9a3202494d3c30c6e124c3e68c90923f4ca467c863709263422226d3290a4a4f0c27284e709d6113463c8b4919f201a42d3892918321e0442f8cf5099e13445ca86db0326006c2e28b39011911369e1844d0f9b009c292846d877e169c034802708d91136226849319211cce976919c889b4ca422a8c8087f34edc9e183f9190a31e4994844f19010fe69db80090a4a4f0c9948b7707f2113467c892910be247c64d444d80124edc9948b7707f2169c29280270f9a2e04318844d089e352a226c549089a19a21fcd3c300121ccc39781f103da1cac27384eb0a9e155c2aa8b470a921134334851f0c8e0fe4008916f18b20b544ba4b81804e169c28990f90f0613149c347cd806a002427384eb0f9a355c2a4844d0cd218c428f851307f21e0c00a9387032604c25bbcb7708b611546a04b778b4e149467c8b4919fa1b8431b90f88537023c004829b0a524edc682444d872a4e84096429b8012023c60d844d1a8e4f0c646877309ce13ac1f8859f276e3414013829b19952d3e1618bc28ee713a427585570aaa1dca4bfc01502510a6e85f87af053618fc31b8373199a246c6b1489f807e227a494c5a7217e1ebc606863f0c6e0dcc65d891b1a1124860479165011e4f0c1108087057d247e6828c790b4e31322a5c54b12fd206e27484e7103522fe1fe83c488db1394273880b100e1e2445f408f811e4e8c236491d87fa217c40683e8917f43ac04a85cb03264ef244dc557007e09b411e481b925210e449247739a3e475c63544938382139427393c08923155c2aa8c2323ae30da21ec2090e9648241da408f88da301c21e808f18160ff4605808700121cbc0f8871d03be13ac4908bf4811f12445ff8027001214a41df880721d6202c3c4806b09ca139c27584d1099e43ec0c986db1836023c2d28b390b8512461ee8c0b07fa302c5c0808703e2077c275881a887b300c21e83d517fd10f62368c07092200244078529004e0efc40490fb183616943d58631236210f46074491980601ac004880f09ca139c44d8c0f099e43ec3828c1b183e14942d286370ee511b6249846d1826301c2488c1f1826116c5ff480f89d213ac2ab855517da475c60144918012203c607849107ba302c04381f103be139c27583d518062e040778cae901f01ac27484e72362111c28e80f9002645bc1ee8b811806302c00d83fd00821d944078c1088db124c04381f109ca077c27384eb117e2d3c9948b7707ba0f54077846d1a6a344c5cf83fd01ae247c259891c88db124c45f8b4f16ee0f742288d3d010e07c40ef83d51a4603bc5d683fd01ae11b25bcc16f23652dde9948d2508a234c25a7c8bf09262d3c9948b7708b6352a5bbc8bf0926113c5a7482390460ffa5a7d3291a12114467c4b4989d213ac2ab855518ae475c6764b4789d213ac63791d71a452d169948d40917f124c45f4b398192180421a48bf9aae4ca46a08b39165622fa59cd3291a82355c004872f0e3a13a42738d53167234dc312860916a210e45a44b39a65235041ee88bf88aa33f23e6c4e909d6155c2aa85e198ca475c68b4493801222fc8ff8b79168a33f401380090a524c346a0806b0e5e1c7427284e90f9a354c59c8493087210f45a385e10c4e2d222f0c5a516ee139426d84eb0c0218243a3860b1a6e13bc21a8841108e032443785e119a12ce62d2852907d6203466547cda61a350432a80870b822ce45a787cd0572310a5a7c4e509d2124c21c8b47169a1cf437188931092287474c89eb071e2c523e6c2b3190a1f346554b39a61a35040f884e503be139c27585d9167210e45a78b3b182e2d4259cc1f109ca13a40ef84eb168e2ce45a48c17882a34dc0768434968b2de40358c170a52009c1df880b0f12025427284e709762d1260bd30d09ca139c67c8491169e12fc2608b53072a27b25efc027012a2e9e3c4936296f34c346928d27089e33c245fd30d010e07c40ef81e709ce304c60381c5181e12445bc844f17fe2e041ee8c0b01de035c45f4b79980e304c9868c0f092213942738b4589822d3a541c27317e9248e29590f69237191c235c1090619034627384eb22ad00262358d0101a200248ff8c1680130344004814f09ca13a42468ba70d620554673446b81a24c346a284e509ce4e742278c171a9e1c1496b43c5808615741e240d188d60344680489b89d2139c22391b1002614748b7481b81de1e6e06b890c81a3357c27484e70f36305c22c80d11a891e6e6af81f103be4ca46a284511a9e03f41ee83d517be34ec0778d1b174e035c23683fd276e34aa236c4e909ce13ac48d8439123911ae2358d5e81b7470434b40098012340406d8d4f278a036c6a780091a024ca422e8c1688d7118422a93bb182d036e27284e709a24ee427384e509a2133c54180091a0214bc44d8d2b0b4a170403580272589)) (q (ReplayFast.packedGroup 6 0x4c3a603c749247d2eb62af8bac96eb07f45ba4c03804a089a5ffc029044d2ff629790ce97f3149460e4bf78182424a5fac20724e113ce26e84f297e31d0c44b45138a6e144a5f6c75b22712e7e0a48b9e97d309b45fe4be5828235225e3c5f11aa92d860168bc6842308445b04be183fa4aba425c3a3109520063a5880097af02ec89644cb89ce132a5eac52922bd2f4699a826f04fa367a5e6ca35082e28ea5e4c0691f3d2f1624b83f68c7700d431d4bc1a18204c25dec55f0ac21cd21a7c25d069d0c6e338831a977701e403a82d49773061c2554bb58e521c8c32991c4976307840ec81c4975b16b429c8520808f011c0f94b9f848e0cd25ccc27b05024ce25cbc2df075a45444464b95841a02dc0f94b8d88b611847704b8784be4d1c02c4b81a57e0c325bec4eb017607ca5bcc20102b92dde2b686c896eb12dc8ec4b4983f6081410088a2968f272408f8968967f18b414785ef04ad2ce62fa852091331d2c44c4a83816210642f18400931b1c6c39187089253139c97e49218eae358204fc21b086603ca04cc20b251a027c04c891fa14e05ca40dc4df25b213c2408c33f067a269a407c3fd167d1f6e31c82fa8fab0ba407247cd8c8e198a3c8c6b1172d1dce24586668edf152414182328cd71d0c998450f837e04b226dc83f22e61f62248c519046510ee2a48d1486a320443dc42f1803a4eb211dc109026103f618f866a811f15542ab84e509d215c411d835116922484178808f053603f440d849102de4b9c13c801f091a1dcc344892885e315542ab843b168e153c1a88b4907aa316411d85070a1e13a4273801d0f22124413c91010f621ed407b87d50ede116426d84470026095c16083dd193e343c30880dd05e11e462ab855504760d445a483d518b20a0c8c2443b8aaa0d445a4855707ba08ec35883d51a1e46cc0a7892108761e4413c849086a315542ab835108c2115c5a3930d09b51dbe188831f197e03ec17d43518aaa155c11d857101fa4ca43b784db08aa2d1a18ac80721d6170a11dc5570aaa247c11d93af12420a0418a835102aa136c22b8b4907ba0f54687879187aa155c2aa8921003a141c21d849118be089c5e887b901ae1df403144db89d213ac63091d71a250d462ab8555047615c404780fd0fb6206a18ac5570aaa247c38e872b0ae24d7c5a3423b8aaa08ec4078351062a00745cc43158476203c18a8491131a0d4438e872b0ae246cc35d843b8aaa4c34689855712421cbc0f8871d03be15c422b8b4900720f7462f91db1a1e2f4407787730c4a1f321a8c5570a9e13a427384eb23ae45bc1ea80131692115c2238c60862b08ec40785570aaa247c283854f09d213ac13b82270f721df418a91d7170e055454143158aae155448f82770a0e089c3d987670f6e1fac3dc877d0f221ec407b823b131a203c28784db16ea32fc07d82fd05f60c544908155024646cc0bc86890afa0d4403193790e9207ec05682eb17ee0eca11dc1ed0e560ccc2ab8555123e141c2a78571023208ec24882770876053c490801f044e1ee43be8a8318b2017c01e829304a92a0e8b7803d00bd248627484eb1732475c5c3443b8aae155448f8571023208ec2488277124246cc344843b0ee624a4016801f16920f545cc49298aaa141c11387b90f6620243b3857d0c1224a45a483d507ba343a494c507077d24862b8871d09ca13a439586bb0919247e27484eb19ae475c629486184f234b240dc4e909d6492a409d0af0eed124627484eb09211f6e08487ab837a422a3b7c6b116f11c960de812c89271dfc409443b81fa002421d84930d1214ac8ff8b49193609cc112c57910ba1eec1124493887603f4004849304e609dc6448cab0d624ca42278cde88771c943d5843b01fa00248ff852b265207b43958b4919f2315c5bc833519a6427465d863f02060c4c17d87db0ede42d43db823f0002089a3d5c4eb09d2475c392843b01fa47fc6768009172a007c29582270f721df48d9910717291c9621d8009092714ac660443b801209cc13c8b8c81fb0a6c047800917622fa407e843b183511b618f8308887714ac973846c81fb0a6c5f487250926307c21d8009101e14ac3d58809011e2ec407e8c0b07ba2ffc289c02d077d03f6392880f183e10ec28990eb0c12170c37080fd1825124e004829b17d214ac249854708db11b45ff47258b4a169c60393c317e1124e14d8be9011e2ec40048493211a2ffa249c52b08db00b41df880b0f762a0c113429b856e0a6a21dc4e909ce18dc31c8c0f21d22fe211dc23b053606fc9df429b8476023c5d8829b07f3070497c429b89260a6c5e8849317ca4ca45eb845507aa2f3214dc3c31792002414d8bb904d6155c1fc8be10a4a1c7439586bb17ca1a3c9be91b3029e11b42bc93b710ae2f542d287ae853713ac27491d717a20fe45f08009178215542928b7d008231ec42b8763078e10ec14d82ab177910ee994843b17ad0fe65da8b2b17990a6e2928bba8477023c00487250e3a13a427582b905360fe436d870924020aac15b8259071a0e545de8be11782246c2d385250c162f142e2885f10c242bc3b392f9179208ec5dc91d717a22df42aa8c7a8477155c1618313047511b65f08bcd16fa2f442928021234d113615582d487f30ae404780090e5e1c7431383f9056e2f6a1fcc3f9089a182c15b8be0889b) (q (ReplayFast.packedGroup 6 0x4441bf8306a7a30f9424183d091fb242c9ad88fca79f46bc12b52119f3e12bc4228437242134fe0fe8d3e8fc71d0c3f153cd8abe15a414853cb83fa33e29e4c43124b14b8e0eb92e2a78b16d48a04129821604a29e0c30523894efe1a286609a8f047c262873d1a8d427e32a869498f7427c9a94b7589ba31ec5ba4c79817631e28e4c6c5239213da9dec4b51585235625b817b11a9452e9ad8840833f130c8a5819ea777081c67c53b98e864732994c9bd0e82473452f527b9532274c56f86618e7207dc08f86590cc147ce0fb927a8fc71f9c3f1884910f613bc34984b1265147368f981cd23990c6e18d8160a39b047c8e651c1868a470206dd18f0cde036a9dbc73d097e3a7a9d9c1fb07614ebe2cc8292a6b3081c20b84f6910307ec4408c2d26b14eb62cc91caa747147428f85fe911707dc44583b0a743047c10084c51102222e3fc87fd0f2a1e8c445539f885a0652330c1370ce21982265c43f09954e7619983310292094a9cbc1e901e91f86391872906021f8419b53298caa26328e0c203231e4704994435190c20d449bb53298e864ca29bec3d908f14dee12b82908fc307841c346bf8406306218dc20309ba19c409b839f0e82130c8ec884510821e543f2935b109e057418d932f0d7e046c00e82fd007e01743be87e0a6f3159c1f25363a3821a526a3c1f723b2211442187952292222e6a3815c8dcb4d6c362888b0dc94d7e2af859ca21b007c886886096730d4c64045f98bf22ce29acc7390cb21a4a9a3c14b268e2f629a7c21d266d437e86f8b78a68f194419b53398486013a998c02f0255441e0109106a5e71944290487186a64bcc1208870a6531fa49758096a3e7080c08f91f314394c461ec80f4a55f20b418c470b8c8a199a34cd2af08dd1a5634c870b0d294c3e337869697a32f4413d9334a5fb002c12b52ed830e0712972c14124de05cc084863aa5b3031c0f952d783fa22ea962c43101e14abe21b84ae997b047c4de44f1840604dc2784895997a22420cec895033949c61f392c086ef1b141bb525fa5ca4d4a59fc0f5016e2cfa925c27304b636ba84bc73d212d48fe6ce82731c051efe31f81030f7d4826218858d0c51024e0fe8092a3e309fc13282711de9472e21686289817080c60c86590e1a302a3b4c769012919863308692a36719c49ad51b194ea467620b8a72a31f1d0c27b5173802a004c06344f1a3e613c28b7c14b066d2f362768bcc9d3f4b9474f4cbd90fe32f28b0c13b08dd456608f89d2a2af472c27a514ba2964762528c74314a144b608f89c4a20f01049bb849300b9058609b8741264a058430887971106025a880c73d097e476287dc43908dd43e61068b7c999b0d2c66650f7867e025a878cf2904e237a285dd0bb04fe09cc6cc50d583c20cda867c13706351d9602e87790ec9129e25684a70316112285dcf3904e237d285ac47b23ad1fde3a587f6a13b1d0c3f4c2030fd1424e3a384f69f3f1d1c2774f89851e0a4c120836a9e77131c2564ee7a3ae0f9276bc48123ad3b562aa92ba9a5334a44ae4e2980823226644895c9ac743040a64d618176109c8f04d5f822207ca36ec6dd109d2ff632c8bfc9ab706440c4844a9aab007c4308041221934a642b90af1a5135460a5833487270e4c3324d4f805a089a685cd0b0f61352e00f80251aed352642f8867217e1eec85d82269a5315746944c91a1aa4d0a40ac1fb11011fde64884f48f4b20e43fb41c7804a1f7c9bd8226834720541f541a18342071c0d141c989ba1e940cf416389120dc20afc1630392057a6a3c1cd033933c63628cf09a8b05dc3b84d3f89862f848a581a29a7b475c8ae82d0959f2b3c479841715b534ee56488a7068a238a465c8cf119634e620a88cc9a6b34d46ee82671b4d34d613f82651edd34c613d82631b2134b62618c9a9a5706441c34d25809a094a691cd9104ce367a68fc6b106e1346e8b080629a2b00fc62b4d138aae226c3dec7bd0aed335e3a2820119ad343e1008cd09a132ae465d8ada9a0b2ae464d8ada99f319c460c4cf5968e04b467c8cf49a033b1c5c68ee899f318443078ee699eb3b5c3058ed499e319c409b915899db38a406a8d98993f1d0c10184f68f8f10bc64f47c18f8e08f2176c23d0f820bb266fcced0c1e337a676cf4d0c223cea673c489090e0daa66fc60b1e71335e99793590761327e10d85170a2a1ad464f4cd5803a365a18ec87b110a1f8c3ff831d03920ec2669c7390bd243fa668c3b127661fe2666c2011919332e0e0812c997f47cc27b4cbd8ce21a4a65dc2091919316662c8caf83d203b264fc0f5017617fa64dce99192344ac4004c8d8e9648ec4004c89a34a0172640c219227131fe0208c5698f71b1c8e44c79884e03d2637c1f724bd31ae06d84f698cb10148664c618f0e334262cc5170a2a1cc461b80ed16fa02e42ff4093812613da04bc6710d2d024e42286712765000e04b80030125315e010936b00b9314e7c482651c15313605c82d0987f0b342ff4c3783ae078c076481390260172619cd3f077d134e27c84d2984f083407647db81f61f6a611c2e30aed2e1e00f8b86983f4c3469c4c1da3324d3a60dc20323e106661018198972f08145cb481b8966206a604c5251811306639c8d50982f006c66a4c0f8a5e32f2606c417262124be024892e833f07f40cf4c0b8e7a) (ReplayFast.packedGroup 6 0x27240d0879d106e2acc54f84df15692be6583927095d3406430790151e3e299629b8cc092bf08d44b88b03016e03d40fa821b12be2994596898b16662fc45744a6596b6427c57e8af892bf25c45328ac912be1d0444b8a9094cb0b845328a78a55f1ca41f180f114fe1b9414383db27ba02a495753dd973e0ccc17f9274a55f03c49718a7f160602dc07a821b0e461ca415883872236411e23c848c94cb33443388a64938302ec20546e587c603c415b83db07c629fc9f080f10146021c2c9871b279202a4394828b067249d43728b39066e045417f8479072e270489a898d0962265c637d15913a631bc09c8ad496531d0c3a28b2c93830ce42c98571226a26342588ac91382257a587c1fb19a219bc58749c18e822ca44e482e10402334433789c09653222c5a38c6f02722c52445c11f11151b961f180f127924f7414583390146164c054836b07221b945948ac88dcb4e8c38d87310e5e1c8c5de838906120e44331821907c603c41ed8a7f27c249d48a180a325c60f842b885df025a045c21b90470a0a11ec2588ac9255e1d04560896712e6138433786590dc94abe3a092af1581411e97180f101460e44064872309b2421c8238b3f13954abe33792af267d411e823860f20a63e147a48e050a6e227a823d0471be63cdc44f8f7c99a31d14668493985c208040fd8938a7c302dc02753dd85160f8c0788a7f07b6164c38d87310e5e1c8c5de80a90e5217d405d9129009e0dac9e7ca87066d067e0bc819ea7972c1c55c5191a3220e2c2354b07960e2b229d9c041272f007c887480f8c1e203a687c7451a1d4dee0248b02a5cb08249724afd965a335c57e52e583fa080c49e4b3f89762b0a4d1c28713452c9e2db82a885db02dc65782ed05260a44593822d25ca2c0a176ccaf0e621c8c397871b0e520dac59f91af05060bb259fc28f167e08b4972c2ff25f52a9e0bd8179154d278e97289e2a4e349c45645257801a08b492b5379802a0c32657c1d9195d4d0e05b8149009d4c0628a9300a507004400582472152013a908cb03051d2cfe4d1829094cb2b8c1708a64965349ec4b74b278e621ca49e689750521257e4af898495f72bec4b44b0786962bee4b7895f85c2257a57cc9a513120b844b04aeb973e2552543c521060649d253fc1d9272d29be15f838b055123564c481f713c520061b58283066d1f8e558928314ad1a66117854c85db17fc2db82be81530bb459f8d61015216b415d85ff0abe15a414740a99ac21c6c2448b3f24fa02a4277869916b60b84543841514fd1a666b0871b091249f459f82ed015213bc109841301ea02dc39480a1013648440f49343160615c424180a30d324b943cf874506724ecc3fc887f21ee1a5c3378af88d33358438d848924fa2cfc17680a909de084c20980f5016e1ca4050809b242207a49a18b0309061e7c3a28571067220043fc887f21ee1a5c3378a5d05c22bea277cb1b1632105458940a9967e0bb404d84890142084c39487e307c603d40f480b7268602a4581879f06722c1a054c72905da028404d8b3f1ac21c6c39187e304260f8c07a81e9016e4d0c0f180a90fce120c24480a324fa13bc5998b2f164e29bc4f28aeb0e8e04ec1d08a1d0cea23544228b2910621a629a1c35924de42548e344ef967e358417682130fc60f8c07a871b0e621cbc3918bbd0bfe02dc0f185b70b264e8c241848901462c0c277879f856e0a2a277c5710e3649f419c866715721d0454880971106212455b87410e462acc277879f096226323f1c2ed167e1f8c109872901464f2c849937b0672122458347e38fc62b22908cd61042603d405b8d090a964de49e847e38426028c39493cb21264dec19c871b091249f42418a91056e0a3c11a92110ce22adc55987e326854f2e1ac814124de05cc084908aa6f705cc1488b030026422a972d2e513f54c0628b85fea5cb0b844e15271956e2ad433589c8967f4b9459f93c8962305ec0bc8b10961f49c40bd8179161d2cfe10987310e461cbc38d872921ce186c1498359167d427e64d880109621fe44c6887f213d4b9617682bb2791409e3378a94a033375c813900f20324b56020852f18ad22063388880a4e307ec96a93b2a4232adc4e48abd27962a42849c13f02d24dea176d273016e03c41f182ed1a131cc4391872f0e364f72581c7310e461cbc38d93ce85db084c9629273016a02dc0f48c3701e21c6c93e8723045a0aac1768b0302e6005c94f810918b30e1c1cb4b03a4e602ec1558413016a084c38d927d06720d640b7848909061f9c56487231a122c0c583ccbb27bd2c0e5488b190ce22acc09d879f038a12c490884ce8fcf16d41fa479f872e0e1c17993010fce212484981fd13910bb693980bb258a4e8c1098c590cce0ae405b80f10e461c6c394870907c60bb49e6829125ca095a176c71b24e602ec96293a304263164333872305721c2407884f9072a0e3426884830962104c61b927d04b20ce41ac82ed08e34f7c55b42ed99360bb45938b0715d62794599813b0e8e1e7a176cc9b01921c8c3a18a9109de19c442288410fc62acc418887f103a04ec9a1809708e211bc2ab89c9008610dc3cf82ed095e49c458153df95b60b8452f53dd85260a3c1ac93cea6f74f349bd53db8c8e460a9ecc7310e5e4f5e03b807503e52f365e688c8a7ab002c00680c6a7a7))))) (q (q (q (ReplayFast.packedGroup 6 0x33c4788d5f857a4eb26a2c141212534269d193010ccd33d6616932682c305841c7895b02c202a45e9c38f17a52cce1b58292917708040fb88ba82c302a404980cf02c22c3c5998a8107760d4c668c2b724212cce4ad8160951b22c416f8a8c82c32ccc05480cf11e20adc1dd835301260582662c5ad0bb932f620b8abe819f024c2b382b7019d31462f48aa2934b27148d989c6819f033c1a9838f012602a40b040cf8126033c2f889a514e631442b3490b9206242a539c41714e60b7c5894c6f937a4acc52a4c6b87b22f623f1c81d0fc62af454f83c326b62f643378ab298a30ce453cccbb155d26960498567019e26940498413057a18a24d2c9a5019e024c53c8b25856e082c1ac85ef051e06ac5384afda5ce0f9253cc9a5012602a453c49a5856e26941b5809d019e17c404980a9051e091c06381ab051e0c94398872f036e07ca4d2c0a906724b9464688e691b3029404e90a70e621cbc4d240cf8e36033c93e895b11b1242e1038c8c91b3033c054871b24fa2f4a0cfc8d91215033e564808701521c6c4d1838f019e44e41c4839103ea067c57e40cf93462fc419c8353019e29a20b0cb0f2421033e1c78ac90126033c20d8ac6819f033c54c82b71649033e103918f108a21fc3f288410e86137417189bd14a60e7c09b81610fd2433c04b8cbf019e014402a889b01f61dd46a287c297e302a44744bc38bb61482599c0a917a521de43b86e2964b1d0c94a87e8934b26948d68291002641e241bc837002d29e658782b71a1129c6398872f26f6479c12b48a5963a0b7c53c40938b322c940498a7107762a04592871b012629c489c81f507220e241c780871592067e3a188a515be2aac0cf89d2914b0b8c20d89bd14aa22945314b25812629c405483bb11e2021c38d838f07120e4489c81f515922bf63a188b911ca067c47a4a718b32256c53840db8e86036a545ccff266129c6054859917a5269604e8925a53e46b2481c34b05be256247ec115089523ee263870891ef2b24473834b114d238658b84391629237e16f833f14a522ce4738ac9067e238a458cb3505c629c2454c671067e3342452c4c32525228e20d8b1a8f2f1e5c9a8834b068a23da3cbc90911660cf447d40938b32024a34bc84926b10be655e8cf9156d024e19c85710152024c1c788a305f2120c24488a50e862384103892485f302a438d8093071e0be445183db07c60ce42b885df0e520e2c1ca81c3036e1e5c282869711491e5e1b5814b11622f6234bc6971206237a34bc74309ba22a433786971a1e23f443d409393460d7c1a983390ae202a456489a5012611ec1c8879714d325bc4b0c2e312b11e5e93d81ff05c61d0452e866f02721a5c4418797197a0572049c5710722024c57e927a8127258453480929503297c1718ada94d3106c4cb49a58152268c1a9835f15920ce41c88934934702a44c5c95b17a525f626b850492b733146284935914e24ce47188b90cc223d2496c171043d249646f866f0d2e220c42484f708363142470c38f11ce08241c788a90cde334246cc8e105c224d2458d0d7134522a645488d8914b229445848df91be0b8c16f8b2492071d0c10190e10cde037463548a5914a0bac4c548df94d20bac54048b197e224b2454c90305c22492452cb2d05be2a12451c8a3114a2ccc16f8a8a914b237c8d548a3978624ca049c7430126081c27b884510fe025c4be82e312b5024e3a188a3012622a217cc8b105f222ac17088a493170b8c535496384124b5a458c98b11620b7c4b1496192c2269417188ae97e3236c17089049787237c4844b398e522bac8e24b31a272076419a4b0f80164e2a583ccff06192bf61719328859302cc1644afb8b1e175c3144af98e722cc2574c2ff072d2a260218bc29393130c92f495f8a82177241bc7310e5e04346af48018e920ec23e3c081164d19ce3a283b0815302a4339861b24cd19ce3399267015119ce05485ad084e17fc2af856905720a3a176ca9f156a27241ce8b748343199c38440a9a7922b1c0d082ed01e202a42b3c2b7052502a69e481a105da159c38d80a9167244a433980b72421159e9718a7f01e21cc410d87c708f603d45be908d016e0f9418dc56707a102a60d082ed01e24b8c05482b10672028c3918ac90636184415b828f21320e1c1cb8cf505c2427c52f431b83420bb407880a90672028c9e4883719e90bb60d093c901521cc438d8729084e10bc1ec831b19024f3414982911002028c9658caf016e0bb44ba8939a1ae411a400d3c906361c6c64080a910022c1c557480186361c6c640893886374f2421393a3085e068405487230e520c6c106838f01464b2c61b8caf016a0bb43f38b27057e20041ca919121ae071425784ce928b0b84544431b867210bc05480c904b21c6c2ef894516720e44564896b158a272c565831b1525251619c8939a79210bc20980a9106e02a49e4842f15922bec55b8741239a272241bc939191a4f7a3ced2cd26f22c9a372c6e50c22182c6fb46e59bea183c70441a1a79202a412c87310e461cbc38d87290ae22ef41f1859307c20f6c0788a7f25c6021c05186e5050a0a1c64092af072e257c5cf8333150e435c2da8479095e06849e58ac915721c6c84f874527be086c28284b118de2c3c4a241a181e21c6c64080a3010e03245748b0715f2086c2828b470962) (ReplayFast.packedGroup 6 0x1d2c91e46138e92184c360c875247119863a286890ce2204461e4657a5ca08040fd8942833b1b140bc819d0dcd0bf605c92ca85f3204457f42ed8316421a054c55d1511024e9808cc480a30144244871b00a249f4054909300a2024c17e82ed06b22b2439485f10bae16b42f7926f25e6120c05485d90e3649f453982f886f308b414942f9840e17c42ef91c506021eb2176c0a901260bf40288ac905da237c3f142ed8e3649f484985d90be21c6c93e8a73040e1c6c93e87c705f22a42054c09305fa186c30c85f10bde014439480a906b22e7c149854b27a102a6054871b00a249f445982ed01260bf42ec88f111ce08243b642ed8152245a049c2fd275a0bf4049871b00a249f41bc86c10cc21e743f490930e360d64394926f09060e5493e81610e86435c2f692570e522e7c2f887230bbe2acc32b87750cde0f9c59c88b105d91fa63ce80510e3649f4452479d815223c4028871b24fa02a4473839b01521c6c028927d01260de43608661072a258c564874305fa17c4394835924de435c24185ed24ae2e7c39185df11d6239446988b911da1dd43378b3916ea23bc92d818f09ee12bc42083e7103a4b023bac519045e1e7415f46c18e36014493e86c12126014417e86c115921dd43f1c71b24fa2aba3bac2070be20b7c46f919d191919861c6837985fa024c38d805124fa1ca4330877506f21fa4425835917ca49bc14290d70c52120c2098ac9212617c42ef82070f5b1eb43f148b1831e12ba3f1c74309ba1f8c96747ad840e0e6c16f87ac912b378406a8e548f5b1d0c26e8a5d14c61eb452a437985fa0144049872910960d64937830106f1212e3ba871b00a249f4849871b00a249f4557877505fa17c438d805124fa29cc3ba8ac90f8f237c65d4775815223c417e80510e521b045f280930e3649f433087750fd20a1431484131592120c05487c711e91fa615f839704160dca3e3c9010bbe08241cd874309ba23b447287ad8cde47223bac2fd0bde17b404980510e521b041ac926f06020df415f822f0a411b0602880a90d821c6c93e88e68d8302a436088f08edb23d467c88e28dd30aac14746c18152014438d927d116632ec92d82fc86f30df41bc91c48cc3014417e85991a89195e8498c0d1561100647888f5117234b447343c38b6a10141f84379845e0afa1b9c7310e5e16dc15487c700fa07ca17ec71b00a249f44d141f5951a0bac45841998cb212fc984405180a20e3c5578bf102c30b7c52c4159871e2aba028c051072202a40b08159115905860b080510bb216643148413275a0664564909314f2240c557419982c201442ec85990c52104c9d680a9122e23c466688e680a301444b5415992b20b7c4b44055985a1a52028c05102c201545b1884b0672056456481990e724eb421685c1032a196425886e9112a27120ccc9d502b305842f8805500a2066456481590e7207fc425833916c611ec32c8661023e21a454a415990960ce41c48b6315a22ab454e84e3026e047c0ac419982c2014402a884b06722d8c0548935159105fe72880d51bad0156028816100aa4eb430c861b072e0acc15c8b330bde17b4391871b0a420c041c381d7032225f204bcabd05be298a02ac42d15f5014656281f502c217c4028805512e6025c0bbc4171321025e300893b17c217a41c4896680ab02a4453405183ea05842f88bf115922b2c65e81610be20144101918f108220743a184dd0bbe26f44e683a1015e303420083c3012e27141a28054812f1c6c2ef872906a644e41c481d9138e0ccc9ad90d70cde2f644e740558406463c422887f0fca21043a184dd138a269433881370fd2433c04b8373109e1a4c3ba85570c7203fc36186c10cae01c40bf87ac80a3080c8c78841103a1fb43a1871b02c217c430087230bbe1ca40288339068a44e41c481d703b231bc1d080af18a2303420083e7078601540bb833280ab17a454740518406463c420881d0fda1d0c38d81610c021c8c2ef872911ee02c4606840107ce0f0c028805506a644e41c481d703b231bc19983a102ef0bcc86b837917b212bc5528aa70331015630085e907122a3a028c203231e211443f87e510821d0c26e839f0ce204dc99290cf26b61a4c3ba805100aa18e407f82fd02ee1db247bc5f10c0217a41c48aa28fe3435c5ec41f5815207d43f890928087010c11f47f182c217c405481f515922abc539890a83eb23c447b92e511ce1d2c1d887fd1092245c48c88d9117905860b0838f12b602a45e9816181521c6c394816113460d4c89c83bb07120e440fa81d906660bcc49987f1137a0b8c4e947f195921fc456f8adb19a62aaa3f8c2e314c62a043f88a54926722e456488e511ea23c43f8c3790fe223623ccc4c50f31236639c90fe82c302a44d1839102c22b2453488d915320b8c52948d9958e0b8c4de82e3068a19845314161914e2b2469d8932819f31ec1bd409382c238240678093164a236284fc4c9249d38260b08093019e029404e80a9213e17c485482b7035606dc14782471c11427e0678093071e0adc5995093956e37de16f8a5e95f31d1457c4a7d816202bc53e40cf819e024c2b383531bed411e15d828e9bef024c0548b0f19a1357e15b828e819f033c0b08df71abe2ada6fbc0cf02c237dc16f8d5f14bd40661498325051d3826398872f27b24b626fbc0a902c2)) (q (ReplayFast.packedGroup 6 0x4f7e01980a6a7bb01a43e0d3dd0a12141c3e08298a7bb089c68587b10a1a42fc14c53cb8a5609e443092b917f5342e6858226a7171d6c31351ab898607f4984512b80c644ac8d553798972137a9acc839105d4d461d485fb0e694d1e8e2862ca45f07f491752d3898e04ca0c7c18f25a54c762408666a5cb4c749725329843631e2993c6430c8a2ee2992c39709b24d1298ec4dd08f62b12969c18b002d45ae106916aa5434a841d85281a5a60ec2369c19125011b3e36786d30a414ba605d840ea5cb138456052d9838613624bfc00d12fd4b5e37085c8a59f00cc03d80a6a59b030c00b52c188f60f422e1c50d0b85205e4128816a55f0424097529580ea01ec863529384ee2ffa948c76326ed4a3e31f82faa4f7004c123830687d716941f54baf8a6e2eba887c01f014e032488752778f76218264ec557007e200c64e90af263949c63a384f4a4d7106c20c8acc8fef08243fb525f843231e292dc65d0cbe17e292bc3a70cfa1cd2925c5d124ed39662f98e5899c30214670523d8cf61aea848d09104ad48ee95f8308a47319645645235a19a02f41fa52258c9a192439a467f8cfe1cd432684789e4b11447924f3f88aa3cfa911c45b08c23a3205ec0bd05a944ee3ad913b0be6485e216862ca27717cc1dd84e50eb60e8c21685990b0216340ca862b0e0e0acc16982d50182095419387350b5e0e3c89d84d6a423159412a44218842209e4138806a417190c320873499eb08143a28cf5076947c62a486688dc71b0c25c86e2a3cf02cc90b409fa45a1d6421992e9013d1e4e08f815d0f2611ba8e6c5d90c51472633c86770a412f0e2e98bc2a38f0ac491651b3840a46ca8dfc21b0eba44e28d9d23501c946ae17587e2a33b04e43378745076a1fe43ca883110fe2de499f84590d2541fe3ab8c80945f488c3f14a0b8b0a282a031c74700c5282e2c886c888871d343844063840e106c27b4061888612ba000c0630002018204fc0b9013d23064608a0b119e0b7c51741a18a2e147c0d04a059f8a3f243708fca9183281417582e11181281650282e3118d1b2e227845b20fd060e0938125075247540f98183253d068636581a0876708141d9518f846a2e5a5dbc4e3074217ac5db82c6a30f05040b950ff840a015287ecfd11fda11747554a5d94ba4162870cc3d1faa40042308eaea19f11747e9502f883249aa808cff71fae115c7584f599faa3fd422b8eae9e9b1c8c38b86269e7716042c686c88f3b08243ce4f1d8e461c5c3154ef58b1615fc3644edb82820dc275dc37106653a2e2c1858f0d9139662cb87550c592f3e06a8bcf00b11a8e29c851b0b5e1a8c2ce4c898082182c292827f19112d962a185dc966b1d1c39e8b3493f72d945b684bd13f531be5248a4f097a26ea4bdc4c118dd25e64bd8978925f04344974c3f8b6e30fa5c3c537170d2a060df8a80902317044084af98e862be245dc1ff11752ca63a08b289c6b1b3479d4e09868a433a6e6c685268d36462988c029aa31a146a84d258ada3492411c4e31045287e50f8dcd1b222c726e6c33b06922bca6c8c34315c5361e1738a0785c2281a606cc0d1333361c4cc8b1c9b0f0d241a689849b07086c2824999868e26626a2c5b507e129de16c8a7684c3098452e4d3b88b2396252ed07f08ae3ba2130c45508c229741308edc951b29745468e9294bb11542308e8a8f5b29743d691be946b28d451e4c3d987a3ad422d8ea6987b117c22e8fda934f0d244d34aff8e8221a2513c17b02f2289a43ac87506760d2457f4a858ad209424bdc97b05b20b9c54249cd987a27324bcc979145934ce5ec848c987f15a461f4d239b723f1c1368f54943f28fc515833f143d346e6e482791e1d33e65158899147528d651d84151469185630a923890eb2cbc1a18ae68c2b21d430a4cd380e634ca65ed18719f5323622d844f1c0131ee6d18d9708c235ea637c4b31371314685391c6987b47c49258d22985b14cc7a74c0d929e28fc1a58a2a97e33adc76084551d752f9613a8da48a2742f4947851297a7007c02d910b04552eae29a900695cb2eac5728d9f1b2209ac6ca4ae595ca09dc12e8dae95cb2b946ee4bab97560a0413482751de92eae5d58eef04da3c725d5c27904be3dba5c3c52f0a523d325bac52b0a6214dc82b4b39817247da599c56904a52c9680384611d652b961308da69563155c556c26125752a9e553846108ae40ba553d01708b2404231bc6370c723732551c04122c52a5654a8d831b0e11546c74a95952a118422b8e00952b37b422c8de4951b115c7a24a898c123722540c02f025127365408dc7139a364a540ca8124163bb2540c27904be3d82539cdc704ee364a52eca5d237d29a67578ea7089e3ab252ec45908c23f4a4e6c27904c236924d2cf251d0a116479649a383fa4a424bdcb2d05ba29aa4bcca4b05c228224b1c52b113d256e01f8b8692b340947b6826d1bad17d62fa912f138124d619f8978926714c49cb490ba2be008468d4903808200fc71a48fd808200fc7ac48f78ca223f2477c0291b05204629791688caf195c40848df8696265246ac1fd252522c63a288a582f2323a425c34515c9204697288d480ab1d1402a83b485f3204417c834b12f51fa676d84551d891f8e3a483b48f8f03ec5d546158e9218523d6d0fd1d591e7691d91268eeb1d1c91246e78412) (q (ReplayFast.packedGroup 6 0x1b4c26a51e9a3d20eca0f3c1e70e69353e29b8d4ea80719f419852b5804a01ac95a4cb7901a32daa00c01f0a62453c11353ff850a09529fec52f22bd4fee29785c721de457a9b5d36b00bd010e2ae8042a7f30ac491947d583fe015c3ea53f7864e09529fac20f266d4fce39482d2a7e3081c3ba53ef8d8a47b273bce771c0e035480053eda2120f8c8f253eb840e0394031c78b108e018a9f4d07b08ae3b829f3c5f10811432606290c8a7cb4f1c86b811102654f761ab867d0666076489f53c38a2a14742bf81dea76b1934222522fa45e28ea9d5c2150eb60d5489c52ed84164bb29ccc91305ca2c62986c34d0692263a637c6a90ebd25ee4bd8c6ea5c31fdc55c449f8e6a127c94746fb8df61bbc39a4a6d843244fa413c827083d299e5368a6705b62402947d225089548be4da8d2d1481487e2158628a3f3130491751ed898607f490745bb8b760e0c154519d89321b62503ca11140e28628b7c5ad0b5e1cd28b2c4bf1481437e50888c305be280a419c515106540be86f902ea2b31914334502f957240bc47950dfa1be239c1748a10a1bf0b9c17588c2a183326c46650b9a33214842d982d49e5745644b74b87a6061f9c5c34a45948a105c5254b87a19a0b4a5bacb75170e3cac2928f28a10b197432f8520a05f0b9450c4ef1a606433275fd00f01b2393a6c3c70523e1358e01383be9aaf0b0c2844d558eaa4d1a64cc2ed09a9241e4838ef104ce3ca2483c27304b63dda46ec51f1931221e443890711b929b617282d911ad241e16d82d9120d237646e82e514d9354e05d80b507e935260138d418a52155c6194d37813a25fa693c5f300a1345e38c87290c59344671781971d1d1426013806901221e043c490bf10160a6428483be9a171d6c8fc4d038be20c6a67ec0b905ad33be21887550b2a47e2675c74f23c9207e33781390832178c05883ff103e11ba2e6c1410b99001e31c800699c71a148b747338e662f5265cc42725d132ae15286d5070d326615088a0991f0fdc6448cea8bc3006c2f04c8999c248641f94c8584aa468402282d498ef34443dc4c61892e112a621d0b907d530c62608898985b1fc48764c138a2e147c3344bf184f235525e4c2c317912f968ff80f2819f183c0674bdb825a43825e5c5190bb9185617584190c29072e0a5868521da0cdc120837081cf4304097813102ce47b2070c0e10396039a5d3c995276a26425d1c223170609946154467a3b2119c414884297271cfc0bd84bd191d2dfe058902e96e71d6c6404b458a2a2a9e28e8668915f097412f8db890af2f947aa480f85c617943e0c74700c6106c90f47a7893211123cdcebf08ae4052397caa717e11cae32c8a1a8e3b2b241a68a128e2b48e4565461191ee2f62306c3710669156e564834b12d5057e0af820125c11566081928e89d708048ce44e98b2e18a21cccd6303e50dd61ba8a2b14ce0b7458d43759b0e29dc51e43178a5e14a4299908485f714a4616429b8a720a5c2ee4003974e000a14bc51b0a2e167211cc3a90eb217cc39a41f18cfa0cca0f6c7450272437c98741dfa38a189a079c29b17960adc64c82231726099401f829b19b232e45e581ed1a0607c463b85a701e62dcc1d2839907520e8c61882f50a62352400f81bd03be089c685839700de01b43d8855b0ab21b6c85f90af0b8a0a5c11c860d06ea0c5c38a89bd14ae07ec3d3429b9932088c14d826517250a6e0f88c7703da340c64c80f317921f2c3be808704462e4c5bf803f275507c664c82b1179607c406a8b9283e307c464c822304b60aac618423f8a62453c6c841f185622f2c1d483a518fa33bc0f68d03055630c46c8802518c21ee20f6cc9904460acc63b80f3172600fc13282bd05722f2c5bf93dd1861077e63b822301e6096c3e040f384460b0c63b40d184020814457408f8b4e172a003c557062609ac2bc8857215e03dc11f800705f500260478c43056e0a6c068800919561844397871d082618b40f881df17b603cc9cc40d199562e8c0f6829b09d62f6c06c80d119fa009c274880b0f124f0a274c0d119fa023c621853f22be14cc6ab930d22da304a0f6c1f10536104c27581df01e62f6c06c80d119fa023c62181ed0e3a1cac12c828505120cd46719139174613a462b85331aae1ab445944eb811e310c5a2829b1956034467e852f09d6183c40390eb011e310c15690f3190913ae0688cfd0a5e457c5d140d18536104c39781f10e3a077c27580d122ca2f6c6a98cab01e618ac06c860f122913ae693879b1aa60f5c68b829b08261cbc38e84eb195618ac407479b811e310c15d83d71a2e0a6c1fe841303e2077c2758bdb01e61e6c5d1429b853634da5a2c2bb1aa50a6e0478c4307c60a6c1ee8cfd168a115c6448d56998301a43b04c139826115c6a04c89a61a35022f0c0d51911023e66080090a564f9404785e11a6e184465545e199824f9400485e109ca13ac21a8ba3019213a48864cc199820f8467e45e1998233f42f0852b07c200222f0c601198233f42f0808f00120f7c69b8ba3003e13a411387b90efa017406e8caa811f023c2bb885d0f7621845d145e18bc22e8a660cba30a6e178466053c381221f7c0358c852786349a5a2c46108aa2d1460952f1a5e2457a2f0c271195513a627484eb007e01042f053e5801209cc6554e9f8e7a3a7a9f1c5431841) (ReplayFast.packedGroup 6 0xb0c69454818c4203c2a3fc31f27212e2601f8557171151f62cd8292a8f745c412b5479830207caa3bc8a7023e22e2a3ad4751c62149471754758a5614c473c5195a32a1f7aa39c6c90e1151c628f8308a8df0cfc564546d83ca07740e24b218e321ca43154af796420cf457b48db91b60b644824bff8a6a2ffaa35c5a5047d068e2d281a2992319c464854698fbe33043c05467a5020c2a251c4a303cd519636784aca1d3435c92190e8a8c70e8c3ad8bbca8c31cd438483a5072d517e0c68189002d51761388a64a8b710ac86e5459828a045aa2bca1727762832648c23706863242945c1db251551563aa859723c9512e10980b903e5382e110940104e209cc7055449809201140f9531d822a19445f152c98042512a772c28105e13b7e00a812e9d874b24322931c8fd31fa47728edf08b63b0a772c44f08a23b2a3f4c7e91dc9508e0628bc6810302040f951ab8d8a46aaa00cf11200a09e46e553d787ea0fcc2dc84aa964f0b34593400980125122023c009008d4d4600494228d530024354523b801248ea8b7c00922dd127e004849ea51f002494746fb80121bea1ccc0090731039e00480e6a1a700248694ccf8012333a991c00926a119fe004867e970300245c041838012060a95fc00927ad48960049224a4170024905509180124242351c0090d45495e0049256978300245e04b9580122e525dec00917794a0600492bea24b002489251bb80124c8a167c009059d223e004888ea35f00248dd5171801246ba83cc00920f1448e00491708d37002434d50e78012439a5ccc00922451cd6004873483e700240f94a7386722e645e88a72a3a707ec94091d2a753183ca004b419682245c20b8b569487106c52144e58aba1eba004c4e527520022a29c5190b394aee00f92ba99e7007c67954518a2e08ca885c51d0ccd23662f488d880bf442c00f803f04be017a68ec2871a394bfe00592fea89f14fc142916ca7ff15949ff544d857e0a941cb540184e2500262dc6b918b5512e06b92f0993b32745ea4aad80522ab29dec16f24ef1ae41b8492b897e24aa65fcb43082e2462272d277072a13922adc55b155d12d658b84b5163d28e652084b514712d4e09c8cbe896f12dc273c9f5096a27b225bc4b709862d4a272c4e509ce4b7e9de8acaa4ef13942738c468cf349dc42e46778cf219dc394924b26a9224e1868336858b02c42f582df058922463a792de8fe7131c6c1446f91261fcc448883108dd51261d1875b2449511e19c8b731111282616f82e51411322629f8c88a1874ddc14090c28f9b14ec35787cca77b4ef45624edb9db60cdaa22c5f1084a49fa2bcc861003e1ec43dc87b3215e1df43b38be9062215e29cacce306d5458621290dc81c7081c07145798af22e3c02f46978d2e1f42025c53b0cd1011e02580468b0b16442c285209a8b06040e24199840e06623d2c17b24261e9440a4d39883234e2644c28922d91f4e3e9888493fb13145ac431d93fa0c744ed42c98bd60b2218ec74521ee0cfc338831c90fb15f43134829a2821b4a2bec7290e361aea04ac0e501c6010400d806b00be4e5404a457b806e4db2283c57d0a0e15ea232c69508ca20a443e44df89be458205ed0cd1912351405e54438bca2e5aa1ac7552869458e2979162a8571c8c31641e783ca079a906c73f241927260fe89c8a80f1794a0348af84b622ba64ec269193944ae104912a975f00b45d7533981824ce2674c18928551e9e32687a6974733a45d142fb8a6e0bea949c75b221108e6295929281a30824068418b89ca08e2030c18b00c12cd63a58b34a2af07f48ab49c98e7a27222fac5f525d11e660fb87989a1f0d2c6874aeb8d022baa886c2792219307e3228c1e92ab1a044aa4a718ad229c266bc33d19ad43de3a290f69a7b486469e544190ae3bb477f82691b2550fe05d90c6a87b1f3c4465307a60e4cba266c3e3099950ee10b8504a2a348c48a882c683931cf40e454398b320a3aa1bc027270d4d6638d81db227148a61a4857324511856102861489bf4d6426f53798cea4de2a1ac59522414a8e36292a2a8670d8c33251b38e8a46caa18c0f123c202dc93a542f8cfa0d9a46cc1fd11b150b608f89ca9de33bc4626542b85fe0e1aa14c5fd0fcd2b865ab8b41082a2d6a021c53300420c4c0218ae10f851aa634e86a90e69509e0df807b24d95096020855d04ca2d3a18ac50d0629508e30d8623241540ae22e84572055380629b85291e19373e22c8eaa8c7f076c0f180a5038918de31b8dcf0c7e38025b3c5a700424e22460c4bb098a13045b34887910e2302a10c4af09521b3426c52298e9248a25bcc5390bb928be1008a2f16f1241e3aa91e484c31eb474b890704ce09823cec74b0f39458633a9160a83f1d542cb86baa83b166c1484857915e215aa0dc2df23cd506633e8334a82f1cf48ec536b80424daa237c43908de0734909506388aa418a35fc6710d7d4d4e338833f0d2548369a9920d1d311afe1a286bea82b1b141048198a6f345849ac93789a43138c690488b8e8a0d2c445516188724582861d0c317f532fe1018cbea8271d4c640437787c618aa179c29505e60dda696c3491a5950461a58814a81f1d64219862a9a4317ac690540d869619ca43bc877108518562f18614a8173bfc5328fbaa8130afc1c482a8a80f1d241708616a80b)))) (q (q (ReplayFast.packedGroup 6 0x275a573d4e3142d276e01f8557169d270e69a8d229103287c9174237846e17649e49581046f08dc962888108663b9c2cc90472791220611b92790d7253f218ed2a113c108deac493c9167249e411b875b142e4b148e391a1056e5624a2d809b014610c478e887925c613643f384ad188e3d7a11bd589279249e435c836f258a028c59c833905620adc91685712342120c11b8b2f14d628b45738b2315f2324211bc4d9046e27f47af8a21149e2204526423793b626ec4e182370639562615e92c4a7430d841cb52a1936a0b644df49a9956e25b456e89a1840225024a1cb59274227ba4a0c73f25411e964d48943134225043d25481857a5202278c96909e22a42ac3c6870e692ce69348b388b7f47142df5585aaee326aac1c4bf163d2ce659c958187220da435c957d8bb2439283ec9a313652ce6abe92790b022ce496280a309da0adc26c957714263d7ea938dc51ebe097c785504ba0fa536482587e8aaff46ec93a5279886249e2abec36d2af710c4a4d5579a3764a3aabbc4bf098227d2abac2711e8d52a62dd82bea937165493c4e8b9d161cd29e1c74f29524d349e1949b111e4212054c2c3015155ce2ca8628aae31d549e15171846a088c97194489dcf086c04f875908f649948b88287279231e407892e71dcd45c611a822323ee4944a159170aadf1ae41b645778aee4ae46a7556d8b9a084ca24944b04a53bbe42b8eff1b2a09947774b39842610c459c91e0915f17cc542485790ae22bc138826f1b4d55ae1c08308aad3020c1f95567a892094aab2c58d0a41549ea938dad04b63672ab1c381170106160c38184aac31264267555fa4164e02aadcd2507c92e0e1a48ac88db31b3439a418583ca079c0c286d890cb21948794003804e000a1d7c745075d0976111955b04d209745c1555d8d0a1232aadc2231722097c6175559a68a288c6955557846a0944aaac22322e14f0669593c1088d554e38b87230c4928e651c8a3a976f02cc5db55519bb640c413c8f1a9aab1d5468b8d550a821aea99aca3b098226d2539ca732669553e1a584ea87a302ec1e8554d889212ba917d22f14552e4e1d281f292a322746dd494d9f1a3f047aa8fbf00e63ef249bc93712ae25345c98950aa97011ca735549805e2f023dec26d0aae1ef45f444218842358a5c4c26d1711458e0209162a2a337ac70684551bfd209e4139174917f08648fb45ab816617ac8a840738b5601cc1fe830f117d205e1d3852129864a049ce441f958a10f455743e987fa0fa440b841e934f269c4c455478a3e1a1aaa2ca4f0dce28caaa1ca3b0dce28aaaa0c00d07e954fe557953d8dce2b12666cac91422285c66689488d0f1584343553b8a5214947ec553980563a02851c3332a6e1c6439490a298ff31fc7de4bab8a622eaaa9bd4c3066554d6a61926eaa6705bc1b55457a8ae286aa98c5650562438aa97c3e32525547633286f92a39083e1078bec8b7f16fc290552d82de0a2aa95d519051554a6290830525f5549e13882651de544de5de9136aa4b494400b94f719d1548e1328e96aa431d0c39c8b6caa3f0f8c0ca48118a6614dc4088f50aa3b482c33354c9870e1b44a64551b8a76482c33155198aca4242a6ac2cd05152e661d2873517325352a8ac7212a29545e8ee86bb0cfa095aa8ac5bf298534ae36b8d2a8db345bc36c55138e9e189a9a8c54126a219a2a88c18903e604341c354bb802252eaa70d4e122dd543e9128448a9f353e4a33487d8eaa21f2a86c1dd03de03b2a15c7172855542e28a9090aa130d84a535507a416460aa82c353052527ee25b89faaa0712dc53a5501a892093aa7fc48729fb12241b654fb841a0712a7cc32b06460a42a7bc72107020cdaa7ad171212153ce01a90ad2921531e37994c6a9e303ac07481f2a9df129c22254eda9861cd2a75c72107020ccaa74c04504a9539e1f28481063553963a69256a9c732ec50854e189061a1aa6fc5f307521d548e48734a1b726d486d8a24a9bb5374793845f1e59537622e84611e95536e22e87e8a9b31fa4230907ca9af045c00b54d58da21482a69c4c313951c3620b8b128333081c0cc870d1831335e48b88ad1202335c47c54af95ce52bc597532f908a1f945648973265e2a72a68c383296924ae259892aa99f080c45552178eb2485aa66d2330e363202a65d0850af9430e34790c2a9931b542904215825a08545e04e7388ae11847394e19a3761122709ce131c42115470c54c78dfe1cd2a62c1bb09fa087a81ad03508ba117c80b5035a026118481a4ebd88b63af2a61c6830d021482a60c5b90e6952fe34f86ab0e6920de41b94bda376194aa5dc0150299454e8a988f0a9731cd41c392810d0d52de37886fd0e694f46a4c93d106d552d635286b70e6952ce13f8c32a9630ea4853944aa95f0d144c454ad83ba07bc07a54ab80fa031aa54c71f0e62189a714c0210a5238a2a53d1c90d7552960b3816d03e5001e3478527000d528e2b786c8a9430f94239848ca93f0f8c078549d8a3e1a1c8b7549b8afa4d529fbc56b27ed52661f29497890234f2a4ac23504464a04195916f0a41524e23b9491a84213420dcc7210e2e1aea0d6c1b9035a07caa47c2872379523623991d6a917486421a54898aaa30ca891d1c92245521e37a920aa90b104421a46798cf22572619c5291865520e28a82569a53) (q (ReplayFast.packedGroup 6 0x1cd2215d04b0fd2117c215549b8e5a1c7c35d53d9941e4f6450b4343869a0d0a530ca61057d3186a2d83f0978b2f1428f8c60a4f3128cabc4b9392d60d1c5574111822204345c9830894ef516c1fb4a5794ee0b9c16e8a569a031d3435d4b8d9a022e3493c54818c8e19a236cc7530db151be3349463a746482aa2dc5b52981514e2d38ef6a897111c3d65431a8624382a23c303066d40463f390108b7316d42dc94b4a863125c3d6540f892e111a968d2d10056009c70851958b4e46529f0ca1314b20b7456353d9943627244d65359a092299479e526b88164d642045153957e2b1c20a8ac4959f2b3c935915294ef29dc55c53cf85ce2b1a4afcc1312bd4f267e88ff308c23aaa991d3230c5e0b3a9a9c34b15914ce6a72836694c30a741cb48f391e6286446182e3140523ce47982db05d22982479c8f305ba234a990cac711d20ba4509434386862592978cac711d2106c5624b8d9a022e3422e9080a27b0e9ca765011a27a1cd269cceab08be3fca5b6c51d28a52cb6596826b20212cb674a8f5708ae3d721a0cfbb1d4a115c7e1431d863a0d02522cb5505ce2c62521cc9b09dd2506596894116d9232e4658a45119634e452142d7a3320b5a968ce4100463a9a962cf070a263f4295dca3d1192106c51d52b593e227a420a89eea4f3416422f9050a4d34864692455f8abe144c7e68fcf1eae3f440398f8ea45b530c94252219f76144c77f4bcb8a3e2f2a90fc0fb25694876692856d1a7948269408330a3db272c56291ed15951a0e340868324964d328f4c3571661473613c92ba91270504449446f897211ba0c1c20b03051e4e0fb8792979f09c45e750478a62023a3a2c74526a5237628b88dc83db0d2c0f64a87806a2a1a773d0471dcd193e327956aa35f1d04a90511183fa44428b3c3a928951fce3a887f2943b1d0c50e413f827e4ce2889c4970a2e0fdc00a8519089517562ea85cf0a41439611a9554a0fb07e48f44d2180424bc21d0c3a11a41413e2d393fa8f2704e43c94bcf803e2f3a001c52900051a8e2d686a29a2709b4689502981b21422781cea51f7611847e54d35881a3492386c9010e1a2c62556c557155933be2eb924b238a15ba5e6cacb15422b144e489ca969f2f3450b4afd963a196458f4a6794ce437a45fc0c703e5157e7818f051dda3c1c0398ef688674f6495f871f0c5510c63ad9166846f403c75c84612051027e69a8a3a80c3018411b83910866176424384892792027c10d91cd1122157c8fb837101e202849028a7f16420cd4a238eef142508de0308433043611ec9328237242e18a42f8831b15fa03c211bc0610866086c932809f0b3216042c691f701ea03c453f80a301425204a0784310bda08dc1dd82b12a520e5a218c0610866503c59085ed279d0c768898b4e80c3018445f867d063a49a4827907d086233bc0788a7f066e349457e507da1ca413e2ca88be9d7725b41a38a16917f10c445f821300c20504962831d24d20af41588629164248b419b917124a122fe96282bd24d24b14158922d21ca1604218806116420c7453f8337117e3aea78dcfed1be609c479b4d23963e130c4f04b3795f21cf459b49a7a1520cca4a9c9a712a52f5e695839696e7284c5c18aae863b10c418e4b0b857e2cbc154431da93610c418e4a87892211aa4ccc0352129158e3fb907c863b018418e93ab028256249348b210c5250c4007801500260c0c0848111022a52c4928833506724b1405183e1240a16349c091c51122136491787151ebe1fa4215c45329b6413a18ec31d24d22f5c03085f12b12487c2158b2110f226645858d251a4601342b18a8725892c2e19a81d918f1266618f83210c190c760309589258a4f8493c8b730136028485480a324d20e9c218858d1e3a2c841198335046a2c2c90e8301238a46bc3158737063916ae6eb82711e2d0c7632b8a1313320f8426c8f1b24122afc9908aaf24421ff4424831d22222b2a18ec9bf063a16aa904c65716324b4453a4b0ba7c201849349279258a026c05090a92b1210c459083350b1a3c740518b73010e0e9c1588397245a1d3c8d786470e1212c45098999238e29d49048b0aa7c310c4934837124f2086496280612b123c7407a887928c602dc2f68a878b1a2a1a9e1c3f107e6146c99ac01104a52cbe1be82be902f186430f8565102d269e4d38347069a2cba4a9ca2d149a0d2c4a952d187621fd43e782d923ce2b32904c2d916312c2e58c89ef161622c45ab51c799362aba7cdca9328de2aba054c0a91f3501860308599238d02a680680a91ecd471e03091c7279131661558c58a38f018411b92c505760a4a17cc2f9295d220615183868b2f165c2ec93c280c308dc5b9806129c6287a030d2c5238e220496883e12342028404d80a30bb21d3ca2d82370862160490483db11223c7453f85ed0fce08cc9f08eef0a42005c03084d1266a3c6a968c43125a1538e2ca91c6a5430e3415451c7aafa220644091c725893c6e8098f1b1f8a51746ed4881910208dc5b9957b143d220696282b7254255ec051823716e62202950d279234208dc77750db822207ca823c22304d2098c5c54ee7844632541328b909a6b436c5204d23854248b2081c10328d12d3e4c2833b12ed2ce625b87f68cff19fc9254189831253c2591cddb1f8a09fc81849e58eaa1aea4ebc9e50686) (ReplayFast.packedGroup 6 0x1f603e94a4856b085c8c3405f8b3202a4218805f056a287a210c48909b1017e02f82b900be10840bf853f00c2180415588c91ece377c3b58ebc88433dc402fc0a90862018442b828b056a287c02f817f11850ad692a86810ac2492c590405f851602a40a7805f08420af42188061056a05b4936929f14ce06945fb9108884302a4218828b00c24a2c7ba814f14ce017e42b8eff1f7636e47aa805f1a9d0aee50f8c94856b05b40b38432810301f4040410382122e02054c0a9090e040c14888a902060ad4054842d0522270c4ac42b58842040c05480610c02394415d8291056a0eec8718a670aed1086054842d084117565158a3f129e11ec2758a36884318a4081c5990b2a040c05487e9077614e430c87590b0222241d385d12496530c90441038b2a02a43f483bb0c421d6427680610c0216045c4817f17da1754210810314cd2fb60bf8ee71191175630c920b0baa546a5c4c2bd0fd110867dd8fc11f9638fc29984208fd316543f44b2d95262a845608ac326f22b2a3f4c5990fd222a64548c0c8fd302a445487e9085a1d64884817f00c24eb423d8917120222b45338a8d89d6243a527c4eb16991fa62cc8f7111520a2c60680a9085a02a43ac910910ae22a4030847b14ce1fa224fc475093d24de06a8de6918b471431548a9877602a6054875511520a4449b88c50bae1744a538b2d063a0e9ca0194190c8e07640f491c5151a0e0492b48c5926e22a4462829101521d54030934d0c4e479435d8a4f17120c74a01864723e229cc86f4b89918a22a414880a90eaa479403089371386437a49bc8c5071e0e241c888a905222cb449b8bec965b22a4403493784f6098c13e8dae918b22a40548755118a500c33e86bb0c8e24dc6aa83d919dd24de05488a9118a500c3aa867d0d76191ca0c81e91aa20e9c0ec8c1f23d20a4403086010c4e077c2f685f1149e2a342a48a73165e15dc0439589151620a475d84d9096e24dc53481551b892316454829101521d543008b2d0bae17642e894a717120c7464a89c30aee0aec9a888c497132cb445485d9052218041c4838f057229cc2f44b2d91520a443008b2d063a2e22596c0a911521d549a686bb0c4e293c148860107120e3c0968b8917da2b948f8864516592fb630085e897133eec7e489c30aee0aac75e4b3188921cba527c5ed0bde532a468ca330f3a293a43bc73d10ee505a454c595015117a650d8a0f142e17a44d6476b9dde3d9c6ef82b722da0aac297817f11a236044328ec082070acc87140a98152040c1488c0d17da07641a186830669040e2cc8103181a02a2081c0a90eb6040c29c85d105720a2c1a194c31661040e05485990eb60d0c1f18b21166102a63b586010206270c7a988c51a9222a41ec8d6b171237440548e4e971314a45c48da71ba634a46d94b898a522e2406a8e331a2638e25c4c0210a5238a45c48f689ad737747b78e53203a3e7406a94249a93270c30082b90aed231614882b91a9115de7dd8f551f8e3bfc70085570aed040e3b580610c42186430f85990b0222a48718f5302fe492c08188c514cd23466b582651c6523162ec85c100c20e3c1c482b91dde22de46688b711a227244624f53857a1daa454c2b30ed71dac4548291138618a42098ccc9a270b0c6894d0f918e32ec46640a981aa02a2454c5710ed601842cc83e31ea605fc48088ad122e034468788a90cde23e46a8890e9ea70adc15890e300c2299c9104ec19b6609947a94ebd9b72413c7c64eb7a182231a42cc859275102a67b380a89bab40d475b8ebd1d811dae3b588078522270c509476b8eb618042cc83e30c5643745098eef1ece377c90392051b0214bc00683bf0fce201c3b58dd49edb43bc1df4d4995ca2566030860112b235244644e5185762b926a4cf6d1ca2035c6e88d491b4d39466b58e4f004239447194f6d9bba035c7294e518aae394c6198e4e92b32564812900f1eda3524728471d8e3a25aa46fcac911be2ada18ac3bf062a30ca348c87b0d211e6e3cd902c82073eec64a8db91eaa3f0471f8f8d244a4a04010803f23263f0c0818fb2809f078c027558b918e1fdc4665589814a02749425581a57e029aabed4030639453e298914f045555ee912844484df09bc13d8d989ee300c49024f6b9a5613526eacfbf1ed609946ea4ddf9bbe3dc41328fc89ecf3eec6e882651ecd55e68729566a4a71d649295441a0960c2a888c735177a17fa2f4c5e92221030e20780c324a134c67838dc104ea3f0242bd4411dde215c698417fa32605fc7e0556b977a1482ab4c53d23792e66a618b98990b1594642555580ae244a198d4c306614c6e9ce91a09b0300840158d809a6b34d48eb4dd7a04a375c13c8f169d773aec5164b6ba8924942025d20b00952ca60d394488eeb17943ba4a8da0960c32460c72926351f8e2fc8408876b1f8c1da8b2916d5139e46084e69287250c4ca46258c4a44843f349a5951a26923f4ca2b129e28dc2758a3e89f713ec3f484d6a36346c446b5529a2de2de2a51c98d294554860c795689e6b3cd422a8f3c86430c841bf81f2aa2b17f418d54fd881a475a0d7c1bb035e07caa76c18f095d538e36784aaa98306dc0d581f2a9631ca4a8a434395920d0c5648a0d068a2522a57c6110919436e18693a3170126fe26b819485bb26fc16e89f0a097043486d47e98d9e))) (q (ReplayFast.packedGroup 6 0x6140e28c8d117d000e21183e528fe3aec0c980029d770e5c0968d2b088a1eb2739cabf158e23a430a8aae9ca7262c728c0c10482339a678c39d19e1393e1d3836687a3086c217926507ca11ec1e880f480071c5496290051b963f6c0018e4c9c73086c94d4e339fa63f6c2288fd49c5353f41f24ddf8182377c6f2c48706e1377e06087510ba6176c15c87070e061bc41ca828f090e339c120913d1a9301445ed4b6f9eb2114c8674b53804200ac6bd40c185660302582c28f06b64e424c0cf011fae09e46dd4963958e23a4557912b15891e9604e80a5002d1e4618f93a681830af406044b7a6622a2c082810729e111aea318666880f201c54a910d13490e061478359272109865828b531301030615c87910182101c235896316de00ec0788caf186e54342138bcb07020e2c17e8c2729f6024c97d84cf1a92045c2368260870303c42138413195e30dca8685c106720e5c9c1842b086e377c04984b707024c7488d94b5051e0c8c30644b78cae34ac1c386bd0f4a12dc55b4ddf989a48cc98e8723070d2dbe01d80f1186e54342138b6f05fa309ca7d809325f6133c3d68d4989321104a5a848c96df4e0c5ed49638182101c2358d4924e602dc6578c372a1a00ec6aa916701e20324245848317961d7c6ef838b29f62dbc86b846d12c52dbe08b87a716de0dd26efc39727065564222842a9a9335241c58db389b243826a4cc3706720e5ca7d84b1083d11ae19c80c1080e05bc97c838b05fa08346578c372a1a2e54078841310662f2c2358d4912822b245628cbb157a302c4b44d4982de0dc41b382530d4a0cda203c707071a0e5497c8db3080d13c63a491d2880f03042ed85d30e0e0e3437886fd072a4be407890e1080e109c209950d1bbe13c41478c5d0d4a19d6193836a89e3176c19c8c4d246643943948d49086e09041b58481155619d465d8b4709e1377e19c8ae703962e32203ccaf186e5434245817124e6459c05b8b6f080e36ce86b842a96df0a3c1ac947a880f0da4abc831ba98615e2060c7910181072e139827f18f5030615c840716de36cc060828f13160f94026856d243209049e840c1910e48641f281cb04c20b44169847301820c6a0e5c3e52432456c2b691d72142526424181ca9b67101ca45898a96df101c15c816f16de36cc147898b048209141f2949706d536ce0b78371110e36cc28a949896df101c4c592f903662dba594d1a923021474a32440785722ca420393c91bbe0a3c56792190f5a0f949c8847306b20d6c2464b8988e6288a203cb2905722e24147823504461eb4870870709b233242678435106606ec24c9219128242443af9019064e1cd420381ae9713104c15c833921c21c1c26c8cc9086a20cc0dd921915ce27345d1956696530ae497c816f034e06cc1ca8b291bca09645c489fa9c274e441f24b89851e08d41118833159e48641f289411711379659482b91bbe4b126d9c3e5090236ca6efcacf25764864aad89cc96532ca497c83950366069c15c828f046a088c12c883316de25046eec7151ba73c445328fda96534be41ca81b30c7a2ca245fd449064a22fa594c2b90b8220cc5b78b29136f27344db4db3a43a228428e8d3c9b4f0d641ad8c069a932f0c3648652980f4e542464b398d6e1d7a4fdcf0713c729947e849ab86e22686120828e933f35ac6c0498f84ae0d6c1294945a7e635224a0c28f06b6424245ac99f116a263c30a89aa896f12dc9078b1e8f4b195c59c87a513c627ec4d08945128127eea818c0713f5367e85d8f071fde09e46e04b2984a62ca48474d819e1629947ea4d6b9e163ff413c8dc49aab4bec9394109991a04bc8548109066d352645082d103d2511c8ea4cbda4322dbc109843496df4a6ca4549478a66251a39ed1af0e7a1d1c5b74c5d98ba1cd205fc0bf259916c6022840e8af33b6c1b441b5997a16c20d4c1b5035207ca130c2610af12a364538a8d11cd32360068ede8af33a5c4038a95134a155c01f89e70af1258e74b8807152a258c4d24c5da1ca17fa377c6ef0c9a46724eec9dd1b3d2e261e5848c96a314d462e822a8007035c0014b3b977a45e2500cb1909662c5a4fbd0a9066d279e17d85350a5641624a3c069259113ae4f38a01128e13ac4fb4a4f898a2d7c58f8a4f1335244659d8b51083224424d8cb891362323269dc27916d134a66fd8b8904f22e02184c30724760c2482584072745344e0098c0097db48948d446cb8d962fb2677c9b5098a2902646cf251e592fde28989b097db4134228905897133d2c79f8f2697034204828845520f52da66468de508a237b2555cac50982272a501c573226127fe20d8b6893f3061c25449b993fe12e44fc48d995b6274c56f88d9155526de95d8a19142e230c50185e527e126c622d844f1e8926be4d789b71372137c4d84a5d888a4e8cabd4a3786124e8c91d46a38d462de2088c11106151e4e289845b1e7919d654b8ad312da274433a879293bb144c6f44385810a0e1415449d7835e13622e3cf6d0b8d256613a82811e8d201e52e91cf1dba1154763468384d60a046d640a98d9e12ba02fc0a9091602a402f829108621a0c02f88068e571cac56448a988262b9a3f4d16514751dae7098e731a763982341ca1f0d06495219dc9d706920cec4ee4621884a44822bbc4f924a5017e1f1805e88672b2455b833f152d) (q (ReplayFast.packedGroup 6 0x13ac243840c8ad723d456f82eb157910360018da309d60ae41598d5b07ba10346418cbd000613ac15c82b31ab6368c1ee840d19062f2c41993e30a860f04007856b0c7e42e44c5456b872e490c623844b0ad510369f18543159e1f8c20683d7160a3bba641cd5b0006320c2754e95a80a0e5a641c5430bba16bc5e593e323b61364267800f190612042244d5b89d6121c6ad4e4786b6166c14783c121ca4bf26adc00309d60f743838395057a0ae46d192f106722aac45f8f1b1d7a0d94ac54d3984da3a52275c00307c213aa65ecd391fd92a3632793d329e926de204840b008a2c0a488cdc11fba01047f78eab1fe63f9c7228f071f6e149c90f47c787ba000a37dcacf19491b4e00e87c689d7368c00185c10a9613ac3698a8d091232f444389b70006150c1e08489074e003c00593f704a62ccc28e848310661bec2248395122132f636984eb0582368c00185430782122400692e70a9640bc97882b3243232f47c88cfb1fce3aac7f984db1e0d2a3627583688da713ac1b8456b9e9641bc22c8ed289d713ac00185430b820e549f18cc507ba0f542048e7289d7000c2a5854307820a3c007800b1b4613ac1ac856b0bba20cc5e58257061642e40f18cab072d15ae2a5854307820a3c11a822300161b4c58182570ad652da488caab11691b4e2a58543078200341ee82c105661bf43839219287633ec5678aab0b6741b479b8fad20ee136c76944eb8006152c2a1828f046a088c6d185c106720dac84c8241064e1b4c9f18cc50bba2f2c2d9916f0ebe0e5c6558d2b03c6356c26b83dd218e11ec4c584eb1b4d1b4e1b58327046a088c001854b06721b4c56494b70bbe0f741ea8911151a2abc5cb8a58949f371406b8e46922311a423d8351a5e20d42275c4eb116a12e448848b59fea3abc22c900089d713ac45a8a4f023e3aba7a5ced920e2114c83b4edd9dba3ff2796d181030e2ca2794c4bf08cd24ae12192f4924f24ac4934edd9b8a3c2c9e58fde9ca70f4ca4243519b823c1c7ee83511fdd369e7f98fed08a23faa6d1cb2b00051f8e5e58c210fc62b3a18dc31b06d1300600789e797c6147460045018a021d7a17dc9e705f63cb42938f288fe30dac6d387f10919103e05f840e99cf0e941834bcd853e36c25bccfd71d6211848024189874a06224b0c7511b05229e1dc875e8da70dc41b5828f064e090402894b6860b19c481341f592de2584453419f83ea067a0cec8a1060a36c20b1ce0304ca3e0a001c19d000610bc93340038006058c0ce86d3071e1ae45bc853918420f6c1f1829b050e33142d982d30512262c2af46d38d722de461a847b053614e42d985af18422f2c369835317991b4e244812d08f6339c1cb8ce908921b4c266c4d70855058e0ce8003099a058a380c4891bc9058e001819d07221c0435c81629a933c447b2825f1b952c5e0ed85048e030af43804945962a137c58b47018722067424480030b122f0c2cd8289050e06743a885d30a720daca6189450e02191c19b81d907c614124a2c7510ba614e42c486c9227a166c096803b05661c1c4a28d4883db240448b81ed121d35b604987ac99bb037406c8d6c833b0af40ce49c991e223d445c89c911c92f361d183b919b906766d1819d1799368e001949f033a000c35c829b00060f6c1f18da3033a0a2429c8bcb18421f8c56792c49c1712346e6836a9b47067400186b90536000c0ce828716f223744c54cdd97961a1ca94419d87220672222c4450cce10aa0cec2bd0006527c1ca819c979f002c902419d833a000c35c853922f24d7c1b48561074e52da0cec707057a000c0ce835925e20af4555812d179d0676001859b05120a1c1b5814f25e22aac1f1819c979f0f8c75e419d9be639ac7f68f7d1e6e00fc5e7400380063b7415e819d085e44ca3aece0b1e9e33746d1419d80063b741c782b9057a0acc1c883890eba53fc1aa83570eba17044e989cd033a104c1f2847b2439274e50d89ad098a3d2a0cec35706aa1d740968665033a23a44e98f53098a199491c8e76833b199456485c1096206744e98f4b09f2394a7a5c949023e3d2a7a9c97315be286c02b82e9023e35fa4e9c93b135a274c02b82e92429067645388b911ea2394a3b81f70e7206727a5cac9118626b450d8a0f0e7207e40ce4f45a4463a4a3aec3530eba49f49a78f3f95922a4c4b589cb277e2b2a79ec9cd27b13c9e1d183531e4b42441474eefa5762b3c93489cc9dbf26b450b8a1b27de283a46cc9cd1425030656488d91d8246bc4b3839d02f203040fc8edf12da2a5c56e8acd0ce204dc36284e327613b7e27b89c9265d3b760018391179b0e3c1c485c117993b6e3d6952315293b1e2308fd09d83271449d909d13a13af676988bf28ed36c68ea82d093bb12fc73b493184ce09fc6d844f783fa13da0c2c1851d5d249e49884b9124d267e4cf89dd1d7709fc1398d9c93bb55d44ee4967951e259c84e8aa89ca742ec9e44e5191d22b1c1718a589bbf2b2447a88e3114e1afc47848bf9fda39ac06a8df287a3003411940c191c6229c84e88f0800703042448ddf12be377c060883307a20ae40608003051e3792001c0031bca03023b5c27f04e6365a0c2cd8901aa386a049ca9501aa1daa001c2350446377c5e582b3057a0ae40608e511ca6121c23d80030126475c1f284f90a02140c5ed8ce7064e) (ReplayFast.packedGroup 6 0x5bc26783e1085517760e583630bba1f8432645dd83960d8c2e885410396160492586190c3e00242e8853906c60af415c85c102de16542c085dd072e2e641b445dd89120e2426c83e1116e2e8c912842a83970d8c0e5838f0b5e17741b18f39001117762ee800906c6072c1c7848b07160af415985c10912120c69483390c5a274c5a78eb72432437c50a8ac893a7391c5578c9b05ca081457b462d9c8e1c540dd45dd801205bc2eb85d106c6072c1c7800909160da4a618623074e186c39a841309120e2c19c82bd09060f742ee92ed2af6375a2eec6ef1a1d0d8e2ec862c8397072c4af81cb001210341dc835506c60e8c0018543179620cca7085dc8397002479c81ca8da346241cb41cb80120af415982b90b82122c0e5848909061b4426c89a986720e5caac84e7080322fc20046d187120d5495285f3150a3cf20e5c61b0c46002424485d10bae072c1cb8369298644f488f86d102de26a24e4d5751c0526a626a83dd126f28c421541cb801205bc1ee81cb00111a8e16d8a5883970e2424482bd057217049c188b71a5238bc4e44009839618b400486a30fc31abc8f546a38012072c316864d881a0e8c35145af92be1032004c1cb0c5a193435880090a86072c2ee85af198a10341d194b48c9b00242a181cb0bba0db41b883a705720ee48b7832711b118b61c887030819072e0048543057217440e585950eaa1f841c7864d285618b4a6f85f10bde0f040058253090e27345a7833915cd1f860e585950012193424382b90a861744a1594df0eaa18b42f783c10016094c4e68b2b0be2176415e84d9169e33bc75e41cb801212a41f081cb06e24e7c1b8875b06da00242a183c100160f7495293470be60f546e6848c8c9b0f7400444cd8be62cca254c38f06e1072e004854306da176415982b90b820f0426c800b1fa6485c28e85f304a627343f089d2837737e473780d51fe5002619c82b9000600242ca8755090e13341c781bb0c5a0f942f885f31a4a27345a78ae6837713341c78367074e06ec0018009090e17443aa85950d12176415c861b084a4d4492b848107b2072c64681a717da0fd42548bf6839717645c690e103960892266c1bb000600242ca85d9057a0ae4625812d17b62e340e58937118506ee0018009090e1d542ec8339057a17042588ccb09b233241c7838b03760d9c326861b1896495c35e86ef1351002600185d10bb2175c332836d06e20e9ca61838f025a395c2c0861921ce492c36780090999395e1b8838f0712000c2ec82b90b823fd49cf85c10572000c2ec8371071e0e240968ff50cca123472b800306e21d6c2eb85d106da186c89e86bd082617042ec838f23d93fd626c842d22760f9469289cd13a53f4e21687590bae492c2c093469e97439412b4f39891619926ecc18129ad34365818d0d1c252cfe6ec8ab68a83150435791fd0c3e1864321951b227a0e8c1b444e7967e139a73bd0e5249538be6b5923f04e209fc06a8e2e916f136445b893799de06168708e77030a118449b4943aaee250c58c456f8e6a15bc3674a4f955e1fdc562416182c22aba45fc8bf01b303645274e59824a3d2a69ecd3d1c2537365998dcc9caf0f94239842a9c8f3f4c4784d0b8b320a3ca158d171ede0f9492584730ca64264685947e8cff08d41118249064a19fa6facff508aa4002687c8070f5a024c54a827f1a1d375e40387ad01262a5413f88c28c9b1d542ca862d07ca17c481a454f9cb250ac72342259a5208942a7842b0c9a492a694cac5097e2b2a112cb8d044a53747464cb7887a2bda4d4c9a91ada3f4a652c5392a521f8c1d4888719492e0616594aa93cb175c2e885952392279213bcdd7170237d413b8d9897030a0413a8f3892b3256470182771b390bee69482fb17012fde5c08d29147127fe1f28d2500bd26c69138c46844b14ac11244b3896612fc4ff46cba0c237cc79b93cb20e50bee17d89b116d21b2c5fb8b61044e47349e587b10a1a40e472b8cb720792e064d88b6917024f2c81f906320cd3f4e47388f5241a239257bcadd156e4a8c55449db84ca276a425c84b15ed26de86489b69f871c5c7e94f9d9f8612c47ce46ef8b5e1bba1c2c5bd07091cf6276873c8db30e8c36c50458ab6471a81ac7312a9540b68549524a04f0e94a5c50258e3253e2811c1e12925276e30589daa03b288c9e050178eae54227e9c7232ac508561d182149f870ef4a6c4f9d877a536a4dcc0212965139e27389b89cd7408c6f9907720e641847358f3700361a3c29a91a69f232b3c69d4f758b121482796cf2d0a3246a27b7c58907ca15b41474e139c260a3a425c34b10950f361e6840e9edb0f9485089cc9ed341145328f36926f24dc72d4f67959e08da06cc0dd01b235ca78bc3db0525285650d8a151422196467a4d3b9e2e144c80749479f7638fc7c68db91f96251c7e0444589a21112694c9b11a5234ec36548a3914624024b1cf9b12c53d561208d509ea71474340939c9e9f466416a4f4b846a088c83c4f219e42299480b4f1b846a0a2a777cc0d160a25c26fdcfc51f96116c7dd4dd9840e239a6d1d55b15c922868de8b6d1141356e1408ffc808709a40214c8394e646f442b4b6996d237ea58bcde11ba211546ec4b05a16e0904157828a8c7f092419a44eb958e23a41758aae8817412c18344098812102c38d8b16881b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50ca1f5c06b07d51cf60f281e30e792a8e73e8fb11f16355c82d4a49a9060a3a523ce9b1efe115c7bb46118c2243b243ad52b05250cee4e188750d06130419d4a31829e3f5c6e38aa31fc1289e8708c1f1eb126bea31843a87030f6c1c0497ba0e637cc8308bf11e6d256e7918de312b63dca408c81122d11cf68dd8a3089bf25ec26f89af0e7a289c8fc4a29809a005a510ca112372285a4ddcf511c1a2fc483544df948e26ec5108a49145212ec26f49e58a922792574c08307e92aae11a8223230e46dc848495992b25542252c4a507ed28c670c93a32a1d1a0e3418e0304d23e0a50ac5152215129e36684a693cb1be42354543a096150a4e9c3171393272482c852d20ad2726292852720b526de7bd90591bda276c7d249a99596534c562499f9f3629e227fc4ff114d150ea2093a30a85262657492fa930f2c6c2b98b1c92c7000c15f49518a6a4e5a49ecebb139124ce6e3900312663c3249acbab1e1e149478649119572226456d4905874630dc88c950091cf2cbca388b0a917f49d465748b7a4ea03b236ec6030db9153e068854e8cff034433f81ff1209205e5928fd8809f12bc02794ec8fc71d3c384876b9e763d32383cdc51ffe3f548278f928dfb06f454546f1917e23a2377c03104651ace13690048d434114562467f81a2153c4c444a189420fca326c951113a365c12d8da88c3f3e8c0348e5e8c37078c90d45dd8ed643c20b1c16304fe099c6d645db9c023c042958fd68baf34a420f45d384824c0a2e8ce0b091a0dac19284788b5f384c714828e8ad7560c58c454f840e533a2a1cce728cd103622d844f1ff51026473843d11e110061d18e4e86c7486ca7482d280e73ccc7798efb00e63cba15dcdbb01ae3902063c075018d08de73a8d7304f238b2112c26d1eb906d6694899e8013002406087030ba6176c37e8363036a166ca5341b581820d8c00482b91a32089406083630e060e441ca800904b20af415982b9051608d40da82c1160a0aec2448eef025a502c11b8cd70802299475f42bb801203041b181b5160a0acc90c82250722176415c8f9b1f2106d606086fd0de20ae40048363051643945e18f17044a176c38385d30722176412c85c10576122420481b500a2156ca054409881239ca15dc0c10dfa1bc415c8009044a176c2e983910bb20aea0dac2350446439489e922504ae06d41e6c00b00260f3215dc2590576014497889fa857744f44b142258182176415d40c180120ae41128d19001203041b082b9044a10342d785430b361d542a7440d87ba089217dcb491279089600480c10b360ae411282928537408480784571d71089606086b1044905860b088e8844b0024060859b057208940018292844b002406089e506b6166c24082b3057216ac00480c10eaa5114243859b0ba2175c80b848b090219dc15c868904b20af430d83d9051e08d41118735053608945f68c8d19f60bea14dcccb0535061649a8986818303040c28c3488033c4c77c90291c490306060800904b20ae468c8ddd0bba002415c80c11e2e3464200818504b215ac38a840d1e4115ae2ee80c10572002468c8401030a09642b59358881b103424482930a721f8a2b5d2390ad5177615c800901823c5c2008185052614e42ee8c2124d5177615c800904b2061420080c11a320eec567871526b11036777898a818306140048665081a0d7c0c2800307c20ae4004828f046a088c1ea93e3080210341c7838906a60ee44db80c108f62d9428d949c8183170456780c08803061415dc00905721f1c99941bb9ed60e5a0c2c0090b320ae41498401030a1224004835906be16642e885d7057a0acc15c85c102de05a424185ab07820f540dd85dd07164bb415d45dd86be26a20ddc28f046a088c1ac835f0cca0ce425884d9035e0e2c0dd92191c8e2abc1028c9b1bee32da0ddc00f060e00349ea83f50582391c30f89110bba06ea30fc70d19362b120ddcdb51b3236140dd84db1bdd177606e80d5037633b471d8e1709b6399a2d5cf6f1a7a0f92200c185090600242cc82b9030a0a3c30d862309120d641af8665057a0acc0b783dd053610041c592ed1659100611a82230cca0e5c2d5957b08550a6e30d8623046a088c15e85c109624e0c1c5829b0dde489473b429b9ada391a0c2c5dd0012166415c828f046a088c0c2942b0cca175c23d8d0b07820f54005829b0eb60d4c95285f328f50a6e15c828f06720af42e0836b04922f64925843f099e10041c58d29053510064a184008bbb002415c81850cca17442eb82b3091a1664147942b1a2e485c0c585f11a1a475c1a9831f07ca2ed41e0901d001a003c1cb83f5213e111a0c2c0090b320ae4147861b0c4610b433282bd07ba0f64246867f06d60e3c09693831bbe2aac0c245ab8dae0644872902685774b7c14dc8bf1c8d002615980090bba0a6c1ca85d907221c0c2e987070dfa1bc415d83e1091604b481790e0857714e4450935f1676221c89e82ba84df34c413785aa8537177400482b30c3e0f8c1ed829b0d421acc24395290746329230fc3e307c214e42e885810c3e186402f8c85102e525490d81e9214518b665d84b48bbb002415c854194e6284a0e5d31716bd00261b181cb0bba0e3c00487e1081900262ee8009071e072c29c83630ba212242c085950c3e18642a0924b06d20e9c89e92250d9e) (ReplayFast.packedGroup 6 0x215c26f42158142026c07c80e9042a314219dc0f91ac20a5c64087170e320e44244838900e6084c94d9133222e30dc65783e307b202d405b928b0a82136401a916d150e42b428a897527ae013c5098c470d062c8a14bc0f900e6120c24584890426018414b82b705620af41aa92e3228a0de45b5885706750d5607c80e90142026c1098636852f0a5c078433b946a0cba14bc3e308260a5c07c807309161224539832f96e62b9a14bc0f900e6122c244821301e230dc0768caf08260f8c05a928b006a45b411d85150a2e55b41fa832f29e6287c19d8ae681f305a410980f907ba4b8c8b383e100e6152c14b83552a02236214bc16901f20f74971916700e6084c2229567052e145405083c0888b03e41ee92e302d2084c5be854b07c201cc24489cd067201840c74297a3f603e20dad15312f5063e51a8ae681f3063c0b4821301f24b8c0f980b7016a2df48b38061000605bc0398483091612240da80a1056e0ac41bc829716d6354c2228af721c2284c16e952708d71304562444596da4e041b4902d072e129c49b4379829e018406483e516ea48744e68a3512b627ec5328cdf147906d607c80f0831f2fbc07c92e3091213641c8807301f201840b4816f0912084c8b38b7d22a60dd49e440f981f2109c1f1841300c205a40b7833900e6120c245848904260de422280a101d253c41588175036a3ce457b8bef183e1be4376836908d60b44125818f188e2b9c6b58ebb27d111ae1b48c1f010e0ce423585172602450439a8d07064e311c4e68309144d06d60b4844529e20ac407480f907c60184001807309161224109854d094a0b4416a87290e4646642b981b506d115ce18f824b2afe194a252c42707c6104c0b78483091612241098061094a0e441dc84d90e7a10aa252c33915ce2b241ba8b79187a15cc488444581f2109c1f1841300c2000c0b7833900e6122c2448213253630dc01d82bf1aaa43342228381142a55b44e68ae6888b084c94d80ed016a0afc2dd8c3702d205bc241848906aa0e441c483b911ce0bb41b9957b022d0e061ba8c3d149d0de607c83e300e608c450943098ac625e2118c5dd130106d61c884d9036a284a07cc42702de01cc241848b0912084c03082b7253603b43bd8231144603e41bc835507120ee4184437980c20da41918381001e0de47ce438180c208cc4c49301298e3e7207cc4830462288c10982b700c2109c94d877b000605bc24480f9001e10ac1bcc4d90dfe0e3486d423184260adc030842725361dec1f1807309161224118838106aa0e4448283788703018400183e3062e084c94d83d9082605bc19c807309161224064837515ce2b145188c3d1936261a1bcc4d914261c54562957702c64002118c213056e0184213929b0ef60aac1f1800302de01cc24580c901f2003c118838106aa0e44482871506f23f6a1c0c21301da30dc94d816f00e6120c24584890702559c28d851d1aa61124a1084448703104c0b783390906122c244831b0a3e112476d8ae681f301842138213056e4a6c3bd8c3705560f641f18073091603246aa823301f21454ab6838107220184064837509490e0638a84a506f326dc551407380e60de42a58d1886f30de48f080b5042649940399287251642b4971914501e231e412c8483091612243cf82b723ae0a4c43a859312aa199c1c0814f00c203248a985c51bf211546f845c580021de43d98d4f1e690e0603080c922a6378c824903b1e4601044a8407386f203c415e86870b8a0ef41ac835f02de0ce41bc91e1016a4b8c109914501e231e412c848b0912053c03080c9056e0ac47098381050e164c03987e72a3a20443ef91530f2637ca3efc3bd004200043bc87b3044e53747a24073891612240308ac514ca267c277807313625612343c5c5077a0d641af833906f2084c8a291e118f2120c245848909b202d497180f1056e1bfc7098f6f0b261a1c6a98783aa8e4042343c4d909a212c4a10868700a2107a343c6ff298e489434345c586f217142c9828705120f848f080b5042631e42458489029e018406487df0fce54743c147df8fbe0de41ac835f06724b8c1098c79091612240308ac5133e13bcac289b119351f7e1bc85c5050e0a241f0821318f2122c244814f00c203248bf87839022454c4ad45c586b2084c8a29265250e17142a58a49078117161ac8213228a03c415b8e1286f3084c1f18b2506f2171404d80e90c6f552462845c5964a4ccc15c83e3164a0de46aa80f9251a42b4109929b26660f741ec8c7904b2053c03080c90b8a18dc3bd831712162da23bdc48b13ca3ce231bc379251a08ec8568c3724e609642458489029e032426c94f30db6354c2cf917f062e242c31b91512712172c013885f0f5e35bc2aa8d748b8b49cc05a8379251a42b461b821318f212242e293d72842311c47e8fd48b8b4a3461b9273042631e412c848b0912053c06484d929e61b6c8668d530b3e45fc4e48b2d000217143bd8e411f1e1e0c00d87de965b37446f68d431bd1171600087770ef643ac596804116ca17143058e5d16923e825b2c0411cbe3e8c5a4c01b19812cb68208c6320852c961ac835f0826122c2448b2496573f54828860b20a52c964cf8ac491fb379c81f8e5b20a2178482944a59b764b447208f8f11fa51a20f3c405010612940f34b059d6234e46bf4af78722)) (q (ReplayFast.packedGroup 6 0x1841f184d91352454c7b440b381660e3402780a9007a166c14383db0fe102ce01e859b050e013c1b583e307b629fc9a18116815300f42c485930b360a240b4828705623134051809b085e4ca4971838106a60ee41c88195137e0f6c23d81130abe014405980a8870300f410d842f24ca29fc994859b057a0a240b48811050e0ac4626825900c2045c3a887f308f6297406485dc86ab07ec0fb896882d30f8401e41178562028c027836b072e53dc674927482271e0c8a040b3a44a1e9cac3403d816603c40518355051e02cc0898391009e0ac41c6803d213249ec23687910a3248cc2fe908d29cd00f608982b1057a0d541478391013602cc9438259022e0d6c01e84810b5500f6352833907aa0f04291851507021a2403080c902d212c4a6383cf04ae00f46828637080e15cc304856e879f018406482c10bfa50a48a98573094a337c26d86e482d3263422192e90d9a05a21c0d2e30436258435a8a71298d045e1aa828f016629fc97181130722026c943804f06d6091c93a9459022e0f3c02783d5091a11042fa84d102d3311c1c04117851e090453f92e300c2086c3f9875116fa11ec52e4113822e02cc1aa828f02d20c7c10c9147022505a608b8355051e0c7c32780b3009e426435b94b521ca05a4147931d063e026c158806109ae51fc581801317c64e8c99285f489af26a403082c1243250a48a98e950b65045e15e811687030184064915307aa25ea08bc0b306aa0184064811706a60e5c97182b119560a3c6958387225e092438b8723287e53242a683d509ae360c27381b4822f02cc1aa92e30562026c14781170d124d049d086b70d4a34ac1c38a770e460e04a1f93910b5e086c4be45af80c206ec27391530d95045e1478a7f25c64a1c027836b04320ee41c4914722523c9ca248b7d28f64bec28a851b07ea45f408b8441078216ba31bccdf221e1b922eece97152a00fc2ee416984361ad40b445dd934a4e5c54a45c58e46421a2b9cfef1e0e37045f88fdc8adf371c7f080411265150e101820912d102ce059854180c21f1a280cb3d257a29d2089c3b9151902ce089835304320d5414780b3186e4464076944904260ee4a3d40b3814603a4043811307220d4c10c933706aa0a3c11a838908160f742a68501085e013c2098ac91d82259c0bc8427009e018456489a91d82259c8d789a3159a297c4b68adb15ba2a5c27185e3016607dc67845018562090c1c09233183a49d439494bc89b74e5c02085011f4e417476684db20d1140630589bb1e62417c76784db1f51044e2178112880f3c3c8018dc927963f8a1c0c72327f1044e1ec83810562026c05080a3084e03ac0748355051e0f742a6811306b61a9435b8481080e090c9198c1d24ea1c8c41b440780c2150c2038397037634ac52e842a880f101c22184ff8d9a4ed4215440780c20324a638a7116061cf401e840682270d54147804f06d6406412394f124ea044c69944f193a2047c4b6438186aa13c41ee838089e30afc6578c37051e01841068c2729f60e5417e838b016a084c1b98a6f0a3642444a0832709fe1cd21c0c3550a9a0afc147850106b60e0412282a1053a0b34891839687030afc030854107020afc19c94d1009e018455789cb158e25ac5508c3d023e13c21c0c2bf29a230dc1cb874d0702086c076821329e90e06209833900c20e02280c355057e0a3c03085010a83109c61f450186aa0a3c027836b064e09244d0854d057e104c19c8501072e1504a6390e08a0315341c682a5070614022a0c061072e1b2439a875107010f3e1f2848d29420f3ca6b4355856e0d5223bc4771c31137e07d84de8a03013c03094b506d6140489e44df80821d92011c01b004635fa253c7091f02528a1c0ca7908e10d561aa838f06aa0ce461b80f129f613e461b94fb09620e0407844a5a5c22b6a222d45b1aa50d5603080f10a96000c11783d9084e0a0c19c82ab189a0d549a084810d4a1adc222842b0506288c52e8d2b0ade26349d0444581e210bc25883818826293a1aac0f107b210bc027835507220d4c79f4355809e0a0c19c87f1071a250c35040998d5a0cea027c04f0146543404c433b96da4e0214bd22b155d05a69718f2481330d540b48099009d05a60b480a3009d05a6078816f052e03a4027816929810a5e217829707ba01840278c27067602e42098339071e0e021bcc3750f590a5e14b804f06aa026214bc2972552013a1aac04f024a049c02780a31aa90a5e2178296867730dc5f794fa852f05bc209835f0672013c0518c3729f612c452742158a6249146c84213816a52a207cc2e713c101ce1ef854b2406542c147404f809e52b402783dd00e654340438ee7056e03cc5328bb281df0adc17a4073809e0e9c1d1848b06d20f8c111823503de357c939404f9ac203e403984830912084c03080c9009e0f741f0854b25c603bc04d80a105624b9c1e08a730a2a145c28c891f146a55b48a091a9284213446238fad1fda37cc83a907313b63df2077c54b07aa0f841ee80f900e6120c2448213029e018407780b5251647fc90185150a2e1464ab683f523522b94a108a3509a2311c735404f9ac203e40398483091612241098061052e0e441c48c8109b21c5c19d80870136028415b82b1057a533410a92e323c2499453f928b06f2422c84a90ad07b62dac98993d7009e) (q (ReplayFast.packedGroup 6 0x3e3429381c68c1f002402783910abe17641ba82b9057a0acc5398e392432063a2ffc979001116b62d685fe8a6f02e460e450f9b8e035c7f744bd897a1d2439f8b5c897b2c6c39d8b1e855b4a8415f42158a1e085425e8eeb1db221946c78eb50c1e20da10aced901e2363c25e8eeb042a3b2c75a860f0559143e6c782151d9612f477583e31dd2143c75a44bd842a3b2c15c8e93005a14dc25e82270f7220246b182bd1c4112f615c8e931d6a09c46c743d38a5225d210ac3e107a6363a0d1c06b1b22068c2d28683097a08521e9ceb507a6037447243d39dd20f4c71089c917e226e24e4c3d51da123961ee8ed887a73ba41e98eeb010e0f74434c0f100110f4e2f08ed10c160354043886507a603c448a48659b1e11047758eb510d238844328ee90c521784768850f11c921966c78eb507c23b2c432945d1d2525d662b80051a4121961f0860108823bac75a88691c42363c00d80d51d9625d429788649377110467b486990d226e615b8e9290d321a476583e10882363c3008ee90c5224cc1e98ed090d33ad4a2e8d8e8b8f09e4020801f08da089c9cb93cb126607fc3d8874110d24a42156c52f0042171c2d38ea3055a3a4ca2e8eb4847f14ac30490cb047d25d61558ea291cb0f4c7654097812e23d246cca5505be239244dc23504462c3c0228049035920e66888f468fd72fcc22b8ca68f6f191423b478383d20ccca744725a102143c70346fb8d5a1992287c02111b10d3e1b583710506042219dc7190e421ca441c40b3837a02cc12ec489025902ce19d850f01e6021c15b8bb30df60af40df8cd90166088c97c8725029e013ca13825d1a9e1edc3da87eb21d632d46498cb3192a32845fe834e8e4b332c37d433b856e1bec0df833b044608d41d483a325f21c9414588868e4b07ac37d83a30752088c11a833b056e1c94540872d016606fc97c878312ea11e23c1c223046a07bc0ee83a907461234145949b173a221a392c04f2a5a221a37dc1bd01661c9c398871f0e5a0e8c15e94608a1f143c02781bd09121bea287c50f0e4a06f437d472587ba52b237dc33b07520e8c39288870e6207bc967926d1ca64a5437d450f8e3e07741ee850f0a091c963c183a3074e54cc3c183650e491e0e111823507c20a4219dc7310e3e0cec200c4410c4d0cee2cc8223046a0e9c1d183e118b6017a059c2b707520e8c4dc80b3067610044439371192910064dc87270e3e0ea48ff878286770cec4dc83a70746122c50f433b93720e9c1d1831d1372100419d8ce5185e088c5c88c9511362f9219dc9b90e4e1c7c1d483e10d5a1e0c19d49b9a6e23c6c11149b7970a35624d8d243256e493a4d2c29f059a1ca4a6a822d2509268e4fb8337014232ba4cfc35b142526665338061140d262656d806111e1261e5648a9d067e2af214bc29715892606027803d06e125f601e829292f30af4a4f497583ba07bc9884025804a2ac24b4c11f13590e06590847882f71c8438c90e50701056e09c81f7097605ec08f815a86932d043868349169d259e027816d02ce56024adc6451b0d227e29a801f04ea089a40fcbfb12ba30449bb881f26c1226e2ab8baf0f661d9c3d890af0a6e096c44d8c23113d251615882d4926f03749d949338a5609e433c49318a5609e4020846c925f19f4680491f8f0e218a488c285179e4942485c441000523f6144920491cf14bc2e348d98c1614944dc850d0b8d230e2d385a51f5521464988c52907b29dc00a928e90731cd435492db222920de06e8914906310d444783f4905f35446928c2c90373a0c78984571e311fc605f883c8fbf368c51a47c7850e301a3d0c8a316311e4e55b8a9f167e2ad440d8ab28f2302941e04783874e4dc4aab805e8ef737ac1328f7888e30a2423847798cba077a3b2cef51e991cf654291a10c4d1bfe1b5928306e11b961f182908d834b0ca1b440d9c6610346fa46a583721c22343c06b17bd1a0e0128c6d1805194e012801f1ad1193e9c392c3011d18de3ad91e48c5b0644695892f03e5186628c85151a262f8a2e7c74f0a761bac2e78619290e55aa24ad11b268a4c520bdc17b092917760e987a08baf015c1a690968b630d842cb45af840219bc1a58c408873166490b41d18cde1b0c21c933f105e20c441c885103a2484a2d5c5ab0e8e29422d5ca4b0e8229321c9c393025915bea2d91108abf2e4c5094543aafa30322a0c2e10d82501a151c2bf05460e5a19ec33d1525148e03088c289b717c444844d78cb24d8c88044a58e6a0c8c91d4471850a017a236c01f269101f60938125002e060403e444180c20022203d3910b62095a1e7cfb91b6e09e477e4381864e0942109ce231ad209e47244113a8924fda039d37d091900f601e92670a8200f608986b9042601cc01e81bd01e1098602e91a517f501ce10980a3186e00f410682fd02260d6c1c080730d324b2c209934103820e2c1ca811906721adc3528481088a2ca44fc85d7009e0184238862d166a32ec130894515c50e062438112842700f40b4c04f0259045e2a1896d04022ada089c1170226527a08bc11301e201843e38113007a013c030812d191a2dc41ca838f25960bf41c5842f114e045c1418999180d045e14782bf04262c9c39a832728f5044e01e80b3809e1c92054d3891e1d00f601e949f007a0a2412c80a302d202a4059839124be) (ReplayFast.packedGroup 6 0x21ca8683a30b32299a26fc069011e2fcc079846108ba32d43f58ba1195111c614484de872714bc36090f280d303cc047865100d21abc61540698166023c3288bbf19b6324ca8680f304460e9c1d1853f057232248b68cb3192a0aac238852f17160c4c638806925922a441c988e28ca302cca8683a90746194429f916d08e2262a328cba307520e8c328859913311946059863daa1a13161d483a31315023e0798cad0ca2023c31e84c5188a1abe5d18a64898b2dec6a68223057235644db82ab0a5e321c5e487cb217e1e1c42f9437098a172a31ec08f0ca2021c65687310e3e0ea41d186af188a0ae431386f10c7a20f44c546f1874e0ea41d18ce52936262c02789708d5f03cc6ae808f195a088c11a83a90746088412d845b1a9a0fe41468998811f088c0798cad011e311412d8c150ca208d41d283a907461abc6ae8999051a1bc41cb870508ba3532378c08717de51b2357cc3901e5023e0798651004e32b411183a507460ae41558d59190e14bc5e487cb217e1e1c42f938726d2023a328cbdd01df02cc077461f8a524bba2aec971009e22ca26fc3a707461ae41b44393840a0e9c1d483a314a62a442a08a98869f19149b742c38aca4c6a091d1c50be63d4c45740fd8ca203f207dc68f05022fea04ccd272715023672580d71fe1017649d89ad00ae22e202cc03502de1ac41c9833b069d006614488fd230a3dc4005800f0032017404c8deb1cbe0aac7ec8fa30c3e03540468781215e016480489e71ef2157446740598512461404c805920b63dc472f8deb1fb2035447e801900ba0aac30f808d0f0a1e3c3c080f7058603ec3ed81230622053cab74059851246147b880991cbe37ac7ec80d511fa0064155861f1f46002c35786650d5e03cc6f583910df21bb41b89137029e016492885f32abd026604c82c30a7e137c35784570cce19146ff40998a7e1ae404c913509bd026635c88fd00160a2429f84df013249448de85f307c6224443c861b9e720dc204cc4df05860a247b880990a131dec72580d70f99026635c82891ee20f8c04c80f1164215e41c780db28ed137e1ed82c3051223f400c800b1ee2461415584610de1017602e82c38512322447e800b1d660aac75082c31b1a3dc470f80d5230a142476442c385820b0c9288e9c80bb064c14488fd0032003c0058f71230a14fc1ed86b90c360aac378917f0eee017492891bd0be6486c1f188791122078c78e8c5880bb3dc426f8d77216638f471b8e63120609942ae87c30efa01743bdc3e301b9137e0cb8e0520ca3ebc7c28fff201601a413280d509bd1bc67068e7d20b641ac7d8900701aa01043788f8b04ca204c2ae46f1a4a20b04284461b8d72064c47e800b051214fc3788d1d24a246f42f983e3112221e478e82ab0c363162378c2ab0ef60a247b891850de23f647258f970a6601a496487cd87c63fc2378c2891ee21dec35c81930a7e0f8c07887cd1142438c06e94770de2299a06ec0d501ba39b2450c59d1142221c1d183b917791f363918f1d05a623ca3bdc289230a11846f54777a78e0e343e640599ef21dec01f82c300b21ddc85f90af053214349c248cf87b6410a291c523119d286e90c9140941f1ae48de455d8082157413293848b87170c6044a0784da350247fc2e511fd20f6a86803c84c3010413043c3892e0f0c41e44f79dc209fc6c44415882a327a183c84909ed0436030830727a628dc0868b7c82bf015c172815e93f30c7c84d46aba2260f04006800f1789160e355875e83cb07942c149cfa28a47da0d1c531034526fe29790f48e5b0e94a8841138e5a044a222c1ef08892206059912483931d440e4467f884a50d221cc5f3087106360c688808a9f19fc276854e8943020c2504941808a2e02393c7271f8523ee12a851d0a2a3d3c12744fb89f61362476c94105251c4e12c8f6c862b149418a43b5a24e0ed2388c729204917a612c8c82893f127ca87458383ae49e225bc42f137d11fe23d9022863302cc25b40c1885e0302182d0850885072636688fa802f2e7c00b41638012189a09dc62915f6160c29040db871e0e449ab844101b64eac9c588af039227341559185124218048e58f3909b204ec4d4816282771c5409d41c989124d5c300839107120e3c2f4413b93f2372a06dc38f27560e441c486f101b611fc9ab82b1141e46847b88601135213647af85e881b74eac3ad9357086224841c88389071e1bc41588a0f010e15c4220833909122b240308601140e072438887130bbe18ac20980db154a23b44e792b315a5036e56480db142e23c454b89d114be04ec0fc82db015e1ea40bc8aa881b7036c0fe82071171072656483050392138418c4a0f8be654c41b141c9954a273c569839d0d8a05e40e4431995921ce45078ac90e720c149ad8318941f283c5478c9114a9281e03089d515ba286c54e88f515ae07e43a180db1922104c8848a628de30f8c0308489071e0e4426c89a90de127e67cc8fdb209e401a4f2c02f037a56024edc1c109b127262c98f74915707dc0fc81fb115526ae4d5836a9373013c01e836692eb161c14948e5885e258216bc0b905ad21961478370906f0f6c7e641c789160c72001c1c70bb2000c307c0090bff0af48fd41c78bfe071c15c8292838f17fc004804f0722157c064860f1f8e1c0c15c82bd05663f2c5398eff1c7e)))) (q (q (ReplayFast.packedGroup 6 0x28922fdc74f00c215fc0678689143e17ec3a780612732186410482e50ed918664808b1f27762b8a2fdc689143e515c46445f780c216c600493ed0131162e1f191088aff018404c84f78eb213d6004928886c723fc58040cf9592033c2ca93211592033c1b186b920fd0d8e030836309ee026405c92cb01f212f40278aaf0b1614bc2bf84f50bfa2e9c2d88a3489eb02649fc84f48aff07ec5f0884d0ffe15fa2c5c487159113d61b18061013202e496584bd009e03c471c8413022e14bc2ba84f5109a1ffc557857f809e157c1d844f789ee2c7a2bac52f01f20e8426184f681f303e44da452f948a28ea27bcb5d05ce29021d0cd2316310d8e1c88aaf14260d8c03093ce86c70e4456480cf013240bc2f9858b0afe3bd4a6f94e505420d8a16ec9f3161a4acc5af40cf95920b741d0804f019e14bc2438575025a13da2d8c0f905ce0d1c6a38b5c81f303e44f844f789b216c44f79577285a13da2d8c4d9023e13dcabb89fc8aeb013c0308099132e266c49f899505ce26148a3911908260ef40438d3e8a5f0bf404c40cf890e0e84027894f013202e496589b503ee29040308a3b0986033c2fe8a3517c2047c421914923a228941c4855f245d033e520809901724b2c4da8a3b0986018451e873b2466498414a8a25019e027a1d0ca13074214a647482e9158d0e8604c8009120d0b7616e83a109bf1d3c2ec86268743284c9e783a088530aac53943a187222aba16ec0990be60b745ad8abb147d0b7600180990bf617dca6583390bfa17cc3918391060a40bc25882dd031e471c52242dd89f21ad204cc161072202641d082dd00c2246453d82db148102661d082dd02c202642d88aca8133058416e80610b32002404c43a182c20b7406d875b00c2137c29488e914b225ac562838f03fe4d3c5b189cb00a22b241c48a9324fe1ce45508671026e10a4362817907422afa26fc4df0a530b7403088e90d46284a26fc4df05ba058456493f506c2272c33b8389283e2a8432a91aa89bf058416e875b00c21804344805124fe104c4748471871e0e244e592b315410b7672882dd02c20e4423842dd82c2137c1c782dc89bf0e3c9a0804f127e27cc1c889f50cb204b4332942d04290b7616e89b4898b064c09683bd098911c60c9804f077a11c2262c7150cca0852238c04f025a058410c8471042a1c5499b93e088e3058410c8665168a4cdc83f8a6d0fc2094421dc22514250ef608f896a8753104c13343a78bb24d3417043a380124eb2170c0250bb21d3c745862682c3058452c8aaf05c22b1a17fc00f05fe269a17dc02528dd0586030816084fb00945de90e5052109ee0128473183d09ae3148ace84d3120c5114267801218a2131c36901b60db2112c269044a273412c826304f609fc13289c304ce3a6c01a920110a211541898f7e84cf0ef408c8461148e0e94428426384d208944e682671b5e098c4e1826b1b16118422b8851074a37f2135c259006a48044288455062637f2133c269044a273412c827d04ce270c1358d7d006a48044288455062636aa135c46108ae21441d28daa84d308944e6825904d209fc13291851eed09a611289cd04b209a413391851b5109a64e68259230a37a2112c26b04b227348c2918b04d609a44e189cd07462c14230845705f60e9411243a3939a09ac13489c304b200d490082fb08aa0c4c1124269850209a47b04225844a3fda135c9cd04b236946e3826b138646146dd83a31b96480458284571b860e96322843a874709644e691851b7619541d1846116090e8e12c89cd1b4a371c13589c3230a0bec01a8dbb08aa370c189c16f26d90bee6e586b31ec90bd63238663238a4d52157c2830c3208ca061c5f1263e030a146d555147508fe11f92b91b2109b629787c50fb1088e37785150a2e286c12941ef88b608520f5cbad0af9077601280332b0106167f785551fb905ce012803d052103ce027855a81df14c42959002811f0f547f14069909606144ce402580d20f740478223046a0094077828e804b009439881ef0e3e07741d483a301ea221c004862a816722ac45d82fa811f152c034402580d2152c615802501de32b42958689011e32541118235074e0e8c5c5828f06de053c679402580d20f841118cad185600945568bf2804b30ac01280ef011e32541118235074e0e8c0b7828f06dd009611180ef195a02cc5df86890049023e0478cad01df0f84034408f811e324c62a808f1926336c5f98c4f194e116465a408f81de023c111831304d615c419c8235074e03cc1468a0c81e70ce4111823505224802077c0ef0445023e1118313011d03be0038cb4811f2fcc111826b0ae20ce411a81eb03ba0e9c1488b8b02e6252a034c0690446023c0778c9501e632745c540ef811e088c034855701e614a41d383a3171600fc1368733171e4daa047c08f010e03ba047c2f5011e088c11a80690ae20e9c1d182af0dd20da2157d50d07520e940478c7d00d2088c133855701e614a42b882350d1211c414782af0e662ea45cd860b137e4a5c2ba447180d215c4398871f07520e8c0b18886811f0bd4047896300d215c4398871f08010bd60348571044608d41d483a30522017ca868886811f0ae4398871f00d215c4313863c80d3088c11a808f00d2137c17a8471056e543402f84c485eb0bd4043950d07520e8c4c583a905ea) (q (ReplayFast.packedGroup 6 0x1cc14384d700e60a1c19c808b00c21d64562811b875232ea06fc00d0241022e04c835f01160bf427540d58116026406a82fd06be13aa06ac07301320336030842881170354045819d1525022e06f80d5011601841af80cd097a026408d8135073a058c0fb817902fa2b8c57a8af3258e2bb4362941109c219bc3fe87f503aa4d6c3f681ce82fb037c1af808b00c2033406a811b026a058c0fb84bd00e602642e9824119fa177c0be87ed0fde1fd40ee8b1d07620ce417641dd873a503458f8b13162a1b14271866f10a905f6045809900e609046268295026a0d7c03080cd01aa037c08d816306f62b2a0b1c4bd00e602644f889e113ea27644f989eb0402174c1a5867309c219bc4f4932d0fe904d60458073013204d41208c4d053a2a8209ac0d51525046e06a808b00e6026408d8aa1053a31341208a92823705f41af80df023603540458061019a12f40398099026a278410083b113b21fd41208ce30fda0bcc626413582fa0d7c06f811b026a058a0bec0cd1595058e1af8aae826b05e440a87fd0f461e6208dc07301320ce47aa8a9a81bf0354045806106be033425e804f00e6026449f8997130a25dc4cd839b0ba609040ce8991189a2b2427185e3052a0a744c186c506f61fb43f787f510aa205433783391eaa264a066c0cd01ab022c4e5835f155e0c44027896b067a0d540308ac70e920ec43fc8795026e47ca066c35f013201cc045838d009e018454985d3048206746268cfd1de207ec14a82b30e52033449f89f113c227cc4ef89e9040220043fe87f510921fb420a817d13de27b471a81c9098e4f9486a40cd811602640398a9306be06740fd85d3009e01845638ac912d62abc55f835510021ff44248415246e2b12045c35f09d6022c04c85f300e616641d3857f1351022e03980990872099c209835f03ba058c231860100e602640458b1d04862d5c17089710fed022e1af860108c6058c0ee82670826022c06688df149d0336133841306be058c231855b1975022e059807304b20264160898513c22c044808b1905de0e740bc88d509ba1d0c8ec87d722ae022406a80cd0116046c3b8813501bd0916004925883bb058c1af807301320a748718241046a118c2f9838d19ae0dac4b8926103c600242cc8f4d070e01cc14982b727b61c5444a4163804a02642f98073019e0d8c2d887190e2e1d3c294852f053a058c93090e303c6076c0f48245070e446c1338623057e33fc4f281dd21361a6427d842a84cf14a4133452f8b620d7c3a783968a53166403944d780124792231c09900e610a6004945482c70a0c117816287ff0094a5a42e1848223742f983a705c2163ca6141fb8672033c2ad41f983f207ec1d0c985009e24021cfc02513710676039809906b619f494e82ed03390d8e0398359019d0d7e1b18099072201cc438838906be4d044b58a9315922b2c55086c500c22b1c39d83a10ce20e7c04c80b9243248cc1688abf0bbe08d4271930687430d8c99e809886c70264039838f07220d8c99b836103b6067490d82b328a90d8e039809910e23cfc1afc07306be033a176d0b70482269467e42dd867a2aba0cec4eb071e13ac067819d0eae0b720cec0cf033a0b764b584eb077601cc04c887115922b1454992f123810676067896b139613ac1dd8ac500e6166c01284eb2272076c0ec83910776033c004812d023e275cabb8ee318923b820b1c22d05560672067c073019e058c9d74243922e0b745ab41d3804a082ca3c4163813201cc067848b02c6109421c85990522090412193570be6013c1d3822d001203e47a68015027a24942a586650e2a074c26c80bd2a42125462c41d399320bb427390550e4a420a0b1c073019e16640278266824300545e640cf809e033c27540f992564c12067c38912422b241c7807324fa1d4c39b9241013221c40278ac715262b2c9788ac51542272c33884dd27de2f84302914a80e701cc067804f2641033e0b18073019e1a240e9841306c604841c4852f181a03e41d093b913090d8e039809905fa0e3c817412186c60a540e9841302c60484214839107fe027a214c36303a6104c09083a114560ffe1f184288743033c3448c0d00e6058c65d852e86c7074c2098163024201cc06786890132486421a80b92596533407c852f181a130452741d380e602640e991472641074e039902f01e2026405c92cb019e1a2460681630a5e048415b82b1057a486491981d304de2f442f48a430a7612c44c6857483a730340c74163824201cc04c83bb246e40ba090c073024240bc02780cf0d120dc2090c025019e048404c81632232021c10c914701721a241b692cb0142026c0e989cb215249d44948ac30cd60b962178ac483a7092c1588c4c82c7284c03985288243284c039804f0a5101ce039875b013217cc0308163088201cc3ad858b013101ce2fb8619024215fc06780730bf50486067868916e501ce03082e50e9e02640398363053a0e2c90c83a10e1a293a039c74f163e1b1403093991202081c3a78b1f0e321cdc300868915fa15ac26b8c19220221dc2b8827f0e1e19bc42288410b822c54415881d0c52052c2418413084a01cc4c285d718362c4c21b81d302420ffc231863d8b4a239a172c06127321d3c17289191a5a22f41c5941506c518662bf80cf0d122dcc51d874f148228ac917838b282a) (ReplayFast.packedGroup 6 0x4860d7833900c221d41c5854f07b230b409083a30919153e122887485eb401c3479002852f110431441af8672083c090897080d3105c0344121888204820c6c4f9198d04863aa887510d60ce4314934d23ca189c05285ed035e2e7c0908c8d14de08b43db4121867221ac43a81af10fa01843aa86550c52029420991e51e9a083c1ca93ad2666153c11791f1045a0bd457581f1031a2ec4258829700c21804090809726121b1446c8a9e835f0ce443a941d10d60ce443e87550c4e47945818b71008a21d4149937b072a47c43228629035e0f7440048758672083c435839510ea1d542208629269a3d34ab8887d23ca189c052831d0bda4e7432391f1238a151c02f87ef002229ba43ac339041e3032435c3390b32083c2ca8c0c86974c344ab834b1465217e1f18b2090ab04e487d424580c20912429c4250be22146030800910f1213e508843d142d0b6e16d88db1199212e48e8bf8907b288c6a8911a90630acc919482b8a3a190c1678256895700d48f88395026104ce2558133168a1b3a2e7d1fd0a761d3c2e788c48b6323ec11240a58b6202942cc82b710560d6c14945b1888202942cc8061161e4d542f79455056e06dc0d585b090571104a2a859919a24d5240ec7a5029a087c2fb40a588821654483875500c2189c2f880a507ba017c599881d161e0124271410992d22522052c061088216544839571014a2c3c4c7843a814b11043aa85950c4e17c49e28f4d014a070c92740a5871e1ac4220859509020e543aa86270be24f149a69571120e10b41ee848b099e0d9c052801316e2111c21540a5872a133c052809d131e27dc08490e90855207602280c6902b1aec0dc867d2aad204e0398d808bbb237491644a3965e0e5a0b2c02f02ca2a2a06ec01f11dd023606e808c893f127c2ba836328ca11d425142e985d2106c3a18057069a177494c427184e2099473f432386460cac145430d871a1c1486b891b061a2002281c503043d20060398770861b191c1c6830d001e20623fbc1971d551ace1c687f6815302a47808fd9003e1aca054c02114ca02a23fbc647072a2c1a3f7d0e504a51bd65328f0e8dd7206400782f68baf1bac37a85cf0bad074697281d08dbb4b9436e47eda5ca21aa3f5d2e521891ea697287a883ab4b940ea47e1a5ca214a3ebd2e5109d1f3637c86ed03f5124e759845d1ffd0bc67e08eab030a37047ee937509260bc233ac293051e0e9c33a461d8c3a10d2135c41304d51f2e3e595391e011f2e01680291d4d1f160b782928f87156c6fd47b7a12a269a3d1c20b236e07123ccc073052d1e3e24184468f0b049c0e94783859e163a3bdd2bb15cd1de61cc82548eef05040e9477196de29a23b6c395025915ee564848b0af505de46f870d16820d2c0bb88ac896b12d458c47578c163b8a3a9c4410eaa197c3bc473b8f060b54161473588ea07ea398c3870cc905ae48d8647071a47c20b2c0a702ca05ac19e41bf805e06fc32883188c77042c31d449985e6174c8da8475093207ea16dca09145a0b6c5354725863a07c4606459d8a761ab42ce40cf8fc21be406743d787c605fc3928fc91b723bfca05853107ae4e5c0208fbc8e4b0f8438f83db0e4a3c4c78a92d51e3d1c965329015201a403c29889368e3f37445328d948e23004403e46f1a3aa0a7c378470f83860afa378d0a703e51bbe1ed83e10186017a374c36b0d620e7a360cc3718b11ad60fd86cd09b91ace2989245044d1aa645a86a91d5a114410a46af90c2007c63b46a9916a114c22f8ffa8d4708543478eb08787310c2e44025804a0f0a02cc02500b10436012810c8d3700943db433b804a0cea33bc02521f119c6012897c8cd700944c04651804a259a040c0250101173e01285ce8c5b0094418456f804a15ba311c0250c5900f6012803c894b00942524321804a0c8203ec02500f9186601289ae88ef009423b4605804a21d2205c025081517ee01295668bef0094ac045d7804a2cea2e9c02517d9171e0128c5c8b7300944eb41a9804a06a224fc025093d16c601288ec82070094081404b804a012a0d6c0250359163e01295788aff00945b54575804a543a297c02514ed06be01281ae8a5300942dc44fb804a3862275c02521b5138e01294c089c30094a2d44dd804a318226bc02528c512f601294c688c70094a834429804a1c4220ac0252a310ec601294f087530094a5243a7804a52fa1cec0252a010e660129448808f00940234387804a1aa21bdc02524750d8e012928e86bf00941cc40e7804a039a1aac025199d0cf601292be85e7009491242ef804a482a176c02521210b860128b7c853b00945e04267804a2e52121c0251779080e012888e8403009434d41fb804a1cd20f9c02503e507be175841b0dcd07761ee8fba839f1bec2b3419d88ba07ba0bece811d523ac46bf80ef0b8d058e0128081055104d68cc92328243424c4c4411b804a434a06ac98500ae28aa067c025226e1bb43f04099840607dc4f7407386be01cc557408b801a005407c40738132022c03980cf0482438c09a86e8819f022c03985990242033c1af808b02c61d6406a8971158a022c030811a82c70264045806109ae04d603985990115048604c808b0242438c19c80730566058c3ac813524b1058e04c808b0be60ce4039927f087204d62098cbb1589048604c808b00c2))) (q (ReplayFast.packedGroup 6 0xce412c8dc1003a05540fa82931e0e0a6c7e88d4f0f721df41ed93611fb90a6e19c8d1903eb152c0e741e187aa3f720e7cfd1023243f42308ff308ae256c7f5414da1c246d42064147a8320c720a2d2652581048e0968b471001043e096880081f301cc781404b83c2076486880490536012c091841501f229fc2b383df021e1cba07cc049024648440f081d9082a4ffc07c814d039e012c14d90d103d208d40a2810f028e1cbc29e879107ad051e4008571028e07d20a2c049024607840ec841501f205340e790d1053607a411a81450f4a1504400857103eb02cc5648f2b168e138c3a08c2503ea1fe443f90f712c907d644b912c828b0124091921127fe43441eb412381f205340e7804b21a20a6c400804903d20764188814506520b3412c82850482048c45b81f513162b2408f83bb07220e3c4ea8c0b13a10b360a2814b01f205340e7804b05364344ab48b6d1661073e024856500c216649288255029613dc246414d8b2a01242b2859b04aa0ca424393dd0aca012412a81450096434414d81e903b2073c0a6841e839f22dc817414d89620f846ea41478a820f5a091cdb91f663bfc3698fca80970f8429d90d10536200407c804903d207640f0804b0296051c90893ff082a166460e85670c8a0f5c3d2854109c60d02025c53b21a203e402481e903b20784025921127fe105460e864302460bbc10083e3091a29fc3a881cf07ad048e86881d90092012c90881e1082a17f4166853b03d2307428f80f9029a043c12c93ff05360f8c53f834100120f5c8a08d3b0e3e1e6c40d945d10b1012e0a2804b05ee14ec35683290536434416a812323790b5612080510681012e196804b0d4e1f34332404b865a07ec2b2853b0d92012a14dd44f21a20f8409ec073244103e62d990d10aca173414281e103b2050430281e90a76307409e80f90bfa19142cc804f0b360f5c3d5917f09122004567902b07c20f8c80740f98b6643442b285cd050a07840ec81410c0a07a429d8c1d0c8a166409e804f009203e416a83d7110200cc24483e325e20a6a2d9d0d10aca173414281e103b205043028599009e059c1ed848907c60f8498f8f668acf49d494d43d784b200241eb4541a2721c6c4a244e3a8ee2d1c1758f2a896f00b45a94029805600a466a447f8fee391221dc2df07650d4633787ea836f2b1c557854114b106b63f78224835701e4078413b80f20f84434862880f301e41f0856700f20f8450982b714e50276606892f063901e603c809d043600cc40c803d07c204ec20981ab044a273c28a83c0835701e40198819007a284a0c7c0730ba904ee03c8033103200f48c280c907c20f541ee80730ae502760d592d9035601e401984b1013a206401e804f00c20ce43668391112a026c09d9429031e295c20f418f9332213a09dc07907ba00cc40c803d0722018419c83d5138204ec0c741ab813a01e4019881903561b3415e8f81131a110c36c866a83570f740d58033103201e401e9185009e0ce41f083d514fe4b8c1e08515035a08944e78219128606d649e8d6a835b01840648cef035a28d44bd41ad85c2086491741ab814601e204ec033103201e401e804f013a121c1b883dd032a070c1c884b6813b0f74019881900f200f48c283e107aa02741ca84d1188e06d204ec07901460f5403c8033103200f484683e10a2a02748c284d5036904ee019881900f200f48c2806107c2454c6cf409d9472139c112820d139d01e615b8033013a0024053839500f20f8421d828f035a18bc40c83d5211a0f7428a85170a3204ec0de81ab036e0ac41a8848d0d121b2a1a8c35906aa0bb406282c107ea09ac69485b2813b01e41f0843b0c5e004400a807700ea0d543bd809d00660edc40e409d87c210ec03c807700ea0d543bd81d90c5e541404e407987c210ec0d6862f06a201dc03a835500f24064a82833d013b138c10f407980f601e403b801500220f841478033103242341ee92e70fe21454135825705822eec391898d013a34dc8438c470b650d46019800908d20f8421d862f07aa0f7424084830c5211fca8289a113160d4223fc0a7071e0daa0d6c62f087600cc1f0854b214a06b49cd807b013a11fc2fa41ada736005403b807b00ea1124a4881ad06aa1bf2317c43b00660f842a584870c5e11ec24486a88ef70cf437ed01929751aa62fa81c3203252ec053462f806618bc053807700ea0d5437e8cff0a9610ec40c83e1211a0f7423d83a30a32065422489ab13161aa2317c3e10876152c12c803310320f541ca81bd091242341ee92e70a2a0654955862f1342262c65e87151b9608547f28f11200e401400e8c728e032ae44b7954f15a918be0db81ab051e0bb41c78f888bef1adc453443b887600cc31783b7071e17da317c3e107ba4b9c314908d0a2a00cc21d85f5067220641ea862f037a06ac0db87010ef608942fd931f04d640bc65e462f806610ec2fb81711bca087a2fac1c30bee13f41db892c88770f8484685150c5e10ea0dac0c900c217d40da4835aa9e2b02365cd2925e21b2a3f0c8350fc1225699c837091234d0c447c145117d21e615e8c36890b121422446838a621a0a43bc4d51e9a421a187c30f1821037e06f8b8690eb4bcca9b423f84f208fa400c0731d49189e12882248a9f009c010802d1acd06be06b853118064e5c3dc8005123d) (q (ReplayFast.packedGroup 6 0x1cc28044318c0e1b72205c21912090ed61d583b487bf4c8c2c743d78672150a1c1c74d0d49079e27081e684e309c48a642bb99ba0aea1afc1e90d350d3e017865085f3076423b40698f2e01a417c41cd8a3e191ca9a419b8eb2018427a415d908a210c3ca914902ba07340cd42cf939604b4167434580e61d6caa1434187ba001a194c3e102d3183c03983dd000e18a40d583290a960a4c0b44329891206ac30783dd0c5201cc00381330a9629cc14988c9257601e40bf83bb181906ae1ee81aa82670f7409942f780e60c743f48cf885bb17e465c413380860f8403c83d50902121c16e8d2f05e232e44e0916b0e521c6c2be854710321bac006852f24b6136409942f180c2454a16ec043090e04ec97842d591f22bbc20d8af0859f0ef440042cd80c230d433842cb85ba25aa12ecf111fb6500453241b384060ab20bccc111fad027e01b809f072a06cc332817903820e3c09380730f8506ce01a809f071e05e40d9803700e648842cd81270abd06ce01b8073024e00d41498a730abe502a0bcc02f006a027c0d981c1034e0e3c093800d006e01cc48582bf02f2097424086b905960d9c1668225133d0b2e01a800b06b60a3c165835e84bb00d401b8073013e049c0958395095209646ee4179857e0e2c1ca8a6f0b7631f428f8c13095a05320b4ca732575027e97c812d0912272c04f812d009e0e341c88073023205a42588ac5155e23a4550874b02f241f20b4c9cb006a00dc0b4825908d6204a0b4c037006a01cc04f812d0722122c5b99220813f027c0b48008813f4be4039802f04ba00d415f8295025a013c167843125e2027c00342cf825a00dc01a825d09b200bc16782bf00160e5c53084a3289a0e0c16a926f06ba54d438c86810cca15344e487ee85ab093c12b82930a3a2722167c28b10ae1fa4409409f88260e2499983e314e6027a166c325059607ca14dc6b9120d040e39094eb02060cca144c5812ac909be2a78b611b2e006c71341f58be617bc2f893350fcd07860398db8839f52ec0f94185890612041b8410da1c21e9c3d641019122506207ec139145d02e610c914701e229fc9718c810f3e1c6419982ec80e317cc2f8917280d704044114059821a02e4205404380e6001a009c0bd271d001e02c8259000e004c1f089fa8027001c035801300b21f14665400780d6073c13b81ff00860f6c00340438a963f440e7806b03fe3fcc13b8fc100b237047ee8071050a3d6c021883d1f6d01c60e7806b03fe3fcc2a58fd11b8209dc7e0805904b23fbc0c2868f0e6501ae755805900d607d47e0406b9d56073c009805904b201ac78380710d563f9c07e8ff30c8a1ac432d8c5f1fe23914166868281fb01ac7838dc1003a016412c81cf086e328c29a8bff0f621ecc3b1876707c23fbc1ea8fdd05aa03f435740719d563f4403884611fe501c65f7801280d70164144826e802701ac2a5801321f901ae02c806b00e20a4a035c01321fa01ac7f986b1039e04162a3870a81fb3b549bb8c1112ba18d4319868d267e178c3f0406b80263aac22f8fec80273fb402c81cf03c2004c3e28293051e041407e8ff31f6e18e416a83d500d5004e0f08fef039e004c0ff8ff304ee3f04347857a84ef00d418941ff821607fa0f0c1cf02163fb403881e11fe607fe32284aa83c30f84035c45b1fa101660e7805907c23f440358fed08b60782035c1cf00d618ec02c807187c24b12035c05907c23f440e78eab21fa11845d08ff280b301640358d9f07aa27ea035c0591fde0f54009405980b23fbc0e78dc100d607fc1d2807105023f020ffceab1fe64614763407180b201ac0e783a50a920bc4234936705ed01ae7558fef1e0e14ac6cf8dc11fba010400e81cf086e328c43085730d5e1ec43dc87b303fe04740a887630efa1d9c3b0881f015601c403587a880b33fbc0e78dc1059e3c1c6cf801f04ee3f0402c8fd107aa3f7414d868f1da909de1678f071b3e09dc01b89e285ab37047f78f0710c21ecc3b387b90efa1ec43b1852b003e367c0e7843719463f740c2857317f630444ae87af103e1a2c34685e70b4a16a43f642cf839e00d418992011f820b3c003cff3006a3fbc0e783d51fa2116c0038fec859f48047f98fef0a4e00d40e78dc11fba430c234849123510a6e7f985471d8509de18981ce83c330147f941cf9fd6073c7f98dcf03c2073c1fc8da683c3073c14d82771fde3fcc78385351b823f0402c889f1fa21ecc3b380fb03c109de7f581cf1fe60f8413b429b839e3fcc7f5854b04ef11547e8426f9fde152c00941cf9fd6073c1378eab08ae152c7e8426fa3fe09bc0098fee839f0a6c7f581cf04df0f843568fd1089e45fc7f641cf9b823c1c00f826f1f823fbc02c8fd10a8e0f547ee81cf226a3edc1148ed504ee1aba14dcfeb02563aac229829a84ef0d143df41cf9b82007c3448ed482d70e44332412b82de041609683951895016613b8a651e0d004e2b883e51fa2073c755803500263fcc22d84551fda3fac189800788e6042c223849b281e2e247db8ff30ae23f040038f5b291a02fc1d490c7025615f4264848c802700d4900834f0a9205ac16a833b1fd6016400a8013020e04144d3844f05224e447f68329072a2ddc37b812d02da0b3a194c6690cca190c2409515070d0b56098812f072a3ce2166c11908fe0a6e5f78fec83eb) (ReplayFast.packedGroup 6 0xc9c16f84bd050e16141b883e30011079621a81e485bf17f4244843505bd0bde0278b0e827b0bdc29e853f02790bde1c883e30b22164c2c68c0d009e40bc60684890b1a013c25542dfa05e12a2025c5650b321734435804a84033bd410042d5a1ae15e2169d10304550b4692d87cc859b039c07842c9809a46b211dc04d04750af62ab861e85733a0413c8eb0842b1cac084821485671f6c1e742af843a44e214fc419223909ce26c89a91b8907ae26289ca83d3036c1a6896a83cb2b3c02141d38a9252020dbc9cb03f206da0d3c1a7071e04220d3c487071e1ae4677868909b23b846c4850710b6217440487bb034e3a348c281811d8a4ff477141a7803e20ec757415d823e05720c7ca891b8d05fe356917e80130f84039818f0012438432287708013122c2448073000e063c02783db07c205bc0b381a7001205fc0cf80db0955069e28c851f0a3a073443a840c833f287c21985991146466c19f82d4831f01cc241848b07c2063c8d493810819063e039848b07c24e04870417f829e01cc026834f02de3ef47dd8db91f9205fc8b14183964216542cc83db0dde508c5e3818321ba07a43ad860d06dd060e2cc8d25018506060018008828b42dc14f85dc821f0b4446082d2820301841ba40c1981a063a001c00300c21c0c4af40038bfe0ae400180611066067c060810f02023314418818112f20a4c0c18a73088d03064bc80c1028a0f920c1c4130fbd043e001818112f2170483f91bf07120e3c15c82cd14e60af492e8ede8203000c0c089790566013c06485c10a8a0a4c933842f07b204042348481021e533417e8a730cae13644d48ac903060d2c4a986591d3d043e0c09267020212044bc83d9085e1514149819f00c2000c41985ad021e09440a58c6b0c221a140e9875f03ca447c0d341d3871220ba087c181020212044bc85450526013c5728d5103a60e3c0848343021d074e933842f000625e40c083d9020215141498ae50fd23544030819f106616b42408469009e0324444875f03064e0c0e981c10e5d074eab0873482030604933842f082625e42a2829300c2000c5e58833009e04040e9825115ca123483f82f683a70604027883103d61232080c1010302499c21789790a8a0a4c03080031066013c15e8879195e12342be81f11062288c12980b704ce16e497f842a834f094c13383968203060493383d9085e013c080848c828b086c0a2419f884e499a0c3ca731999060e8188ddb2036441c80941818356242a0b1c1cd0ee5051e157800b1801050e4c69512827f0bac00341279c2239342308e40824b09642d840e780f20f9205fcd1b04fe09cc6d04081828e303203ec441014a18a2026c07d009a013c0048080812f01e402f4081837a0afa03ec125024e082c03e81a70de101f60e0838b024e0e5403e83c10a2e1c44154407d8716082c0408c1300f902061c580730416020428f807c81030e2c63e812504161034796844b028602044d8407d82ce058a026c1c1024a01348c292072656480409382330a3205bc1c7838b150e01f48e182ab1b62025c11283950912082c02780e700be02fc44388cb140a551204bc04f143e21f42428887081901f6093804d04661454092820b0b9a477c0d381f2809b05bc1c7848b024a049c244804f072a013427182350306059c09f819f15f2025c0c388f1156e297c91c848305be2b4c3378cf50866091c3bb8181253e01f405f807f159a2edc35e86c30d8a2b645548d2b060255320c3c489009e074c59f818683a708240c3d239276d025e2448395033e2be40268167027e138c11a8125024e013c56e8abd012e02fc0c381d3048e261a0cfc125024e1224105804f01ce02fc5a0807316ae1b9c58e418389c6067c164804d072a199472c81832472407c6f090371caa17847e5419f872a2af41ca848915ba0e541648187009e32fc65d4187809a059c09f8395024a049c244804f017e0ea40c38bc7033e10f43ce84b3124d0b262718235072a04940938489009e13d412082470eee02fc1648add07be025e04b8ad111ea298c34b91e68593013c27184f5048e4a7c093877700fe019403e8e59009a0e543328183023212240c9830f08760f7c1649239062e3ca4104820712110b260928127048e1ddc05f8241059248e4123929f00ca060c08c8193062e053c25f8467040e0e8218bc5c1062d0b2602782c911d6296c16f91ee862f0c5c5ef42c9841208d408c804f0972234c91c84bf282a44042338841004e1f3c8ca82c88877013c092812709ea138c1238777017e090411a8395091223c45648acd156e297c57c941b0f9e1fd421d430f8cca060c12c814f2472230c7328e7b1af239a4020852509ee0f748d1830e89ef4dac73044f589c60e543328489009e22cc2198987097339640e0923913b9013624184e302ce0494093804d0972475a271c183052112e605f878489574bc400341838b321224027816707c60f6c09f838f0306262c254cacf000d060e0928127041602fc073413f827e060a248cee5234a25721efc74b166d00b6010802d1b25044e08983de839b14640e640c38b32030a23fc53121e511de3a08a0288d7008450340fb8a4e03ea0f2c1e303c9037601680dc874701841d141f983ee07e217fc01505fd0be60f482f880e3018403844578d721f1a223c0732a85074625c81d0886f))))) (q (q (q (ReplayFast.packedGroup 6 0xf74155839729924bcc2154017808e0b94076842f00c2005c09a8b3909c104d628f85170a3630dc17283dd28ca304c0a440a185ca03b40f18396802f147c0238c3705ca000c217804f026a0a9465582bf0716464400b924300e625ac2738dc51d5e05547e240178142011c0018135054a0afc1168c37195606241f79345092a045400b4189808e147c09a82a50daa30dc655804f00060afc8c882e5085e018407684e10ebe16d41c3814d87ba23dc21541358a3e145c28d8003008e30dc17280ed07ba013c09a82bf072e08340e291f102d6538c0a4c073029904d628f8517014214dc17280ed085e01842db82a7256e07ec3af82ab28f9028628b8003008e0b94076842f082602848b6944d057e0bf41c582a70b7a4adc3cc8111a49e4b7a050c517008e0b94076800303c651341198397001e002c28f85170a36011c61b8caf054a32ac09a92f70615011e17280ed085e013c07480eb01460e5c15881490a2e147c36a8f4f0e5a49d402383af09ce02840888189063a04047e241898222052428f80eb01d20b9405180ed072e0ac428b8f4f0daa1cb493a8047075e0adc149859b06dd044612380a185ca028c0768397056203a407581490a3e145c7a786d50e5a49d4023809b014242a41d8837f0312269a023c0ed05ca0e5c21784d5037606443118111008e4d0a0a4c2b101da0b940518397085e092c26a81bb03220ec40a4911b084e20a2125c2b101da0b940518397075e0ea2123c0ed009e1ba20c4c2e5014610bc076839705620ebc27382b701d2013c075809b0142021c209806121520c841d8818913ee05d4a2f8a290496091c37f868906721ae40da83091db90ebe0c88d2b0762052424a43a981460b94076842f08260e86273879886f3166c338436f85ca028c21784e701da0db602786a0869f303402782ce869b0c74394939d0ad20f5a1a5c04f085e12321a1c3f107e6145c1e842e5885e0b940768413072a272c2608798862f0aac187c0731f7636e47e48b671f1905260a4888e83cf079c57443018f3a2b12170c12d09e22002076c0ed071e504c180804f03d503b61dc8219062e03b405a8caf186e0b8488c830f0602000c0308391142600f461d84d72306502218bc301009e03a41c892cb03d50c3e1f1822504b20c0410c842f009e0c3c640941314e61c6438b82b7195e30dc076911908160ccc2fd8d250a360e3c6a99087295d0c3e2178317061e0e44694431787c60894027825906020db4193821907ba10bc61b911907322ccc2fd8a15071e0c5c0398bda862f134436c84d8861f028c1f1842f0722136415b81b486030f8c10c842f227e4d04180822508160e3c15b8391135213640da4301a682284a17bc00900790b9ea16896a85bf19bc28542dd9c6209e473c42c385ce48a2151c09b016a445c15141e3841a4b2c05181e303890ab68188fc50c1640ca05fc0bf26750a166dc8c7f1f7508ee1b8805e842b08ec95741cb875e1fe443f8744836f15f491e85d2833f027c84a417f809a0d3a0bdd2e3228a18120b5c09f26d9058e02687a281fb0dd40308a6681e7037411540d5825a0852048c0050121033e2d384e48173178c0bd402980523a12059cb210e7500261f186ad0a7600242c480b3019e0ce407991350171033e059804f12d600242cc807307c61ab432a8571019e11ec0b5866511ca0e543f984b1139607e408f80fd00aa238423240cf8d5a05ac059804f001216640d983db0d5a14ec32a8571022e033c58e8b1909de1a5465c82dd11061ca4322884909e603542e8848d1402132c16740d589622c6469193270969033e059804f022e00242cc81b300e60f6c356853b0caa15c41da80550ffa2b845ab884905ba02ec74c8647019e4b2c0e540cfa5ba115c16740b3801216640d980730d5a19542b880cf01aa1bec059919b0d2a22143ff87a121fe449c48940b380e611ec244839512d6272c059811f01fa015458d8aff162903f60398b5b169603f458e40d58d5a05aa067c0cf06720eec004859925e206ca067c6ad0ab60ce40d986ad0a7612240b1819e80130f8c356817f01aa033c0048c0c819f1bec35680cf01aa175c1f083e30a760a1402f9293226a46847a987730e39035637d86ad0a76035403081b681ab1bec06783e107c61ab429d85d701aa0a1402f9293226a2c8416142858d5a14ec0dbc59d26be15843e640d5819e07840db817f07c61ab432a8571001201cc08b81f101aa015456441f180e6245c02a8900836f05fc37d80cf07c61ab42b8847b091223940ca839512d6303406089cb03c2047c02b81ec819f04ac03983e107c61ab406785cf0c8a2fbc3b841b380e60f8c003417b8e82185a054c565027a06040d982850b3209641ca86db0ae23e04258838d02f6095ca61859f00e62b244e58a59158e2abc05481b703f2179430992471b2506de4e58aa111622aba0bdc0730aca06cc1238729050a166412c817b072a15c40db8407000e454ca0584890ab506de20981b683670e54928801103e201842ec8b0f1222217c0d941f187c2494402491a102f604f41ca91bd091607c41c692ff21ae0de20bdc28724a2002c47e801102f606041ca82ad00c22c3c0d942ad850e283c09ec3950a2e14e429f813d050e0b7c9288011055a0bdc09e8287072249da16fc13d050e0e4428c85170b0a1634335837106d2) (ReplayFast.packedGroup 6 0x3c2c6e28ffd12663f7a076c599052103ae7de8fc729123eea074cfe3078a3d8a064c181053502de116822f0482051205ac18123ca0a5c2128181085615dc2f987170e9e063426c92350b7a486c02280b505061c3a05ac807152a1eb413f842b00c218040c085230e1e088c04940a18e3211d42ba4085810a028412d825f1b750286042825b04be08d48cf8d48810b31ec11a889d18f609947888c7b046a11841384081856e003a02cc0030085011e039953e802f01cc57186e715dd003e078800387c6005c0018059001e1ca4390871905ca03b433e8047044a0a94aab404781da003c33e8059009e0c7421788a8802f000c02c80ed009e0dc41a7400380b2005c00787290e421c6407683dd009e083405192cb05fa32bc61b80b5016e163c0238003033e0e2c25280810e5d000e02c800f01da013c001942f0cd5000e027820d00b20bf400787190e42028c61b858f01da0f5c96580b7016a32bc001801707ba021404f872e810b08cc6ec851903822ee40a44059801e1c8438c842f009e011c01e817304fa016410680a325960bf461b80b705da545caae405980b2003c3908719008e00f413e800302e608bc325832b085214dc9d2405980060adc001800f0e420b9407686c0808f000c00787290e421c64172838708c5000e00787290e4203b402780030cea19c2001c00f0e521c8402c838705ca03b4001804f001e0164320804714e6018450c842f0caa195c3368413181a2b242d590b10a16220c4d983071459000e00b800f0e521c8438c80ed00060f742178413041a028c96582fd195e30dc15f80b5016e163c1c58c7d0552089409a81c1007637641bd867d065d016600780ed085e104c02780590cfa0e7c18e8a7315cd0166076804f085e000c1ee854d082601841b885e91999005e076842f0826013c02c808507c6005c1498186802f0adc00b408580b2003c32487290e421c6417280ed009e19ac1b8846323fa19d202cc00f002e03a4075867b0c9213ea00bc00f0e520b94076801705fa0a9200bc00f08ea0d2c1f18017186e32bc00787210e320b94076867d073e446c02c82910ce2545c1338c5880b3005c1f180ed001e19f41cf8719036e013c18e80ed07ba0404781401785ca005c00740478e521c8434f8371230619d200bc7290e421cc2007c2e50006011c04292cb05fa02d400780a122b2011c00b800f186e000c04292cb016a0bf405082e5085e133c5a28c130d9e06e4257400f85ca10bc00b804f001e332c26783dd00e650c2007c047195e005c042800f00b21c5c172842f00c203b43af84810326000c1ee804f029a331c51183330595016600780852596064c0238caf01da000c1ee804f088a016406480fd0e4a05360398fcb1f7e3eec7e48e3f0a5a1a1a07ec00f0dc903260238caf001e0164199808505fa083461b80ed00060f7402780c9073a4e44176841504b247744e9897100e60a1202cc085001e08341c5805921ae31ac1f186bb0695003e007814d03f6021407680fd007a0bf400b83dd009e01840c28ccb06ea04320a6c0ed01fa1adc33540fd801e021496580b5008e0bf400182e501da10bc03080a10b060bbc0a640a18a2e1524537400f808e30dc65780850cee0bf4172806127464c0433487230e3602140238c37195e19dc17e820d01da000c030839f007a1e0c19b838b26021c6c1b982bf0466003c2754085802e0b9421784d8802f011c0278017010a01cc07e812d05ca03b421784130142490c1d040fd800630dc65782e501da0f74217804f00c2083496582fd0cee071405a8a6f02d610342a48c6f05f5021600b8085259602d40dc408581fa06240c881bb010a078c07682e5072e109c1a184812ab1078e00180ed07ba013c3358c0d062e01cc5024085802e02140dc41bb81fa062402382e501da000c1ee82bf14c20a8c2a685bb0b220b94076842f00c21d7c213856e8323000c1ee85930d31062607e8017008e0b940768003085e018429d8549057e298415183970b7633840c48293051e160c0dd911e8313011c00180fd0a920afc07682e509460a8c53085bb0a76013c030818906e20d9c1d389a3080a30fa0c4c00305ca03b42518caf009e01845398725143233bc15640fd831203f428e814d85ca19a207ec14d19c202140c4851d002e011c61b8caf05ca03b4217806101fa14dc01e819105524f3424a86d7223e31644ba875e81fb053467080850312005c17280ed085e018407e839f0cd6091c12682a90dae078a123c0ed0312053404280fd0cd60e7c28e8047195e0b5c19b838518ca0ffa07ec51d01da0f740278247063a092c16b80fd1bf5092e1ee80ed009e0b942b4824b054b498c1cb424b863a093c97f80fd1e05091e00b8047195e54dc19a824d06fa0aa20a6c1890a3a011c00182bf01da0b941cb814d1a56125400b8caf0cd20644119800d0373109c1fa4191807a18fa0a6c189008e000c15f801705ca10bc02783f7001a25fc119819109ce091c01e8c3705ca03b42c3814d03723162123c0ed085e0db20c8c2e5154e062600b8047186e0b94076852103121914a718ce10da1062600b8047195e0b940768003085e013c030812d03120afc2518a61054616ec0c8839f0cd60cdc0f1c5f707fe06ee20285c68323011c65780ed07ba013c1998dd512e20de418e4189809e04b461b82e501da)) (q (ReplayFast.packedGroup 6 0x352079c2b7001e0ac403981650db6176c12c80d5830201ee3e5807500f62994a29938880f71f2c78081231f1d01d637a8fd8801f01cc007406584be01dc03a81ab00ca13542e28410801f003c509406584be01dc0d5887700a9013e06a8f10801f003c15b804f00ca2fbc788406582ca0adc0278e81056205ec032807b04be03562308f0080f73c3411281811e1e01d403b807b024a03cc78283250fba0cf487583b717f2001c1aa824c80cb0adc027865502ca3a041588ef7001e05ec0328d9317d60352032c1811e1e169c9288d1d24220b0477e83110fb61f743e487d905323c140328c8f08b2125c784404f80f2013a079c225024a0c4418f82b2809f05ec15b8165001e2fbc90a8181102e1eb43e58bab04f22de407987b10f7203dc404804f01ab09c432684611a91013e98e9211062245d47538fdb08c21f6c7da400f80f20adc0c08165009e05cc00786b90d6e03540ae8397131a0534221400f82e6013c0b28079056e0574007813d072e00cc0f58231033a06d20f5c181067209943a881eb15cd09964c68709029b1b341b1842a827b003c02782b7030203561c88a13017e06d40a6875c801f05cc02782b7056205740bd8181027a0e441339251001e036c13280d4801f0f8c0ca93e1001d099e90c952f07c6065401e42659ebe547c4d4413d83020e5c1b4837100663e045b68893027a523a0b9c04f02ca01e4158815d02e610ac3c784832ab105ce1c4838d009e059403c82b706e21ae403e8de5030226a40da8a19021243843ab8b8c8007000c0b94177800605da12fc00327bd07c600181f080d3000c03441658006059212dc0030519093600185028497000c16d4247800609aa121c00306910176001805c8477000c44d422f80061e4a111c0030c59087e00184088437000c4a041ed800607b210cc00325e1083600191b083ef000c5a041eb80064aea0f2c0030e19078e00194c483bf000ca1341c1800649b20ddc003205d034600180d08357000c967418980064f520bdc003161d05760018cfe814f000c05341158006087a07ac003118d03c600188d681cf000c48640bb8006244a051c003122d0286001890e8133000c4744061800622e202cc00312290156001843480a3000c48c404f8d62013c1c683890c35013e00186b102ca01e41588cff161e4f1c332803307221bb437c8d1f009e486444387ef0af21ca40508770809f00cc244803d80060792007c4ab0007000c07880a300a2060419c8059009e018405d800f01ce00f417b865502ba05ec04c807313962d5462f8115023e1ac42468b57079603d427780550c1204b4759417b82ba02ec027896c82bb014407382f7007a003c04380bb06720164027806118be0454358848d07964ad45d38ae103ee2874260815c82470b4c82340e780a2013c07a83710246003c0288a130d72089469280e68247003c15880bb00b2018490c915281eb000c10c9249031202ee05d800312c2014407a8bef0079045600183e481eb02ec1c88051009e379205dc04f0103121c0f540518102014402c800300c244a405d91528103020402780f50abe51f42ad40f580e606ac91040a9824610f4170409b872a0b3a028c081090e086c0e0800302f6003c03c81bb22e2026c94389550526002497180a3077645140288323139232ac054839680a3086c0e0800302f6003c03c80f503764a1c97d8293001215948b88a7f0136028c1dd91450f6e0ccc17f8115072e1d4409e86c90f5a01440fd41c59a96089a0e0c1bb0436000c97191451a4a15fc00182cc8377121c8df88570516013c06041ad8cca04ce3588132834f1d540ef419b83024d520bac0350429050e30487b50f6643ac3b385c2818f143460440a58c020e441c7812d034d00ce0638391014a16641ca874f00c200cc5878beb03363cec2ca84890fde08ea019c0a50e9e06042c580330de61d3c1ca80a5071a0ac40c0858d028617b41bb41438302050c03d916107e9050e5f5806119fe4dfc2688b0f048606042df814300e61eb20a1c59924a20184324843f05e6340c2f8861d008616548d88b4f06921c3416a82d9129902961c880a4818f1c1401940a5814a06049d6874f006612c403081810c4209ac3cc40a580f206043a791e5072a018458780a503023d340d640a587220604019829700c2021c258874f23ca1884209842d014a0e5458780c7142e3d343f7805f06e20ce41aa81750ac500ce0a18033056e4eba0a1c0330b3206ec3a7818100c2050c15b86ed072a544c14b8b0f02ca349c1ec8655067206049588599139650e40be8f4b06b20ef20a1c0330b3206040a1403380c20604019839519fe2c3c1c881c1038a44147c087650e4e15e20e2c061072a2c3c0e0839100660604359800903760712019c06103020e5458781c100be00cc40c87e283831d3c0c081e30dda07043f741e383021f8a0e2d34d0af1070600491e48377060405287532aa6110a0dcc34723c506de0a082c8833f196416f419183024d320c6c2dd1aed039e00180e683130bc402c41878f6a43ac3dc88090c1245d423f8f8e830b18241f4417380e62d5c4898a7d2365009e013863c82d7060415f416380120a5a0a3c283028d05363708aca829306043154145809a4bb2075ce3f1f76009c07541019ffa3f546e28021020104d60b1812082033f7ca448fd481fb) (q (ReplayFast.packedGroup 6 0x1a456440a982c6104c0234069872201a204ec03d0e9a1c24505838280d3011c034841301ea0862034c38d00e6122c1ca8115025a120401e874d0152550c00383dd07c6089408687ad21c230f4034809d0afa126c08940a98826011410c409daa8608bc8dc8ad91552274405d8ad312da1b1c02b815a80d301cc2458181007a110c1ff811b09620274054403d80120e4401e86b1052629cc034865d0cbe0e543768387061a46642458109069a200201ec54b007901a61ca848b025900f632f812f046619741ca874d061a1bb401e812d211e0d94148835d00d23d2a01ec65f025e1bb411981190e0a197434e87cd05a2466435893cd228601cc01e877108fa53ba097c69d05a21f34376800d0e0a19743f3812f090253ba097c705007201cc01a87708233197432f91c5040206040d3410b89c2079a061c717018500be0c0802e820b0604675410383021daa07ec181220903e60c0938a81eb0604274401983020062079c1d906bd03a60c08b2081c706047a640dd830255c206ac181252503460c08f1c819f0e6441540c581a21982061c7230205030639c81d081670604123409f86720604314841307ba485412e809f15921964468409f8462118415c404f80e60f8419c804d001212248708c3d07c6087c90a800701ae070c0934017809e005a031c41b00c6038a049c41b27d5021604f812e80f7060431b4077867e072a038c1810e7900c6212803080db1ae4358875c80d346641c34049830255c44838626808b0604ab9403b852e00ec1f08009030200bc07c403b87c2017c23d83db0302120c2c685810b3212040188043007643b45ec92f30bda18ac3ad82428077010c0c08251252601a2018c0490276136c241803b00be0ce4018803b852e0f6c0614031852e04ec429818124b2012424480450cfe017c004803b11fa00c49818b210af2288c21584b100e21eb201dc073052e0f6c9f3813b00be01240b8800910a6060492c8489008a19fc2f883cd001e00ec207806d1a8a48bc4d4804b010a3e1a036c58d10a6060433f84cf07da01b414440718496326c76d809301e901b61b483030635012e57e843d16ae19645ac40498302060c14b4045830218a4017c59900f64ef41f0805f00920114590802e808b0f84036804910d6166402f85810012010c03b804b0e321d3c0599193008a01c40398a0500a1012e2cc806d0b0216341f0805f00ee01ec02480c107b6012c0858499093d012e0258380818321ac2ca859907c204640048571091a1d64108896b018246040f68057162d01262cc83e100be160403680490eb20312024c06d0b320f8402f85810092031697f910904a501261f0806d0b321bbc02f807b07b616042ca81190ae2010c39b87190e3602cc0058049025211e44b581e5142605dc0af81ec8167094c12a809f25ea00543db408782f6494203dc06d23e900be01785650b3206c40d2804b0ef20cf41cc87b680ef17cc5b8825280e3012c0d4406d87c205bc02f816d009a027c2b28599211e04c414e821504a60314038821b016501960d686db0a960f848ff86550e0a01b403d8077026601944e580870c12172443387bb1245021e0438e03032e362a043c0d7035e09d41c881f903e101de03d8087035a1c140c091ff1c0a363403b84531bfd021e06b809880f7152c03691ff00f242241ea83e1030251d403d8e631cf235dc0c68c8b038901ee0c0854b00f20f84a3a806d035a1c1436d83d523fe033c0438e751ae608dc03d40cfa11238546b28e1d04f231ca043c1810a9601e41f0947500da06b436d845300ee39c46b8827900f7050c430407782660412036c1ad0e0a01e48ff806d1c5a383c0998453020a38aa036c06d035a1c148ff813300ee035c6ce8d7b08a604146cd4077882606b437c8705103200341ea83e1030201dc7a38f2f0c120fa402c86251e6501de0998413035a1be43828819001a0f541f08079030247fc03b862500b218247478453020a3d0203bc3951396065c41c8e89030a3a1a036c18123fe3a440d687051e92114c09981051e8501961ca81ac805312dc06e8028809f2c640e58b56801f01cc03c800f038606f402786b121c1013e03c800f072a070c0de866521c1003e039800f04b2059415b82b102ba060403280090b320a1c03c87cb1022013c113806d0f621ee43b1880907c60f6c003915307f603a48ba8fcd078a3d5a027c009009e3a02036c8110f96089c1ed87b910121ec440887cb08f61eb42248631102e45d47c78fcd019e3d5a032c073001e059415b818100da1804019925900fa3d348e583d900f606ac12f806500ee12b427380fc80f719940c091cb1b6501b603c807302ca060406a806d1fb2205c037cbef092501b616082b124320adc007828f01e601cc2ed81650f960964043818100da01bc77b826d1e0a02f48a08d2b0a2e147c03d86db2742198ca18406f810e0ac415b8165001e09640398a6500db176c3e58c971e023e3c6dd8ea71fae089c2d387b1217e0a64002806f00da4434236815302a2061c3d440f382ca01cc0ae931d13f21eb206ac0f318960352092cbef1e15035606a8073001e059415b817b010e0a3c0c08259102e08d409282571ede104c4e58dd314b22b1c04c86e1015e179416390ab0fa1049619c835314b22b1c04c9443155d035615b80730bb6059400782590562) (ReplayFast.packedGroup 6 0x10e13481750f5a07342a4877280770ca40c8802f00e60054209800309be10043aa834514e600cc241926f14464f6c0ba87ac80672abc039896b181a06e43ce80ba805f10b400ac0030062010c00a83bb142600bc02281e903ed00be194801501aa000c017859513fd00be01d8329008600541dd803101aa08340018073142607dc4ff810903c215c411a802f12d6096c02b874301ce02848f387d3261d005619480730066012c00a82968097000c2af40338062010c00184890916090c017c109065201cc018848323ae0f9400ac009005e3c0a006c031001a4334009816a801b000c0258343219a00340a38d2b03ea005406d8033009e32141cb83270e9e1ad2019c04b002a036c0098003001a051c0fa8343230a137c20081330eaa455402681450cca125c1aa80b500f90056001800d03ea012c00a80f908021d541b84015800600340fa804b219a244464280c9246a0c9c1b8875b09c1003600a800d0fce017c019885080bf000c0258015001a0fd406f807d00be14a41b84015800608cc28b83f5002a4d7406f807d00be01cc1a19185010a50c203ec07f031251441fa405f8096000c1a1918500e6017c1fa83550942127428f85170ee6103202fc04b01060d52025c003009643341f9807f24364f0c02f83dd052e012c1f0800300be02f49e1404b8006012c02f81f500fa1d64216814880fb4334025807d0006017c0fa808701120f8c4284089a19a012c03e800300be07d40438595048606ca043c00301f210043aa8c0d08021d5426f80f9242e000c2418087036e287a043c4d92ab20e5a03ec04b0006017c0fa807d09be10043aa80870a9208cc61d9540810f000c025805f03ea01f490b84df219a060408c89db009606048668119092e1cba03ec04b219a00241f1801300e6251a025c3e1137500ce1f180f8804b02b40724013801e004c2ca807d0025005e00184cc802701e4012801300664e0c0128073002e004c18c804b00ef000c38e404b9f76200422e8fc4804b004c209801700e600cc001820f0242078421681c31f8a15ac4b5879d04b5004e02f80170006034407480130eb2062c3f7800b0022029c11d92aa802f000c00b817f236e009403c805f010e000c00b817f00f2017c69291b7004a01cc019860102f6093c15a84d9135209cc7e28d5b0201009600181b704160e7404b40178be62eec00b804d0381005e94582b12435004e01d848c8007004c9d782b70005004e007800380e61664001807b08722abc122841300260a4419c8300802709141ec8599000601ec21c8181025e2abc08d953b00260334082841304b21804141824101d625c4054804d0cca1b9c0a18b56802700c4039812f04de000c2f982590302180404582bf05420fd403a80131e0218f4782401394ca3904a358fce800709141ee80310096004c0018017004a09141d183d900e608b403b87e707e60fd40cd8c3b027a0e2c044836b02de50c2044c2830b3206441ac89f7215224e203bc003002e00940098283048a0e8c1ec808300fe0d5403b835b091a2f64671813d0716435a03bc0030106004c03f8355009601cc9b2836b02763234870404b8006005c012838f02790096866816a802f000c00983a30b32137c2f887e700fe0644122874f02160e541c88355022a07cc1ec80e3002e03f4012813b091a2f641b540178d624d940798d32800709141ec818100e6046ca9d801306720e8c12284130b32096430080170db60e541c884df13962abc2ef879d14ea02ec00184d1091e2fbc1fc8b9725a2049c40b8d4101120f0c7e74003848a104c3008391155e1e7405d8a750b32137c2f785df0322080c01880e30236060418280fd00062d5c32a80770f7a2e5a00bc6010b3201cc1d18259029618042cc80730746038c12c80170222040200bc3a309620604039811b2a76004c19c801700964fd420f404b848a104c300803100260ce403983a302360e3c557821f022e012c3ce800316ae29d459e8c25018a17ac3fa87bd2879005e122841300260ce403983a326ae0d642458aaf0e2a1e7400b401380e60e8c2cc80e3048a03b400983dd07b203ac0548395024204d4164804d0416331c17c851d155502a60c0824507ba0f642cc82590c02052c1c884df01522abc4c684b123722b12054c3910151052e26c89a90201004e07683a30b32064407182450062053400983950e9e165c111810b002201fc7a58151022a07cc0a5848c82a303b4009874f0b32038c0c883a3048a00c411180111e9613740a693af00e649bc2a58175015250c2009d3af027a05443aa8031275e03b403981532722004c0ad8121026a013424b854b0cca1eb20adc54b01d5054e0c98031048a433403981810c0206dc0908fc91c7e3e341c981dc82a3091401880ed00e6166407184010fce00447a5812f07b203ac0a881b70241054609e93ae829b4ebc3ad8391232e04f20a1c6a30d1e372c2488fe4827b00c4866807307460604300854b09b226a4383413b86b60d9424081e3039d04ce1558bd681d7166412c860101d5046e03980310b3206043009003023604bc7eb88e70042371a08dc5a7023503c607892bd01cd04be1ee8244823716947ca90cd1fd104660398a05061d044e4d484d912b104363a4907c81831ce43378855018211bc371882d0c061a42084c32900bd03d61ca8abc80d3)))) (q (q (ReplayFast.packedGroup 6 0xc56a401d8006016200cc00315bd005e0018b5a802b000c563401383021824000401185d60142006c0030431002e0c08be7000b001400085310442002c0068dcb00223f6c12e83e3000e457c4058a650f1209d460b8fcb03264be2008cdcb07c2401411f8340801b04ac0018221000200245398293143200341ee8010801b000c110800914e60a4c50c8001001a004600381af031d0036110800914e600345328dba801b000c110800914e60a4c50c865314ca00046c887b30ece1ed487587b90efa1ec440680090a623f5c301800d1f9e169434181a307d6172c0c98b2b091e1b6c269400d80123f5c7dd8c9708260f9c00683d91f9900363b1804126ee4d846088bf10272055c058806b103d002e0018653000214c41108d691c9a002409582131c920a4c1138a190c12001c1ee8c0f1c8100160068007000214b4329822b0f661d9c3da90eb00160f841108011000a182496b914f036a031a002c221001600340088007000214b4329822b0f721e1c3be83e1006e371c7fe8e490a1e305c4318193000a11447fb8313025229cc5d2401187c20fe40b4400d87ba002e00085131b76007c0058fd50dc200349c68fce801b0034000851300163f543708dbb003e14b40918f8f0562390486c92470f621ed428685110b4616843b190eb16a24b5c3a08413192e433420183fb1f9a3044020835107910036000851300163f543708dbb003e14b400381231f1e0ac415d80988017144c6dd80010016390486c87b10ec6003400184f907b201547e683fb07c605e2006c0010a2636ec0058e4121b21ee43c3877d000e305c4318193000a39046dd800701ae007c02d814f0259002e00f80010a5a06fc0ef80071f9e1694115914f0f6218244068fd705623e3c66983fd106d00066e48001001a47fc0088001001a07fc7fc854900261a2401a8fd90016330c333866506760e543b6813102ce05b40e68107089e033c37b8ffe801b004c0008011001a401c17a8fc904ee3fe42a584551fb1002e00682251ec6004415b8e4b20063f64a9d800b1a29004e006900300263f6400880151f922f54402876705024dcc7f182b71c960f4c1ec808c802b00440098fd900020adc725801b006a00348018015200e48043b78259057a3d8a00ac01100263f64000827708aa3fe2009c54b002300440098fc9001a0bd478780bf002e0052008c00d00223c3c077801f017e400c00c8fe30aaa098430f808d07ba3f6200cc00d1e1e02fc1ea8014802f47fc000401594ca3f62009c0010256401c0088e4b1e1e007c00680bf2006218403a87b90f0e0f74046809112a1004600680bf00f201d2006c3e10ae200041ed8fe3001a096490383e11fb2008400490070a660efc40587bb217a3c3a000c011102e0004008806f1fb100462a58f0f07c202fc07790031d66372400e822907ba1ec43dc87b3000e1d8c3be876718ea023a000cdc91f920004140900300120f8440b400180223acc6e48fc902aa007400a801310161dfc9b080011fc60f6415b808c802b00541f09002802b00e47598dc902aa00741ea8fe326c21dfc42e80fb1032401a008ceb31b923f240aa8f0f002a400c11c89311fc60f540088dc8802b372475981550012401c9a5804107b63f8a009cfd91d6600ac23090070012400ca9d83be80231ee44048bd51fb1003680180411fb2008400490070a66315c1df880b0f7600347e4889f1e1e0adc284400d9fb2006437a400b8aae032c06980d7003600fc658953b1fb2187c8af8d4126d61d0440190af17d208f409b931910da21cc3f281d51c1203fc0334003801a004c0c0860100e6000c0178dc91b7e364c2d28653229d000e0138015155e004401980310912010c64485950022000c1318103006246145578073001a060402180090b1a481415580fd071a1eb400594b1097a005c16a4043872a272c03980110672000c05984df020a30c42ef80bb147629d48c782248067009c2448033091600ee03987150cca13644d490008067009c24480310022005402780b3008d00be013801500e60044001802f139612240278395009a122c79c809e805f0054013801303020afc557807300220ce40fc83ad0fea1f3c017838d01320a54008833900621224019843709821d2c039889901ae105c4528b088067040c3a780030be6032408282a103f6098c3408288805f01cc00883390026060400a8aaf03f20eb43fa87cf0326009c15f829514c200bc01880f0805f01cc0088339155e07e41d687f50f9e00bc039801106722abc0fc83ad0fea1f3c0c980130062122421b8cbb0986108406c402f94f60b140188b42804f0044001801506e225ac557802f00e6004419c800d0026000c35c829708261e74243825b004e35a2017c011000600541b886b913750056008839101b60e3c4e580150989009e0c086011b9236fc0138dba802b036c001859506ae012405240118022036c00a832900e6003403b8032802b1654001810900221d6c03d88150d3a00c476b8391005e0ca40398601232e0374038814b0226074c9ce4011865201cc00a800d006600ec1f180108077000c0e38a1e8067060430081e11f7e3eec7e485a527f500461948191005e042400a8413000600ec38d85ef0be617b400b939d002201140218033102a532c0e9403380663332021c0730085011600981811615) (q (ReplayFast.packedGroup 5 0x48c2007c339155e0064007855c803300340f78ac4802f0e440c98689007500360068ac5002e2abc1c8801908e2007200bc0732a79003e05b82410515001e003800980122b24243800c80130264006847b00021a242098acb00122b045578195091225ac38a84c50182272c2648ac28013121c24482eb159225ac23d88348003000427c8181001e0e5400b8751091204b4000842300560ce485a848708f60f8c004865500e60b9c016854902f900ae24383910ea2005c244837100020f741ec83e3005e0c341b5842310ca00ac155810e805f1a6425340178912003c3b68751002e00f423e8008802f1db43a8803100121d4404d80171aa200ba018c09b002e0c343a881a1055e25c460683310a920a2a00bc09d0ea2122400b8395059e00be1578970802f00bc00b809d028200c2017c01700020f8c1ee809d08460cb41208249006600bc3e640338ea21a64a3940178ea2005c199830d0e12072406188f700020f7421540178cfa005c2448031872a0b3c3a882af1819005e7c080170a9214ec14940179f0219f43408666801f0f74000400989fe1c22000c181072a01cc000807902ba422c004803d08fa0724a2540098722000424483951396057484583bd0ab6003c4004001890e002410b8395025a272c1de821d09fa075c03981810ab6200400b8ac325a607241d28000802f12ec04c8e1b1b12035c76940098912121c1ca87510a0a131c2588391071a25ac4e5811f00e62abc445801701462c44086400180120002016c70b0ee100a61b0829080270e54028400b890e0e3c005839509122d7c557896b08f60046aa78b4c80170e3c1ca80f5000b004400c40018016001c0c08001000a3c047868609005a45d4402876700260c5461985070aa6154432c87391852060400083391e221a4c43d87d70dbe0492009c0130016001c0c08001000a3c046c98f0d0c1211ac776856d005a45d44028825100603dc12c871322b6349418883cf0ab23c24239948d1a6a48748ae83fb0b7a209c20e80d709da388c6348f0b08b63c44036827b02e21232005c005001600a401881810002001c5ba822b0f7220248ba8dbb047e003c7204031800a144c7eb401387ca00160038065000e0f540c0800100f2004c6e38d691b2636f46e58005109600c46bf8dbf08b21aac6e14013830201e400383d50026002c7118f0d01ae00d2009c93500f2001c0198e231c92390c10980130cf100ce00380d700663c3401ac013003900ce00380d7126a000411f8fe1200a3ac4020883f17a61ee43c3811f182d00c66bf845f1b89000e0018700805f000c684402b80061862013c00303750086001896e803f) (ReplayFast.packedGroup 4 0x1d8c1e3866f086216ba007c487001b026400b8ac5001a003c5fa8aae801f003c0068ac5071e01841c489c7002624841c88ac913aa19649854013958a005c006800f071e01848bb88470f16081c004812d1276004c4d6807300ba00643ea80e11afe02ac011811d0ed1004e1c7800f002626f41c489c7003a2b241c889d50d8a2b140068061266e0d840ed918d0caa166c2be844d05250076562800f071e24ec0068061002626f417489ad10e2271435f839113a9005e00789cb072a34a2009c013072234a400b4013958a005c25f82c1001e00340048aaf02c2004c05782090bca4a9c04987c10eea018c420801b0a4a1f3c327917a8027004c0304017801a0b040048ac5003a0034004802515922b147cf884710de11dc42087cf001e0e3c03089ad05c6005c19c839103322752012c00f004a0e3c0304025801a179456287470012081c8bb82e3255a21049c987cf0ae2223411a838f005226b200ecaaf02c248aa007c00f159200744908025001e01a2012c193158a130426c812d00e60b9c757401d955e2b1400684c117ea026200cc0530049005e2f2880f25d62232007cac503fa003400484c124e221343ff8017155e19cc00b8aaf158a1a242608b83001e009c510400f802e2abc562868903fa003400484c124e221343ff800f02c2))) (q (ReplayFast.packedGroup 2 0x264102935300060bac0cf801e800700340058423090e2b2423d84890756001c0014005801a121c564847b09120004002801112e5002e006800b157e003c564873f03260264102839b0162005400482eb0bc618545bf83b305861ff43fa87fb0f1a2084437829f249a2a0c05c801b0082025463385550f02) (q (ReplayFast.packedGroup 1 0x3400084c4800b00140078ac8800b00342448689001a000400184c51275000e04c800d0912002c21180030042002409f4003800a00342438ac908f6) (ReplayFast.packedGroup 0 0x68489001a000404081590006272c002800f029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35183 : (runProg 6 (evenMask 217) (s35183,get4 s35183 0) p35183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u42 := (R (R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102) u106 106)
  have good : Claims4 f s35183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7563 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z5192,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2002,Z6134,Z2002,Z2002⟩,⟨Z2859,(R Z6873 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3861,Z7850,(R u65 Z237 65)⟩,⟨Z990,Z5496,Z990,Z990⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6328,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3057 127),(R Z7039 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4850 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1274,(R (R Z5654 u38 38) u102 102),Z1274,Z1274⟩,⟨(R u108 Z2497 108),Z6560,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3220,(R Z7205 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z645 79),Z4991,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1480 94),(R Z5960 u68 68),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u100 Z2679 100),(R Z6736 u68 68),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3372,Z7387,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z7667,(R u1 Z39 1)⟩,⟨Z864,Z5243,Z864,Z864⟩,⟨(R (R Z2056 u36 36) u38 38),Z6170,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2897,Z6900,Z2897,Z2897⟩⟩,⟨⟨(R u86 Z285 86),Z3886,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1053 86),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2339,(R Z6370 u88 88),Z2339,Z2339⟩,⟨(R u108 Z3105 108),Z7080,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u42 Z474 42),Z4880,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1370,Z5730,Z1370,Z1370⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6598,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3253 127),Z7237,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z696 u30 30),Z5047,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6014 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2701 49),(R Z6762 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3454,Z7450,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7738,(R u1 Z92 1)⟩,⟨Z948,(R (R Z5284 u38 38) u102 102),Z948,Z948⟩,⟨Z2122,Z6218,Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R Z6949 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4769,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1129,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z1129,Z1129⟩,⟨(R u42 Z2361 42),Z6418,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3126 63),Z7117,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4916,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1402,(R (R Z5794 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2572 113),Z6660,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),Z7280,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z716 94),Z5096,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R Z6048 u88 88),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨Z2753,(R (R Z6799 u68 68) u88 88),Z2753,Z2753⟩,⟨Z3501,(R Z7505 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3811,Z7778,(R Z166 u36 36)⟩,⟨Z974,(R (R Z5428 u26 26) u90 90),Z974,Z974⟩,⟨(R u42 Z2156 42),Z6272,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3012 u106 106),Z7000,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z376,Z4812,Z376,Z376⟩,⟨Z1191,(R (R Z5589 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6478,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,Z7167,Z3194,Z3194⟩⟩,⟨⟨(R Z590 u44 44),Z4962,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1438,Z5833,Z1438,Z1438⟩,⟨(R u113 Z2622 113),Z6710,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,(R Z7317 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5139 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6096,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2811 63),(R Z6828 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3560,(R Z7536 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3639,Z7595,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z768 15),Z5218,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2024,Z6142,Z2024,Z2024⟩,⟨Z2871,(R Z6881 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨Z1011,Z5505,Z1011,Z1011⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6340,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3071,Z7045,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4857,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5672 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2510 49),Z6568,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,(R Z7209 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),Z5008,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5970 u68 68),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u100 Z2683 100),(R Z6744 u68 68),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3380,Z7396,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,Z7672,(R u1 Z43 1)⟩,⟨(R (R Z888 u17 17) u26 26),Z5254,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2064,(R Z6177 u88 88),Z2064,Z2064⟩,⟨(R Z2908 u88 88),Z6910,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z300,Z4738,Z300,Z300⟩,⟨(R Z1075 u81 81),(R (R Z5528 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2343,(R Z6386 u88 88),Z2343,Z2343⟩,⟨(R u108 Z3109 108),(R Z7086 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z506 u90 90),Z4895,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1381,Z5745,Z1381,Z1381⟩,⟨(R u49 Z2544 49),Z6618,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),Z7254,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,Z5053,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6022 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2717 49),(R Z6769 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3463,Z7459,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,Z7753,(R u65 Z128 65)⟩,⟨Z952,Z5303,Z952,Z952⟩,⟨(R (R Z2133 u97 97) u106 106),Z6226,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u113 Z2952 113),(R Z6956 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R (R Z4775 u38 38) u102 102),Z353,Z353⟩,⟨Z1155,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z1155,Z1155⟩,⟨Z2378,Z6438,Z2378,Z2378⟩,⟨(R u127 Z3151 127),Z7135,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4923 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,(R (R Z5804 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2576 113),Z6670,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3273 63),Z7288,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5104 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1791 u33 33),Z6056,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6804 u68 68) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3521,(R Z7510 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3823,Z7795,(R u1 Z200 1)⟩,⟨Z978,Z5458,Z978,Z978⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨(R (R Z3016 u90 90) u106 106),Z7015,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z383,(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),Z383,Z383⟩,⟨Z1201,Z5605,Z1201,Z1201⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6486,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3203 u30 30),Z7171,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4968 u26 26) u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1442 u90 90),Z5867,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2633 113),(R (R Z6717 u68 68) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3321,Z7334,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5157 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6104,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u63 Z2824 63),(R Z6845 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3579,(R Z7543 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z7646,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R (R Z5224 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,Z6154,Z2029,Z2029⟩,⟨Z2878,(R Z6887 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3876,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5510 u26 26) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2300,Z6348,Z2300,Z2300⟩,⟨(R Z3092 u44 44),Z7051,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4871 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5700,Z1341,Z1341⟩,⟨(R u49 Z2518 49),Z6578,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),(R Z7214 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5021 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5982 u68 68),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u100 Z2687 100),(R Z6748 u68 68),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3418,(R Z7404 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7682,(R u65 Z67 65)⟩,⟨(R u86 Z909 86),Z5266,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u100 Z2075 100),Z6194,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2912,Z6915,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z4748,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5534 u26 26) u90 90),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2348,(R Z6393 u88 88),Z2348,Z2348⟩,⟨(R u108 Z3113 108),(R Z7092 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4900,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1389,Z5749,Z1389,Z1389⟩,⟨(R u49 Z2548 49),Z6628,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),Z7263,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,Z5061,Z708,Z708⟩,⟨(R Z1629 u30 30),Z6032,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2732 113),(R Z6778 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3488,Z7488,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z146,Z3769,Z7763,Z146⟩,⟨(R Z965 u81 81),Z5310,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u42 Z2142 42),Z6246,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2958 113),Z6975,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z360,Z4783,Z360,Z360⟩,⟨(R Z1176 u88 88),(R (R Z5565 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6454,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3163 127),Z7144,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,Z4932,Z567,Z567⟩,⟨(R Z1420 u26 26),(R (R Z5808 u38 38) u102 102),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2595 49),Z6694,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3293 127),Z7292,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5111 u26 26) u90 90),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1817 u97 97),Z6068,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u86 Z2783 86),(R Z6819 u68 68),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3542,(R Z7524 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3830,Z7822,(R u1 Z212 1)⟩,⟨Z982,Z5463,Z982,Z982⟩,⟨(R Z2214 u44 44),(R Z6294 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),Z7024,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4822 u26 26) u90 90),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R Z1205 u22 22),(R (R Z5622 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2476 u44 44),Z6540,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u94 Z3212 94),Z7178,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4977 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1446 u90 90),Z5887,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2647,(R Z6725 u68 68),Z2647,Z2647⟩,⟨Z3325,Z7341,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5162 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6112,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2840 127),(R Z6863 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3596,(R Z7550 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3668,Z7653,Z35⟩,⟨(R u79 Z792 79),(R (R Z5232 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2040,Z6162,Z2040,Z2040⟩,⟨Z2886,Z6895,Z2886,Z2886⟩⟩,⟨⟨Z275,Z3881,Z275,Z275⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5518 u26 26) u90 90),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2327,(R Z6362 u88 88),Z2327,Z2327⟩,⟨(R Z3097 u44 44),Z7062,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z459,(R (R Z4875 u38 38) u102 102),Z459,Z459⟩,⟨Z1356,(R (R Z5721 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u113 Z2527 113),Z6590,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z7232,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5027 u38 38) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1553,(R Z5996 u68 68),Z1553,Z1553⟩,⟨(R u100 Z2692 100),(R Z6757 u68 68),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3439,(R Z7410 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7733,(R u65 Z71 65)⟩,⟨(R Z938 u17 17),(R (R Z5280 u38 38) u102 102),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u42 Z2084 42),Z6202,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2921 49),Z6934,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4754 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R (R Z5539 u26 26) u90 90),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R u42 Z2354 42),Z6410,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u108 Z3117 108),Z7111,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4906,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5790 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u113 Z2568 113),Z6642,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),Z7275,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z712,Z5068,Z712,Z712⟩,⟨(R u94 Z1645 94),Z6040,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2743 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,(R Z7498 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3794,Z7767,Z162⟩,⟨Z970,(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),Z970,Z970⟩,⟨(R u42 Z2146 42),Z6260,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2977 42),Z6995,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z369,Z4807,Z369,Z369⟩,⟨Z1187,(R (R Z5577 u26 26) u90 90),Z1187,Z1187⟩,⟨(R (R Z2400 u102 102) u106 106),Z6462,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3175,Z7157,Z3175,Z3175⟩⟩,⟨⟨Z586,(R (R Z4952 u26 26) u90 90),Z586,Z586⟩,⟨Z1428,(R (R Z5813 u38 38) u102 102),Z1428,Z1428⟩,⟨(R u49 Z2607 49),Z6702,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3298 127),(R Z7311 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5118 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6086,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u86 Z2794 86),(R Z6823 u68 68),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3553,(R Z7529 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3854,Z7832,(R u65 Z226 65)⟩,⟨Z986,(R (R Z5479 u38 38) u102 102),Z986,Z986⟩,⟨Z2241,Z6312,Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z7034,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R (R Z4829 u38 38) u102 102),Z406,Z406⟩,⟨Z1254,Z5639,Z1254,Z1254⟩,⟨(R u108 Z2491 108),Z6548,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u94 Z3216 94),Z7190,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4983,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u30 30),Z5942,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2671 u36 36),(R Z6730 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3352,Z7360,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z760 15),Z5183,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1923 u97 97),Z6120,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2849 127),(R Z6868 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,(R Z7555 u88 88),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z7564 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R (R Z5208 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2004,Z6136,Z2004,Z2004⟩,⟨Z2860,(R Z6878 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3863,Z7851,(R u65 Z238 65)⟩,⟨Z998,Z5502,Z998,Z998⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6334,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3062 127),Z7041,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4853,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1277,Z5655,Z1277,Z1277⟩,⟨(R u108 Z2498 108),Z6562,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u94 Z3221 94),(R Z7206 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4993 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1482 94),(R Z5962 u68 68),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2680,(R Z6738 u68 68),Z2680,Z2680⟩,⟨Z3375,Z7392,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,Z7669,(R u1 Z40 1)⟩,⟨(R (R (R Z885 u17 17) u22 22) u26 26),Z5245,(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨(R u100 Z2061 100),Z6172,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2899,(R Z6903 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u86 Z287 86),Z4733,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1057 86),(R (R Z5524 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2340,(R Z6373 u88 88),Z2340,Z2340⟩,⟨Z3106,Z7081,Z3106,Z3106⟩⟩,⟨⟨(R Z480 u26 26),Z4881,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1371,Z5739,Z1371,Z1371⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,⟨(R u127 Z3254 127),Z7250,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u30 30),Z5050,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6016 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6763 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3456,Z7451,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7739,(R u1 Z104 1)⟩,⟨Z949,Z5288,Z949,Z949⟩,⟨Z2128,Z6220,Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R Z6950 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4770 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1130,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z1130,Z1130⟩,⟨Z2364,Z6422,Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z7131,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4917,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1403,(R (R Z5795 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u113 Z2573 113),Z6662,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3270 63),Z7281,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z717 94),Z5098,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R (R Z6800 u68 68) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3505,(R Z7506 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3813,Z7783,(R Z167 u36 36)⟩,⟨Z975,(R (R Z5430 u26 26) u90 90),Z975,Z975⟩,⟨(R (R u42 Z2157 42) u44 44),Z6278,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R Z3013 u90 90),Z7007,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z377,(R (R Z4813 u26 26) u90 90),Z377,Z377⟩,⟨Z1192,(R (R Z5599 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6480,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z7168,Z3198,Z3198⟩⟩,⟨⟨(R Z591 u44 44),Z4963,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1439,Z5835,Z1439,Z1439⟩,⟨(R u113 Z2623 113),Z6712,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,(R Z7318 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),Z5144,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6098,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2814 63),(R Z6841 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3572,(R Z7537 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7628,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),Z5219,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2025,Z6144,Z2025,Z2025⟩,⟨Z2872,(R Z6882 u68 68),Z2872,Z2872⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨(R (R Z1017 u68 68) u88 88),Z5506,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6342,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3073,Z7047,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z441 65),Z4858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5676 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2511 49),Z6570,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R Z7211 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5009,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5974 u68 68) u88 88),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2684,(R Z6745 u68 68),Z2684,Z2684⟩,⟨Z3395,Z7397,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7674,(R u1 Z44 1)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5259 u38 38) u102 102),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨Z2066,(R Z6178 u88 88),Z2066,Z2066⟩,⟨(R Z2909 u88 88),Z6911,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),Z4740,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z5529 u26 26) u90 90),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2344,(R Z6388 u88 88),Z2344,Z2344⟩,⟨Z3110,(R Z7088 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z507 u106 106),Z4897,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1382,Z5746,Z1382,Z1382⟩,⟨(R u49 Z2545 49),Z6620,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),Z7255,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z705 94),Z5055,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1606,(R Z6026 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2719 49),(R Z6773 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,Z7467,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,Z7755,(R u65 Z129 65)⟩,⟨Z960,Z5307,Z960,Z960⟩,⟨(R (R Z2134 u97 97) u106 106),Z6230,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u113 Z2953 113),(R Z6957 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,Z4776,Z354,Z354⟩,⟨Z1167,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z1167,Z1167⟩,⟨Z2384,Z6442,Z2384,Z2384⟩,⟨(R u127 Z3152 127),Z7136,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4924,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R (R Z5805 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2577 113),Z6672,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3274 63),Z7289,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1796 100),Z6062,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6805 u68 68) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3524,(R Z7511 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3826,Z7796,(R u1 Z201 1)⟩,⟨Z979,Z5460,Z979,Z979⟩,⟨Z2203,Z6288,Z2203,Z2203⟩,⟨(R (R Z3017 u90 90) u106 106),Z7018,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z394,(R (R Z4818 u26 26) u90 90),Z394,Z394⟩,⟨Z1202,Z5606,Z1202,Z1202⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6534,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,Z7172,Z3208,Z3208⟩⟩,⟨⟨Z603,(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),Z603,Z603⟩,⟨(R Z1443 u90 90),Z5869,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2635 113),(R Z6719 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3322,Z7335,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5159 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6106,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u63 Z2826 63),(R Z6846 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3585,(R Z7546 u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z7648,(R u65 Z25 65)⟩,⟨(R u79 Z789 79),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2030,Z6156,Z2030,Z2030⟩,⟨Z2881,Z6891,Z2881,Z2881⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3878,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2312,(R Z6350 u88 88),Z2312,Z2312⟩,⟨(R Z3094 u44 44),Z7052,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4872 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R (R Z5717 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6580,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3245 63),Z7228,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z671,(R (R Z5023 u38 38) u102 102),Z671,Z671⟩,⟨(R u94 Z1542 94),(R Z5990 u68 68),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u100 Z2689 100),(R (R Z6750 u68 68) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3432,(R Z7407 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,Z7683,(R u65 Z68 65)⟩,⟨(R (R Z914 u81 81) u90 90),Z5267,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2076,Z6196,Z2076,Z2076⟩,⟨(R u49 Z2914 49),Z6920,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4749,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5536 u26 26) u90 90),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u42 Z2349 42),(R Z6394 u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u108 Z3114 108),(R Z7093 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4901,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1390,Z5750,Z1390,Z1390⟩,⟨(R u49 Z2549 49),Z6630,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3262 127),Z7268,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 Z709 94),Z5062,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1630 u30 30),Z6034,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2733 113),(R Z6781 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3489,(R Z7489 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z147,Z3773,Z7764,Z147⟩,⟨(R Z966 u81 81),(R (R Z5418 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u42 Z2143 42),Z6248,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2961,Z6979,Z2961,Z2961⟩⟩,⟨⟨Z364,(R (R Z4799 u26 26) u90 90),Z364,Z364⟩,⟨(R Z1177 u88 88),(R (R Z5573 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2397 u106 106),Z6456,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3164 127),Z7154,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z576,Z4933,Z576,Z576⟩,⟨Z1425,(R (R Z5810 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u49 Z2596 49),Z6696,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3294 127),Z7295,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5112 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1845 100),Z6070,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u86 Z2788 86),(R Z6820 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3543,(R Z7525 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3831,Z7827,(R u1 Z213 1)⟩,⟨Z983,(R (R Z5473 u38 38) u102 102),Z983,Z983⟩,⟨(R u108 Z2217 108),Z6298,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3036 63),Z7026,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4823 u26 26) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1235,(R (R Z5623 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2477 u44 44),Z6542,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3213 94),Z7184,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4978 u26 26) u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1447,Z5915,Z1447,Z1447⟩,⟨Z2665,(R Z6727 u68 68),Z2665,Z2665⟩,⟨Z3326,Z7355,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5163 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6114 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2841 127),(R Z6865 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,(R Z7551 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3670,Z7656,(R u1 Z36 1)⟩,⟨(R u79 Z793 79),(R (R Z5234 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2050,Z6164,Z2050,Z2050⟩,⟨Z2888,Z6897,Z2888,Z2888⟩⟩,⟨⟨(R u86 Z276 86),Z3882,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5519 u26 26) u90 90),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2328,(R Z6364 u88 88),Z2328,Z2328⟩,⟨Z3099,Z7065,Z3099,Z3099⟩⟩,⟨⟨Z460,Z4877,Z460,Z460⟩,⟨Z1364,(R (R Z5722 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u113 Z2530 113),Z6592,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z7234,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,(R (R Z5028 u38 38) u102 102),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5998 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2693 100),(R Z6758 u68 68),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3449,Z7424,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3739,Z7734,(R Z87 u68 68)⟩,⟨(R Z939 u17 17),(R (R Z5281 u38 38) u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u42 Z2086 42),Z6206,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u49 Z2927 49),Z6939,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4757,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u86 Z1121 86),(R (R Z5540 u26 26) u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u42 Z2355 42),Z6412,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3119,Z7112,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4907 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,(R (R Z5791 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u113 Z2569 113),Z6644,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),Z7276,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z713 94),Z5069,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1657 u88 88),Z6042,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2744 113),(R (R Z6796 u68 68) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3496,(R Z7502 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,Z7768,(R Z163 u36 36)⟩,⟨Z971,(R (R Z5423 u26 26) u90 90),Z971,Z971⟩,⟨(R u42 Z2153 42),Z6262,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z2987 u26 26),Z6997,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z371,Z4809,Z371,Z371⟩,⟨Z1188,(R (R Z5581 u26 26) u90 90),Z1188,Z1188⟩,⟨Z2401,Z6466,Z2401,Z2401⟩,⟨Z3177,Z7159,Z3177,Z3177⟩⟩,⟨⟨(R Z587 u44 44),Z4953,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1429,(R (R Z5814 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u49 Z2609 49),Z6704,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3299 127),(R Z7313 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5123,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6088,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u86 Z2797 86),(R Z6825 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3555,(R Z7530 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,Z7837,(R u65 Z227 65)⟩,⟨Z987,(R (R Z5480 u38 38) u102 102),Z987,Z987⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6314,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3050 127),Z7035,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4836,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5640,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 Z2492 108),Z6554,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3217,Z7198,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z622 15),Z4987,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u30 30),(R Z5954 u68 68),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2672 u36 36),(R Z6731 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3353,Z7361,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z761 15),Z5187,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z6870 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,(R Z7556 u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7565 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z5211,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2006,Z6138,Z2006,Z2006⟩,⟨Z2863,(R Z6879 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z239 65),Z3864,Z7852,(R u65 Z239 65)⟩,⟨Z1000,Z5503,Z1000,Z1000⟩,⟨(R u108 Z2278 108),Z6336,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3063 127),Z7043,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4855,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1280,Z5657,Z1280,Z1280⟩,⟨Z2504,Z6564,Z2504,Z2504⟩,⟨(R u94 Z3222 94),(R Z7207 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5003 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,(R Z5966 u68 68),Z1491,Z1491⟩,⟨(R u100 Z2681 100),(R Z6741 u68 68),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3376,Z7393,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7670,(R u1 Z41 1)⟩,⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z5249 u38 38) u102 102),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨(R u100 Z2062 100),Z6174,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2906,Z6905,Z2906,Z2906⟩⟩,⟨⟨(R u86 Z290 86),Z4736,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1058 86),(R (R Z5526 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2341,(R Z6374 u88 88),Z2341,Z2341⟩,⟨(R u108 Z3107 108),(R Z7083 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z486,Z4891,Z486,Z486⟩,⟨Z1375,Z5740,Z1375,Z1375⟩,⟨(R u49 Z2542 49),Z6608,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3255 127),Z7251,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,Z5051,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6018 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z6765 u68 68) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,Z7452,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z7750,(R u65 Z126 65)⟩,⟨Z950,Z5289,Z950,Z950⟩,⟨(R (R Z2130 u97 97) u106 106),Z6222,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u113 Z2946 113),(R Z6952 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4772,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1153,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z1153,Z1153⟩,⟨(R u42 Z2367 42),Z6426,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3128 63),Z7133,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4918,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R (R Z5802 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2574 113),Z6664,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3271 63),Z7282,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R (R Z5102 u26 26) u90 90),Z719,Z719⟩,⟨(R (R Z1788 u33 33) u36 36),Z6052,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2775 u22 22),(R (R Z6802 u68 68) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3517,(R Z7508 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3816,Z7792,Z194⟩,⟨Z976,(R (R Z5434 u38 38) u102 102),Z976,Z976⟩,⟨(R (R u42 Z2159 42) u44 44),Z6280,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7008,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z378,(R (R Z4814 u26 26) u90 90),Z378,Z378⟩,⟨Z1199,Z5600,Z1199,Z1199⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6482,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3200 u30 30),Z7169,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z594,(R (R Z4966 u26 26) u90 90),Z594,Z594⟩,⟨Z1440,Z5863,Z1440,Z1440⟩,⟨(R u113 Z2624 113),(R Z6713 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3319,(R Z7319 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z749 79),Z5146,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z6100,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u63 Z2815 63),(R Z6842 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,(R Z7538 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7643,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z5222 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2027,Z6146,Z2027,Z2027⟩,⟨Z2874,(R Z6883 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R Z268 u22 22),Z3874,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1018 u88 88),Z5507,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6344,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3082,Z7049,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4868 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5678 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2514 49),Z6574,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),(R Z7212 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5010,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5976 u68 68) u88 88),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u100 Z2685 100),(R Z6746 u68 68),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3397,(R Z7399 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7676,(R u1 Z45 1)⟩,⟨(R u86 Z902 86),Z5264,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u100 Z2073 100),Z6182,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2910 u88 88),Z6913,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4742 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u86 Z1108 86),(R (R Z5531 u26 26) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2345,(R Z6390 u88 88),Z2345,Z2345⟩,⟨(R u108 Z3111 108),(R Z7089 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4898,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1387,Z5747,Z1387,Z1387⟩,⟨(R u49 Z2546 49),Z6622,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),Z7256,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z706,(R (R Z5059 u26 26) u90 90),Z706,Z706⟩,⟨(R Z1627 u30 30),(R Z6028 u68 68),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2727 113),(R Z6775 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,Z7470,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,Z7756,(R u65 Z130 65)⟩,⟨Z961,Z5308,Z961,Z961⟩,⟨(R Z2135 u97 97),Z6234,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2955 113),(R Z6958 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z356,Z4780,Z356,Z356⟩,⟨Z1168,(R (R Z5562 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2390,Z6444,Z2390,Z2390⟩,⟨(R u127 Z3153 127),Z7142,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z562,Z4926,Z562,Z562⟩,⟨Z1414,(R (R Z5806 u38 38) u102 102),Z1414,Z1414⟩,⟨Z2593,Z6690,Z2593,Z2593⟩,⟨(R u127 Z3291 127),Z7290,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5107 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1798 100),Z6064,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6812 u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3525,(R Z7522 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3828,Z7799,(R u1 Z206 1)⟩,⟨Z980,Z5461,Z980,Z980⟩,⟨Z2204,Z6290,Z2204,Z2204⟩,⟨Z3018,Z7020,Z3018,Z3018⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4820 u26 26) u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1203 u22 22),(R (R Z5619 u38 38) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2454,Z6536,Z2454,Z2454⟩,⟨(R u94 Z3210 94),(R Z7174 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4975 u26 26) u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1444 u90 90),Z5870,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2636 113),(R Z6721 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3323,Z7336,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5160 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z6108,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6847 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,(R Z7548 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,Z7650,(R u65 Z28 65)⟩,⟨(R u79 Z790 79),(R (R Z5229 u26 26) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2038,Z6158,Z2038,Z2038⟩,⟨Z2883,Z6892,Z2883,Z2883⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3879,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1023,(R (R Z5515 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2318,(R Z6354 u88 88),Z2318,Z2318⟩,⟨(R Z3095 u44 44),(R Z7054 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4873 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,(R (R Z5719 u38 38) u102 102),Z1344,Z1344⟩,⟨(R u113 Z2525 113),Z6586,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z7229,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,(R (R Z5025 u38 38) u102 102),Z676,Z676⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5992 u68 68),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u100 Z2690 100),(R Z6752 u68 68),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3434,(R Z7408 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7684,(R u65 Z69 65)⟩,⟨Z917,(R (R Z5277 u38 38) u102 102),Z917,Z917⟩,⟨(R Z2080 u102 102),Z6198,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u49 Z2917 49),Z6923,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4750,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u86 Z1112 86),(R (R Z5537 u26 26) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2351,(R Z6398 u88 88),Z2351,Z2351⟩,⟨Z3115,(R Z7094 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z517 15),Z4902,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1392,Z5751,Z1392,Z1392⟩,⟨(R u49 Z2550 49),Z6632,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3263 127),Z7272,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z710,(R (R Z5064 u38 38) u102 102),Z710,Z710⟩,⟨Z1631,Z6036,Z1631,Z1631⟩,⟨(R u113 Z2738 113),(R Z6786 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3491,(R Z7491 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3774,Z7765,Z152⟩,⟨(R Z967 u81 81),(R (R Z5419 u26 26) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u42 Z2144 42),Z6254,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2965,Z6981,Z2965,Z2965⟩⟩,⟨⟨Z365,Z4802,Z365,Z365⟩,⟨(R Z1179 u88 88),(R (R Z5574 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2398 u102 102),Z6458,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3165 127),Z7155,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4935,Z579,Z579⟩,⟨Z1426,(R (R Z5811 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u49 Z2597 49),Z6698,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),(R Z7308 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5114 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6072,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2790,(R Z6821 u68 68),Z2790,Z2790⟩,⟨Z3547,(R Z7527 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3832,Z7828,(R u65 Z221 65)⟩,⟨Z984,(R (R Z5477 u38 38) u102 102),Z984,Z984⟩,⟨(R u108 Z2218 108),Z6302,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3037 63),Z7031,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z4825 u26 26) u90 90),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1248,(R (R Z5624 u38 38) u102 102),Z1248,Z1248⟩,⟨Z2478,Z6544,Z2478,Z2478⟩,⟨Z3214,Z7185,Z3214,Z3214⟩⟩,⟨⟨Z618,Z4980,Z618,Z618⟩,⟨Z1465,Z5918,Z1465,Z1465⟩,⟨Z2669,(R Z6728 u68 68),Z2669,Z2669⟩,⟨Z3327,Z7356,Z3327,Z3327⟩⟩,⟨⟨Z758,(R (R Z5164 u38 38) u102 102),Z758,Z758⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6116 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2846 127),(R Z6866 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R Z7553 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3680,Z7657,(R u1 Z37 1)⟩,⟨(R u79 Z794 79),Z5236,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6166,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2891,Z6898,Z2891,Z2891⟩⟩,⟨⟨(R u86 Z281 86),Z3883,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1051 86),(R (R Z5520 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2330,(R Z6366 u88 88),Z2330,Z2330⟩,⟨(R u108 Z3100 108),Z7066,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u42 Z463 42),Z4878,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1366,(R (R Z5723 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u113 Z2531 113),Z6594,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),Z7235,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z694 u30 30),Z5034,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6002 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2695,(R Z6760 u68 68),Z2695,Z2695⟩,⟨Z3451,Z7431,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7735,Z88⟩,⟨(R Z940 u17 17),(R (R Z5282 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u42 Z2089 42),Z6210,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u49 Z2930 49),Z6944,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4759 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5541 u26 26) u90 90),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2358,Z6414,Z2358,Z2358⟩,⟨Z3124,Z7114,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),Z4910,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1400,(R (R Z5792 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u113 Z2570 113),Z6652,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),Z7277,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z5088 u26 26) u90 90),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1712,Z6044,Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R (R Z6797 u68 68) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3498,(R Z7503 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3800,Z7773,(R Z164 u36 36)⟩,⟨Z972,(R (R Z5425 u26 26) u90 90),Z972,Z972⟩,⟨(R u42 Z2154 42),Z6266,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2992,Z6998,Z2992,Z2992⟩⟩,⟨⟨Z372,Z4810,Z372,Z372⟩,⟨Z1189,(R (R Z5583 u26 26) u90 90),Z1189,Z1189⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6470,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,Z7160,Z3182,Z3182⟩⟩,⟨⟨(R Z588 u44 44),Z4955,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1430,(R (R Z5815 u38 38) u102 102),Z1430,Z1430⟩,⟨(R u49 Z2610 49),Z6706,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3300 127),(R Z7314 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5125,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6090,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R Z2800 u102 102),(R Z6826 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3557,(R Z7532 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,Z7839,(R u65 Z232 65)⟩,⟨Z988,Z5484,Z988,Z988⟩,⟨(R u108 Z2274 108),Z6318,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3051 127),Z7036,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4838,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5647,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2493 108),Z6556,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u94 Z3218 94),(R Z7202 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4988,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1478 94),(R Z5956 u68 68),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2673 u36 36),(R Z6732 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3357,Z7379,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),Z5188,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,Z6130,Z1978,Z1978⟩,⟨(R u127 Z2852 127),(R Z6871 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3618,(R Z7561 u88 88),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7566 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R (R Z5213 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2013,Z6140,Z2013,Z2013⟩,⟨Z2870,(R Z6880 u68 68),Z2870,Z2870⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1005,Z5504,Z1005,Z1005⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6338,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3068,Z7044,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),Z4856,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5661,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2509 49),Z6566,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3223 94),(R Z7208 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z648 79),Z5004,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5968 u68 68),Z1499,Z1499⟩,⟨Z2682,(R Z6742 u68 68),Z2682,Z2682⟩,⟨Z3378,Z7394,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7671,(R u1 Z42 1)⟩,⟨(R (R Z887 u17 17) u22 22),Z5253,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u100 Z2063 100),Z6176,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2907 u88 88),Z6907,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4737 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u86 Z1059 86),(R (R Z5527 u26 26) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2342,(R Z6378 u88 88),Z2342,Z2342⟩,⟨Z3108,(R Z7085 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z496,Z4894,Z496,Z496⟩,⟨Z1376,Z5741,Z1376,Z1376⟩,⟨(R u49 Z2543 49),Z6616,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3256 127),Z7253,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z703 94),Z5052,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6020 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6767 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,Z7458,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,Z7752,(R u65 Z127 65)⟩,⟨Z951,Z5299,Z951,Z951⟩,⟨(R (R Z2131 u97 97) u106 106),Z6224,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u113 Z2947 113),(R Z6955 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z4773,Z349,Z349⟩,⟨Z1154,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z1154,Z1154⟩,⟨Z2377,Z6434,Z2377,Z2377⟩,⟨(R u63 Z3140 63),Z7134,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4920,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,(R (R Z5803 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u113 Z2575 113),Z6668,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),Z7287,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5103 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6054,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6803 u68 68) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3519,(R Z7509 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3817,Z7793,(R u1 Z199 1)⟩,⟨Z977,(R (R Z5455 u38 38) u102 102),Z977,Z977⟩,⟨(R (R u42 Z2162 42) u44 44),Z6282,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7009,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z379,(R (R Z4815 u26 26) u90 90),Z379,Z379⟩,⟨Z1200,Z5604,Z1200,Z1200⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6484,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3201 u30 30),Z7170,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4967 u26 26) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1441 u90 90),Z5865,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2632 113),(R Z6714 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,Z7333,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z750 79),Z5147,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6844 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3578,(R Z7539 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7645,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R (R Z5223 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2028,Z6148,Z2028,Z2028⟩,⟨Z2875,Z6884,Z2875,Z2875⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5509 u26 26) u90 90),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2295,Z6346,Z2295,Z2295⟩,⟨Z3086,Z7050,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4870 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1287 u81 81),Z5693,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2515 49),Z6576,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z7213 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5011,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5978 u68 68),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2686,(R Z6747 u68 68),Z2686,Z2686⟩,⟨Z3417,(R Z7401 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,Z7677,(R u65 Z66 65)⟩,⟨(R u86 Z903 86),Z5265,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u100 Z2074 100),Z6186,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2911 u88 88),Z6914,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z4747,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u86 Z1109 86),(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2347,(R Z6392 u88 88),Z2347,Z2347⟩,⟨Z3112,(R Z7091 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4899,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1388,Z5748,Z1388,Z1388⟩,⟨(R u49 Z2547 49),Z6626,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),Z7261,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z707 94),Z5060,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1628 u30 30),Z6030,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2731 113),(R Z6776 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,Z7484,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3765,Z7758,(R Z139 u68 68)⟩,⟨(R Z964 u81 81),Z5309,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u42 Z2141 42),(R Z6238 u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2956 113),Z6972,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z359,Z4781,Z359,Z359⟩,⟨Z1174,(R (R Z5563 u26 26) u90 90),Z1174,Z1174⟩,⟨(R (R Z2395 u102 102) u106 106),Z6446,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3162 127),Z7143,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,(R (R Z4928 u38 38) u102 102),Z565,Z565⟩,⟨(R Z1418 u26 26),(R (R Z5807 u38 38) u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2594,Z6692,Z2594,Z2594⟩,⟨(R u127 Z3292 127),Z7291,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5109 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),Z6066,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2781,(R Z6817 u68 68),Z2781,Z2781⟩,⟨Z3536,(R Z7523 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3829,Z7819,(R u1 Z211 1)⟩,⟨Z981,Z5462,Z981,Z981⟩,⟨(R Z2212 u44 44),Z6292,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),Z7021,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z401 u68 68),(R (R Z4821 u26 26) u90 90),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R Z1204 u22 22),(R (R Z5621 u38 38) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2475 u44 44),Z6538,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3211,Z7176,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4976 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1445,Z5872,Z1445,Z1445⟩,⟨Z2645,(R Z6722 u68 68),Z2645,Z2645⟩,⟨Z3324,Z7340,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5161 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,Z6110,Z1917,Z1917⟩,⟨(R u127 Z2837 127),(R Z6856 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3591,(R Z7549 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3663,Z7651,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z791 79),(R (R Z5231 u26 26) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2039,Z6160,Z2039,Z2039⟩,⟨Z2884,Z6894,Z2884,Z2884⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3880,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5517 u26 26) u90 90),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2326,(R Z6361 u88 88),Z2326,Z2326⟩,⟨(R Z3096 u44 44),Z7058,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z455,(R (R Z4874 u38 38) u102 102),Z455,Z455⟩,⟨Z1355,(R (R Z5720 u38 38) u102 102),Z1355,Z1355⟩,⟨(R u113 Z2526 113),Z6588,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z7231,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R (R Z5026 u38 38) u102 102),Z689,Z689⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5994 u68 68),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2691,(R Z6754 u68 68),Z2691,Z2691⟩,⟨Z3437,(R Z7409 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7686,(R u65 Z70 65)⟩,⟨Z922,(R (R Z5279 u38 38) u102 102),Z922,Z922⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6930,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4751,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R Z5538 u26 26) u90 90),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2352,Z6402,Z2352,Z2352⟩,⟨(R u108 Z3116 108),Z7108,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4904,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,Z5752,Z1393,Z1393⟩,⟨(R u49 Z2551 49),Z6640,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3264,Z7274,Z3264,Z3264⟩⟩,⟨⟨(R u94 Z711 94),Z5067,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1644 94),Z6038,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2739 113),(R (R Z6793 u68 68) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3493,(R Z7494 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z158,Z3793,Z7766,Z158⟩,⟨(R Z969 u81 81),(R (R Z5420 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u42 Z2145 42),Z6256,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2976,Z6992,Z2976,Z2976⟩⟩,⟨⟨Z366,(R (R Z4804 u38 38) u102 102),Z366,Z366⟩,⟨(R Z1180 u88 88),(R (R Z5576 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6460,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3166 127),Z7156,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z582,Z4936,Z582,Z582⟩,⟨Z1427,(R (R Z5812 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2598 49),Z6700,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3297 127),(R Z7310 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5116,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1847 100),Z6080,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u86 Z2792 86),(R Z6822 u68 68),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3550,(R Z7528 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3847,Z7829,(R u65 Z225 65)⟩,⟨Z985,(R (R Z5478 u38 38) u102 102),Z985,Z985⟩,⟨(R u108 Z2219 108),Z6310,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3045 127),Z7033,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4827,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1251,Z5630,Z1251,Z1251⟩,⟨(R Z2479 u44 44),Z6546,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3215,(R Z7188 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4982 u38 38) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1469 u30 30),Z5938,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2670 u36 36),(R Z6729 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3351,Z7359,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z759 15),Z5182,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6118,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2847 127),(R Z6867 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R Z7554 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3684,Z7659,(R u1 Z38 1)⟩,⟨Z810,(R (R Z5238 u38 38) u102 102),Z810,Z810⟩,⟨(R (R Z2053 u36 36) u38 38),Z6168,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2896,Z6899,Z2896,Z2896⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨(R u86 Z1052 86),(R (R Z5521 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2338,(R Z6368 u88 88),Z2338,Z2338⟩,⟨Z3101,Z7067,Z3101,Z3101⟩⟩,⟨⟨(R u42 Z472 42),Z4879,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1369,(R (R Z5724 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2534 113),Z6596,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),Z7236,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z695 u30 30),Z5035,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6008 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,(R Z6761 u68 68),Z2700,Z2700⟩,⟨Z3452,Z7445,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7737,(R u1 Z91 1)⟩,⟨(R Z941 u17 17),(R (R Z5283 u38 38) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2121,Z6212,Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z6947 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4763,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u42 Z2360 42),Z6416,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3125 63),Z7116,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4912 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1401,(R (R Z5793 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2571 113),Z6658,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3268 63),Z7279,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z715,(R (R Z5093 u38 38) u102 102),Z715,Z715⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6046 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2750,(R (R Z6798 u68 68) u88 88),Z2750,Z2750⟩,⟨Z3500,(R Z7504 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3810,Z7774,(R Z165 u36 36)⟩,⟨Z973,(R (R Z5427 u26 26) u90 90),Z973,Z973⟩,⟨(R u42 Z2155 42),Z6270,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3002,Z6999,Z3002,Z3002⟩⟩,⟨⟨Z375,Z4811,Z375,Z375⟩,⟨Z1190,(R (R Z5585 u26 26) u90 90),Z1190,Z1190⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6472,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3185,Z7162,Z3185,Z3185⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4957 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1437,(R (R Z5816 u38 38) u102 102),Z1437,Z1437⟩,⟨(R u113 Z2621 113),Z6708,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3316,(R Z7316 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5129 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1856 100),Z6092,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2806,(R Z6827 u68 68),Z2806,Z2806⟩,⟨Z3559,(R Z7535 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,Z7841,(R u65 Z233 65)⟩,⟨Z989,Z5486,Z989,Z989⟩,⟨(R u108 Z2275 108),Z6322,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3056 127),Z7037,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4840 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1273,Z5648,Z1273,Z1273⟩,⟨Z2494,Z6558,Z2494,Z2494⟩,⟨(R u94 Z3219 94),(R Z7203 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z643,Z4989,Z643,Z643⟩,⟨(R u94 Z1479 94),(R Z5958 u68 68),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2678,(R (R Z6734 u68 68) u88 88),Z2678,Z2678⟩,⟨Z3359,Z7385,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z763 15),Z5189,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2001,Z6132,Z2001,Z2001⟩,⟨Z2855,(R Z6872 u68 68),Z2855,Z2855⟩,⟨Z3619,(R Z7562 u88 88),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35183 ok35183)

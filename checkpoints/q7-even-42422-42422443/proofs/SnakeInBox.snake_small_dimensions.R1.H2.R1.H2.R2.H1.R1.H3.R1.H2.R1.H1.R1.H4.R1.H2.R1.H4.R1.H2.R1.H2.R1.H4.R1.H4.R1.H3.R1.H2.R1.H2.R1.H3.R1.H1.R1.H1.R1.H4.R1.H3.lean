import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s39366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 9932767252) (lf 57349)) (node (lf 1319067) (lf 981891930814890000) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 85772107743256) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 9298167939321234718810) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907719) (lf 3490073) (lf 8560199067492894195748) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 1008900885470511148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463941) (lf 8855301932278463594524) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314407980) (lf 12819152934) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 87970662170760) (lf 3522881) (lf 111063023042616) (lf 87970662170760)) (node (lf 91277957943849737030778894) (lf 102265520816186) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12617996332616565440534) (lf 102266795671606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275))) (node (node (lf 88520954912905) (lf 3342697) (lf 8707746009480191049784) (lf 88520954912905)) (node (lf 1116998273120780440) (lf 5756068777307456864272) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 963872580610719802) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 1044950569250971730) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597575) (lf 8658067577) (lf 7748515297854340235284) (lf 1597575)) (node (lf 2214830105) (lf 927831143637172248) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 10201235480) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 891787499385962504) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1269899) (lf 3195173) (lf 107763280150566) (lf 1269899)) (node (lf 127555698196616) (lf 1135014320159031342) (lf 127555698196616) (lf 127555698196616)) (node (lf 131405532717255) (lf 9298167905236374257692) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484269) (lf 860285396771553322) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 3244363) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 1135012670153392192) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843353) (lf 117660629778496) (lf 1843353) (lf 1843353)) (node (lf 139104933028083) (lf 1004410481660166204) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107127827) (lf 3252619) (lf 1098981670956695612) (lf 6107127827)) (node (lf 138001260109979) (lf 8855139796094808195088) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 1135012667535818816) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846315707) (lf 7231790284410349322248) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074084997) (lf 17249018049) (lf 6789167521225479897124) (lf 11074084997)) (node (lf 15100813465) (lf 13087506460) (lf 15100813465) (lf 15100813465)) (node (lf 15503909063) (lf 927825091759816728) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 1004400583371014164) (lf 16712016101) (lf 16712016101))) (node (node (lf 1417361) (lf 3457325) (lf 103365502009386) (lf 1417361)) (node (lf 129204361715851) (lf 14631067738) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 8264961094718503436332) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 12617244732) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771907383428) (lf 3359063) (lf 127556905664586) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 117658683621460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 16107044948) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 1062957271447494724) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521685) (lf 3383707) (lf 8707908145663846449220) (lf 51129505521685)) (node (lf 68723570745373) (lf 131951059927056) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 9150548944137946316878) (lf 1892547) (lf 1892547)) (node (lf 114852565098911132447113276) (lf 9127460872) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 8560090981101837107236) (lf 13355786375)) (node (lf 1315106069256880132) (lf 1080953531236483100) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 58829979639883) (lf 7600842270470639566876) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 12819136548) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 3522871) (lf 882798990822244394) (lf 11745239183)) (node (lf 11611234469) (lf 927841589735833654) (lf 11611234469) (lf 11611234469)) (node (lf 51132995625029) (lf 9298167914032467279916) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 14765514844) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1253401) (lf 3408225) (lf 134155988795496) (lf 1253401)) (node (lf 66524816023607) (lf 1135024766928781398) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 138554572243056) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872496543863466164280) (lf 1004418179181199434) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832345237) (lf 774708755769425936) (lf 14832345237) (lf 14832345237)) (node (lf 1135012671898615964) (lf 9150512881256066826256) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7852564549) (lf 1117012562409111636) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513900345131228) (lf 7231862348601457147924) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155655) (lf 2056439) (lf 129752305074196) (lf 155655)) (node (lf 1826977) (lf 1080971122617221136) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 9297861658262689251352) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040927463) (lf 9298240000213807661152) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 3391773) (lf 8117513238520078680100) (lf 9731907717)) (node (lf 12416508041) (lf 1135001675037114412) (lf 12416508041) (lf 12416508041)) (node (lf 1941707) (lf 8855364982673246896156) (lf 1941707) (lf 1941707)) (node (lf 16175177963) (lf 1004410480183771174) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570207763) (lf 3227973) (lf 127555697705016) (lf 5570207763)) (node (lf 131403384938639) (lf 981886984287633466) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650899) (lf 123157516910646) (lf 16577650899) (lf 16577650899)) (node (lf 16309182643) (lf 1044940128856637490) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876937) (lf 3309933) (lf 8707854095871248138296) (lf 10268876937)) (node (lf 32439015923739) (lf 7084234350616960499728) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 9298167921729048674362) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 1098993765584617535) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 9002902902068126203924) (lf 1335443)) (node (lf 2214797329) (lf 963877532842246168) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 131951596797976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311524) (lf 122604673957896) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476885643) (lf 3326245) (lf 127554489745446) (lf 11476885643)) (node (lf 58827026571307) (lf 13087752250) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998051014) (lf 100067101294636) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 1004413778987139114) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182728842672787832836) (lf 3490127) (lf 120959433146436) (lf 10182728842672787832836)) (node (lf 1089971177395601554) (lf 963883580894396494) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 136352327729216) (lf 1794139) (lf 1794139)) (node (lf 138555110105330) (lf 1044940129527726140) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10537361555) (lf 3449251) (lf 8117459212916736180292) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 8855211853688846254096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 9298167925027583557696) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 6567779555349635563528) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 9482761497348356702400) (lf 101166076067876) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 878304192388087836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630405) (lf 1008889885857841176) (lf 1630405) (lf 1630405)) (node (lf 16712081641) (lf 909808494965243924) (lf 16712081641) (lf 16712081641))) (node (node (lf 774704907479498884) (lf 3457327) (lf 11409162282) (lf 774704907479498884)) (node (lf 8633859947400709554314) (lf 15033172035) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222141603906) (lf 8265006130714777223212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 14966882372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838675991) (lf 3490135) (lf 14764703824) (lf 5838675991)) (node (lf 135802102669491) (lf 123156241842260) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 123159664394326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781975) (lf 909835982755938374) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 9003002008747719229510) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 8264961079325340647440) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925283) (lf 9298140911126400680014) (lf 1925283) (lf 1925283)) (node (lf 139105067245757) (lf 129751499767816) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355901063) (lf 3375377) (lf 828752496758816804) (lf 13355901063)) (node (lf 1368103) (lf 1135014318951071772) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 113260167282716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 882810541331480612) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3326265) (lf 103366038880306) (lf 11745222791)) (node (lf 15906218155) (lf 963877534855512118) (lf 15906218155) (lf 15906218155)) (node (lf 46734814781461) (lf 11677630510) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541480) (lf 15570108511) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 31338296188949) (lf 3514795) (lf 8560172053591711318066) (lf 31338296188949)) (node (lf 1405189058262908952) (lf 1080983770423492698) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12839492374438441811996) (lf 8265006136212335362102) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712130805) (lf 1062960569982378058) (lf 16712130805) (lf 16712130805))) (node (node (lf 270363) (lf 819744752043212816) (lf 270363) (lf 270363)) (node (lf 516143) (lf 1080943082922999824) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1135030259721961556) (lf 16443580645) (lf 16443580645)) (node (lf 9335178535360133824700) (lf 9002749779680795328532) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1106053) (lf 2023663) (lf 8117396136133673811988) (lf 1106053)) (node (lf 1826971) (lf 734172511369134104) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 8264916047727113371672) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 860277697908342792) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187977) (lf 3522845) (lf 9003001990056021557284) (lf 1187977)) (node (lf 15637880997) (lf 878301994572759086) (lf 15637880997) (lf 15637880997)) (node (lf 1941725) (lf 1080949679992766492) (lf 1941725) (lf 1941725)) (node (lf 139104396091621) (lf 1004418176765280294) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3162439) (lf 108864268189756) (lf 10403094675)) (node (lf 1071961176664227982) (lf 1080966176089964602) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 105565599039546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415253) (lf 1099000916571226162) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416458905) (lf 3375473) (lf 7748515319844572790844) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 9297843639466133225488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 8265069192104676802624) (lf 1827023) (lf 1827023)) (node (lf 8389615675) (lf 1062970465587028060) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 8657969217) (lf 1098959680724140052) (lf 1409359877)) (node (lf 6509830161) (lf 1080971123154092056) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 8264961083723387158552) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1044909887320743944) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187979) (lf 3326247) (lf 8117414160427787976742) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 13826023502) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092016033906830) (lf 11543412780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 990885382885965866) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981046450943836164) (lf 3342673) (lf 13288210502) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 1008919577168183374) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 119860592590926) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 3219847) (lf 9002920942854914785348) (lf 12550627475)) (node (lf 35738222026781) (lf 100065222246416) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 981897974504915022) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889558125) (lf 9002749773083725561864) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 111061680865316) (lf 1006706695)) (node (lf 417827) (lf 89620667334684) (lf 417827) (lf 417827)) (node (lf 1630345) (lf 8043744270026546003992) (lf 1630345) (lf 1630345)) (node (lf 7449976939) (lf 990873288258060308) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154255887) (lf 3195187) (lf 129753781469226) (lf 3154255887)) (node (lf 33538124898341) (lf 16644333688) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953375891) (lf 9150512896649229615148) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856913489) (lf 13556768842) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282175639) (lf 3440987) (lf 120960372670546) (lf 12282175639)) (node (lf 135801968418983) (lf 138546787287075) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 123159932829786) (lf 53332555817045) (lf 53332555817045)) (node (lf 2039929) (lf 990900776048754758) (lf 2039929) (lf 2039929))) (node (node (lf 10537361557) (lf 13086916643) (lf 1098999263142838352) (lf 10537361557)) (node (lf 139101174472877) (lf 9297996761853464100880) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 9298239990318203011150) (lf 1876069) (lf 1876069)) (node (lf 141304224719069) (lf 8117414143935113560072) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13745036271623) (lf 3195157) (lf 8560136017098110894116) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 878301994438541356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698537163) (lf 123155772080156) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 1004413778584485924) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3473723) (lf 115460666966066) (lf 1187857)) (node (lf 15906349229) (lf 1008913531129298998) (lf 15906349229) (lf 15906349229)) (node (lf 64327672045589) (lf 138550143057966) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255348851) (lf 15838576735) (lf 8255348851) (lf 8255348851))) (node (node (lf 10330428896601853558792) (lf 3228003) (lf 8117414170323392626744) (lf 10330428896601853558792)) (node (lf 136902151184567) (lf 1117015863829921888) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353243) (lf 1008906378532257846) (lf 16980353243) (lf 16980353243)) (node (lf 16712130745) (lf 122609640030288) (lf 16712130745) (lf 16712130745))) (node (node (lf 221207) (lf 864780748316999696) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 9298122862643030704144) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 8265123247394833252438) (lf 15906676933) (lf 15906676933)) (node (lf 1056863) (lf 9002758786880050085908) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1597573) (lf 1958079) (lf 8117414150532183326740) (lf 1597573)) (node (lf 1564815) (lf 13087473688) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 100065759117336) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 14966390792) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885902347) (lf 3473695) (lf 93469628776486) (lf 2885902347)) (node (lf 127555698213028) (lf 963877534318641198) (lf 127555698213028) (lf 127555698213028)) (node (lf 61028331806795) (lf 8265123215508996046876) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177901) (lf 1099000915765919782) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 3293511) (lf 120958896275516) (lf 14161207443)) (node (lf 11289920813158002606098) (lf 927847087293972544) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2040023) (lf 136351925076026) (lf 2040023) (lf 2040023)) (node (lf 13724936103172250681444) (lf 1004418177973239864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946378259) (lf 3539313) (lf 8117459208518689669180) (lf 1946378259)) (node (lf 138001394393267) (lf 7600761199080276983824) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 981890277923520576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599019) (lf 1062977062656868447) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 17249050849) (lf 9003001981259928535060) (lf 4630683653)) (node (lf 12953329821) (lf 774708756574732316) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 7600923333064909127704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908967) (lf 860280997248581652) (lf 1908967) (lf 1908967))) (node (node (lf 10537279621) (lf 3309867) (lf 891803991053746214) (lf 10537279621)) (node (lf 102815948431499) (lf 1597524) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192721) (lf 131952938975276) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 14966734898) (lf 16175194343) (lf 16175194343))) (node (node (lf 702645114753925252) (lf 3293523) (lf 129755660517446) (lf 702645114753925252)) (node (lf 65424767508519) (lf 1080977173353726030) (lf 65424767508519) (lf 65424767508519)) (node (lf 104575551798932480008470554) (lf 138552290541646) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147447) (lf 990899676537126980) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 3441021) (lf 8117513256112264724548) (lf 14698373275)) (node (lf 68723570860061) (lf 9664364560) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1135020364117213262) (lf 1876163) (lf 1876163)) (node (lf 68726792364093) (lf 101164197019656) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 127554355527716) (lf 4765048839)) (node (lf 1466531) (lf 981874339434151964) (lf 1466531) (lf 1466531)) (node (lf 15637979273) (lf 94568469331996) (lf 15637979273) (lf 15637979273)) (node (lf 8255266891) (lf 1098983322371915796) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723143) (lf 3326259) (lf 7453331375972059414570) (lf 5301723143)) (node (lf 1351112876580225060) (lf 16913031292) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 981902380672499858) (lf 1135001672419541036) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577380161132323242088) (lf 778320) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159239) (lf 3244381) (lf 127558113624156) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 1008923977362178134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 131956428636256) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 1099000917913403462) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914654638229) (lf 734170311808974864) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730668) (lf 8855301925681393827856) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047258149) (lf 1080981565829988436) (lf 7047258149) (lf 7047258149)) (node (lf 139104664527069) (lf 945830694042075144) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1188959098322862084) (lf 3375385) (lf 8707745998485074772004) (lf 1188959098322862084)) (node (lf 12282290311) (lf 927836092177694764) (lf 12282290311) (lf 12282290311)) (node (lf 14698504331) (lf 8264979100320919928860) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930605) (lf 1004423674189283364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023081257508878) (lf 3408193) (lf 134152364916786) (lf 1225023081257508878)) (node (lf 61026049777679) (lf 1135014320695902262) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879316) (lf 1116988373153251374) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896691) (lf 16375513183) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 3211625) (lf 7453367412465659838520) (lf 101715094462613)) (node (lf 12953526425) (lf 1117024662070427760) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 9150666024534118629430) (lf 15101304989) (lf 15101304989)) (node (lf 16712114409) (lf 134153237332048) (lf 16712114409) (lf 16712114409))) (node (node (lf 188431) (lf 107212048072720) (lf 188431) (lf 188431)) (node (lf 11806492703664705601592) (lf 9298167898639304491024) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15369543845) (lf 9150593984532266614870) (lf 15369543845) (lf 15369543845)) (node (lf 974959) (lf 103364025614356) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 90117) (lf 2105583) (lf 115458653700116) (lf 90117)) (node (lf 1319063) (lf 1008895936393117712) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 6862891440528599253016) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 9298239996915272777818) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907719) (lf 3522841) (lf 945846087204864036) (lf 9731907719)) (node (lf 12416508069) (lf 1008913530458210348) (lf 12416508069) (lf 12416508069)) (node (lf 1663173) (lf 7896134290838605381660) (lf 1663173) (lf 1663173)) (node (lf 13429788191944845590572) (lf 14966636582) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1204243) (lf 3547567) (lf 12348686392) (lf 1204243)) (node (lf 96218744414351) (lf 107214866645050) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 105565330604086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 105015306485810) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715631349909) (lf 3178861) (lf 9002893914660080746552) (lf 101715631349909)) (node (lf 1531963) (lf 6346364587667236257808) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 981886979388637242) (lf 794719) (lf 794719)) (node (lf 17249018041) (lf 1062964973599031378) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1204363) (lf 8658067569) (lf 8117450179329202356244) (lf 1204363)) (node (lf 2214830097) (lf 927848735823216664) (lf 2214830097) (lf 2214830097)) (node (lf 1459221260487139394) (lf 117657945423896) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860044900) (lf 1004411577682149384) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1400971) (lf 3227941) (lf 108862791794726) (lf 1400971)) (node (lf 1400875) (lf 12215148598) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 9298239962830412316700) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167084) (lf 860290894329774122) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 3293515) (lf 111063828348996) (lf 1220629)) (node (lf 133603213598867) (lf 113255335444515) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950489) (lf 119859653066816) (lf 16711950489) (lf 16711950489)) (node (lf 139104933028069) (lf 1004413780195098684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107127819) (lf 3375481) (lf 8117513251714218213436) (lf 6107127819)) (node (lf 7010609527555859234970) (lf 9297861653864642740240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 8043744292016778559552) (lf 843877) (lf 843877)) (node (lf 16846250203) (lf 7748299118475156291592) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1220741) (lf 17248952545) (lf 765702101975515172) (lf 1220741)) (node (lf 12953329809) (lf 819744752848519196) (lf 12953329809) (lf 12953329809)) (node (lf 14430036103) (lf 7896134288639582126104) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 1004410478975811604) (lf 16712016101) (lf 16712016101))) (node (node (lf 1286277) (lf 3359023) (lf 107763548586026) (lf 1286277)) (node (lf 129205167022219) (lf 14631329882) (lf 129205167022219) (lf 129205167022219)) (node (lf 63227757764691) (lf 8264979109117012951084) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911055) (lf 14966816828) (lf 16040911055) (lf 16040911055))) (node (node (lf 85772108734596) (lf 3408215) (lf 129755928952906) (lf 85772108734596)) (node (lf 93696104730989123407757334) (lf 117660831105108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 16643981396) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130743) (lf 1062972120760156228) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569877) (lf 3408255) (lf 9003056050843736145988) (lf 51131384569877)) (node (lf 106115557187757) (lf 136349106503696) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892515) (lf 9298122896727891165262) (lf 1892515) (lf 1892515)) (node (lf 114852675792886373586534460) (lf 115457848393736) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208351879) (lf 3260681) (lf 6936804524210208047140) (lf 11208351879)) (node (lf 11611185285) (lf 1080971123422527516) (lf 11611185285) (lf 11611185285)) (node (lf 50033081278475) (lf 100066027552796) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 11006631972) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 3178809) (lf 8560172049193664806954) (lf 13892722831)) (node (lf 130303739125925) (lf 927848737836482614) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327672045651) (lf 9150666019036560490540) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731837160) (lf 14967079004) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13745439023113) (lf 3440993) (lf 134156257230956) (lf 13745439023113)) (node (lf 66524279136281) (lf 1008926174237950042) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 138555109113976) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872528070710259417144) (lf 990902975072010314) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121508719730837) (lf 878297594512916496) (lf 121508719730837) (lf 121508719730837)) (node (lf 532543) (lf 9298086833846011674640) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1135026961187029076) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131196) (lf 7748371182666264117268) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 286727) (lf 2056431) (lf 134150351650836) (lf 286727)) (node (lf 1269911) (lf 1116982327450206224) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 6420241640352802766872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 9298276029010826690656) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778629) (lf 3440925) (lf 8560235096289913225252) (lf 10268778629)) (node (lf 15637880999) (lf 1135014320024813612) (lf 15637880999) (lf 15637880999)) (node (lf 15906611397) (lf 963856087936303132) (lf 15906611397) (lf 15906611397)) (node (lf 16980484331) (lf 1004411579695415334) (lf 16980484331) (lf 16980484331))) (node (node (lf 5570256915) (lf 3260741) (lf 129754720993336) (lf 5570256915)) (node (lf 855780147877691534) (lf 981891933633462330) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134423) (lf 131953610063926) (lf 14430134423) (lf 14430134423)) (node (lf 9224480056519836713138) (lf 1062954527366152242) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416393365) (lf 3342701) (lf 9003002001051137835064) (lf 12416393365)) (node (lf 67623924949035) (lf 684626313834856464) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843423) (lf 9298239979323086733370) (lf 1843423) (lf 1843423)) (node (lf 8389615731) (lf 1098993770618060882) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1597587) (lf 8658034785) (lf 7748542319452104507412) (lf 1597587)) (node (lf 4362346521) (lf 981891931351760920) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 136349643374616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098150) (lf 1004418174752014344) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624369291) (lf 3162407) (lf 129753513033766) (lf 13624369291)) (node (lf 58827026554891) (lf 12886237248) (lf 58827026554891) (lf 58827026554891)) (node (lf 999912930287337614) (lf 102266124582956) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 945860936517435434) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 127556503011396) (lf 83418980732527781374738436)) (node (lf 1089973376418857106) (lf 963883583041880142) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 138551351017536) (lf 51133398278219) (lf 51133398278219)) (node (lf 136355885498596) (lf 1062972120223285308) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10537361547) (lf 3506553) (lf 8707755023276515573828) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 9150359758868735950864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843843) (lf 9150666030031676768320) (lf 843843) (lf 843843)) (node (lf 68727732084845) (lf 7305649318299359805448) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221666949) (lf 3162371) (lf 103365099356196) (lf 13221666949)) (node (lf 303139) (lf 864780749122306076) (lf 303139) (lf 303139)) (node (lf 15637995717) (lf 1080947480969510936) (lf 15637995717) (lf 15637995717)) (node (lf 1974505) (lf 1004413777510744084) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 3506479) (lf 115460130095146) (lf 1171471)) (node (lf 8633913990596238000266) (lf 15033983072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 8855301941074556616748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 13289119814) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 3539287) (lf 15570108496) (lf 5838921751)) (node (lf 101717107859607) (lf 123158389325908) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 131955757547606) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781943) (lf 122608834707526) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020239958042) (lf 3539327) (lf 9002956974950468698186) (lf 10478164998020239958042)) (node (lf 139100906021037) (lf 9150404794865009737744) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 9150593980134220103758) (lf 1990851) (lf 1990851)) (node (lf 139105067180221) (lf 134149546344456) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 8117396144929766834212) (lf 13356032135)) (node (lf 56628540203047) (lf 11544059948) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 10469670940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 1004410480049553444) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3359035) (lf 107764085456946) (lf 13892706439)) (node (lf 12684992677) (lf 981884785264377910) (lf 12684992677) (lf 12684992677)) (node (lf 64327135158293) (lf 123156980039726) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663525096) (lf 15571083368) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 31337759285257) (lf 3539297) (lf 8707746006181656166450) (lf 31337759285257)) (node (lf 1405189058732695576) (lf 1135026963804553306) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 15101305051) (lf 8855301946572114755638) (lf 15101305051) (lf 15101305051)) (node (lf 136905775554745) (lf 1062972121162809418) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270359) (lf 878301992559493136) (lf 270359) (lf 270359)) (node (lf 1581247) (lf 1116971880478834704) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 1117024657037197396) (lf 15638241477) (lf 15638241477)) (node (lf 9445872510601273245884) (lf 91269397528596) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1138821) (lf 2023647) (lf 9002839851673342902292) (lf 1138821)) (node (lf 1237135) (lf 878287699444989976) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 8855211858086892765208) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1004392885984198664) (lf 16040911015) (lf 16040911015))) (node (node (lf 1253513) (lf 3359007) (lf 8707908128071660404772) (lf 1253513)) (node (lf 15637717129) (lf 878304193596047406) (lf 15637717129) (lf 15637717129)) (node (lf 129757137682628) (lf 1116978477548601372) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177957) (lf 1004423674323501094) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 3211591) (lf 111063291478076) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1080971125435793466) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843415) (lf 12482936890) (lf 1843415) (lf 1843415)) (node (lf 68727597867093) (lf 860290895269298232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393353) (lf 3457393) (lf 8117450201319434911804) (lf 12416393353)) (node (lf 94905178124558541550600218) (lf 85771570872336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 8855365002464456196160) (lf 1843297) (lf 1843297)) (node (lf 8255332443) (lf 1062972122370768988) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 2483101701) (lf 8657838145) (lf 8117513229723985657876) (lf 2483101701)) (node (lf 6510092321) (lf 1116999920173121560) (lf 6510092321) (lf 6510092321)) (node (lf 47834057990151) (lf 8855256894083166552088) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145191) (lf 1062972116733624328) (lf 16175145191) (lf 16175145191))) (node (node (lf 11611119755) (lf 3162411) (lf 7748515307749944885286) (lf 11611119755)) (node (lf 102816082665643) (lf 688163) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 117659287601196) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 1062954526829281322) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981046451145187332) (lf 3162451) (lf 115462009143366) (lf 10182981046451145187332)) (node (lf 31339772796951) (lf 1008919579315667022) (lf 31339772796951) (lf 31339772796951)) (node (lf 50033349713947) (lf 123159127523406) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147507) (lf 1004413780731969604) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111123) (lf 3375485) (lf 945863679390908484) (lf 14698111123)) (node (lf 68723839311931) (lf 102264245534736) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1008919572671791182) (lf 1892581) (lf 1892581)) (node (lf 68727329366109) (lf 91268592222216) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1543577607) (lf 3227907) (lf 11006509092) (lf 1543577607)) (node (lf 1351843) (lf 107212853379100) (lf 1351843) (lf 1351843)) (node (lf 15637995657) (lf 9150593950447406153752) (lf 15637995657) (lf 15637995657)) (node (lf 7315742795) (lf 1062954525352886292) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3227955) (lf 134151828045866) (lf 5301739535)) (node (lf 59926403964965) (lf 16644595832) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092909203) (lf 9298086849239174463532) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926084186217) (lf 14966931530) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429659287) (lf 3473755) (lf 127557442535506) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 138546787287107) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 131956025983066) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440393833) (lf 1004423676470984774) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386186389) (lf 117658683621443) (lf 9003002015344788996178) (lf 103914386186389)) (node (lf 139101174472861) (lf 7600923328666862616592) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 9298276019115222040654) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719037) (lf 7748515291257270468616) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13745036271621) (lf 3277077) (lf 7748515306650433257508) (lf 13745036271621)) (node (lf 12282355879) (lf 837764099630121004) (lf 12282355879) (lf 12282355879)) (node (lf 15772278987) (lf 131951865233436) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 122606553006116) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361898505) (lf 3506491) (lf 120958225186866) (lf 44531361898505)) (node (lf 1062952877763674276) (lf 1080963977066709046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 9150422825756193669166) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 15839518828) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330428900450345598984) (lf 3309923) (lf 8707709980683172020280) (lf 10330428900450345598984)) (node (lf 12416639129) (lf 1117015865977405536) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 1080963973643927606) (lf 14832853149) (lf 14832853149)) (node (lf 141303956283625) (lf 120959097602128) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221199) (lf 927831143100301328) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 8265123208911926280208) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 9150566962934502342742) (lf 15906676901) (lf 15906676901)) (node (lf 1007735) (lf 93468420816916) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1138823) (lf 1827007) (lf 9002857866071852417044) (lf 1138823)) (node (lf 1826959) (lf 878301993096364056) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 102264782405656) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 860290892048072712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033385995) (lf 3490079) (lf 97867675353126) (lf 5033385995)) (node (lf 127554490237064) (lf 981891932828155950) (lf 127554490237064) (lf 127554490237064)) (node (lf 61028197556295) (lf 8855419025868775440412) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 12819185706) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 3342663) (lf 127555966140476) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 981890282822516800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761433) (lf 138550948364346) (lf 1761433) (lf 1761433)) (node (lf 13724918087124272316500) (lf 1004423675531460664) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1946378251) (lf 3178869) (lf 909830484191166524) (lf 1946378251)) (node (lf 103916399583387) (lf 702640712344371216) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 1008911876090396736) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980599003) (lf 1099008064269221996) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630814725) (lf 17249050817) (lf 91270471270436) (lf 4630814725)) (node (lf 15100813469) (lf 878296495806578716) (lf 15100813469) (lf 15100813469)) (node (lf 14430101703) (lf 8265006119719660945432) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803301) (lf 12819005460) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187973) (lf 3326251) (lf 9002956955159259398182) (lf 1187973)) (node (lf 129205167038635) (lf 14362632278) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513271053890756686) (lf 136350985551916) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194319) (lf 12819300408) (lf 16175194319) (lf 16175194319))) (node (node (lf 702645114753925252) (lf 3375445) (lf 134153707094086) (lf 702645114753925252)) (node (lf 30239992635415) (lf 1117005968225271886) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 14362001492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798679) (lf 1004423676336767044) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 3506557) (lf 8560235113882099269700) (lf 1286173)) (node (lf 35738221912093) (lf 117657408552976) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876131) (lf 8043744299713359953998) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672658419804) (lf 103363220307976) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 129753378816036) (lf 9597689991)) (node (lf 1351717) (lf 981891931620196380) (lf 1351717) (lf 1351717)) (node (lf 1908873) (lf 8043555121041219354652) (lf 1908873) (lf 1908873)) (node (lf 7181262891) (lf 1099000914557960212) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3359031) (lf 8117414162626811232298) (lf 5301985295)) (node (lf 1351139265865949226) (lf 837769597188259894) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1089988771729391762) (lf 9298140892434703007788) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323242064) (lf 1826896) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14429642887) (lf 3277149) (lf 129757136912476) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 1080981569252753494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 136354475212896) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926621024313) (lf 111063492853834) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12684894365) (lf 878285499884830736) (lf 12684894365) (lf 12684894365)) (node (lf 1135012671898730652) (lf 9150449830861283524624) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 1135024762163740756) (lf 7852630117) (lf 7852630117)) (node (lf 139104664527037) (lf 9002956938666584981512) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1188963496369373188) (lf 3408153) (lf 9002893903664964468772) (lf 1188963496369373188)) (node (lf 15503646887) (lf 107213927120940) (lf 15503646887) (lf 15503646887)) (node (lf 129206509461643) (lf 8855274910680699322396) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 1062972118612672548) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035389081661512728584) (lf 3440961) (lf 103366441533496) (lf 10035389081661512728584)) (node (lf 11142112669538808283150) (lf 864793393975787578) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262509764628) (lf 1135002771931168814) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846332147) (lf 16376389748) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893333) (lf 3228009) (lf 882806687403638840) (lf 10268893333)) (node (lf 16711688377) (lf 1135039058432458864) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 864793388674187322) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905641238713) (lf 134155384815696) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778263) (lf 963859940119330832) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 9150666003643397701648) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 9298167937122211463254) (lf 1892455) (lf 1892455)) (node (lf 974943) (lf 107762072190996) (lf 974943) (lf 974943)))))) (node (node (node (node (node (lf 155653) (lf 2105567) (lf 120956211920916) (lf 155653)) (node (lf 1319055) (lf 1008913528579162128) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 7084252369413516525592) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 9298276025712291807322) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268778631) (lf 3244315) (lf 990882084149657636) (lf 10268778631)) (node (lf 11208532105) (lf 1080958479508570156) (lf 11208532105) (lf 11208532105)) (node (lf 15906611403) (lf 8043708243428550230044) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314358828) (lf 1004400584578973734) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1812111379) (lf 3178821) (lf 115461069619256) (lf 1812111379)) (node (lf 131403384971431) (lf 963872585778118714) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 12214501430) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315731) (lf 945860937054306354) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805780629) (lf 3195245) (lf 8117513249515194957880) (lf 10805780629)) (node (lf 33539064487979) (lf 83572547584016) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1116994970223018042) (lf 778331) (lf 778331)) (node (lf 16712016057) (lf 1062964968028889170) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1335435) (lf 8658067553) (lf 9002893894868871446548) (lf 1335435)) (node (lf 4362346525) (lf 107212584943640) (lf 4362346525) (lf 4362346525)) (node (lf 1459212463387459588) (lf 119856968712216) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196226605860044900) (lf 909801897895477256) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1663115) (lf 3260709) (lf 11140726822) (lf 1663115)) (node (lf 32438747504683) (lf 13087719478) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 95669054717996) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 882810541734133802) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 3359055) (lf 13153992772) (lf 46730922074131)) (node (lf 837769598262853778) (lf 113260637093966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2039961) (lf 123158187999296) (lf 2039961) (lf 2039961)) (node (lf 1135043461982863588) (lf 1004418178241675324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107389979) (lf 3408249) (lf 8560280145480326545468) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 94567664025616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 8855446067257749012544) (lf 876645) (lf 876645)) (node (lf 16846250171) (lf 9002677715489687502856) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1351813) (lf 17248952513) (lf 8560054952304818077732) (lf 1351813)) (node (lf 15100813457) (lf 878301993364799516) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 9150512885654113337368) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908965) (lf 891794096455729172) (lf 1908965) (lf 1908965))) (node (node (lf 1417349) (lf 3408175) (lf 108863060230186) (lf 1417349)) (node (lf 6862972516324592599178) (lf 15033172003) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 63228026200147) (lf 7600923344060025405484) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040911023) (lf 13154902084) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 3424599) (lf 134153975529546) (lf 1237015)) (node (lf 101717107957927) (lf 119857706909780) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 16912449620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880279) (lf 1098986074036666436) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478020867438799962132) (lf 3441023) (lf 9003074065242245660740) (lf 10478020867438799962132)) (node (lf 106115557187741) (lf 138548129792016) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 8265123242996786741326) (lf 1990891) (lf 1990891)) (node (lf 139105067245805) (lf 120955406614536) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 7305739405685070168100) (lf 13355835527)) (node (lf 15369347237) (lf 1116982328255512604) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607051) (lf 102265050841116) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943819) (lf 14966620196) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3211577) (lf 9003001993354556440618) (lf 11745222795)) (node (lf 12684992683) (lf 100066497560630) (lf 12684992683) (lf 12684992683)) (node (lf 51132995624981) (lf 9298239971626505338924) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507124990184) (lf 15570108479) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 31337759301653) (lf 3473761) (lf 8117414167024857743410) (lf 31337759301653)) (node (lf 66524816023577) (lf 1008926176385433690) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861204) (lf 7600923349557583544374) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710125199416) (lf 1004423676739420234) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14832607389) (lf 10939924496) (lf 14832607389) (lf 14832607389)) (node (lf 516155) (lf 981863889644453904) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1080987063388209236) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345000124) (lf 8117306064141126238228) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155659) (lf 2056415) (lf 7231952420594004721684) (lf 155659)) (node (lf 1269903) (lf 1134996725959720976) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 94568200896536) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 9298276037806919712880) (lf 15638257863) (lf 15638257863))) (node (node (lf 1122437) (lf 3473693) (lf 9002956954059747770404) (lf 1122437)) (node (lf 15637733513) (lf 11678277678) (lf 15637733513) (lf 15637733513)) (node (lf 1810629) (lf 981870486714220572) (lf 1810629) (lf 1810629)) (node (lf 139104127639725) (lf 1004413778718703654) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570453523) (lf 3293509) (lf 134152767569976) (lf 5570453523)) (node (lf 1071961176664260774) (lf 1008908582051905594) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650887) (lf 136351656640566) (lf 16577650887) (lf 16577650887)) (node (lf 2007157) (lf 1062972119552196658) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 3211631) (lf 9003074058645175894072) (lf 101715631349897)) (node (lf 67623924949019) (lf 8264825971336519286800) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827035) (lf 927847081992372288) (lf 1827035) (lf 1827035)) (node (lf 8389615723) (lf 1099000918718709842) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 7158066364012550996100) (lf 8658034753) (lf 945837291111841812) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 1008913529116033048) (lf 6509830169) (lf 6509830169)) (node (lf 1876165) (lf 138548666662936) (lf 1876165) (lf 1876165)) (node (lf 1621361844068098148) (lf 990866691188293640) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 13624500363) (lf 3211559) (lf 134151559610406) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 13087801408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998050958) (lf 105564659515436) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 1004418177033715754) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046451145187346) (lf 3211601) (lf 129755526299716) (lf 10182981046451145187346)) (node (lf 8929061901273685835922) (lf 981897979403911246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278171) (lf 13825114190) (lf 51133398278171) (lf 51133398278171)) (node (lf 138554908754148) (lf 1099000917242314812) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12550643867) (lf 3539321) (lf 9002902928456405270596) (lf 12550643867)) (node (lf 1548349) (lf 9297933711458680799248) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 9298239982621621616704) (lf 843811) (lf 843811)) (node (lf 68727732019293) (lf 7748371176069194350600) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 107763145932836) (lf 13221798021)) (node (lf 319523) (lf 927831143905607708) (lf 319523) (lf 319523)) (node (lf 13356277897) (lf 1116976278525345816) (lf 13356277897) (lf 13356277897)) (node (lf 2040041) (lf 122605479264276) (lf 2040041) (lf 2040041))) (node (node (lf 1140973579) (lf 3522863) (lf 120957688315946) (lf 1140973579)) (node (lf 8633913991695749628042) (lf 16107462768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 927836086876094508) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856946281) (lf 14966898758) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 3359067) (lf 15838576720) (lf 10268893331)) (node (lf 135802102669479) (lf 131952334995540) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 136353804124246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 945864779774967878) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020038606868) (lf 1597475) (lf 990907372917112912) (lf 10478164998020038606868)) (node (lf 139100906021021) (lf 7084387473004291375120) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 9298167932724164952142) (lf 1990819) (lf 1990819)) (node (lf 139105067049149) (lf 7748434226463977652232) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7305658333200028598407) (lf 3490065) (lf 7231970443788607258660) (lf 7305658333200028598407)) (node (lf 10846928735012479320070) (lf 13087637548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328519691862294538) (lf 117658213859356) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 891802892548751396) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3391803) (lf 111062620389426) (lf 13892968591)) (node (lf 130304812884133) (lf 981891933365026870) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327672045637) (lf 131953073193006) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 15838576703) (lf 1990771) (lf 1990771))) (node (node (lf 10330320810210796666888) (lf 3162467) (lf 9003001997752602951730) (lf 10330320810210796666888)) (node (lf 12953526455) (lf 1135026965952036954) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218715) (lf 927841584434233398) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712130793) (lf 1099000918181838922) (lf 16712130793) (lf 16712130793))) (node (node (lf 270351) (lf 837759150552727568) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 1134986279256752144) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 1135039055815114836) (lf 15638241445) (lf 15638241445)) (node (lf 1056891) (lf 7231871355800711905300) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1204357) (lf 2023615) (lf 7231970434992514236436) (lf 1204357)) (node (lf 1564823) (lf 878297595049787416) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 95667712540696) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1004393985495842824) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3408159) (lf 9003056033251550101540) (lf 1138699)) (node (lf 15637880969) (lf 927848737299611694) (lf 15637880969) (lf 15637880969)) (node (lf 1695823) (lf 1134992876326518812) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1044957720237375526) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161191059) (lf 3227975) (lf 12617121852) (lf 14161191059)) (node (lf 1466419) (lf 1135009371618508858) (lf 1466419) (lf 1466419)) (node (lf 16711950551) (lf 123157785346106) (lf 16711950551) (lf 16711950551)) (node (lf 66528306045013) (lf 1004410481391730744) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 8560172059089269456956) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 6862891436130552741904) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695248) (lf 9150512907644345892928) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8255135803) (lf 1098999263142838335) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630585349) (lf 17249050873) (lf 8560235087493820203028) (lf 4630585349)) (node (lf 10805813401) (lf 1134996726496591896) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504854511682) (lf 7084387477402337886232) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016103) (lf 1099000913752653832) (lf 16712016103) (lf 16712016103))) (node (node (lf 1286283) (lf 3195179) (lf 8707745999584586399782) (lf 1286283)) (node (lf 96218878664843) (lf 1335380) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412305) (lf 119858310889516) (lf 53331750412305) (lf 53331750412305)) (node (lf 110620845065368920025317422) (lf 1098983323848310826) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657363) (lf 3227987) (lf 120959567364166) (lf 86321931657363)) (node (lf 65424767508531) (lf 1080977167783411747) (lf 65424767508531) (lf 65424767508531)) (node (lf 67626072694811) (lf 131955220676686) (lf 67626072694811) (lf 67626072694811)) (node (lf 8121147495) (lf 122608700489796) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 3391869) (lf 990899676335702084) (lf 12550627467)) (node (lf 33539064438813) (lf 105562780467216) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 1080977167783460942) (lf 1925349) (lf 1925349)) (node (lf 68727329366077) (lf 93467615510536) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 115459727441956) (lf 2617319431)) (node (lf 1368227) (lf 963859940924637212) (lf 1368227) (lf 1368227)) (node (lf 1908933) (lf 9150666008041444212760) (lf 1908933) (lf 1908933)) (node (lf 7315742763) (lf 1062930883168428052) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154239499) (lf 3277107) (lf 801734197529428010) (lf 3154239499)) (node (lf 59927477723179) (lf 16912769148) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361344659) (lf 1008900880974118956) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129722695761) (lf 655423) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 3490139) (lf 129756465823826) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 138551552344148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 136354072559706) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440295481) (lf 1062958370959122502) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12684861595) (lf 119857706909763) (lf 8707908153360427843666) (lf 12684861595)) (node (lf 139100905906333) (lf 864770298930003984) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852597349) (lf 981902372551442516) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653501) (lf 9002893888271801679880) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9739988966106397196292) (lf 3293461) (lf 8117450188125295378468) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 878304193461829676) (lf 11745419399) (lf 11745419399)) (node (lf 13893197963) (lf 136349911810076) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712109) (lf 1004418176631062564) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 44532435656713) (lf 3350935) (lf 127555295051826) (lf 44532435656713)) (node (lf 1433647) (lf 1080971125167358006) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 7600923345159537033262) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679219) (lf 16375513151) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428900450345582600) (lf 3342691) (lf 9002857885863061717048) (lf 10330428900450345582600)) (node (lf 16711622839) (lf 1135030262339436640) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 1116992771199762486) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018101) (lf 122610311200848) (lf 17249018101) (lf 17249018101))) (node (node (lf 516123) (lf 927848735286345744) (lf 516123) (lf 516123)) (node (lf 35738222010401) (lf 9298140877041540218896) (lf 35738222010401) (lf 35738222010401)) (node (lf 16443547845) (lf 9298140915524447191126) (lf 16443547845) (lf 16443547845)) (node (lf 1007727) (lf 97866467393556) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204359) (lf 9445859000902036996286) (lf 7305793440084505690132) (lf 1204359)) (node (lf 8191210140627507527822) (lf 837759151089598488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 105563317338136) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1004410478170505224) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3522847) (lf 101166210285606) (lf 5033517067)) (node (lf 1044936279761125512) (lf 1008913530592428078) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100949364644900102929465358) (lf 9298140883638609985564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 11409285162) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 3162443) (lf 129754989428796) (lf 14161240211)) (node (lf 102816619585683) (lf 1008911880586788928) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868569) (lf 113262583201856) (lf 16711868569) (lf 16711868569)) (node (lf 13724936101522781798484) (lf 1062954527768805432) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959660571) (lf 3277173) (lf 945859281344397372) (lf 3959660571)) (node (lf 138001394393259) (lf 8043483056850111528976) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 1080969471202066496) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980598971) (lf 1099008066416705644) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122437) (lf 17249018097) (lf 6789149506826970382372) (lf 1122437)) (node (lf 10805780625) (lf 878297595318222876) (lf 10805780625) (lf 10805780625)) (node (lf 15503843527) (lf 8855301930079440338968) (lf 15503843527) (lf 15503843527)) (node (lf 16175145189) (lf 14966489108) (lf 16175145189) (lf 16175145189))) (node (node (lf 11611119761) (lf 3375405) (lf 97867943788586) (lf 11611119761)) (node (lf 102816082649227) (lf 14362894422) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271052884099088) (lf 138550008840236) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194287) (lf 14966784056) (lf 16175194287) (lf 16175194287))) (node (node (lf 85772108734610) (lf 3391829) (lf 13556645962) (lf 85772108734610)) (node (lf 65424633258023) (lf 1135020366734786638) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 14630469716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 1044942872669577284) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 3539325) (lf 9002956971651933814852) (lf 33537051025429)) (node (lf 68723839311917) (lf 119856431841296) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925351) (lf 8265105228598277226574) (lf 1925351) (lf 1925351)) (node (lf 114852675792889672658288700) (lf 107761266884616) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 134151425392676) (lf 10134560903)) (node (lf 1315106069726666786) (lf 1008895937198424092) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 127556637982856) (lf 8264916049926136627228) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040960235) (lf 1004393987374891044) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3424567) (lf 8707709972986590625834) (lf 9731956875)) (node (lf 1351139265865949220) (lf 878304194132918326) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1089990970752647314) (lf 8855446056262632734764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132323209296) (lf 14094426194) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14429905047) (lf 3318163) (lf 134155183489116) (lf 14429905047)) (node (lf 1515577) (lf 1080981571400237142) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 138553498501216) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259515496) (lf 122609103142986) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719763613) (lf 734172510832263184) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401632412) (lf 9298023783451228373008) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693637) (lf 1008926169741606996) (lf 7315693637) (lf 7315693637)) (node (lf 139104664395965) (lf 9003056017858387312648) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1188963496839159814) (lf 3424537) (lf 8560181053094384680996) (lf 1188963496839159814)) (node (lf 15503515783) (lf 963877534184423468) (lf 15503515783) (lf 15503515783)) (node (lf 8634058124478159274122) (lf 864776895999770652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630956) (lf 1098983323445657636) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956873) (lf 3473729) (lf 107764488110136) (lf 9731956873)) (node (lf 11142328850567594852366) (lf 927843788759089210) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 9150548926545760272430) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 882810542271004722) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462601) (lf 3260777) (lf 7748515317645549535288) (lf 101715094462601)) (node (lf 136902151184537) (lf 1135039060579942512) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980353181) (lf 8265006138411358617658) (lf 16980353181) (lf 16980353181)) (node (lf 16712114361) (lf 990907373118521426) (lf 16712114361) (lf 16712114361))) (node (node (lf 516111) (lf 963877532305375248) (lf 516111) (lf 516111)) (node (lf 11806492703664705601568) (lf 9298239956233342550032) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 9298239994716249522262) (lf 7449944167) (lf 7449944167)) (node (lf 115457138689183988937637950) (lf 108861583835156) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 548869) (lf 2105535) (lf 127553281785876) (lf 548869)) (node (lf 1564833) (lf 1080953530431176720) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 8264843990133075312664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 9150666047623862812768) (lf 6912794663) (lf 6912794663))) (node (node (lf 1122439) (lf 3375389) (lf 1098968476817162276) (lf 1122439)) (node (lf 15637733541) (lf 1080971124496269356) (lf 15637733541) (lf 15637733541)) (node (lf 1810635) (lf 8265069172313467502620) (lf 1810635) (lf 1810635)) (node (lf 139104396091627) (lf 1004403883113906214) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3422724115) (lf 3195205) (lf 120958627840056) (lf 3422724115)) (node (lf 131403384971407) (lf 963877535123947578) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134471) (lf 117659958689846) (lf 14430134471) (lf 14430134471)) (node (lf 16846315699) (lf 990896933328093234) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094446217) (lf 3244397) (lf 9002956965054864048184) (lf 101715094446217)) (node (lf 67624059232307) (lf 6715299469142098378768) (lf 67624059232307) (lf 67624059232307)) (node (lf 778327) (lf 1135009369000935482) (lf 778327) (lf 778327)) (node (lf 9445854497302812360888) (lf 1062972121699680338) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597579) (lf 8658067521) (lf 7748524305053594992660) (lf 1597579)) (node (lf 6509830173) (lf 963859940656201752) (lf 6509830173) (lf 6509830173)) (node (lf 1459221259480481796) (lf 123155503644696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 1004413776705437704) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476787339) (lf 3309861) (lf 120957419880486) (lf 11476787339)) (node (lf 25841543503883) (lf 12483584058) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405532684431) (lf 7600842279266732589100) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211051) (lf 1004410480452206634) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190542357) (lf 3457359) (lf 115461874925636) (lf 46731190542357)) (node (lf 1089973376620322978) (lf 113262784577614) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136354475983000) (lf 131954281152576) (lf 136354475983000) (lf 136354475983000)) (node (lf 1135043461982863588) (lf 1004423675799896124) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85232590957988797898440714) (lf 3424633) (lf 9003002003250161090620) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 774698306382430224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 9150593972437638709312) (lf 876647) (lf 876647)) (node (lf 16846119099) (lf 90169080578056) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1613957) (lf 17248821441) (lf 97867541135396) (lf 1613957)) (node (lf 15101075617) (lf 837759151358033948) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 9298086838244058185752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 1004411578487455764) (lf 16712081641) (lf 16712081641))) (node (node (lf 1417373) (lf 3440943) (lf 111062083518506) (lf 1417373)) (node (lf 8633913991695816810658) (lf 15033720928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 63228026216531) (lf 864785692092792876) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 13154115652) (lf 16040714415) (lf 16040714415))) (node (node (lf 3691192343) (lf 3473751) (lf 14093533264) (lf 3691192343)) (node (lf 101717107957911) (lf 119859854393428) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 119861129461846) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880247) (lf 1099000917779185732) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164982626875818004) (lf 3473791) (lf 9002956972751445442630) (lf 10478164982626875818004)) (node (lf 139101174472891) (lf 7084369458605781860368) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925315) (lf 8855419053356566134862) (lf 1925315) (lf 1925315)) (node (lf 139105067245789) (lf 127552476479496) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 7453313358275015016484) (lf 11208417415)) (node (lf 1026915284114751620) (lf 1134996726765027356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328519692063694914) (lf 105563585773596) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 1004406082002976804) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3277113) (lf 101167015591986) (lf 13892706443)) (node (lf 130304812884139) (lf 107214598209590) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135158341) (lf 105564793733166) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663541484) (lf 15570821224) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 18143619751945) (lf 3490145) (lf 882803388868755506) (lf 18143619751945)) (node (lf 1405158271937331224) (lf 1080983768276009050) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12839492372788973043740) (lf 864791189650931766) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 136905775554793) (lf 1044946171204460618) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414157133615939732) (lf 13087408144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 1008885487811330064) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 1117015860944044116) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513899808129212) (lf 8560027921910960783380) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056383) (lf 7748461254658811691028) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 1135014318145765392) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 7600833261072361553944) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 122608834625599) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268844169) (lf 3490077) (lf 8560280132286187012132) (lf 10268844169)) (node (lf 12416491657) (lf 13087653934) (lf 12416491657) (lf 12416491657)) (node (lf 1941701) (lf 1008892084881096732) (lf 1941701) (lf 1941701)) (node (lf 15906726061) (lf 122606687223846) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 3342661) (lf 107764756545596) (lf 10134659219)) (node (lf 1071961176664260750) (lf 1008913531397734458) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430036119) (lf 138550679928886) (lf 14430036119) (lf 14430036119)) (node (lf 68727597867123) (lf 1098983324385181746) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805780617) (lf 3285391) (lf 882808886426894396) (lf 10805780617)) (node (lf 67623924883483) (lf 9150269686876188377104) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827031) (lf 7896134310629814681664) (lf 1827031) (lf 1827031)) (node (lf 8389615707) (lf 1044956066809110620) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1089541) (lf 8657969249) (lf 990873288056635412) (lf 1089541)) (node (lf 4362346513) (lf 1080953530968047640) (lf 4362346513) (lf 4362346513)) (node (lf 1613957) (lf 7600878297068635340824) (lf 1613957) (lf 1613957)) (node (lf 136905372803303) (lf 1004423672310235144) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537279627) (lf 3309863) (lf 7231952430489609371686) (lf 10537279627)) (node (lf 90068884532266470469812234) (lf 13825761358) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998018190) (lf 113261241024556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960527) (lf 990896932791222314) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182981044251920580612) (lf 3244369) (lf 134153572876356) (lf 10182981044251920580612)) (node (lf 1499191) (lf 981897981551394894) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 117661569302606) (lf 67626206978123) (lf 67626206978123)) (node (lf 138555110105316) (lf 891820484734795844) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14698127515) (lf 3187075) (lf 909834882237677636) (lf 14698127515)) (node (lf 35738222026797) (lf 95667175669776) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 963883575726997582) (lf 942187) (lf 942187)) (node (lf 68727732019261) (lf 8560027915313891016712) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1105927) (lf 3195139) (lf 108862657576996) (lf 1105927)) (node (lf 352291) (lf 927848736091652124) (lf 352291) (lf 352291)) (node (lf 1908935) (lf 1134990677303263256) (lf 1908935) (lf 1908935)) (node (lf 1925227) (lf 1004418175557320724) (lf 1925227) (lf 1925227))) (node (node (lf 1140973575) (lf 3162419) (lf 127554758180906) (lf 1140973575)) (node (lf 1417261) (lf 16107724912) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 8855364991469339918380) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946257) (lf 13557555274) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893319) (lf 3391835) (lf 16375513168) (lf 10268893319)) (node (lf 100617327796375) (lf 131954482479188) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 138552827412566) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 1004418178912763974) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020239958036) (lf 107214866432035) (lf 1098993765584617552) (lf 10478164998020239958036)) (node (lf 106115557073053) (lf 837748701165731856) (lf 106115557073053) (lf 106115557073053)) (node (lf 8929278100447367282850) (lf 9150666037728258162766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719085) (lf 8117369107938839773192) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1122313) (lf 3522833) (lf 8117414159328276348964) (lf 1122313)) (node (lf 10847144907794593103878) (lf 819749701120606252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 119857237147676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 1004411579561197604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842263877932630150) (lf 3440955) (lf 11946033202) (lf 7600842263877932630150)) (node (lf 15906218149) (lf 1008906383028650038) (lf 15906218149) (lf 15906218149)) (node (lf 51132995510293) (lf 136351119769646) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913395) (lf 15839256684) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330428900450345598996) (lf 3195235) (lf 7231970454783723536440) (lf 10330428900450345598996)) (node (lf 106115288719513) (lf 1080987068958376032) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709890977949) (lf 9150512902146787754038) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905775456441) (lf 115461539381328) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778273) (lf 878304191582781456) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 8265105194513416765456) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1135043453861691476) (lf 16443613413) (lf 16443613413)) (node (lf 1056887) (lf 7748380189865518874644) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1335429) (lf 1958111) (lf 846758099175309332) (lf 1335429)) (node (lf 1826967) (lf 10939990040) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 783709903683698712) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 12818907144) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3440927) (lf 9003074047650059616292) (lf 2885804043)) (node (lf 101166211170440) (lf 107214061338670) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535523139655) (lf 8043744272225569259548) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091565) (lf 1062972118746890278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 3260743) (lf 115461338054716) (lf 12013723795)) (node (lf 11289668611578869858322) (lf 1135014320964337722) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101255833) (lf 131953878499386) (lf 15101255833) (lf 15101255833)) (node (lf 112434676557187077582389332) (lf 1004411580903374904) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269787) (lf 3506545) (lf 9002893916859104002108) (lf 1269787)) (node (lf 103916399648923) (lf 7084252365015470014480) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600452128) (lf 9298086860234290741312) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980599027) (lf 1099000919389798492) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483200005) (lf 17249050865) (lf 9002956945263654748180) (lf 2483200005)) (node (lf 10805813393) (lf 1135014318682636312) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 9297996766251510611992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 1004393986301149204) (lf 16712016103) (lf 16712016103))) (node (node (lf 1417355) (lf 3244331) (lf 9002893904764476096550) (lf 1417355)) (node (lf 129204361732267) (lf 688195) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434513) (lf 123156845821996) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 12819251250) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657349) (lf 3277139) (lf 127556637229126) (lf 86321931657349)) (node (lf 31339772698647) (lf 1080977171206242382) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961290) (lf 136353267253326) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147479) (lf 1004418178778546244) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 3416479) (lf 1098986069003206724) (lf 14698111115)) (node (lf 68723570860077) (lf 113259361976336) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 1117005965339295822) (lf 1990885) (lf 1990885)) (node (lf 68727329235005) (lf 97865662087176) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 120957285662756) (lf 4764803079)) (node (lf 1400995) (lf 963877533110681628) (lf 1400995) (lf 1400995)) (node (lf 1613961) (lf 9298239960631389061144) (lf 1613961) (lf 1613961)) (node (lf 7449960523) (lf 1062972117538930708) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301723147) (lf 3309875) (lf 7231952432688632627242) (lf 5301723147)) (node (lf 59927477723173) (lf 16912449603) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970954113218) (lf 1080958476085788716) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926084186193) (lf 1564752) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429642899) (lf 3539291) (lf 134154512400466) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 981902379597906006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 138553095848026) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621122665) (lf 1062972120894373958) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805813397) (lf 138551552344099) (lf 9003074085033454960744) (lf 10805813397)) (node (lf 864795044787617948) (lf 8265006115321614434320) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047258181) (lf 1008923970718318676) (lf 7047258181) (lf 7047258181)) (node (lf 141304224522429) (lf 9002902895471056437256) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9739988966106397196292) (lf 3326229) (lf 8560172045895129923620) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 864785697394393132) (lf 15503581351) (lf 15503581351)) (node (lf 15772377291) (lf 138548935098396) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930661) (lf 990882084351082532) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971784712) (lf 3375425) (lf 129754318340146) (lf 1224996691971784712)) (node (lf 61026049810471) (lf 1135007172595253302) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200348022960848916) (lf 8265069182209072152622) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7718199347) (lf 16376127604) (lf 7718199347) (lf 7718199347))) (node (node (lf 84122774184073) (lf 3178857) (lf 7305793459875714990136) (lf 84122774184073)) (node (lf 136901614297241) (lf 1135030264486920288) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980386013) (lf 9150593966940080570422) (lf 16980386013) (lf 16980386013)) (node (lf 141303956283577) (lf 129757338239056) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 778267) (lf 89619862028304) (lf 778267) (lf 778267)) (node (lf 11806208975238779568160) (lf 9150593946049359642640) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 8855446079352376918102) (lf 16443547813) (lf 16443547813)) (node (lf 1007679) (lf 101165002326036) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 1335431) (lf 2105473) (lf 882786896194338836) (lf 1335431)) (node (lf 1318945) (lf 878304192119652376) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 113259898847256) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 891817738707189768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171595) (lf 3178789) (lf 103365233573926) (lf 1171595)) (node (lf 127555698213000) (lf 1080971124630487086) (lf 127555698213000) (lf 127555698213000)) (node (lf 100949364644900102929432590) (lf 8855446047466539712540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 14966669354) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161436819) (lf 3195211) (lf 134153036005436) (lf 14161436819)) (node (lf 133603213631667) (lf 1080969474624847936) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040033) (lf 12885590080) (lf 2040033) (lf 2040033)) (node (lf 13724936103172250566740) (lf 1062972119954849848) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107144219) (lf 3309941) (lf 990895278289190972) (lf 6107144219)) (node (lf 138001260109995) (lf 8264843985735028801552) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 1116998268757901376) (lf 15101304993) (lf 15101304993)) (node (lf 16846315739) (lf 81372987424776) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 10000343173) (lf 17249018081) (lf 93469494558756) (lf 10000343173)) (node (lf 12953329817) (lf 10940022812) (lf 12953329817) (lf 12953329817)) (node (lf 13893165191) (lf 9298023787849274884120) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 860285395295158292) (lf 16175145189) (lf 16175145189))) (node (node (lf 1286289) (lf 3391789) (lf 101166478721066) (lf 1286289)) (node (lf 129205167055019) (lf 14630469667) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 7600878308063751618604) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 12819333180) (lf 16040943823) (lf 16040943823))) (node (node (lf 83572884127876) (lf 3424597) (lf 120959835799626) (lf 83572884127876)) (node (lf 93696104730989123407855654) (lf 1135020368882270286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 15033172052) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 1062957277017636932) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537319477269) (lf 3359103) (lf 9003002007648207601732) (lf 33537319477269)) (node (lf 68723839311901) (lf 123154966773776) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 8855401038958056620110) (lf 1990887) (lf 1990887)) (node (lf 114852675792889672121417788) (lf 108860778528776) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 7305712384087305895972) (lf 11208302727)) (node (lf 10773348923200854310916) (lf 1008913529384468508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 9297933718055750565916) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 11006369828) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3506487) (lf 7453367404769078444074) (lf 9731956871)) (node (lf 103915460059301) (lf 864791194952532022) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929206034056095482002) (lf 9150593961442522431532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 14966997074) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026202252887867526) (lf 3375457) (lf 129757942218856) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 1135024764781297750) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 136355548954736) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259515448) (lf 945866978798223434) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12684861589) (lf 878287698908119056) (lf 12684861589) (lf 12684861589)) (node (lf 1135011022429847708) (lf 927820693713305616) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693605) (lf 1080983764853276756) (lf 7315693605) (lf 7315693605)) (node (lf 139104127525053) (lf 90169885884436) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1188963496839159812) (lf 3473689) (lf 9002902910864219226148) (lf 1188963496839159812)) (node (lf 100617059360903) (lf 981891932693938220) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722117) (lf 8265006121918684200988) (lf 14832722117) (lf 14832722117)) (node (lf 13429734148749317144620) (lf 1099000915631702052) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10805715081) (lf 3506497) (lf 108863999754296) (lf 10805715081)) (node (lf 11142328850567594819598) (lf 927848738104918074) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672326) (lf 9150566940944269787182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662515) (lf 1004410480989077554) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393367) (lf 3309929) (lf 8117450199120411656248) (lf 12416393367)) (node (lf 16711622809) (lf 1135043458626453624) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 8855301948771138011194) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018089) (lf 1004423677276291154) (lf 17249018089) (lf 17249018089))) (node (node (lf 86441664369572614215221262) (lf 981874338628845584) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 9298275985030361579536) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 8855446081551400173658) (lf 7986815079) (lf 7986815079)) (node (lf 2105595) (lf 111060607123476) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p39366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a2999c3ef0e8605441ab532f8b0620cc2cc532d9066157c093931725064cb2859d31d0dc13fbe1d8932e89b7107c26d4fed9fda3fbc27990b29fdb13ac2738feca6630eec997c55f261d4cb611283b1265706740e4532989d646e2992c82b0b0e4c8c260894d129e27044db895f12864c942cc5327833a161c99184c1129a253c4e089b7110e250c0e4932583d6140a448c90311214c3e119930ea64706943ca84c10a754c86047823d03294c7e3ce83a4a5df4bbc8398fe109ca41d22cec5830b394c7635c86b70b9d4c6e113855f0b0620ac2cc875d2633258c4d3c9a9134d4c5e2c182270abe166298ad039237e13a48e95313900220243f050b7882200e409792bd0851136e38484da9fe33fc485d84e9216d4c46897900b09d2455a26dc11f09b54c3e2c188330b3249bc8fa530d833e130429c530b883a19b42e743a787da0e9a984c2010416065245dc8f511754c1e104821703294c1697c82350416079a981c11509b94c062c7858b0a4d4bfe401865d0fcd4bf62c6858f09ad4bee30b861310390c661288318a5f308d40ca52f7992636141d88d9ea5eb107c08a84daa5e713a48d152f18f3a0e9a977d2ef1fc613847f252ef89de13a484452ed8caa093c16a9246a5d720ec20452e9883e136a973c60100ae18a403d921b92fe21964ae8864a36344ec8a28497229d46b68d691b1092e46da461d21b11854b9606882fe87530fb41d452e387da1e741d452e18cda02b4165431187e20c4296fc3eb04721012133c2530bee099a96ec5d70c514b6e18692d98d8a1b042e7442588221092206c84708194b5e2eb8428a5ab094c141835705014b4e96992d51a060d9468652d586be0d8c69452d3985630641b08c1ca5a3012409c52cf90461ef2966c3ed0df61bfc1d54859882a196c42c92c8a5970fb437d86ff07494b26127809d055d4b1e12982eb258510ae2ee842a921b257448652c58bee1c9a43ac95d10e94b0e0228266a58317bc3ed8726a57f1f7439452bd921e21de47a8876a57708ec40687ff0af2168295cc80b101a10ec25452b787d6211c1238408a56b211c2d052b381a24ac64b2886b932a21ac07c52af908e091c20552ad8d5a0fa406882fca5570f4c954c83b08150ff641283e304660ef41fe52a78d5a19e436d52a5904e0fea951c583105e12e42cd52a18486102a94fc4110bba109a94ec2eb221d484e2ed9212a5374a0441a881ca533106c2c8858f088d4a5e122927c8f031dbc3c0881c855b027415648cf935e233a94ad2950bc6177c8e25295a0f2176c83d5293823e137a1a0c3e706814a4601a842700ee4a3e4308906a4d30f8c934528d806a109a945c41b00ca03b422350d5849e094486a4321805a47fc1908356a51323dc943c9c111854a162c1859b038e4a0e4b08889936e2222940c7990f2e173a93fc24324fb0384080527b8cca1b2293cc3eb10820dc4206527787d6103293ac1f301f149ce3cd85750fcd49c60cf853c895b164407684aca4df23fc4b3c96912cd49b61218100a4d70f443f1526984660ffa933c043242e00b2932c2470819498e384811f0651498637c85cf24bf1d0439552478b62491c341525d89e6041c09842618bb2098292dc60700b210e292cc25f24af01e492ac8a110c326c443052538d7a1b9a928c16100f5493e41b87e0a49b261c451524b8496098243cc941138221e2924c84d1209491e4c189af12d949163d984f10e39490e36a86530cfd490606481d103ae087291fc39b043948f62138683247724244c3c9a1130d48e60ed80ff019148de3da871c90ab21544ce871c923b1d340ae8356830324744d7890482ef06040bb821ca46b178401c84f3085548ce2758109026148c611381ff0b32224c4e0895ea45f04c4916c8a510e7263c439522b8ece1dcc40e522982921cdc0b98763244f22044b489aaa44b1aec37348db840a080c188881106b11bae35e83108d0b236c4e089a282871e6c2a4413d8286005409e4681814603222d2c6850b4a1a02372c6e510061baa911c6530d0548862e786c90df6207290fc5a70c4d485e088810f043947c646789af133522ae90b88aa895b1b1c256430f87e20c3a3f5c5910d8e12c23f4c7e90ffe1faa491c25923e1001e0038003124522c62c884ac90bb2174458521d915e24664ae8918a43727044c84911935e2472426c84d122148664889217935e25da459c9af11654856489891ea4271ed434148e990ba23a286fc6550ca6437a49bc855126d4846300843692f318a4428c85112f1483e31485a90e2d235642a88d49227214448949238ca611aa42cc46b10b222e2456c9b111590c2e1f8830a90b32164491520d935e22aa905c8d3116f268445b520984a6099a903c115028148164b29203932a21aa900c15702b600b28ffc15902aa00b20a6c14f029a00b2205c3eb081547f63cd81af0a9147ee06880faa3f3163423884aca3ef0f1411c840a83fb07f40f9879107261efc47589c1136547d61f183fc8e5f044c19440898102022401647298e5e16dc39451f384aa0c0c16251f182261bfc19451ef84aa00842e08280a3db13b42709186a3d70d141c0425f8496097a8f4c2550b7e0c7c14051e7900e1ffc0d683a6a3cb447436a911aa3c743dc36a90f4a3c3201c40291df80c6019c10e51dd808605028edc2d505ae40fa8ecc23307f5) (ReplayFast.packedGroup 6 0x35346aa8887129a4e2a9dcc5631a854ede2b58d551a86067c9dac12703914ece11293aea76325844b2899d13261efc3fa86daa75f20c48fa53ad90da23fa9d5c0e1061d0b768fa82dd118223f29d4c83323e94e9e9519283a506072a9d2c4b50972357c69b93a38d2a48929d0c1cb111225849b2539f906647d4937859aa73b034c24e51f981c647e29cdc9930db94e662af8d428e3f4cfc38f53978f36152a9b9d37301f126664808998a72b212c4825393848a168243dc88910f54e462bb85a0a71f4e142ce4881910223fa9c6c1f307254e2e0cf878f2713130429d53878b364e164b38996a7071b1c18753818d660bfa9bfc19d03954df649b890aa6f71e3c29d5379928a140a9bbc7bf26eb26744b05205a40a03ea206c3eb08194dce0698d36a6e323fc4b3932ea6df08ec2bc85a0a5af1aec8fc92d711614db64868898917722ec44d536b829205ba9b4c8ff12ce1584997536792de257a99cc44708b94c9e11c927680bb016c02e821ca64b153c2d0532390ae2262986c1ff12e521be07c86db10de2662972c5e126814b6e2ae8d42a5af355422f89a98f1e26a295ac0d301f54a9e35d86e8a54b41342f0905ca52320942b09364a51b139c7fd52858d32494a938c6bd0619499608f870906554976008801d028149661f89338a48b1564993524180864902190c3ef064148c62c19230a47b104491e520f8baa483a91cc737264948461f892daa3f7089c94251d988224a424e5c03324b127262c2930c8b3320ac2cc49c790464a9a4e2c5db2489270e2c29322938300d496b4859813a21624dfc3e925c926de2c592b4936b0f8c952442b882210aa4d8c41125190ab632d82ac935f211437349a98b0a49c246dc20711b526864219264932b104c9084261849609824b4c03d2471257601c925c862f094418b43ff87c60ffa17ec3e905f90abe12782ae8563093c158446f882a11ba4aac22f23f5166e2c1859a886b104c21a4439882610e21a1c3e7068509c6126827084df0934137426d849a09b217fc3e905fd0bee1f482fa88d71054235433f87ce0cfa180c3e906010976125825c8637094418d490387c647621fdc3e307f50fe61f183f887ef0f8c1fb44278822109a211c4110845132e20b84ca886f104c21b44c9882e132229cc5850a7114f62c2853c893b162424e45378b0a14da449c90311252406481890091c3240c47048cd92062332441c903110521be481886e83ff25a40ff488f92d2223a494c969125123d64b4895490db25a4436488192d22202007c8f5001d22a647a88a890cf23d443348d991ea236242bc95d10ad24e64ae8938932726544c94927932a249a464c995119123064ca88c0927f26a449f4945935225124cec9b71369253e4db894e927b26dc49e48ed936e23b245fc9b7117d25be4e0896e90b7270442d494d938225324a0c9c1128124964e0892491d72704475498f931e26724adc98f12b5239e4c788e6834f26840d3495993422562497c9a1125d24864d089208d6b26c435a492d936224b2472c9b111c922764d7889c909726bc4254933935e24ca3fec9c70ff926364e587fc92eb270c3fe497393921ff24b8c9c50ff925be4df87fc8d6b263435a45b192e216c24b6c96f0b6122764b685b0913725d42d8489992e616c20ffc89b03fd225e44c81fe912722740ff4885912e07fa42dc89303fd069e44281a6801f216c007485790ae003a429c853001d213e427800e9097212c007439187ca0e421c9c3e5072514ee2c2853a89ff161c27f45038b0e140a280c5870a0114162c38504893f162424f4469882a11a2236c41508d9119e20a8466899b105c26653658b0616622cac5830b29165e2c18596a65f08cc997531f87da4c7a0a1c58d02854bae1f592ea881b091c20652ff90164bfa985c25726154bc61f692f0a607107c98152c384a64b0a951c231254549a64199268a593196c96452938e124a4a91ac4112469496e209925a8dd70fc437551fd8aea47f2186c3f106190c4e1f883128963164425842c584ae0b12164c25705910b1e12b82c68a8b16342a2447d883a11f2397c2590e5d12ae2c884aa8953164425444af8b2212ba1aac3ef06a90d661f7835886b70fbc1ad44d7883e135a1d5c3ed07550e961f683a487470fb41d1428184aa0a02165c257059547ce05391f2864b0964192432984b20ca226fc41f09bd136620f84d88a23163c288435387de0d4a1abc3ef06ad47de1f691f6865b0964196432784b20c9a195c25906550b3612b82cc888f106c22344dd883e1372203c3eb080d10261f58408880b0fac20251f98d7647e22a6c58d0a9915262c685488a8f16342a3454b8b1a152a2d0c58b0b414cde20d9336a6670ddc99952fd883e4bf2970c25725c14aae11c92aaa4c70964931491d87de24729b1c5e90e4d4d8682e84f320994d7e0ef813ca6bb05bc9adc96310fb26a443e4895912a07fa9acc5211a86356c9abc55d261d4d5601c8428a6a704c49a8d2bd08514d3e2df8726a69b237c4a4c969129123764d488dca6970ef41df8cbb018e31d29a4c06304394d1e35e86e2a68b4c3c6ad5343847a04029a0c71b08524cfe486899e9fe3041c85b4fed9fda3fc299ec23908154cee11f840a8d2321d44cf46878d0e1a442e75339903a0c2410e533780d61864223533581d2039401644298822)) (q (ReplayFast.packedGroup 6 0x4f6442d839301960344151830f19dd4f660cb81a527b14f7693a839127ba15ee41c857aa86b211ca0e54338af208ec4db53dda4ea0e442bc823b0b421ffc6b187291a8645248a785570f6613b46aa914d224a06bc240854aa4eb357c6ad882f27ba0e4493a83d31a5208cc1d693af286323fca17c9670b394fce3cd93df835e4f5a9eed3c7072149d693a80bf07214e3e9c786daa4eb358c6af8d5b075a2f0c11892751a524b6c9f9527587220eb41e783c51976346433c879125b649d29bbc59d26b605ca93ac82f26ee4a8a4d0c19f033a355468c879b27d51ae6428898487231ae41c889a11a1b4fbc6ad49a18d7249d44d08391096634dc04880e30202090c9ee49a1934234a463a8227075a4f7a4d0c6b91a1a357c4d083c71a3220dc65d86950dce494c9e9c6b727a54f3e18583110d820b2a686cc75044e0eb468693df1a51343663a882f279e0e44a0e8243185649dc1ae836d1a1a051c9e5939922914f2e113854f0b36350c4b1812726490e4635c839124eb357c34a940e872349d435c83911ab631d44d08bc304460eb425b8d370aee4f2c2908d2907ae30ac9d9879d1a8623fc9f58127111e35540cf81c4a4eb1ae41c88d5b107249d29e5c6b90722356c9d2c57710724f2a1c8cbc30d7250bc6af8837274a2f0c35c942f1abe20dc34a92251a6e034c35c942f1abe20dc2c18c7504460eb407c8869240623ac4b288fd275234a41e3941d1a3230ac1f2819d10b605140a481471a9a34342ce874d06da0d5c3f68315072150be63a83ad273221aaa16c5e5285700eca14c4232496509e454890ea84b034415280f9255a508e9438868a79f1ae4401883b279d5086109819493431ae44d08697281d49d663a857724e9507e15b866ea7df20e49f753c387f622064408172a76347fc1ac49a1818226829cec0db093d26866af8c750d720f2c68c819d07a234a411283ad276623fc44789a1107215dc2d082411856350c09381c4a4eb16841208c2b1a8604f49e149a1875a357c63a86b907a234a45e182251ab64e649f946b99ac631d44d08d5b273a0f841ef8cbb2762357c4229275178621141218ad315a2192c04886e50dd2040493f86930d121ae406e80df0176173c16493bb0059501e3d3854ca4eb15844129275096a501a93ac227075a49d2a0ec23f06f249da9d8c561075a21ac5e18243276212cc69b9405812250129d8c3ad0ac219e441282272762166aa0dc09124fd21ae11384b925464e9c4b281f310d54e769ce94111abd506639e814b0a094fee34c86e4a76f06742b09283844e4a0a9cecc751ac626846ad8561044e0eb49ce8d29276e4fce25c939ea73b4e749dbc0c117854e761e18d19033a15841d693a6935305441ab49a198ea0eb44d48d5f108650441f083eb048e26842d0835d06f20db42a78c2b1a1a350c11093b6935326a46b1939d19760f8433c8847048e4fec2d0539d9ac6208c4d48c75075a4fcc69483db044a03045e193b311fe23e447a8929111e26749f691490ab635543d381b927d6152c69b845f0d564e729f9c84727e5505e0689415a3ea4eb69d680f8a7771e849dd540d81be04029ddc1b106460eaa9bcc2b3061d26a663a83ad26f22f0c11189a91abe210ca07869907c20fac12389a10b420d741bc836d0a9e30ac6868d43276f4edc0a3812711164c9643e816e935331d49bc8bc30446358c1d689a907c2211c12393250b421484289856b277630aa9fcc94d110d26a69bc8bc3096e34dc6b1882318ea088c1d682cf27f21ffc40188471a520f6c1c193b311fe23dc47c88f5111e4a1c4ce93ed27d635542ad878f135219c43df53eb88e206e42a549a99a6e26a48ad913f116212b4367885901964faa9fcc82318ea088c1d693f31a524ecc47f88f911ea223c4ce93ed0a4230ac09e8d43024e158c80253f3875a091c93b83c30b421484289836d1a3215ac6158d4d1a8634346aa81270e7a49129bccd6318ea0eb4a068d5f10864e4c9f9854f0ad634dc6aa8d430b12067ca0883e107d626849fc837906da4de46778c2b1a1a4edc1f480db028e504e4448894a8231a64a07c64b0dc950361228d6318ea0eb441180c119760f8433c884724ee26dc1bc854f0ad630ac6aa82210f1e4edca05c7bf281322444de54079a6e4a9e32592a6a80b038c0805403834a1e541c95401834a14f24d4c45f08e226a46aa53ffa61e34a29fec15106b14fee248914ca7f321142489252a7ef35543d393d6a7eb0b241d553f38d76038c9128489116142661699098a7e31a9437352758b3625844b28889240649d40e553ef848a4e422bdc23b0af616829f6c54f0ad635546a1819f0f1e14ec0e484eb0f794fae17e8ceea6f307ac1108c2b0a2e0dbc6a68d0d09824e2c39e937912a14fa60d7854aa79f0eb463a8d29044e4f3c9ef53db8d5612729e7cc75097212cc5e18d3727b6038c4588471279d4f9e0cf855b27cb1e3c29e53e388a204029f0c4b90b394f7e9cc939ea7bb31d49cc93db9a520eb498753d99aaa4f5e238854aa7ab493434153d399de0b1c9e8c2a521914e9e11393a6a79f15546aa53cd9112072a9e5c2470b414f2623884aca71b1e444e386ad054a264494388eb271a0bf29e3c4b9278b02fc5e141fd8f221efc0fe89b3250e0bf29e1c12720014f0623893bf83721e9c2a553bd887612aa9ddcd43276e) (q (ReplayFast.packedGroup 6 0x4f5c458880315a13436615934528b23432a2dc20d0201516696b8d2910664d142a78c2b18ea08942b880c11aaa32ec0cf936987761c0a9acc87d11f60ffa9a2cc7525ae34a41128d63077e153ca2d934498574b5c9b49359178634a41c88c2b1abe20dc34a87e70fd2202c3cb86e1289f17a43954c2b98ea0afc1c88ad3097212dc6ad8d371072168429082010a2630ac6a1813d1a9a049c9eb8d550ab2130480c903307624a4c9788d18a7af1e6c9eb5359a6d22f0c15f85771ab612e425a8d5f26b234da9f6c64b0dc14da66b1936918ea4b5c69493b9877e4ee41c89118a6d34d6c6ad8c7525ae34a4112944b11f2267447f888f11ea209c1df93eca6b731d496b8d29044a4da4a2552d7a5ae0e4463a945907224d6ca3f8d62a89310fc2554ad195a62b442aa943f1aaa12240d984ab087e00b29adc3912542357c0608cbb078219e4a3e839109224472992c227024e4d6c98b52d798ea2f0c99292d71ac54c969928d5f108a0fac3188d5b048e5122318c2bf07222b4c56884b51a6e164435d86950dc218c431e92810fc6513c40e52d7a64a357c11182bf289208141238d5b096a20942b08d3725ae25344af9364a8934c946af88450722102a992c223057e0e4425c8d5b048e4adc42385a10aee15ac1ae85210a26153c6b18d551a8630ac6a68127271605249928950a73f08cc9cf42bf857e02fca4694491975523e2da85c50e555126a248c75057e0e44a3f9115077634a2a24d4491ac5523606082bea91717b49615489808251c62f99208a89331d415f839101825122a2dd44b104e23fc47c88f5111e26749f6544999760f0488a5441928a258aa1ed2e109254dce09381c6a5b7253c4b05253898214da381d1f503961ade44788fe8d0f034c07c42bf87222b4c56882bf1a521adc65d8edb1dae44541dd83bd075e31d46b18d19035a1e7497192f101464b6c16493730d7a20dc92986e9103a1c0c3058686a6e71adc15f8d291786357c1c88cbb222a0eec63a83af1a3206b41de8d6325c6028c96d82c90af6356c419945b28e2030c9b98671091212b469b93998d56034c4375373a22a45343f482d704ce414a96dc5b50cc64b0c677d14d05ae414a35bc0c718ea0b3c15f8d291786516c1c89115077e0ec46b18d190d6e33bc15990c925c608340dc81b5061e355435286bd0d821b1c6af847d1a6e20c489e80d308c24b2407c886f116621b44c189970d06174c36e46b7978631d415f8d29072244541df8d63076234643ce945b288a480c4b286b71ab620e4a248d5f0d2e510235bc8332732166a15fcbc307224abc6ad86b704724aaca34840b1ac6357c3ff80c719764b6c33c911519de45341db8d19035a0ea415f86a30bde453c3db9372a7971874037845c8d6f2f0c1c88c752796357c422840b040250f435b548785161ba235bcc7519760e4488a83c1076a358c68c869525c6494c37380a30d6e0b22a1ecd5f28b60e449578d5b108a50f44b2920301f2034c69b94838c961aeca1d543da886358c34b943f0b2d4f2e63a8391255e356c5e1882f290632ec88a83c1076a358c68c933b107630ac205840704020d749718681007a010c7e0900102c6070c9e59148a6f34de4159840b04020814a1e5485840a102aa41cc75290a33bc1c892af1ab64dcc2b08d630d42520a9b9d45b254645244b28487240612b49b9548587224abc6ad882f28b6034407c9451240619c44b292a32886358ca41c83b287d09fe13f831d00594a8642292a0a7ef06749fb5481835206ac01653f787724fdaa3fc243255151f62b083c12231225e90188969323264436d547b835a4b8a9add35b02e951e62fa872aa5b708c495992db254551de40088090fcd51d641c879d0fcd51ce15290c0a8e3153c2be939f077a358aa37c745103951b6359849ca8d71c0c40e54698472519e422840aa8cb1acc17e54638092099aa30c0492411517e314945d90a22282a2dc391045e08c46949459a55e356aa2bc66b059951560638cbaa8a71e6c2b687e6a8a30344356886ea89f1be4395544d833a0ec40e5544b877e209c8fa544987224abc6948831044603443569417288a21bc1dd83b1077e21a43388cbb1a32358c943879d10724ab43f182a325960bcc132872aa88f088ca2193b787724edaa22c0d101f1510e2b088250b354cee41d933aa6f30acc3ff8803075208349bc54418aee1f9aa1fc3910a9e15543f3879b1aa950f69bc880b07514fee0ce93f78f220e4a9ecc8430b4149d633182c687931af407086e927b204021c8c391017e0f241c892752872356a9d1c827286d49d693a8bc3096a34dc9fb93a31ac54fde1e4864b27f61aeca1d83910f520f640d6943d27ee0f2432586bb287634a41d68553261d50f61e4864b0d7650ec69483ad0a9e4c3aa1dc8450dd149d61e4839124ea50e6421936ea86f47d43df93eb933a23e293acbc324ea356a9eec137026a00b29ecc28d0dd54f4e139835904261baa93ad2751a5220cc11883ad278b50c49d453a387924d6641b93a2a4eb0f241c88845079e0f1465d8d190c961ba435e93d287930e449e29275072215e411d93dd0b42211c69483e31072358c40187ff103e357c1d684b7045e34dc9d793590a2623dc47c8d43185635344ce858702920f2465d83d90cf24fac6aa878f0aae1efa1e4c8eb07220eb41e48d190f22) (ReplayFast.packedGroup 6 0x540e0b09502aad3004400e813eaacf5174312556591422144a7e556380ae05ac03d556187da0fbc1f8955f864e0c942df8f45803a0a0277ec3ed07de3d14a938efcaabb028c166555b90a2189a70fd54107de0fc42fd86010502017c70f5559901e0fb440c83ef07e20b3caac85bd0cde0a0400d82c4aab30fb41f882cf05a60b1c74d5557914e24344d855558cda02b41665553929225caaa1d543099555460198260938b53cc4e2554f9a1a18a2aa6d45d0c4d552e32a889caa9321d4098542f8cb611aa46fd42f11bd245e2658937122d517e2ec945f04c1495692a807aaa8f495412f55458b12036c0ff4b87970e0d845c44995909a2652aa1c939114d55061f783f12a7f18640358280aa7b16f400d8280aa77077c3f255398bbe097c9269222aa6f179401d950e886b180421a5535813a196c23655338dda13321eec7df03ca0f72a87d50f04bd54c6452898f0e3154be37e87249b570fb41f7811f0e120cb233ec9870cf935ae6d583631ad52336466898caa5b0fb41f89504aa570fb41f89274aa5304bc348871aaa4f1bfc19355258be60bbc96155238762346aa90c3851a35547e3d4872caa3b22c4223551b87de0fac0c595198efa0e02a8bc77b0fb61ca2a8ac5e52a27543c92555118dfa513aa87c8a7121a109aa86c1e123b9542e3ec8728a69b4d341a155098dfa1f64396550798ce31941d98c76aa0b028c16255038ea20e02a80c60129ff015c21c522d806e04bc916924aa9fb180496e54fb86c23442a7cc50725e953de37b810d099553d608a813ea9e7263c45254f18dfa4c0aa77c3e50f2225baa76c83129d708bca0a54278076108ca13825ea9d3095c12a830ca9cf134c28854e5908a5072a71c83d0c921b8aa35c70728d553863c887bea9bf088c0e554dd90864e4aa36c0db28d9523611880d3291a1672a6dc23f0809536601985e329af01ec92a924aa9ab015401a807b29a74a3c21254d183721e9c2a45459904a5162a67c0dd01be00b2a66c241272320e49c854c98aee5322a65c247136d532641c86a107961f9aa63c74b06b5531641285530b35530e1e7840aa3c3200c8f083108d0f08c425a868686871cf40a58342a983090ca5cc37b29714fee1e082a527f552fe2b081caa97b052439b8502a97712cc60754b9908249da6b1c3b91ac5499e051825724cd52de2ad85591bd152d6113819f0aaa4e826e7c3631b9d52ce1b181470e720d0a9bbc15d0a214cfe39b875e9b9f051c6e74e07823a046410e4dcf9056372e116937697f70fb40d6821c97ef06b41d44be197c2381c5fd84b51b9d2f865f084b9096e372a5f0cbf709662f82671c6c701da12ba5d5cbab19c51c5e2f08427267e1c5aa58c44d08960a6a9ecc14b27b152be1d79403854a500aa56c393295647d29d4c2a5075e1e540d293a9072652ae47688f899bf028c4604bab99be12e45d549a19342109aa54c0910201230633182c8917b1ab41d782a505b622f4460928711fa0bf40f693aea8f70f34a3d54a784664ea29f9c57127e552962be87e6a94706b497854a18dfe1caaa4fc22f255a20c494388f707fd468e3ca91a2932325bc4c85399905e08c49cc549d82961cf40ff88df0681225e44b80f8a93700f4064549980aa09c29ffc6c727fd525e185821306b5525633582caa9271e3c3df52cf8aba4b3aa48c15506a5523624e892712c951f62ae822d28b14dd60898324a59f4b3c9ba92a2a8b34d949ba87bca8ab23844c641fd854a07f2a1fd3350621502e20f841d0a8d4ffe0768310a3470a9495691a307254f6639e8340a78f12b49708ad088f311e40db854aa6f311c49bc487b90f607129dcc823044621be33c886ea707052c39e930ca6f31ffc401854b041a22c29adc36d24ee4d2e400880319754d16a0481caa34723b44624d63833a1e44a0581ca9abf21f44424d5b831604f26aac5d7084d353602186809a87010c0644d29833e14ea68cc20d0a953436428896c98eb09cc186830b102231d265dc273062231d6109835897870f0c9bc4ad181da4e0a4d0c6290c632144483439180de09a430e829e857f346415f8bc31ac50afe4d08ad1057e2b4c6ad83910c612f0e4d082bf17860e440638cbb077a51a46944bc39a1a268456882bf15a6356c1c88bc318ea358c318c8370d2a18c469bc80f0fcd31d64d08ad1057e2b4c6ad8bc3046231d469493a911fe259c6a1855d265d31d64d08c75057d2b4e11d93d8857f34645698d5f15a2268415f84b91ab608ec2bd85a11ac6211c69483bd28a92b4e6af8ad31a332f0c686c0bf13412b4e56889a1057e0e4456984b9096e356c69b823b0af64aec2d08d63103e211c2898d291a9a350c11791f511fe23d49ef8d550f1e13042ab91a30a76270c9498197074e3462440c88107fd2b464d080bf15a226842be8d631a1a4d2c69452d7807e01740164d0d857e26842bc8d5b178612e46af8c75872251a2568c9a10af2356c2a78ad127fd30ae21d84a895a326842bc8d5b07222b44a348d5e95a34f1c15f49a198ea4b5c69489a11ab6343461582450b4220e49dc8d6293434d6c6b18d0d185631d496b8d29044a0e440608cbb07764ea447f888f1342357c41b86950fce50fc3ce944d1a31268696b8d2918ea30ac0608cbb077602c405d935b1ac620cc6868225057e12cc69b80e313421c0c2aa8d5508e2)))) (q (q (ReplayFast.packedGroup 6 0x32562c5858d192a378c2aa8de8a47b177491e55bd8b1a1644addc0ad0cda11f2adcc1132b6f1bfc19555b58fba15faad9c7a90afd56c600d80c881b3162c2c88c49188212cc62540d781ae036442555af8bee4b0aad6c58f0b1a5582ad5c04b027d56a6089813e8d231a4438e5415896a08c40699414ab4f178485b546581b65192ad2c5250e5104ae95e812aab47205c40286e297df36f425b8bee91fb20c4355822f096e23f41ff55a1905e12e49519385a70a1b729cdc817100a1ba247ed39b11f9567e08a84deab23163c2c69586ab1f1bf497e5587822a136278ec6f5020e10a4482890f1216233c43b8f1caac3107c949555d85da55662f99460991b32542a98c8caa931e9c0dc83a8986b0efc1dc8c34a86f209c3c79436aa8b09541298298aa87160c2ae87130b324c643af551f86e60d62a8ac4232a1f18c4313550980b209ba49cc93911ad51763cd8544a84f174cace945d04bd4dde0b08526a6db06440bf821ca49b06bc2a652378de60434aa19550a427180402b8436932b18044ca4f9b8f3a1f8a7c1c60329313de630086289edf1d349bb4f5ba6fa10a278ec98f1e1f0c6c4ae83b90e393c2e41683fb1e521d7a1eec2f107da0fac1ee46258c4a3b12784c5e30dea492c18c8eab919e227a312c6251d563982783c85b11ed3c163be92be9d573aaca164f038bd21bf43bc872a9d5738ec27784f31d551c0e11287029d573bdc7558ee09dfb0b94a964ea3821a3a8a75ac5e50076097a759c5e5284d3aae1f683eb03ca1f741ed4ea38dee1332312c6251d7d3a86aa289729c7f17bc39646259cc209ac3128ec49c730cc41b4400d801a0c6a681c5e50076109a312c62507da0fac6898d1f075e0ec465880c718d518966818e3f09e63c3c2748f050dfa13bc78385e50076492c45188a1130e214471c82d10c4a1ea43ec8f0b1cb319543414625851a1ca439687510ef217bc7848f0b0c06189436a8f029c733c3c78286fd1d423aaca968f6f1e160b3c32785b51dfa1cb2681c28d07da0fbc1f58f791c7213a427984ef1cb20cc46808d031d460ebc0638ca89cb33aac2f2803b1cb20b5ca874eaf876632b2755cf5b1d6a3aac75785ef2a1139667cd8f1d1f063acc37e877d1cb23dba7c5c77d0e5539662da872a9ca71df43944e398bca00ec71c952d1eb63dbc1678e530c9e16d42e2825f1146261c90986832a3e39627bcc5e500760b4412f88a710ea38ec1c283ed07de3404146833d0662041c75d84f307da0fac6888cab1ef2306c09380c718c93de60b0837f02520afc0df8f73905a1d7c1ff8f29920226b246cd2dd12fe2434211489b8636236444d4f13905a0ffa77ec7a90d053a962da956a9d470fb41f783eb1a02340c1d88c629cd314ac266485d90ba243a70dc45b053136ae2d4831884d73bf41358e6095af00e4098499faa2a2624341426ba49a3bdc1f683ef064e16dc9638f73249a3de41f783ed064e17141f8832500460b3470d8e3b0dda040c3388e691b56203c40387e304d63a94755899f1d4509ae32a826b0f6a3afa135c28d049a0fbc1f883eb19e234ac6878ad704d60d8444e899b0e31386e7b98e3b07da0fbc19283270b6e17141f88023059a1bb40818f79249a39a46d58ec5258e3b7427984110ce20a34126880f100e1f8c4cf8f131d460a3c14886551c363ca44e0860326d9267e279803907da0fac3da92371a3634ac4cf83b12a913de6a928eee9e7f0b84a964e7d82d642da734cefd1cfa17842ed8e692a4a3cfa73ecefd07da0fbc7bc85dd2a4e39f4a928f9a9dfb0c547c585e50bc63bf27c5cec51ee638ec6d5942b09d213cc9268f8aa9af0154a6b4d6786c60d946b35515921a48d2926c3ed07de549a91bc4eb0de648da7bcc3151df93dce1f683ef26e93dbe1f683f12ab91c6e3ac871a9eb70fb41f886632ab93a0630080570c4e01e425b8436851b0a3475b95611d01387e12e924d0cfd265602b958e851b265414685d90496203c1078e1f2b0e5564241848d0a965644209860104be227c45188a1130e2144a8a959d1eb63dcc3299223113a1ea43d986ed0dee3de47b785f509ae14643925515aa2a561aacec6012b371b543135559aab2561aaccc0792b2f486c3135559884255644ca55959126252ca5e55879c3e3b144ca828d0bb2109c48788a91c3e2654130828c9c3f265401d8e1f1d8a265401d95599d02123c24195592b0d564e454825c9c3f3a0414689950066387c01d85d904ba2284428958d2b0d563e24b8436ab13123c22e428d851a3b9a4cad5892b0e56241468e812a8239841428ee71d963b1470b848300ae563c76b8ecf12ee125c4ca55919d025504765558f8c0256362e986270daa3b5aac5c6010c4d556eaad89848d73174c30086d50c4e1ae433f5215a42a11aaac4ce812b120a1473055899d021084146954108b9561e7629515891e3bba708c6fd25d10a3622a8ec51d020a341438e112a2a3a041438e609c2300ec01a8e10ab0b00d4214928f00f1560e0b090b6ab03246444c557f8cb622ec964557d806a243c483886710a201ec1b192dcaa7b0fb41f783f1058e54f4162557b90ca55c2442c8dd1109249e4938946aaf3489c0b755778bde1f643925575931e1c6aab9c53f09ad3fc62798ff0aacb00ecab2924aaae3015c03d556f8eb20afaab6c03702d6535aab5c5c50e4d) (q (ReplayFast.packedGroup 6 0xec2d695e109ce50a2468d4f3249516aeac785ac82d324240b2c9870cf5033e30186011cb6168c06795ad02ca3c5c0b485ab024605ac98385ad11a2578c61084491e0d234608484e91cf916b62c785911d224cdc7a745ab82d2180c3008e5b02ca3c5c06785a3101a201430e85b11c7a393446881131246010c0198161065e050492581df03c2229447383690ea21ca472087e682d3180c3008e5b02ca3c5c06795ad0b4617ec30e95e10eb205a42d88e3d1c9a2344019816124963cd445388a51eae21944c7848f1e763d4caf184e71e9d05a640288130c3a1e1c0b2858b0b1e048c983852682cb033c3008f011c8e180c72d84572bc656b430084511e9e388c74581091c1e17fc2d185a90b5616b42c08429216e2414487816902ca24cc43b84cd099604c4282819f1296224c06b85911a593d4e2d185a90e35388e2748e229e0306244684e8b8072388e22b95e2819f180c3008e5b2486391c7808e8b019e00dc0188e4d050a388a067c6030c02396c9218e471e023a2c0678e4d050a180c3008e5b2486391c78b816b2a263c0440288130c3a4c043c38c211e0f1804ac78f4f09d21394af1848d1ea53c0630185a30bf6163c2c68591266e4a642288e851c2a112400e810702d6578c85b84e909b23a42067d2431c8e180c3008e5b0b4617ec2c785912496229c43280cf266e114470a816b1e75033e30186011cb6168c92588a110a2229447388a7121a219443a889f119e490ca898e470b5216047078f01020e0c6c18c83332a963c5c0b58129260206743a8862d06d601fcab68831076208940678f0723e9552e2d18457084e578aa89c093260d490e30e812327ea23447a5c18905413cee94c804f00f53c5e2c785911c464cdc70a48d18c02187409193f51c9a3c5c980875111a23d5c79a803b006657d4af14f358c02168c92588a711422434428862d0daa3cd4af184491e953cd62d184269e2f1874402858b0b1e204c737c7870a4d396e2c785911e2e4cdc7434e57808604fa726c58f0b2239ba720c8d11c81392e05182c89c8316c47324de18efa57926e4c8671235234671e8eeb11a237843a895910912123c2488f331e6e3cec2958dc909123cccaf185d91e6a125c7988629130222a4925803308a238726e4c58d0b2234c246acdb10aba3722468cde11c9638f47758e4108921764ac882171026578c79b8e892bca0d6478a89231dfe1bdc08683310632234446a88ad114a09c4000924a9c9716442c793371c83123c22e8e3781264c026f0ceeb0bb22cd601d95128ceb16342c880a508f916c67758675008a4fd472385b10bee123472185d70922395c2438e4b1c9a1b5490482cf2ab6490a2d8d3f51cb64fd47208eeb0baa391c33a8817100a121c24684911c96390c72b86e11c9a105432986d5166a25b42d895d8966b163c2c8824d166a38dc24b8de08b6316c444c8987121a19ec38984229c83163c2c686f30dea393cab08e40a7eb19d49fa848d03c204f42c785910126117499b829ea7eb19d40f08d5aa5a31bdc30092469e5b25dc426925a9c070624980481b849e174caa54675901a2014a9286750fc257143f346759c7a549433a881b1c063bcc77187b91d85380e40b880d0436201410882eb03be4b1c141831107c20f7c2da85b7283a0db4968872f00464fd240dce0310363cae0c48f27818e04f2701c049100a08241338e03100a08247934e038812380c702cf9d1c0a3e5a40dc81b053d38163dc8f2c9037381439494630bee1cb42df86ff0a4a012440d88170436085c409813f003a4b54170830e9c0b381440282091f3a3e5c3dc8f2d05d63c9e0ef8e0ba4ee0f82702c805041249dc701ce050f661edc7018f2a9c0b3e4c3da8f271c070bac0ef83e098bf0ca41d546759c7a54947758817100a1b8c33a858b0b1a3bcc77180c71c063b6a33ac80500923bac2c588130b1a099c33a87871dc63bec75e87591c1638142a88dee8ceb0124133828328c217442da85b70bf2567c7718efb2c16317c7798ec91d063b7c20884ed0846093430186f3120a241c44e88510cea189ab05c21b102e0c447798ec91d063b7c0ef80b50822180c3798ec305924bb474f56099ed614ac7c34e038daa336e7018ca298bf162c2c68cdb18bd581e08686f71135360e2958d82ac0b15846ee560391222632318c63125b958064bb86289eaf163c2c886030c023d5aaffc4c11b6557f60c3813e939701544e54e039c0615547044cdb99c2155466d55fb83c6061c09e55f9822604e2afbcf3708ae38aaaface19089a3b32af9c10d063557c624b95ceabdf180c02a826eabdb176412f4f579eae4cdc74b55b583c6162c2c695b4abd7198c1654e6f8c06180472e93371cdd57a620b84e713814dc6119883326e20ffa723c58f0b22180c3008e371bc34cdc7234c939bc2379c2aa8c92abcf125c6d855e583164c02af1c58f0b22180c3008e89266e3cc2af0c58f0b223a6499b8f58ab3f163c2c6959e9ea7163c2c886030c023a4c99b8f52abbf198c35155dd8aba355aaedc52b1d4557664288622abaf044c19555d580824822ae9c75d134e25c2ae8c7b90caa177434155cf80b2181c21b55cd8b1634faae5c6f30d2248caae4c58f0b1a136497e801d0b7e4a62ae3c1e30279571617595aeab87241421155c183ca1f8aadfc52b0f66378a42ac8551215) (ReplayFast.packedGroup 6 0x51ac1954ecd8b22038c10e4b81845605ba514c255083618649404a278aaa4d924acca271452173a49ac225045e08ac5c045678a56576c2b3895912693a666338d1f1d2f049c60e4e93876231c2748c2912a4a1b92747c3d128fd3a3635f85ce9d1315ac23893790b420804102854b101622c2743c0d109724ac49514e85844e20cc9b4449f81a612dc355849e9cff028c1654e799006202c3f04e6984721022733c19f1c6539764e192db0b2d38de11381c89c67089c0e54e2f844a5132629c36106be314a714c82b267d38564b5890124d1384e01b95ca9b8f1bd418c4db5821239a22d6c6310851036601b922f2495002e0058ec91c9a205c402858b0b221874709805701b216b40188dc70ce2174c3708edb2b3a1b544bf8db51bca219425a80789b8f0364ac78dc7091e3dda6e3c5ad1c9a16342c8848d0906123c7c98f6b2c12579a06cce4d1c26015c06c958f0b1616342c8861d1c82568c70a8e7b1eee00cc24684831f263dacb048497242637146e3891b0972219c03c4e159c26385476d4e278a4a1caa70ac5d31c9a56744bb884d2426125c2418ed29c27115cac78e4d0b1a164430e8e2b091e123424195a31c6638bc7138e290daa125c2958dc681b3119430e85b1024616b4709845705064c1c9cd80d91c3218742d8816b1d79036606c8eda9c27002c7644c8d991a323a701d2bd02612afe99f89411345002e005958f1dbd002e726800b1c06384c0058e030072175c2d68429120e214448788a910ee241449980cf0c521d4455f85d7007216b4214890f1152492c73d4abf89120424098924b1ce2124473c8abf0a5654cc9604e138bae162c2c7861d1c7a390473d803b24965594453875110ca149c0b081892ae238ca701c00b1c9a175c232861d0b6216b401c8429121e219c14182852a4a38ccab18f1e97d320aca5a4abf9cf2070c73349139b6a379425a8be8801739342eb861d001616c42d680390852241c428959d1db5002e726800b0bae50ac2eb8423120e2144ace8e72801739342d684e11c7a002c01a803b1c2639e40c484c383c204f2005c5d70826033c2c689131c062134261889d001610e42608abe8987163c2c684c3098a351a701c905084d244e2eb864f0ca619d4738956524961d44aab8e031c4d11967268413019e085c409861d08ca16c471e8e5d2b22092c2ec8e91122638546f0835912463a1437b8e7f1d1238dc720924b1d2e227c766889c9cff187423285b11c7a564474889131646385674c84e709c63d5c74449138c3a119471e85b11cba564474885d91c2a3a6448986f302c239fc7448e371e0e4d0273fce992b223a4440688050b1a120c246848f1d1a3a4c74b87e12b7d385630e84650b6239742ec8e151d1238dca144e158c3a11942d88e3d1647378459149138c3a119471e85b11cba17647268e9912263a1c3ac95651d122c8e22b829c9227062c61044658b5a39342328e890c3a38dc2eb8429120e214473f90b702c24c043a894fc898f058478344659e6a3a4473f85ad1c9a16342c884571c2a3a3c01884831d1a125c2328db10ba614ac74b848b1d25119602b8413019e163c2c68591092e2c8c6d78db12426131c48d8913001e11944b64f358b5a048c72682170b1e204c2c685910c3a107c25f929306b63cd474484571d1e563c97e84d91cde1714011835d08fa3a3424b8daf1ada1cf40a5934d0a053cd62c78e7f0b5a162c30e85d71c6e563c97e8e990dda4d0485b875126ed39fe2c7858d0212041c74895611d0938de01c803b0b6239722d6c5ad1c9a3cd473f80370bb2492c7b287511c6d3d9645088510bb23a0e06786289cff16b430e8e831eca39ac2798e7e9ecb3d947ba84f305063a627bac2831d113d960918f751eca3a227bac12309e63a647b2c2851cdd3a0e7b285ad1c9a563c79b8e751d22175c01c8283050a3c640918e2b260e3a0a7b2c5ad1c9a13a47358e89050a3cd62188f1b8c3a117278bc5f71f153a0e980816b0ea24b9a2d6c4571c9a3c5c2468f651efe3a0c2728e751c563dc42ec803300ae3c6c03d816102d616b478c4f1b90be219c42689812426567424b8f8709023d82741cf7f1cf238bc7ba85d900663a0c43389812b3a3cd2741ce2f00ae3c6c741807a9eff4a647cb84eb1efd4a6627884e51f193d962c7858d0b22563c26c92fd0046171423e8f6509e239fc71a8f6d25323dea7b2ce791c5e3dd47b29299892e5544921d2131e7724644534f179c9a3cecac78f171d2213947abc48d1d253c5e2c5858f02460a0c98385270ea2563c78b8421019e18a44bf88651eae13942468f1b9e363d4c7174f57abee3c647a9c0312ac53cee091861d1e76123474982831cdf20142c5858f102639ba79dc123100a162c2c7881309e23a641418e6fa60e39ba78bc5d30baa3c5c2478f9c9e2f3c5c2468f35891e3e4a78bd58f09ca123c7c34f078ea24c02780c3cd0fc93b3632786530cea3a32745c11302813a0e0b085ac9c9b39347664e5baa9a492a726c5910b1e4cdc7414e4783be350a707c3450e5d16b62c5858f0efa149a067c601019e578c2248ecc8b57070c3db95ca819f180430185ad019e13cc27485ab2bc1033e2d680391c1e393430180cf05063a0a711c039085224144678107063252cc85b4e0f8b4650a22d6c6010c06033c2d1861d0b6238f472695911bc2))) (q (ReplayFast.packedGroup 6 0x5be633382c6adef25840f88889038d5bd64a488fea79f006c07493ceaaf355e43b156f39042088409396f18e265b8ab77c0450d015bb622b8492add7202c40187e309221f921c8c3630721525e12b825504b2525ab74c25504a60a5ab73c231096a1672b72c5bf0b8a1b22b28c2212ca20fea4dac12704560efc2b189b52ca323ec47f887d111e5942b71c1470e725a6253ec41f08363dbc53e56e18dfe4bc2b6fc57d0d2a39e2b6ecc59076232aaaadc3a52ab60e9ab4ac1b505914c661098100872308b4b4a931907215b6ea738f3b2a010e464158390adb3080420556d7828e4d72b6ac281052d5b4e93d8492a94b202c40194a4aa8708b4aa156d18cba1a8ab67c25504b20d52b66c6671c955946b28816ead9753bc3c883b92d9326cc3de56c78b0e4e2c3c796c5929e25d2b61c09105415b0638684f8ad7f0db4b054e8d8d863a32b5ed20905415aee41087130ebd5ad60ae96b51edd5ae612394b8a44f489c5c056b781224a5ab5ac70906b55ace13a806cad630c7c1ad56af808604eab56c27306ea0a7a9adc259083e1c242e748df86da4d6c13988da8723237c6e783912bb12a0e5408a830b9d5aae1b095d8a6bb08b4093935d262d567e12b82552b3d57d6afa8c0c8ecb1bf439547618eca1fbc3b056a981260a82b53c0ef04395a962b8854aa5074a0c2cb56a3879a1f8ab50c0a705915a7e2a6820b0a215a7611681472d2150263898c2083931e3c0cf87bd28120722b4dc2bf0e2633a2b47ccad06ca303231ec63d2d1d4fa60d785730a9515d62ba93e8934b26943af5699aaf21d7ab4bc86d11e55a56415859cad27008c00e80eead234d742cb568f8d261b92b46c15d06b55a2e0a58502ad131f7ca655687ac2e4f3ab42cc73024e3502afad5f518b15a0e1398298ad030dc43c3567f98c6049c682545580264f3a6e5c82f1b950d0e1f3873d28aa0d0ab3ec4c10a0535e61b2835f1af1372e0a38dca909f082c1ad4341828e0d0203cc07910c2213a9bfc227076a4dfab3dc513266d59e641588deacef1cdc28249a5933a269246fc22d11bd21ee110887b02dd59d61398380ace715b42a548df91be52ca429c853043959c6300945eacdf00ec214560d80ae5834ac5566d817647fab35c73906c61d8ab34c43b0d91357e6af816eaccf489c0b956658f721ed48c556638e26488ab30c1b903621372ac9d5931301597e0ae8358acbb4aac394565b8076492ab2cc9a70eb9595e40588032cab0f343f3467d8cfa228aa84c6072a1158ae08d962aaca708941df89b4ac5b253c47c56039c0e1372a49c19f268a524a0e7d62d0a9507360e681e9039d52fe01b825e82eb160cb0194be82e305d40f58170aca307c40e4564f8336215ab26c4f31d654a2e99b928b0615592e2a6857e9a6b34d45e09649896a3562b23c1e507c14f0e41693c2ac8b0afc5c283631761590e15f8d0b06c630a2b20c5190e514f0e11593c2ac470284b1144a5894a124ab1fce7f078a1a02b1ec5710fc158ee0dc83aaa51f4a3c03f563980aa572ab0bc0e52c2d58de30195ef1156189ab1ac51f0a420e026c9cd93096a3692b19c22b2c630fec7948762ac5f3674a188de4ac371ce4aa14853841a586c18541a7834e214ab16c1b9035e0f7ab15c397065558a639c81472619589e415822d0b3956c600895b0ac4b21749aa562383aa0322af3c0432bcd5886457891924b5587e01a923ca86308cca18561d80ae5612b0dc39b01524f3ab0cc6552479585e051830aac2b4d742ce5613878e0caab08d2170271583e997926f120550c641994311205583690d8078ac17090c93b56078c062682afbc79526cd57d60938cb0abdb32f415f87131961579e0ef81392bcb008c06455e3817e0f82af0c27306b1532613994c8abb31ce43b155cb806a572a667c4b5199d572e03c95bfa51e26c2ad1d3190b39567e070830aab3b0c14364559b807213cc37a92e4aaff1bd4083831aaadb543c213556590ba109aab1c6030c4d371e0838dc6aac3268c3af555b81520b2203ac03300e9555e20b9606aa9b13acae549a18bae268270fc5df1c3d39f62eb8e7caa971054abf549d8b0e527213fc25904fd0c862e583208e37175438d456789c2159a72ec5511cb916ae27285aaaa8f174cacd55439042550aa46c4b5291954ce2eb9564a73312dc9cc54bf844e52faa3ec82528f94e361db938ca82f08bca0b4f658c123d92513c227144d3a1e1188e869ccf1554733551f806e492a6dac4e51b694d562eb9354aa27174cace52238bba488aa5bc555296d478607491e0a71715649c549c98ab227222ccc5830b3153ce42292769eaf05647ab54e7806657b2a64c1512a3d1d163a294e6a8971e74a645443844a512a9fac22728854f5e2b893d6a7bf15cc9ef49c1882227024dbc243136d0ab612782ac920720cc4814cdf85d2337a8fec12327e93a562c691fc88cb119474a50b98c02180c85c54c384b2095ca26c3d928530f849cdc1ad07554da62eb89b0a69b17e49634e1389d6384a9a0c5e108514c1e90b8140a5cf154499752c188ea039c2555299807e062409f52938c12182c40e522f8472530a1a0c73906813e5e14b85ed053d3e4e2b78ad29f17123c3724f7f835e15227bac66508f93d9632e85e70b9d0196032821c9eaf09e41ac4f35820e036278fc60304dd01d6aa380749e0f) (q (ReplayFast.packedGroup 6 0x5ec641a87e0af5f10ec6714993905212e49f0896312ca269c4c9875d0ff21b729f0c23127c149a61b2926880ff13542a6407d80fe000403e57ad8bc2257437a86908c2b185440e522f908e48babd5d10722161ecc88641ab826e04d41f89335043a06ac9ee431384aa0c4abd4c0852d655e9e11791f4af4b155c26091d2919b16241f486b3119a0bfabd1c15103295e861178760aad717bcab586a2af3f107420c85c70b721a8c249579d8dfa135abcdd125229213bc80057999a3e32c41d78d12aefb5df4894915d09e64012bcbc4ef224d5e563c881e8af2716cc2de86a2af2312dca76578f8aae1c4c98a4eaf99563abc65e578da2a644ac2749006af1744a48a884e920095e2636787baaf0f0f54bc2c6a10fd15e0e11183c129255e0632f86a2a95b202c3ff86e28c77202c3ff86330dc518be8f2911483db18ec317928083d30ebc15288310d5a07a417e81ed03e652b20f4c8c5250e23b447b839303d24eba31fd46528da24a446546338c6618fc9404da980163baa099c649025b20f437440058266001409648fd9a82347c5dc88fd1a59328e1d98ca29b1336246d457298abe154464d4e138bc6384a9d4c233275148e62a89238ab3b199cace50938bca424ab84c1e12e1135f63388d7cad6b08a4b944da590523692b39c79b2ce50d061b18340acbf1d34b5a539d8d664e722bac79b0ae91d163a6965e82af055c3a254a3879a528a44dc25111355dfe33d9773a476108abb5cb5d16d213045a75311a0a63acc8924c7d9b3631f42aa8d98966b179459a4fe39fc65dcc7f44fe389ce13cc7f1471f8bc200e4279871ea51b5dac9469310aefb5df480584ed1ff55df627884ef225d22ee32d88bb05594e1e41793870db526664cc9754aef73dbc293559d8c265672bbcc5d900ae495ab28c1272ca131fe0a4850098bb317463f5753a75e26664cc9752a85f0274a175395820e4e5238fc71f084d4c8e02c9322999b335c66a84b319995dde12b825305e55dd62f09094a01f403480984e7201d42de08484e9216d4a9624687e0a30f178c8b150938bba175c8494fd58bb2177c2f291c09fa7458c27990089f4b4a942f185e5225d3e8e7d184f309d2461a7d1d18309d645f27d0cfd31f423e8c2738fa49fa73f4c27984e91fb53f4e7ea84eb1fa55dce274908caee31b547e4576f8dea1c72bb6c2d31fe55c260219708aed74c4427584f3224d5da6379871c88d706042354fe1a0e63f84275907aaecf1304093902c9f6b3f247d382d31f695d968a682d3219101d602a8074ae3f0ec4b8f4c2f86c230babb1c05524ad5c4e1829712aec3177c92bc03324ae492a947c9b1006a4a3abafc03909e64b92baec05700aa428a5e5c70917955d5e2ef924a9afb177494a4c7f9afa31faaabc24f070a555a6bbcd772ead5d6e82c90cf05a6457abacd0c305a641328edd04f05a643126bbd1db21a20b4482d4c07980e35dababd0c1223a0b4c825572791d652ba6becd7d076a3322b8fc19d0e0535961b18d64adc70d8cb714d77ae4e5c7a3b0c82d0ec20ffa629ce0709b130c66298d7706ca30c2b01c819102e580a811d03309ce408a71bc19f0aaa38dabaac83107fd0cfe39c833e9e13041c784575390621b6a946d28d20055d46115816ca78b0954129829ca71f20bc9c74cc3846631e641993c498bb330c63c83af18b95d3e23884aa8db320c436c8999275d330e1dd83b1198559b6058966cad2b4c7cb4a92f0ae9b1cdc27f4c07ae4e08ac1128c069b1336241d983bf18f136266c483b119415d2e08a870a9aef314c6bb56698c2259a2ad1c82b2b4638a2ba4cb9517b95d1e04982969e531c4c2ae94588ec33ca43b05745a4ca3dbab33c05904e1576630e95d8a67f0524b33933ea76b0d141504bcd8ac64ed25cacb95172e0ee45e6574388761442ba0c4430a215cfe150834b05352e561d983bf17295cf6794933eae5308ac1108b96adef08cc2ce56919016200c17782eb0fc5593eb2788ae8d3b1a742e753499032205cb94934905012f6e11685972dee5a425e5c11f09b92f1e15f8bb506ca2e125c7cbb5057e0d845d84b87971e2e1c1b28363178d2e3e5ed8b8f06be2f2ab9dc2010b4149ae405880324d55ce621f806cae6f49dc1018358abe71bd4af9569f90162044b4f5283833a4a0ab9ac83107f55cce147828506b15cc61ab828906b5170e2e185c90d9136a663f8d7d077236a2b97c611088d5cb637f8328ae57038c2555717ae2e349a6d2c82b105a3692b18c82d2c6135e606f806c987b00cc7844c3398660d8461e4d6b9af235aab19c82d2c655ca6033970cae4f08cc113822d18095c968f5829aae47008c195571d8b665c7200fc01f0036004413c91ff00d935fe6d68c81077235fa190cf5706415c8655682bf06ca286298cc20326315c7e61d822118fd5c762da86c89a0f1cdc683571b8bba572ab8cc6b703895c5e63983b11a2d5c3640c880b102e200cb8652c58dfe4b12050c0a1013e0872429c819102e0c141838852a47f206440b96f92d4248fab8ac11b072e0c92b89c66705915c4622e851b088d5c3e054821cae1b4bec140570b80224822a2dc20128b55c2608a8138ae0f00ac01493bb26395c16011813aae0708341d556f386c65bcab80c791076e51f2b7fc365136957de2c195f7144d5bf62aa819f24615bee20f94d116d9) (ReplayFast.packedGroup 6 0x6cc016447788ee15c43458492925711cc2e740618b0a160c49880611aa111a625484ab10221116109851080c311a40308ef9192e111449584a90956202c106854c888b325c2348445095211a464b84451a3215c449b4445888a018477c844f0892114479e8e310bc213b47b38f8e926f325c2228931126e3be42c385831a92107c26785191d1a2dc43898b749a3312a4255880b1a31368e0dc9406992f24c42c185891a652d262b88544888b24c42348937088a325a342d66b0d0a0d02222c5890b0a160c6d98b491bba2d2c21d84452d3e133c7464c979262161c2c18dd69263147c4984c5191525d5a498c5130b0a161c6a3851308d23be46288e890b12161c4984c51907215b4b9d9672888b12a44588507088a08342a687a38f3e1e8c2e745658d7622c2234c5890b0e160c2b284711b4636f4234851f1b8111a6234806118a23e3c2b284710b0e368c2c485831b7a532c6c78ef91baa36ba628c56508e2161c6d1858908d2160c6de94cb1b1e018477c8df11b82148422a8daf1886325c6284df18b0e160c2c4851f1b7937562c385830b1236f438984f11b8653346218c5186ca31426d1c56508e216242c185131a65325e27984f11e71159623484c90ac931463fd81ef03f61fc4abc498581c612ba2b2c5870b0a160c6f894cb1b46018477c89851be615942c285830b0e37c43fd81fb0fe21c4c6fa94cd0af6314464b812706ca489c3b149858b0a160c2c3851f1be111a677c85850b0e160c23489851be215dc6ea8df50e26147c6f949858b12161c2c1856b08e236f2498cdaf1b821c4c6e1492b889211442278e311e7a3e0401a85e126f911a623484c98b0a160c2898d5088d316242c1856b08e234ca21ac017005204ea0c0c0132e09018621a8ef903020184763443588923be40c080610daa16242c1843508d23cba21ac1810daa132477c85890b06115c25d892b125a21344c284351ea238843d989310b4a39b46ddc2cf2fa1132677c818100c21b54bef84c903021b547744469886a11a448a44c99e5e11fc7a44469925e12ea030c6d50baa5f74bef892b125a21344838435246a108c94f89b109da139c0178e250846139c27689b108d201842438f7c80c3029420e842309da26c491a84871cee39447168253022a0184016446989ce3d347228e2083033be42ea8e6303023d0426484ed09e6139c7c88e551f0a36ec2838f55086a11a47b44dbb822a161c2c184d90ad615c46fd97090a4a1c4c6fc44c98baa3d042c38583084624144268933086a13247aa8f850a0e1594bf697ea8acb16142c38dd48303398c0c08ec688df011406441818912124476885890b063be42ea81810846241c49684bb0d96242c4ad8905122224dc2c28e4908ce11bc3278dbb0d463ac43d485648303175427684f309ce3d8c7288f7d1c9211a421a8f5129f217142288dbb1c5a3ac44d8818108dd11a62c4858508d1398e2478ef09b7716242c285870b0639fc72593bf095a36ec2898dc49c93175417782e91c92109c482891108de3a72724c03b1cc538967b18f5f1c4a5f94724446f8b12161404e865b08dd24c636a85890b0612ec49888a92aa15fa62d3867aafbf16242c197df0976247e496891e9dd310d448a892f0b12160c25d4937885a3b1c77c85b70ba23ba449b97e92fe200e4bf984ed08462414bf7893309915fce2db85d11f223944bee892b125a2134483843508463d4427394f91ef95fc6bf485b70ba24df421397ef920a241c426892d086a5f747c88f851eaa13b428384d72fd716242c3849308e236babeec5890b065f72bf4cb350be6398a73bcd03084613b473b49379df21744bf484e7099224dc4858422afd31244bf44469922a2134490890508d2000c21357e99df23ba42a785b70b12161c2c197eb086a5fa42799235120e24b425d86d51f0a3d5428384d72fdb15ac6eb57eb8ba216242c28583122a21344978921120a12ec21386d5000611a47b457e98b6e16242c197e909761b547c28e5529f23d52bf4c5b70ba216242c2892b125a24444838427000611a4bf484871ebe53e47a457e9890e39227ccc1e11a853d9e29f8f671362241448897df09223e62774c6451dd14df6273842926fa13227b4cf91090e3da2264c5850b0e1bcc26457e7814a00b2722c4ed09e63d4472297e583125c22bf1c09f2fc3029445857df8b1216143298466886b16242c38434afbb1b5425d57db822a00b2becc5131b755f5e497897aafab1bdc18c57878afa5e1abe9c83b080d55f63018055120a55f49069498afa301342fc9208af9f12e425b8d329177093c45d56f9adf2555445857cd84865012be5c7210e463a32be4c3ef0e862072be0c6bd0265477e8ef8280a92b0e74a4a46eb8d7a1bacbe0830caf8f51ac19346e78d7a2114a6584910dcd5f1656c8ab92f871c4c15f47018e0a1c0440e507389c641ca844c4e721113f9627684f31fc95f0607282caaf7f1bec37c881cae7b08bc416973d07fd5ef611183c103955eee2fb872caf731e741d557b78f1e155c3dd57b5845e0ef48fa5381845e0ebc8fa487981b64e020b7c12702de21e4281473f8e821cfc2e7469d8d7a1a5ca71468d8d1a1a721bbc37727f95ece42186e89703052439b882d07fe23ec43e8945134e2e04a5e84eb0ebd59de0a496768c6b18d4bd953e1905e4f82bd9c6412501))))) (q (q (q (ReplayFast.packedGroup 6 0x277cbef8a008d3b2ab4719869c96e74e9c5b9882f16f14e9e414882b16dd4a1611c83d325d52dfe5be8b17167e2db45bf8a3715f21aac41483e5034a16240698795045258a2719c239255652e4be285cb0b724aac11c94b90e4a5f7c942840503be38ca942c5cb0b724aac11c94b90e4a5f7c015801906f204fc719c419083a107cbbe914522ba455c2958b468d3b2ab4013801901921a745204a338b9616e4396487bafea2dda373c84525091a765e182cf0b9600ac2dc88df0d3a4abca1a840d2d721b9c1d682e507a25abc1ae872728162aa40ce8a33146e21ec57c4a33833a088c25882f5081e28cc43d8ae315ea127c5734a338832107c5158a332f1e308243dc14710f6049c55c469d97862b2c55484b12ff64fd434e855515b25fcc561469d833a160c46f822309621a741d693eb1c66166c4b58aa5156228640698f7c9c67207c415840706f60afa34ec19d04464e9c719888912c2166c41582bf159e1a7456c53f5a76e4fd2bfdc419083a124c34c97f916de12dc59957f9896a12e459c57f7948a3dbc52b540b883a107ca058545041a202c18757f58aaa2db2bf9c41d083e5172b6cc6ab271d4f6e41d83c72db24bc245dc8bb0ab615845b248bb94be154c52d47118e22158c2b08b4a8e23294c2ae8a5e8cef217c03d449f877206743c883e510461aac25b80d30b12158c0e58d631c4a221c33b88eb124a25bc38893f727b6127c30288baafe315bcbef4b49883a107c3cd8b48afdf15ccbef44b18d8e106c20e80ed09615fb6324883d05121d0c3c385cb005616e4a79840704065cc4b09872cafd7082c10181e6afcf191c22e57e58d7612a2befc1af28155dd620d841d01a2034cbba57dda8725f6e063979eafb3106c20f814702925e423f5c0ed0fd55f568f3933caf232b9c7b78b42aeeb2c9c3f58a96aea756dc932811b028549e61b8874306ae080c93c56c98f1e4e2c4108713129a5b22ba7c70509ad5a9e11a8bfaad0b0efca835523aa46541a6c5c3b31e510e76335839d0599197632e865f103935fe05096a6973b12e45ce469f8d3e1a3c2e74cdd900249da667d6851851328e29f857e98f735fc6518c7b077e362a651c3b119452ea65d48ccf19b95ceea4a84031039424e6858c2906be349a83cc023027d41de37e84dc88f7039c23d4fd59faa424c83c85d320ed5cd639087230b9d3e6e41d8f9aae4f1f74bdd570f85920b1433583a6aa1f108c301950eae130f4499d55fd807e57f2b82d7730b49129e41e84a6aaf3198cabc4ff18bc23fc215bc5c5056d5be601c8426ad3f175c301956cad3320dc374568d85c2392a082c1bd020a04c2b39c80110221ba2abdc69705e500361c2800d055d55e6af582c7014e0c4223dc47b11614d4e01c84ef26a554a635d972ea9b70384188456581c61592a54c45119c54d1e33182e91cfd249e41b9346893b1cdc0a484b70d56034c24e89270a05394637a8e50a6a34d4400254938e9a5a32318c63126d151be3d283aa856f0adc9085459aaf6229aa03c27306214fb68d384f323250dde3a18376910b051c4428340a7d70de4a6d41cb833a0ee40e553ad8ab6524a1bec84106f94e8616280e72df14e162da85c50e594df6049809117094d663d483d8a68b3cfc312532381a612dc9d652db8b1e51ba959c3d128cd489ea35832ca01f04f4bbe4fa3896e5d4a7c9c83727d938b611c8e2c9f2305743a6827306b53e3e37981092a513e1685f90e7070a43ea62acd6b18a93e0601f97da9efb0f9c0a388929ed3209c0cf855b0e053d9e06997909ec721142034f5f896a4fd27aac54f29953d461e897d29e9b175cac24f498b6616fc3964937908224da7a0c2c5014e5c3a79ec6ad105e4f8425c93849e734f8425c92b28a83150426b4f2f9f46403a77ccbcb1edd3bc626094bc82e305c411593589dd30434bea4eab821a3aacbea4ed184562e02763c6490dc93ac631b86430b9d3a76b9388f69cef17742eb85e123ad39b62eb97748627095c1894e638e860d5a72ac22b045e2e32728c603066218a44bb920d119e09c400483189c9319d42494e31849a4c8a235c46b1a0523462f188d12ed1370608484eb0de613326dfc561044e51626c7d3e124de5d52694c55125ce4b6c4e14c83835e08ec2b781e69887155c4e14931a94606b40f380432b511fee2ac8d288fdf1fbc3f684c10a0614ec3f8c94f12851b161f886c51039129e98e86e883f7090ca5441ef844e4e82030c58900c2129c2c289310b0e5f62030c931094e018438687fb0b1207bc0fd87f10b0e15aca6585130a3e14846d78d8f1b82310c1b28e312d321d7c6418123135a08ec7c981af03ce24046df83ad2e6924c62c18589094e34ca23cc57108f106de0db89309c8b00f4bf34e31824e5a62716c3cf28cd38969a287bc9c431f443944445888a149a6fcc2430809111621d84449beb4fac8fa4445888a12ba6f9c43b08d137c6238843b1a31375621e8d18926f0dc473444a7894e24dc2c285871d12351a64bc6fb0dfa3dfa5b8c1b91b46136c5b84c2b83722dc63d383a686fb0df411f8408926f129c49b44c98f4e4f7a253c4c9094e11c461544a78a32204464b8213094e144426880610dfa107c07580e7041a4f5c5b88725005a17d42f4803d08b9325e264843b2e9d2dc62dd85cd0e4924ae20e892a926f161c2c18d489263) (q (ReplayFast.packedGroup 6 0x5e1c5314a098836107420f846916725fe43598a09153e146c05f81cb14624cb453158338836107c91c8b5d1ede2bd439c87950b0615441f295f712de298c4af8599046202fc504475595861d54565580789825a2a3aacb73057e1d5454c8bc3300e1aac3568b27152a48e42a881cb15c60d849b85807b00e2ae2bc8c7370e725e42c03cb730eaa2a64c0384b30f2a16141f282bf0aa216544af97ff12dd606e20c841b0d39601e5e183e5057e2c9c91c8ae30e7257dc05f8a4e95331e542c283e5057e106c20e841f13f248e42a889fd274e1ce454c896f12be38cc259846913e92a6635586ad13ea12c44f14755834a1e542c283e5057e08c425c93e112be1d5439b8e5d15311d569f0895f0b0a0afc20d841f0eaa2d0c7b78ae70e722a664b786ab0d5a601c5934755a7c2257c2c2855130361d5439c896f0d561ab459584b115311d569f0895f046260d44b795a10eaa363c79c81cb3039606e9f0896b12be08c420d841f303660d44b787310a22051444980d101a660cac1ac6ab0d5a60ce57184b13039606e9f0895f04621ce44b786ab0d5a606c0e583611b1d606e20d841d083e11a454a56f78d561acc54f52198836107c39b8739303540b690c8f788db712e436d501d892e4072815c419083e46cc27991cea03f40c4273901ea03b106420d902909ce4072813c41b083a107c815902d092e409ab4ac027003215ec9f786a10191385670a96f6ac2b08b4b0a52eb847e4aca1b7c5cb0056171c1e3969525d60dbc1944a279056289ac18c35d2fa52a4e1f283e9152560be41d960aae430d749429720b03f106c20f8737303d60b61e29684b05742fc82482d322153ce61188f38b053107420f87910f1e2aa46d18ac2afff106c20f87370e725ffa8fbc5cb0b72171c2e0841b083e1cdc39c89591ede286a2cbcacb148247dc2cb5827804e171cc1381cb05922ab41d685cb005629b41db83c1155229040d68bf707461ffc194836f1cd1609e1de8a6ca80f0384a0357b5904a5ed493796e6a9df107420f896f29de1e3c5498da315354ff640093fcad3b106c20f87370e725a725abc5870b0a2d5ac12d43916f9608ea6e80c12f3d603606980d1301928ae20e841f14554cae1dc932a95c7106c20f8ae31ede2caa9d3c41b083e4e9ac10cda3162d4e1e20d841f0292051c9c34e299056106c20f875f1c52607e39c9386b03b106c20f8a911ede2a62bfbc41b083e1cdc39c97f69d431acc750581b96ae3dbc5764fa38d563e8ac0cc3bf1ed1605e52f8e2f161d6056824953721f9604e37b920ab0230f8c1f481cb15395dd60659774b01f1aac356980d966612c454e580b90824cf2c04c57d14bd601e2588a96b00b2d7495089fcb0071ab459c58018f1e209c3de57ff954a3dbc55e4f5b807617947ad95daacb71794b2d57fd8e860d52bfac5b900324822bf9c1cb152d482e08683850636482c96457d590aa108ab42c1ad0745599e1f383e306cd548eb42952293132f0c5584983805600640a040078bba194c33f8983131224444868007084d56fe4208406a9c31aac5585487ab7e01eaa09c6072ccd502e40487e2a54718743715283846220cc941859d12ca480c951538795f23dbc5b052a3a50608c420d84190c96117403788bb083a5044a0592a30d2a4ad62be8492a5474ad459f5283804e106400c841d096a22ec59f94110d2a124c2be80c8a3ef22ec20c841b156212d44f380910c9611722cbc3ad0442165c4b08889083a107c8fb8da31cce2b0a8fbcaa9075a088494151d987ce0fa45484fd99fb247648d94bc388361074b9541fd876e07f246fc23109724e1a45dc41b083a5f920e5c1cb28362ab243dc8bb10f629a2375d28d15711a76048845c83972ab434e81cb11be1bac52089e7159e08e42a785cb0b72171c95594b915b21c9c15f8739178629b435186792f8a458a5e1c82309622ac43558589178648bc5548acb29de257c9514e2d878a5f52375ca41108a1af42e382391c5a47dca7994870dd5237e46f8aac9ebf08c49c346e7847252e20e5caad0d3a1b9c0e588df91be2a920e5c1cb28262f0c4f384b115b22aa40a383e7044606741dc8ab10b12034c42d8887179a2ae20e5c9e70962072c66ec0d31561072ea098bc313ce153c0e58a190b9600ac1958aa5047e0dbc0a88cdd06ad072e2588f5f1786072c0ce8aa89ebf160c2c385891666288c28b8b2a83972f0c11184b129c225ac50c81cb02965fd4bf98ab11ebe2b2a0e5c3e710b6221c55481cb15b153861f38223112605140a594e0aff7146c55e57f5946e146c5b057f38296145c55e54e19432106c20f941d1002144455e4a2b9456368c50f54138376502e013801901912f6e56c8ac3104619e41e093ac8dcf06ec013801901922ab43738aad10760f4420582031ea20d74b848bc30d3a15dc4f382230a9e12c42e585b90b8e170420d841f0ae24dcc2c197f92816034c5ed8a2b1462308450f8e5d0f2a20bc35592a307ca53825edcbdb168e2d3c58197d9033e20bc1f2923097b7049c5ed537384462ccc5878a2d1696162406983e5033a5abca099372ad5f106c20f814702925a765788f6f16b153864ac895f0a221cc44b7540b8836107c57f8b33165e288c5938e5d024e2cacb4e8f6f15c54fd633c94e0a74f27ac7b789fc9c6720ac2ca469d8d3a279a5bcc55f0aa2) (ReplayFast.packedGroup 6 0x1c940f782bf0832106c20e841f1b46346458b8aff0e2646b24acc5cb0b721c940f782bf0056106400c841d083e25648de8713162e29a46d1857f0a4204ec51b8127204125662e585b90e4a07bc20c841b083a107c53191ad12b215fc6d18aff161e28ae5e188bb13de12e458949598832172c2dc872514c6107420d91ad03de0afc01580190ad62a644ac84c114b6148409d8add1455256620c85cb005616e42e385c10032295c290813b12b22b7609390249533106c20e841f09fa11a428b8ae3167e293cb798a2294c7260c2e585b90e4a07bc15f802b0032106c20e841f0e2613ac58b8da316da15fc2608b6108d2145c59f813b2039260e2e585b90e4a1074be291448caf1ce432b49038a4204ea3ddc73906c21d7a2cac5cb00560ca4a51449b8832107c8ae915109ce44a21fdc41b083e2c1c7b78adc865b20243f241ef83de0cb4262898314810cb64c18a411596165455c97df057e0fec2e585b903de1c941c1802b004e171c20c841f0e26157453193150936072c19682cd22da43941c281df234d195e1b195428b2b153c15f83fb10421e441f285730936195c2ca888716962b9c2c189030d62072c5938a970d6625cc4b39365045a146c61045958a9e15cc32b849b057e0fec410879107ca106c20f87131596160c53181cb155a08e42ca87310e7248642888a91034a05140a991f7045a51f4b809365075a29c44af946710b62bd406880c11531165653181cb0ae6153c2ca8af115361acc3568b2f11762da22caca63155a160c38988210f220f9420d841d083e25cc4b8896f2ba6259c4d389b30b2a5aec3de87bb06ba0eb41db86d508d239a442280bf018e2ea2578ca630396106c20e841f15e211a459cd6f730062a5257cd4e1159d2bc60d28a63155a08e42a7879111762bc41d6946695e3211438988211e521ef411889b91376269c4b388f52d7616549f2835d0932582c4fa4a638f2208cc6c5490387660d84b07465789360fec15f89030cae2d64b4e8b6515e2275ec0387f11885195e24d865712072d5c15f83fb10421e441f2888716962d1c5a18ae70d62069459389d711fe25cc3598a9703960ecc717449b857e0fec410879107ca106c20f8f6f16ae126c4438b4b168e2d0c0d286b1164e275c47988ff12e61acc54b81cb0766240c1c9835d054631d24ebc967129223d49b2859527ca07ac24b85048d6312c45e188bb152e27e45a793e10d5a4d9a24dc41b083e3dbc5ab82bf07f620843c885cb0b7207bc39283e5083a1c4c3588b592d3a2d9462184c111ea472c8e389730936603c59988bb16dd1ac620d841f1ede195e55e82bf24722b0a1fdc98303de0afc20d841f16aa29a41fd8f6f16c213145bb92392fde2db2262c5792fb90fee15f83e503de2d544c18a6916722be41fd8b772fe22db426283830a4215e4a1c982316fe283a262c585303e106c20e841f096222ec5508b7d14c620a44b98949300e11a45b043fb87f607bc57c898314d22ce415f981f16aa0f942c1882b249a2db40d2855124722d845ae895f129a25bca00853b098a2cfc2588b72898b131432b855124722d845ae8963134e275c207841908361acc35586b109362a845be81cb075e0d845458e290d321c54273924723550fee0f7898314d25fbc1fd524d83de260cbf78a6887f707bc57c898314d22d5415f924d16ee2db41fd882930490fee1fd8aa114c6161459c981f07ca25cc4a498070a262d821fdd81f0962072c59f836124d623dc1fd822b0a4228da935c58516720f944b786ab304949360f78b6d0b0a2be44c18a6916720afcc0f8b5507ca20ac2a8923916c22d744af896b12de2dcc48081cb1c5f0d844814b7394c62a825aec599045a146c51b4b39883a107c3c48795249a2db2531c6b30d5a2cfc45d8b7c9307260c55c4a3d8836107420f923116963a2423484a916ae1a949864a31964e2f0c4fc49838b9616e40f787250832107c94681bb130507be5a481ee94271cdcb6289c294130d941159754935f20b41b29650910f0afc20d841f2f2107be0f78755883210742bb9695092507be15f8755110e2d940f78a7f01821a5c5b287a90836107c5048aad25664bac4d782030a4e20442884a09a50628020f7c82b0832107434a88bb165e282450080bf0926296c2a7819d076a07ba504d6e712be25ac94389012702072c54d82a528c9221e3aa82bf14125a7434a87950b0a20dc1c183e508321074249854f0afa284c4169817110e4fc44b74a13883a106434a84930afa2d2c41b80270032107c5568a130192582c9508d5b0fba4a32509c419083a1a5424998090a9e22ec06092eb26e62812504c69507060afc2e580270b8e20ac5048a1314a6289c2aa8961111252d49bf8e2f075a29ec0e58aad135e49ac7b182cd1e2e0bca509c6950832107495a4a098d2a106420e92b50aa20afc91c882b11761a543ca8585106e0f9420d841f14125fdc5278a571ede291451881cb147a1acc4b7895f0b3208b428d8a12946320ac997896312be269c4b796ab0d4a4a8a504ca091fde072a504c2bf247222ec54782bf10560f945048ae30d665ffcafb4a0990560f9439c95f70d662ac23aac2bf0836107420f8b730eaa2d3c5b78b69247215445ae8f6f15ea60cc504859512c6269c51881cb153e1acc2348b3894631ce41b0960f0ebe0ebc1d8870d150e))) (q (ReplayFast.packedGroup 6 0x106c20e9027032a081425581c7149d14c638682bf1056251439b8503028a13fc27e89a7127e118c23087a90832106c20e841f09ee149c091902b092e13e43b191bb06ba116c0ca8205047e12ac55689f525065fe227cc70d0832106c20f861d0eb211740c98f2e898b257c4a68963128a0afc39b850303e214ec3c98419083e27e426291b3097212d45a788bb164d131623087a90bc25f52234c95f129a258c4a282bf0e6e140c0f8853b0f2614e432c882b09fe269c207875d0c0211a44e884c50bae14c2262c5cb0b72106420f872b237911a615f873712c6269c415894509fe1d74300895f129a140c0f8853b0f2614e432c893f081e13e427a80390bae109c48289cd1139118e3aa846188c2144c35844619596118c0e5841b083e11847b782bf08d22ae456c855d1c6625844ce97c51056164cc1485270f7a0efcc1380c71481118e15f846915722b642ae8e3312be20ac262858908c60f8c2999829151e1acc4b74463857e11a455c8ad90aba38cc4b189a708c65ffcb5d44638b2611842998aad0836107c7b7846329ca149a299d7ff057d118e20d841f08c23dbc197859308c64ddc1b34463857e20ac2348ab915b215747198963134e5f143ae84c5092a2ce4230832f12be249494389670b12172c2dc8725083a107c47188e5241a24442318da30a6653bc4b980db28da4e743c7953528260c02299c41f07d23e2454d84c13039118e0f782bf081e273c5498b1312e6188430f878d0f1625b2230c1ef15520afc2348ab915b215747198963134e259c41584c50b1211841f387390cae5aec1b081cb155a118cc14897288c71accb7b94e51429118620f841d1b460afc2348ab915b215747198961133a5f144158aed0f1e1ef423081cb077e0ef452280c714e111862e585b90e4a5f1415f882b15b22ae4234855d1c6625844ce97b70f1e257c4928963127e259c4b584c50b12008420785c10836107c8ec828115221acc06d946d273a25cc23184610e621cdc399873515d2146c2888a1b028a08b44498533034213d427c90bb0bba00e471847118982140c0f8937a898b131455c84690b9616e439281ef0832107420f8711236e473c27084e923a2407c4438aff1b4621ea443c41b083a107c25584a9041a202c2a6887b83c215fa388c4c5157207bc15f841d083e1c4c58b8b3f16ee368c2588bc311762db45508a0f16fa154474344c595720afc35884c515311ac62908ab908d207bc15f802b0032107420f86b10e262c5c5b08a371b4613145b6813b2ece29a2358cab908d2172c2dc87250056106400c841f236e473c27484e1203e47442bc813a8a632274ae1449b87c60fa4bf9446983de0afc20e841f00c211a44438b0316aa368c4108b470f1e126c5a586b1164e12d429889f914a60304a5a83c114f51ac625886b107d22a5a298c4b5017e27e224dc46916aa01842628a53083e10740f78b031b462d1c0cf855b0f1e0afc41088870832106c2908a252fb2088424d8b270a622a5c0e583bf06ca58c49e593c28a630fa4750449b84425f6420d841d096212ac54b80cb07d228f2234c5cb0b721c9415f898312b211a424d85310e2221ec2b58903092e2a6456184c11579240e274802b0032106c481902890f7256438884e90a62126c23489830b9616e439281ef057e00ac20c80190836107420f857f1b4629245878a2b15fe125c814813b0312146c22e8b070c3a1cdc98d47118a62172c2dc872515b914c623482bf0e2629a420f841d03de2c5c6d18b6d033e126c2bf895909e6139c01580190a62240c813453194d2018420d841d15322cfc5b084b12e5612ac5508a0f01960fa41118521146e4e1caca449baf8a11a44ac85cb0b721c942988711083e126c8e9471183de107420f887b0e22608224dc9590b9616e439284e1093514c62e585b90e4a00ac20c8019083e14c451184e112064c52511c02b0032107c8e984ef120640da298c02b0032107c27684e709e6240c819446994c65f745318ae72f8a5f7c4c185cb0b721c9415f84190836107420f8a5730222d9424985572f1e5e940ef867123a62d6429884691445295e5318ae72f8a5f7c4c185cb0b721c9415f841b083e15748e491d3092e295c511ca2309822cba573c0bf018e5f74507979f16ee12d445d8b3e94c75f142e585b90e4a298c0918ae3883e10649464add883e455a531c5cb0b721c9420f8a6303c240da531c5730af225644c185cb0b721c9415f84e914c62b9c2608adc94c7106c24b81e1205114c624c80610a621304531981f16ee2d84415936716b9298e030841b083e2084bdb89bb1366259c4b787392d3a12d4259932f274e2ab495098051ede2bd24acc95914c615ccbe285cb0b721c9420c841f237a2564531841d083646b457384c1057e15e456ecadd1176288a56ec2bf15ba288e59f8ae316562ccc32b851b14452b7620d841d083e2f0c23489fd15ba2d62573c41b083a107c5978579178622ec2348b6514022b7625c976a94c725644c185cb0b721c9420c841b083a107cbef97c5237e46b48de852b165e295e45d97da92b3260c2e585b90e4a0afc20c841b083a107c4ac8a5714c62b743898a692df615648dc91a90982125c5b08469167d2b7620c841f237e46f42958a5b0ac65bea531c5cb0b721c940f782bf08322c5c58587130aae46fa52bc5cb0b72) (q (ReplayFast.packedGroup 6 0x116c3c384330b9616e40f5872c89f31a6417944c58e7a601a20ec2e1054107be0a2841b0832193422e4027804e02f62928144804f28640a2851f004e051405e94c1155902f60f784f9004e08ac5658aa9017a165456740bd8836107405e84b32e562ac205ec4c518f229b41d880bd1481165e41e86490f0d16560a2841908365f9a27cc091004d13161d78c78883f125c840402786ba051401085c1004e107c26281cb0502126e326829e883f009c0a281ef02c20d7401584190032107c24d8775027e1baa24dc463155a051428f8519028a1d0c2e5802b083e0cac5658aa9157a2ae4731864d265a34a4b9f878714822b0c74a97ba88c705142e5802b08670cac93c402782c2009c1ae802b0832006420f8433155a3d4409f8a330dd510ce0f784f9004e05141ae85cb0056106c20e835f154a118c13484330956084c1958e6288c705142e5802b08c510ce0a2851f0a3210cc4f789e313fa28144fc89f51fde21e469489df11962804bef89670a9e4cba219c06f028a147c24d8a9d16661acc21984b728222dba24dc22b106614cc593849b152a2ce4bfc84328a67034c25a92052dcd13e60f7835d03960d7c27c8aa48a63414ca99912489f305142e5802b04e6118e19597fc804f07bc1ae80270b8e0b2c23181cb18ea13161af8aa488c70514231835d004e1314556884124ee25a420344c5828a19340f780270b8e0b2c1ae85cb0b72170420f97f5053247bc28f84f9098a29d453e8a8314f634a47f78a7f14765f7c74a854f15160ecc98744c5898a2a5c1528b02898b08ac29889ef161e131482982d118f114c611583af054a278c54e84c518f113e60a287510832106c86290c3207e54cc86744c58836107420f84b9096a126cbfc8a9f162612ac25493a9041a202c2a68b68893722ec9418aff07664d5a231c35d028a16e400c864d2d7910ce4aa9423137d0ace40587e483df07bc1af8aa50566279c207c46302890ace15981ef04560d74219840f092a05143a193d3159e2be441884b70936265c36e861d098a01bc07d851f24062b2c4b296e6898b5ab40a2449b828a259c9f0849a881f10cc15981ef028a2a3c20788330935103e20f841d1b46106c7b78b57157a052456184c5033e06840d18a41081e519446589672dce12c627c8aca881f0e0c0a282a328f6103c4b284b0881f2b6435989cd081e480c27c8acb291a5ed425a92c912aa22e4038807310ad13e628f8144898b08ac1f1814510b6257c258d6e70937147c5654433856607bc1ae8433151e2ac420d841f1ede2af40a4841d1b462d5c0a2849b04260dbc134841f083a368c561822b07c6106c25888cb12ce07fc0cf8a41095222ec4018acf27c24dbc56544b18836107417f86a50951126e20e841b095511a609196c0886712c455842b3886612c466e81ef06be051415989eb08c71934c0d42b3828a10cc1ae85b9003231d413982b32412193414c44338866034454744618c92606a219c9e7151e036c4c441ef86ba0514556884103de101a1b7c74306b107be20f841d1b462ab41ae81eb028a21040f783c306dd0fee412936486df0eb4520836f15b22b0c12382430ab62b2c2cb89e710d62b3a1b7c22106ba29b4a798bdb159d07be1e28e6883d713e45564145828a29040f78461294607ac0b084630b9600ac20d841f2ef60ca20f7c1ef1551051615f84c5105607ac23081ef028a2c0c98b8b4912c62c2c4a2836f26ba0d8c77883fa86df07ac0f7814702920fea0a2c41f083a368c15f81eb06de0d940a282bf03d60d941f184c510562d1cbec85552dfa583cbba83bb13f2030453d436f883e10746d182bf098a20ac0f581cb06de051424d8b472fb22a5cb7e80d101b628c20a2c2bf098a20ac0f5816108c6106420d841f262e258c4d3935d264a051403785270a221cc478d876286df118455683c7306107ae2318461057e2d240f580bf086614c45a58a2d14be2d94234836f033e20b42e585b90b8e17040608a8307761c0a298ca191572146c2988abc86df08f40e58aad1d1e0dba298c2bf08c22d240f580bf105614cc2988ac28a674c5c520453189820afc39b81eb017e106c20c808f08ba1874015801912c625144d385030ec605141ae8141264110ce0f58461178602fc0788b4908c607bc15f84190836107c5818b0f14922c2c50f853115fe20ac98b851b011e258c4af8b0708ba25144a687370c3a13fc4e4931b0866125c38a8fd883d707bc5548463159611840f5857d018e009c2e3947b0592072c29985952e424dc22cacee3004e171c230947b059206b41e6879d07da172c2dc82350b2a079c0a8872b24821f94181818b27f914ce2308ab91692154456141eb88c22d2423181eb08d22d1c5298555169511a623485510abe296a234ca5f0ab22d920f5c46116920afc0f58469098a20ac2cc93170462277a234c463057e2d1c5298a27169507ae55c853303d613042344533aff62862298c461169207bc5818b0b143e130428d8b0683d707ac50c44f9878e5f4a0f5d7fb03d613162318aca83d707ac234c46116922b0a0f5c469098a258c4a282bf0e6e140c0f8895f129a14e429884f3105607ac0a284fd12c222244d384630832106c29385330ec6187427c818908b914ce15f875908c6107c293853308b6062481a453386ba00ac00c81410a65188601a94868a67) (ReplayFast.packedGroup 6 0x43ec3a0909f221e0cc475a889f241a504c22991108e83094c82540bd95aa031c413835d04a6095c1798671117628fc11296530e8223e44ce8ac102662a9c3c880bd158e030434c8e8913ca2b347b38aae91770efc51f489184b243a2443c64d2a89213e0fb8aaa8b374ac42cd47fd818e291a3e1c56316010dbe5758f6914850d0612c825504ae0e941d18809109d07de2dd85c903ee4a8406086a314d60c4e12982571aed07de0a582590b76172412b88e315aa07dc1898af3068260b456d836f0d4629bc33c83b7054a43721b7c0c706832b540fb88e306262bcc41189e90296094c12b8a4304460e3495782f315de008633880208627238c27c889114dd07de0fb8f6315aa2b34411814b0d5a4adc4f28ac701a208c425c840710820afc18993eb142d0c4e3e1831283ef2b540a583e906f20dec44386ad1046279415f8a1701a21ce4114836f0f862a9c3c888bb03ee1ff44c688c911c24ab41c483409177052c35680d104520fa476096288f87052c1f4825904ae04cc1d283a311762b021b7c9e515aa052c3e18a3f07722a9c09992af06de3a1c56347c384b2095cc1680c70f85221e56684f9110d238e12c825506da0d541a988010406102245dc789032e1614b1448b986f656fa27cc25304ae13e2448c2cf110f009400b9469019121e65358aa7076a28fa3e1ca6b154e0edc56a46b1900652122c1c803040a49da24fc2cf071b00941c5c01701910c4eb13896311ba25ac4af858307ce1ce41a08f7d154e0e344b7414b951a052c189959f10f20e2c25a887f140d0c4e54683132b3e279219dc55d13ed0c4e54694e91022525c5518a8d02960c4c55594e904ae09541858205100649c41299277283a52e41ae8acd142e0afc4178dcf2c4e01bc4b1829b134e5762189c14b0462160c546849f04aa095c18986b10f86529c99194e90616204435280cb292e0cec57047c38626096412b90ef070a4322358c38307e6094c12b887f110e0eb41d987c30d622dea443c25304aa53a4408949715e650c41ae835f052e024c5174313951a052c189825904aa095ca7492710616202cb818b108717127c12a825724e22cda189c231093e0964189939f294e4c8c57e8133165a15542a98a4d29462cf2189c49f04a6095c1d6831315fa0e2c53982f30ce24e621c5c25304ae4e6416a82d72085052e0a58ac686770f9c12c825504ae20c411790ef219242941c4838b06760cf4986487f84aa095c938487baf720f5a43cc14b151a127c43c885b90b6280a43cc14b151a127c435c4b9096e2cc242dc4b313e5215e12c825727351fb653b8b21076e2bea3e1ca85163e0ebc588431384b2095c1d183a5041a202c18947c1845e3e8a3c9c3b32f4d127e07686c70625052e54694e910064dbc54694e904aa095c185820510061684546959f29d209549ff825724e20c2c1028811292e0964106880b0756094c01280170a9e4e442b585130f861fb40648491059e0bcc1d6814b16822d7c58289d314aa127c5ad414b951a53a412a825724e20c2c408949704b2083440583ab0d4a052c58487c1148d052e1678589151a53a412a825724e20c2c0658811292e0f943c98a6716f62bdc111819d096e052c44b479387ca162454694e91022525c12b82550616032c35292710f221e4c5a28b4d14a22b940d2882304464e0a3c9ca8d29d22044a4b825504ae49c43c989d514b22d9c24fc223093d1e4e4e18793034a255c521889129bd1fb650689e913da27fc4fb879313f51f0e59e8ae1164a2ca457e879316591f0656d8b0116222c541f3873d10465b1a3c9c73d13ad1d8e1b28b808eab112c249474184a6095c179867127591cd612c825707964c7a398c79b0fc91c962e685bb0e591c562e685bb1c4d1bae1e8825304ae55ea36ec25304ae1ac635082f28373208c9fa4133837204ca2e5c7c30fda1f022e3c31d075517062f297628b73178401a83312aca504a2cbc3a7074619ac7254595835a60b41d487070ffe0ca41b68e688a670f8c41687372aa65d32258c7690eea2072230c5a702d110ce27784e92309106e2f285d720b1106669f84b91771103e3a0861a825700e4084812b08510dbe51f8ac70aaa2b020f5c5590ac6157c70041cb877234aa0a2c227044a088c5eb413384b2095c3d383aa817b15843df40279a8a0efc6354019881e279c01381cb003212c479c8a8e804f103c0a2851f0a4a009c09980bd1459009e0a2851f081e08ac00c802713ce363c56541338032276c25c8a2c805708c4010c4b928a10066567802b004217040f58281028a147c32685b900322b2c1b78aad06f604cc904829886df11840a2864d004e106420d93710a9e1174037836f086507aebe081448267051441e864d0b9616e40998ec710221a5c3968786817b009c231402b828a07ac3be80bd003200ac09f8ae31571118e4198e1483df0b94a4a41eb83d602f456781ef08c311840a241ef828a07bc231851f1409118e01393710a9e10ce5bc89f883df07bc1178027028a01bc28f836f145a6034b57817310fe480c07b436f917608bc0138833250614cc9b8855d164d07ae0a2874300322ab40f58433150e53cc32485970406099c1b797ed054110ce0a28841080e0f0c23141eb83d619340a241eb955a05140f582cf10821d0c00c878704ce0a820f5c145155a21043a185cb0056)))) (q (q (ReplayFast.packedGroup 6 0x15d44f689e1275227fa1c6c02102960e34359872516ea2cc41e683d5161a2a04152863f28ca117c462857511da52bc5b1472580420eb466146b380420eb40a58b1916420f341ea8afb14ee0a9431f946508be23142ba88ed28062c6a1c6c021075a052c1c68b1d104e505a1c6c021075a330c1188b19071a2bec0998b1b298a25949018686871b0e0c3d48021018e0f6209ccacd10d6094c12b8139071a0b3c34b90c920a6453432a8e1e827321ac09c460582961acc2c48a3f04462b5401083ad07d20f841ed8aab059e0e0c099882728862b0447f88f711f21e3c2ad943711ea24a4943896f133a1ef42ed93e7273a519430286ef0e8104e651f8ad50052005c2908139142e1c9428f82bf156a1c4c093903090d750e4566485b90d6216a50ed38d1619271e0a58a35271a28724cbc14b288a50944368b15132e271a50dc021075a052c4f88b1b06822bea50cc5e90e5901a62f386a280cb01a40324a158ab65e0a056c0ad0cda0b22508c0eb0059283e1188f2880030004004812e940f00ec92a965a886f560421b44cd82121332502d4d1090e368a316c81110061e1a315c04b29e91856b1094128b4718b42d1862a8c23184430a44a7a43a542200cc019094d280600c97348d3f006434f468d80321a324fec019287d0ade00c82b693f300647c049f580323ac24f7c0191c891e8e00c87a293d7006485941b7803206da31dc0190c7527a600c94808c6b006431a41ed803207b239fc0190e7d06ae00c81aa93cf00649d849e380325f2a319c0190c65277e00c966c803f006400f49db80323a324ebc0191ec9275600c94ce93a700649ee49d18032499a4e7c01925b109fe00c827e939b006496b49bd80324c724dbc019242126ce00c929a93130064930498380324a024b6c019244125ae00c91fe829b00640a6495980324802044c019011100b600c802c8b9f00642e7495580421cd41ea8a46924b15ac4db489b820e1bd444d4903958e154c56046e990161ba23c9c8270f2524062708f5a91e30fcca9148538466363a074c0e92f511f0e42987c28643173419048e5a98600822e3c1b10b8d1506382854091c71e6cb5248c38bca39b245dc5d92a3d22461198e5480ff06cc03f41ef814607ba23dc6bf08f521e60308ed8909f006417a814b26691ff61f396288393156c0e447ed84422f323e1c667247d1efe1b2963286431d1c19043438b0e0d0a3c4c2e52c7d1d06127954a8dbb0f9ca4e46138c264d2236dc0eb2e7114f6568928a89f3094c12b8453aeca414a1b7c5dd0cf50aa60a58aa703ef0a9453540218296095c01082a928e607da1a0c1a5234506e688b84e1221d00860dc80bf004102f607188b08043008405e8341075e13e4535434186822aaa05ec25904ae02f498f802104a60dbc53986951aed0dbe0dc81bb04b2095c05e931f0ff900860dc80bd255600821a0c0bd255606e2010c1b9017a15ec01042a984b2095c05e931f154d008612c8257017a4c7c5538aab0296094c12b83af158e27945358acd05520082015c82f00550086119802105e507a611786d8837307a40128017019206e49f780bc867b20e4a2942f78b42080c1ad42a9905e2b320dcc1b9017a1a84bbb81b994d606e412c8257017a4c7c0a582a5161a096412b80bd263e052c15282a7055221e412b82531aee096405e931f0e82122424786952226443c5889115096611aa0dcc1b903ef29ac0f4c6dd017906e6167825904ae02f498f8879067905d6356882f255a230c36d40bd804a005c05e82cf03d203240f481b90a9e05d456a80bd02960bdca6e81f7054a1f0c52341f78b76172405e82cf0d4607a40ba87ed15aa07dc12b90dd0cf22c445308b1f27ee52aca2142f783d206e40ba8ad5017a052c17b8a470ac22c3219ec257218107a60a580bd03d20bde15282570fda43020f4c0bd02ea2b540dc82cf0b76172417b86a328722c342ae8b00837302f41298257112207dc0ba81e915f606e43f68ad5223215e42b98b0d161208cca1b41e98fda02f40a5825706dd06e60ba87ed017a052c12b81b928e6291a0dcc1e902ea1fb456a80bd03ee052c19e8afb054a06749fd88f311e223ac44788c913665ef40dc89f1163e47e4a328b18867b02f40a58ad5288623dc47593fb02ea2a9a0f4c1750fda2b5405e81f703d20d040fb80bd15aa1fb40ba81e90296095c19e8afb06df0a9486d849105ed07a60a58a4b14b2291c3c782a5295e06940f488f311e223ac53088f5119223dc29e946508a6117c2b28a4c86832c6c58488272e3d0cf60cf87ed15aa209c38141758fda2b5412c825702660e8c1a081ad02ea0dbc427825904ae0e943ff83a3035a04cc56a87890a9e4e4c189c33d0ac20c4a3c4c25904ae0e8c0d680bd02ea2b544138197074a1e243f682530e061efc448c6711aed1efe41393a30f7e08cc11589bd14ba2844480852307f20d84532484f817a096412b83a3035a127a19eca590aa62972189c55b16c505d60ba82f7862602f20bac25904ae0e8c0d681f714962b540998b1b0ab60d0456f8201032e0e943ff87890fda052c1f48255092216848b290db21622c7419e82f7104a05d23f6cad5017a0b3c0fb825904ae0ef41e087ed2d0a292a229c8272f4e510c4ee40bd94d6213c05e80c711762b5205ec84f017a5514129825705e6095414b848f1122) (q (ReplayFast.packedGroup 6 0x1d543704697ab7a122475682d51f0d192605f84cb0c0a162c2c7858d0b2219246e295ff1b79192626582110a9e02fc3028209016a079cae686050c7e048c2c5858d0aae138c2708bf3096e37fc34b8649092e1acc2478f471e621bae2278e408d67153c40b88050dc2115424946978a9e205c2c68591091211f4a718ea51c0919267918f330f72123c7b5463f8b16163c2c68dfb1c0213046f446058b2218142a885531b7212d45f646058b1a164430284b511a918165f2855d17e9132e2a782090422079c40688050fca1f9c24780c728c6122426584f90d361de4a5083a7289e4d1c3768ec31d3e39947698eb90b870b4490544f9ab22162c2c78f371cea179401d8427089e1de422d890f1e9e149c715886700ae4942265c80d100a048c720953a893f015402b8e4c871b30d460183b318090e2e4dd88f51372251438843778e7a5a2a154c6890d26173a0f4c68b0d361cfa0e4c4b5096e37920e2d4a10226248c1bb813e801b1bd42ed87b50caa1c744cd88b3119e00320cbd02d2a0105d60b58f8e8273042427484ca81f3178427687b310aa10aa06cd2631b45018625b9648804b1ab436c401793ca036407c8021004a005c0308ad502722aac1e980c8827304e4418882d159a0afc35d86492d3104e61f98021075a096412b97a711fe23dc44788eb027228fc1eb81332f722b040cb82011cce1c0c563854f1072168209cca6b029600841e68aa7295e4fcc560406181b22b5409c8acd00420f4455583d5147e0eb49d988ff10da223c1e58aa7033a08bc0a580d107d20e3403084b903fe2b1c0e280f7299a058c50b413981f220dc34b922481b3279406c94110272036407c82cf0296125401083ad159a2aac11793af11fe23dc47a9287255a031c3d4802107b628fc1c1813310b24f9c560413981b2052c0688021075a0f3c1e1860510f207245668a3f154e0afc356882304461e441c58ac7141e2ad206cc0f900420eb40a580d90c0a04e41e28acd14d62a9c1548679068205d45608e89158d04e630287a900422b3453583df147e208c33c8133142a2b0206cc0d9027207a424f81331205127e9ac802083d3036407c81e9093e15cc23881af27be151c2e6802925724ba224fcaab158208bc01083ad286e19c42e1922483d300843d483e08273009400b9439019103663d480f900420eb40a5825904a616ec2e486a314d6127c27c81df03ca06ec31f8e8926de4aec40f88570d661ab433c813920b643dc804915b117a07a40838b090bb2155c06c46b380420eb40a58b1f16ce2c441178e9d23e918fe56684b9158d1816a4180f88b8721143ff883711c916263cd963c867721447c1832f0b110c4ea49838083ef20fc9b741c986f6221a09cca1b14ed03e64f2813901f2008412c825703922b3455784b5158e50e4a0883e106260f5a0e4c9e5027203e401083ad159a2abc25a8ac729964e94a1c851f0a26153c2b58ad5147e2ad415f8abb2d922b0209cc0f910b604e40e48a0d299a15dc9c8851f13b2532c289821f141627dc4f8876313f507264fb81c90a3e282a0e4c1c913e214844ec822b06ca144c5c089fa839300841d694cb0a9e15e42b5851f0a2627dc4ee89ff14165b244fd413980420eb425b8139167a208c0fb8b19299615e42b5851f0a422c945268b2d167628840938713044607220fbc021075a08bcbd388fb134e14845108139167a07dc28f8b3a83ef2c941b2825904aa2e043898b290f76524c5704139a99a15dc9c8851f1442532c289821f16762c9458c8763165103e64f2813901f23ce40a540f9829604e401083ad13ca03442e186050b86052c4f280d1027203e401083ad03ee031c19d92bb10ad0cee2e181390676279431f8a7314f22a2453b8793045e4c8a31fc521138e08a44cb45c3867603e409c85c30042052c5ba8a5d079e0f1450e8a808b8703e4a198a3e8677052c4f2813901f20bd436585c300420eb42e6802906760fac1e983d1078e20ec52e8a4d1472291c2c58341054a296431f879b0ada117c40e85450a124ba219dc9e502720cec0a580d100420eb4302d4ed16390cee0a589e501a204e407c8021075a15ec0fbd4ed149503e64f2813903ee0cec111814b01a203e4434928705524ab22c4c6292a0601ea19dc02106760f4409c8aab071b052c0688021075a53b219dc13903ee0cec5578ad50b12088c0a580d10d5a208c5538ac707171e440ce840d286a5ae41b68a17057e1ff4551433b83ee06ec1ed802086275ee4100939083ef04e40fb83130296034401083ad29da2b5401083c715550c4e0dd8021004a005c50683cb019107de4f287a90376052c09c86ad01a24ee45358021078618145574139827207dc1c589e506762b1c0108313071a1acc1e18aa68d672c6457d87350c090e3601083ad273e15842aa855f160204cc39a8b6a862700841d68a4712aa04cc1e18a6714960c4c9cf438b93ca0cec0fb8acd071a1acc375838b147d1ace1c68aab029600841d68833282d0e3609c8ac68717511c56a433b804a0e2c0fbc0210296095c19d83cf078a0f4c0fb8a8927a22c520fbc33b027227945638021078a0f3c553814b04ae07dc9e88a7883ef052c1c688cb03ee51921c6c82512ce5b9a19dc13900420eb40a5838d13e6280c4f894a7273e23fc494946d08be1acc19d8a0c8d6700840a583cd07aa) (ReplayFast.packedGroup 6 0x3b8c10d8217100a162c10488130b221acc3bc95b50c1a10241ab864b020203565c78edb2f9e132a005c4c70c3a16c48fe85ad01a63b8c005848d1e29002e1048217098e18748fe81950b6216b43b180d31dc6563c005848d1e6d002e005861d0b6205ac24f803100f6217c9068f830662218c439826901a63b8c2c5858f0b1a042409480d50376174c2bf87d91e1a084429340d58212105c0b5800b093e00c412680cf01a63b8c402858b0412163403d885f10c6219c906884b10e6239c4c08f832bde035409496670c520cdc1b081bb03361d6c2bf92310fba102461d4763898e18742d891fd0b5a034c771848d1c3916b61048217032a033cac7858b0b1e00e42eb87631c5613a42d685268ec700e41048217032a033c2c5858f093e149c3a892dd12fe2194486807b138205ac2748f18898f0a442d887551dd6175c01c80cf1c32127c3b18efb09e64d04487890710ce214403d84c70c511d8eac7877d1dbe4c0408484e92b051d5676480d3091a3b8a3a0c2e11c9616d496147358de6206a375c5bf0e551b86be8845c83c7078c6ad469783461b72343d625282519d637f97ba85cf17bc17345ad8ea216b231fc023059518362f68049050e0712108c0d31dc617dc409821706b2094c40b880d04221bfcbdd8329064e1f7400a83a924120aec500829f08a2103a302c5e90c9a5282153c2a7001d170e91a8905119e041c37a8dc70bc248d4ad3890b06c655d22c0c3311dd114ce30684468a5f00e49a842e78cc61f6c17386a289f3178ca154499893232d2265c58b0b2234d224cccb70aa632f221bc6390b9d07260e48db281a710dc06984550932034c26584e51c7a16c46d482691645034e26584e109ca14cc24c80d31c86378409e818909f236a42d88269053913e624c854f0bd21de439585c51c91132e40684cb100a153c29987e70932563c069852f1e6e13bc7278de1027a3c640c48e2b0b02571427c45819dd636a4abe93688a5f1264069852f2b1e3dc424185c31ec114ce069852f0932563c29985811e6e12047b08f710b87125c2248f4e8b031264ac7853301a613bc72791dd100a082426584990fb6563c29984ef1c9e378420486a128c639d4792868b01a620342c582110b1a008c08983a70596317475685510abe0b4462d453389961a2c35084990fb6203410884e509c2122429980231c7a518c08983a7059616047908f331cd63bfc75386f70b8514ce27284990a66160622a8e408a67139427080d323ba390a24cc805101a153c26587e109121262265c0d309961cd464a44cb8b1616340f584cb0aa2155c65044cb8b1a162c0f58c9d0aba326224cc0d3086e126426585330a5f14bc2ac858089973db427184ca8b03162c2c68591190a157c6e24533892e14cc27184e11eb211247a344cb9ec2564426545338a6613b426595911e9e112479b45339f1a57247ac452f8b1616342c88c870aa2321224cc4991ee256447bd84cb89e238f224cc4e31ef510de069858b0b1a34fc69e855518d5034e2c58591017e034c24c8437099634fc6968bb9096a3d72265c499086e1a5c061863f059e06ecade84890cea120c2da85c524124bf426585330a5e042475682d31f0d14ce2a780c30c7e0b3c33a85b524121264402880d09121f8421b80bf1ce61814ae6452f80721794701966e89973d1c79b8f431cd61ecc709449981a61a5cac7849909ca13bc7b084831e6d126626580d3017e162c24c84890fb63d743028d3e8933132cac780d3017e030c31f85910e6a573437584990e8214bcb048675270a3ddc1e98bd5096a3632297c6eb0b220b4c29793851b4219d43c48ea88a5f0eb41e683d31af62f546c68795034a0e4cb4b86868933132cae280d30d2e39c473d8675090616d42e28e6b0e5600e42ee875108521de44838eeb10a23a0a069c58b0b1a1d54069855d0c91034e34b8755017e132c2c586e101a635742c583d31a49034e2c58499177e0eb440b858b0a5e034c7b394eb105a35743c98d588a5f162c2c88d328933162c2c887631a66162c2c68d510932125c27288170b16163c2c0852f1aba352403085330f271a54a7182be8ec7162c5df46e18eaa02fc2c68551177a15442c685911a62132c1d680d3096a1b842a884cb0b1a355c1e98d228eab1cd405f84cb0b16164469f87411a3e0f4c6a24741875a20cc696941517711cd62c58d3f0b1a1c962a98d3c8e23034c355886e8dd70eb42c685911b622f946f180d3096a0f4c6cc86e1906653aa34bc6971c791ace10b82090ef24c0422d8194886f1a5c2c7858d1c7a13c427284ef1f1a3d1cad684d72b92120c24784571e221bb47ac84551eda3dec7ce8e3504a2104c02b8eeb0ca6125c2e980cf086d1a5e0ef84ca8c93155c6a8463f8c92132c2c5863f07aa32da31fc63f0d2e155c324858b1ab91a5e35986498c7e132c2c6855d0aa2355c1ea8cb48c7f163469e863f1a8a132c1ea8cb08c7f162c2a98d3e8997132c31f86490aba15442c68d568c93132c31f86490aa63512324c58d1a7918fe26586490c7e162c35985571a7d1926324854f041208440f395911ee11926265854f041208440f395910246031c05f858b0c0a192479286b30d2e34fa359c58b0b1a354234bc58b0b22155c6e68ce117f212dc70486971ec2125c7a786b3091e3cdc27686eb1f191ace2a78817100a))) (q (ReplayFast.packedGroup 6 0x4322586c31d07b12c2e8248b3521f92c26acb807c960f175c2e9912c960b00e47ef4b038bbe461a571c0ff15c52c060508e4695ff19844584afd94d20d5a57dca6913512be622d89b295ef0e5419385c51cfd2bd6534835a95e70a5c7cb92c695e313ccad34aef847253ca337c66f0b9d2bb6307829695d7173c9dd89d48f4b1e943d089f495d3179c565408381065032573caab0b8d2b9641588211c112b8e07e84c701112b862f085e51afa425a56fc5ed28c1183e307879295bb0c1414b4adb99b615842a98c9a95b317b49634ad59cf2162a567c7a107552b1e4048ac687370e6c40e4acd8b8e2752565c65d0d452b1e3378a6895871e9cb1d4ac1906e1b8a2e4c69b0d1629a22ddc5c90b761a8a552c0b115492af612c802c8dd31ffc3744abb858a0b1c00985b52411223e420888e95730db41504ab5804603ba558c8050e5616cc3a74aafa8b62592556c29b2a7e1172555c80907320d6a554c58f0f252a9e7a28328954b171c01647d78f9a1f5a551d53d040a5a842de8792954329a42614a9f90120e641ab4a9d87b20c7c4cb4a9b88ba1464b974a99906a1e0254bc6bd05ea052c1f8883d0e7e130a54ac4ef09e64242549c4ef11c92a4647284f326292a3e32f87a10b9d2a3696d87490b9d2a2e6138a8986c63422543cbb5170a0d7c5d84a858882186a523cd69148e369a541c4d30a4d2a0615f8d052cf234fa53fc2bf185a52cc6874a7da78e4cda287c22d1711057e287815e94f74eec1d587a50b9d29e69dd83ab0f4e135a53bcbdf09662f9a53ac60d25d11f5e3eb84c28b3f4c6409041dd83ba167c1244a7383ca1a02538d30b092529be67195ba94db29b427784f1230529b68bf84f3231529ae276901094d31d2c3a385ce94cf1e8c532c1b70a95298e286933694c320d417a814b0ed61b145004a49a92a2922334c6690985297e3ce8a4894bb1dac3bb84c294b71d3c2614a59aaf20c3252bc6630b9d29563ef83e094a721bc0904a518242213a527c19f0db91d5626183ab0eaa1d3a1cdc39b043929363e587d50985292eb88838094931dc43c184c2948f0d8c61d4a45840e0864080497b814e03ba348c691026105960b2897a948705ec0c2821c94831d642ea8e50947f19b42494a3d8c36260a287c50f08b928ee22e85070a4d28e6051970e946f180c5024a358be6577a519c5190a79282e41a87e28e37083410281e684ff20243ff8786817303841f880b9035a528c38d827f12ca25640a68a0a8d67028c3598d42883310646a04a05807228aa336c0a30cda4b84502847c946313a4a1646b3814616440eb80670d6526ee4dd890686470c8c2e74a2f8f9e2012516c6011457175cab6418d831a05f410e4a27aa7e5622512c3452a7d288e02a86032b31288632696c2830306046a147f393d20872280c113005913fe3d987b9223d07c64b1895f128a253427f85010fe607c429d45998b325104ba64a1f97722e140938b92943b260c3f042c3863a0b0c0164a1b995232b450bc361057d283e23e81b70a9128360e187b918ed282e08b815e940735ac6198c5493ff36541af8d6e93f7476c89c49f7a0ae4334169915a93e7178ca8f49f1930e24524f6c0b100592796209841722652786334847c8b4b1ee42d249dd8f46152a4ecc1b50059274609089d4939b06d44e3c1b1005926ee42885a2937305540904565891215924d9c2052841266e1f781510439265ea1483a492db589c93792688b971c4c2b185ca92cb019c031821c92bb0b84ad749558de604e2494c4f32859240e279895d257a4d0247ac76311d7074410e486b807e21aa472c8e511d640dc276902091d71384271902491cb408c81c48d5aa7e0dd448e48c58d7622c425696a0815302a410e488f8e865a02443c791077236fa032cd25078e3452005c00b00c9184600586108963002c258486f80165f1a435c00b2c2121a60058d7e8cbb002c32e485b80165a9a42bc00b2e752096005936c903b002c7a048178016489a362c00b0d89204e0058c52901b002c78341ab801606aa050c00b01411c060058700900b002cbdf47938016477a3c0c00b2f911d8e005930682ef002c0bb475b80164a4a3aac00b28d51c6e0058bfa8d67002c4e8460d8016381a2d8c00b13990176005805c8b5b002c92c4591801649022c7c00b25f5163600587808b17002c4d94581801648aa265c00b12d9131e00592168987002c40e421d8016087224fc19d0f223892232c1272dc5034e00581d12c21033e00582550f8a1f3c34592fb0b9d002e067800b0312034c2618ee2819f033c71e43378b5e1c72067c7550072033c19b8d551dd5033e19b84cb098e241c4288905119e127c3aa8eeb019e175c3138e651db63bac36a87510016034c771828f050a3bcc77d8ebd08ca1f64ac792c51dbe160475c44cb920e21443aa83371dd6033c96e44c7866e127c48388510eaa3bac06792dd0eb23994005828f1d79127e59a8754866f116c005421b8ef21ca2005c0d31dc61234764800b166a399210bc8a110a2562a108c03328bd082601994d681ab1bd41988dc723e21c6a005c4c7042e20141048813001647f4143835924ee0cdc108821b0b161644292864b2686035219bc00b066e47f2005c4c7042e08240ca800b066f1934980400b8016131c737400b801608462638ebc8017002c77584c701a6) (q (ReplayFast.packedGroup 6 0x208c50a4e25890612a250cc6410ee61d9c2c588051431387e356938e9c3b0384b50411b82360ea270cc117065536be4ed84a8938f0e941d382bd138d2c960f5855d1649009e0138d1e9adb36bc9ec8d6c936b32f46588cad181a26d462c4c538b8a314a70ad2ef2a6e464c80a8dcd89ca46425fecfe31fc12fe62ec86031cb52f8e5fe8be317f212dc6e64be3896612e45f14a3d9cf228f2704c5e323ad381ea9b908309ce421a630c6ad0d5631821a3c347072e0872702c6c72e5d24ae21e892a9c0712b499b4dc59b8a4422591c1b70a9910d601081df086929ee59190aa836306c453d4e018daa456a6ffc6d52011363e20c8d8e9bf7076c0ea821c958f20445634de5976e440a6e8cef90a4d203619596e510192ff65fe8e09096a37426f0ceb31ff5373e56d8d589b7f36fc2934dcba7de149a5b1c95908a2144208bc11716c5371636a910a9b7f11447b74a93966a416a548d13b215a434c32d914491cb2a4447284f1152520fe41f88390e5136f63ce875a9b5317bc32e87c50d45369e263813e9b1f363c6104d959ff613848014d8f9a7e34146e58d409b17180c8514cdb8bde336a3c3c8350f0d35fe3ed97d29a07147c5db4c7998f2340a5a4c83b1691324605683c32aa919a6b7288048ccb19943344b9b99222e6c25c8c8e9afb13649464d7b93c23dd43c04d6f9a7e4dc468f453f8a7e13626b5d77d083134d62b584d88b0712ac2c184a8976f34d4be78bb709662efa6b4cbb91a5a12dc6a04d559a5a34fc2598d409a670b3c694d12520a6453cb26900099c34a3420c4cdd86ca0afa64ac58b149a00825efc3c1077634aa030cc1f00c22e12420c8410e862f7a5d3cc95174d336e9c286a297532ea4be78ba499af1f64ab54cab906a1f92550c3ef1541327e79d925a8b8713cc2e14c9da216440c36a9108873b130ca6d839c99374004278914e992b335425c8cd698bf317caaa4c899022202c38589da990b447c7fc84f3221d31e692495ce98bf30acadd4c5da21a3fdc27990fc98b743f47fb84e92209315674d8ecb0cb63b3a629c5b70d452e866448ba1096a327a621c9db095d30ce8259537221d30c6268852698134494877914f12064002601cb772a6e448489190a1224a196c8614bfb9206411a5fac4db25192fce53489e697bf0dc4b9b4b7f98b232f41dc8caa95b7164c56d46b3aa7a1aca161c257058511961108464819f1a6c067417589d605d21c5c557071504ae274812a95ef20845bf41ab846a06aa0b7c22102dd233646696dc94e70b945394aa385ca2bda4fec3031545240e01c89028f7720b43dd487fa9d227f215bc5b5056d18ee43f863a97b713ccbd649b7979a26da5adc70716b52b9617096ee946b20a4572479f844e4a42171c2e314690aa64159316829f2f6c15440e9829e03a203fc79f00fd2f6e1e48016979b567c00b4bc3872a16dc16f85b52e460b2a5c0c08d010e024400b802c8b1f09a42c74b7f86c65bc242bc3eb10ad22161f3888492630f34498416f829205ba2cac3c50b292df62ac96c896f73fdc87e90492c9a44325bcc0ef04390c8e0d8832296ef413c828903b20a6196c81f4b75a342463c279901696bb1bfc5ae4b37a2222cdc88a49399d4624e47744b7386ae5b3c4b54afd95fa09541a94a9389ca2a4c8de4b6fa0d23acc8bd4b6d937a1e025b5c7092cc249925b4c28315e9279eb6789e6948f30c45234b679a4a309c1af8d0896cb0d7c6b8432380420c8c1d44b63823608720dac023036a317a5b0c83d0f0d2d666928e931a290c8e15d8323074d072e0e58d1095731714335860b09852abea9f829a95234c54548932911c92a362f992c2944f5a3c15f43c98c961b941e480912a4a0a82422c29929120a7a2cfca8d09850f265b083c905120a2c1b9934301c22d8a2b2c269051a017c55743c996c209a41468565108a090c144828305162ae41e4945b0dd22aa22b2cb6104aa0a24145945b144e47ac1c08279017e15945ac80b101764cdc01685071ab6167a513cb6105160a245134b63aa7e2d625b0c64b16c12d2e65e8b4b19592d860488e9105352d7e243854895d72bac12c83aa96bb1bf40904b5b87320c9a5abcb5720952d667c5845c96af3acc8874b55817e0f7a1ffd6f507fd2d3e11283fe969b2014a274b4b877e31625a4c79b09852d1e40587e6910305244404b45905a0fe25a1c33d2f3921ee43d83e09683277c1ac4b3f8bba5dcc33f4b3da9a2136c561458f851a163a03ac0751fd92cee561970709b12ce68609115213e444432d9112966f125c8894b33836e151a598cc67077a31da1dac3b518cd23361d783bb18c9036e06d88cc803320f4b3980190bde1e1a597c45d2e22037c9f14b2d905a5c7a542c3651da11d263a48a8489ab13540a14901a1fa440488390e7220a24048244b2ba4ae4132594d0bf22064274880865b21fd2c9e0108a010fc52c962a88c9c9647426481d4b218bb200ccb064b1d8b664d3a055c0ab036e11f20bac03102e9247e24b84bd123e50ba221c4430059196e32d8b1c963f177427687b32efd2c7604e8497242a57c2163c66b058d2c6e87d904905ae442a58cd75922592c5e74d8eef05a63982305c60b0e9d2c5648e92d296270e3460445658aca503a455c8ab2825289e37283752f82289a588d04b166a443a168d04905a242fa587d05305a2) (ReplayFast.packedGroup 6 0x4014275915ca04f40c48e784e523a13d86ac381af1ec1409608980c70281408e2478a32a0432edc7b2501f9f82414c89896db22953d968a7914909c6451a59bcb371ec93d062788f40a02f464ca16906e946728cc80b8289051e0b3c1748489180523662eb88d8a03b061c01f95fd29ea044c385501b87023d14ba28526a03328442574eb3a2563acc82c501788a228ca80ac4e920a9404e7ef8b351ff540369889001228e13a48924fe9a0ae3acc8944fe5836e0fd27f1c02d14225f825ecd12b200e45847f890f491e323c45ec4c95a25654dc82c425d8dea54c412e440f881e32527f0ca1113de12aa7ecc83927253e8e20188489a0f1ce46834ed1936e4eec7c34e0d857e5f0c7684dd39c1a12dc6e94e07840a1682643ce07190d28ce24482cf14660bbc174828b089e300a358c30b0d620c3206cc0d9064d3e7610185109a532edc69447a58f4a149a478c8f117ad1e96b2f8380874f1e941d34ee39da63c826e8c3811ba20c4a519ca331dc60bc49574f8f9fca3fa27c6cb8517622e4c5e296f317713e2e1f5836d1edb1e4c14d4ee385e2030451993eb018e122424882ef14661174350836d06f60a6c7b682690a0e04f439488e51dc62bda7c4cc71172612e46394ee38a4e10ec5db4ed39da63b8a7c3c84f06153db622e829b1c062aba525cc271496051c6844af795023082557c36d155d292e15f8657149634fc6848c2715ee3572525c2312c2a3084616961b1831195e15f8bb9178a2ec45c28657177d28ce519852114952ad692e8763156a0502525ca4b05de0a6a525ca4b0182031c14186a114660b3c1ae851f0a260afc22e843107fe3b44be18f6c9f03449c89784e32251380e701845c9ef75e2c7bbc4e52f2d3dc614d83752a7d28ce1748a329edb4174a9b912e9467031c177829b018a02dc24886a105e2008417782cf1466117403586192a7e00b434f837306ea4eec54181cb1ab61ca44728b569ed719a43954f69a5e6464a7b2d04b22363eec888924329cd3d8e14d83732a7d33fe1a6838094971df467f4a3388ba01ac30c8ad104e6292c519845c9ec34bd4ac385bf13b93d7628384da9eb7347ca188d3e9eb354dc8904b7992ca0d2c5bc4f4f8a0e4cda7a3c18b2b513d161b9837506253d0e01381cb0e0a23927a0c4ed20293cee80d84ef232d0c4e18985269e6f09cc14d485d90ba3e0a799cf9f1f7a3edc4818fca9e631c140e54ddf95ea0e02528c30b041a084c5284db185360dd43c94d999b622f946cc87c11bbd266620c89989e5359d414d4f25861a26dc18588111016213c089974a9e473acc82e4f21a0ae54dc8944f1ba13e3eeca6a910e97a73c4409f896b02260d6a478c4b309722f4a0e5c8f10396541a6c8c4b71b211b2636484c29423039c5084f1980c612ba159c80305650cb6400832c973312cc5cc4f1580fe0c921ffc2bf1842350469d8d1f2d6a20a41ff96769da334ac6a78ed118593c4600990789e1b524c7608f6e8d93163c3644f078876149a104c2091fd926665dc8d1f19d2350411789989dff308468f896d1a7d1c1e9ba872f0e0e2fda1d0c21d0742386277dc96b06b53bc62838c369dd71e6cba74d97896e365a738ceeb1ce23bc2779d6f52ced3bc6839907a9dd7424484490748e4b1c946a24ee39a7e31ac2b086a11a893b7e2a895dc9db70ec46c04ed9983630b41d98c1c8e0b55245e587049da73b4c2af855d0d4231da769cc710ac61a846ae4705874a0e8c38296609d974fb480c49998d5a2662764d1cd23a2139c8da4ca1835e151a64ccca10aae3262761c79d10dd3b065e5954924c939c627684e12119397626b96e5186d33fe350872899e74874a094c87a31e43848b391af302646ca5cfcba1173e12dc64348159012204440a859e95ef08a457b4b9799fe3974679481793a64be233fc2bf183e0d9468e463f9ce219fa1c8c2bf196e32a41c88c0c873f19ac1cf863f102d0fd63d1854c828b05141fa8231172d3af61c597b69d73195432990d89d63027c5214ead857e34941b08d089d530afc68f83611a093a9e85094132241090612097a29d473b1459a8e609d432cd458c4e9f829a4be2054c0a701513a7600a95e487375a841cd4e93818602d40a64e2b82f60e5e0508d4282eb1d642ea817486a70e5c1a94d9f8a1a38aa6c3ccfb054a361a1b7c4ed0f660dba6bacd7506be367a748c633249d006600c86e49d1f007407781169d1b1f242584e83877a4d5a73dd665231a1edc8c44cc9982233241af8cc09ceb447c88e87b322310dbe1b7842a9ce7414ca16912494db167c29344a7894e573a535ca6d201a29ac8094e71a476109a737c16b29a939b63ce83d69cd716dc9044e67857e34941b28c2688c3109c2308a2a9ccb088c5c64e5b93461d721b7d23b06dd39568bd8b3520d13946832904120d240f432d90669c9f45fc59a906a987f418c59a916e82d317740b4929e80db082c106806c986f1c0426b4acf959e0b941d34b13896a34fa33ec67d04bd0e361c68b13187e0ec461b42d185a243ea726c11706513926759916e9c8b350c01191dc9c87414ca9b91248b23095c02180a32a5a05342c84e4189861d6c3644e3d836a0f7a71ad3b70f3d38ce60894bb182527b605d89ec9c631b542d14a6994d20d62717d42d1f4d38ae26186110e9d38a6534835480ef00d403b4a158cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d8267cc2cf1da6385480b42f785ee3d1264cc865001201ea314c5d92b2618a2620cc41189612dc5c547259b6e2fac25b8dea8c931c9476f86491ab92e664f4812093ff2e644ff40d3841e034a3f5c7eb20592b3e3bc944e83631e845674029805206c253cc4db14f1003616a800c81d703aca2444d5836613525a4c3eb169132361e38f9a93fb08344fe42b7979a0ada183c667060d140612c850094af095c52b475587da1d52575c20d15d52ac64008ab0817302bc05c4ab98cce2ae259dc4db167523d602188f481a708040694b27906a2c9a53cc11d14f1296e62997811092296a592cc8d164a3262354cc6b1a3e0eec7ad46a78d4e1aa444e4209841241d25abc0271d523922392c7251a7d29de1dd8cb092273d0c5ab41c99226072453b4ca98bce10da5bdcb7b1fc525b66208db312da36da61fcf610b6e4bd25d0cd8d1b3a5b646cd46578c72114432b4b9f8c72117430c829a973b44a4802890321e52e661b28d6496f710fc80c4b0f889212a257bd1b5166a421253fc2b32da1292e5d08b9f09722e845cc8b9e948f5de47e84a35ae52157c2a88b9c839312e40e44a3399f236146f7938d1bd523368298b3522491d265238b870972280a2cec45116f514ae70d8296847308e4957852a8adb285469e452b891e08e428988cd002e14acb1a856d0aee4e44345869b056620e42bd820315421e743cb898304f6531c74e832a8adb08e446685130a5658d400b8c530ada556409e92f50af24dbc40080431e8e2f4c8f382730b3a1c467388b351f011676bcc8d1316ae350468f8d452f2a33a22b6c8cd18a608e4289852b2c6a0d7433880170ada12442448e9d25d2239401382bf18d635045dc8d1f07fe35144168223275a3d9c2188d3d1a3234b22b6c23b0af24dbcbf581e71002030c0d481ad13d20cac13c835a8a5719c400b859d0aee4e4434d82b3107215b42bd82070fca30dc09e879d13062394bcc8489208635a4295459d98a61674aac813d25ea15e49b78801008604fc089810f23ce0d5c9698e4f187e2c3cbcc459d98a6005c2ce952509223a7497482bf11ca308468f802706ca30fa2cec23b0af24dbc0f390791002549406181ad13d223947ab979925a630fa11cc48f0472167409e46578512186a2cec59d255608e40eb80b503a2010c699859d091208e40eb80b5008615f419688cd2ab219c432b8931268d195e00b8657095a2edc72a92d312d6578232bc2bf0cae28cc16846579dfe41aa2cec2390b3a356c3884561997a31642b08cb68b3b1c441ae88cd18a608e409180170922010c0e880b503ae32a415f8a351a660fac1b68527027e53d432b8959003a131c3a4843b176e03bc52582310b3a1ac44b1826911ba2bdc53f855d1d9134ce00b838107de25ac69985271e8e53d43a690731e8932a60218cdf1a660db43978ca89a670e041398f47062532a671695ea8e931444400933c8e2308e409e88cd0472556402184890a4e04fca7a8113123a4b7c9698e551be62eda220c66100d108e6247823882370ca408d8326880f5f448324239802e34cc203849104721a6c159883b0fca260c31c85270e921104144845c84731244699840706da233400b8c530a4e0afc51a823908ca5df46a28c6b0832420a232c2bf197a303462c8cb119525f0c232423981865fac11c907b2679101e69988cd002e12442938e692fa6101c2028c53103e1ffc10f820109123a74797854b176e13744728d2d196235045dc87111a89420e1e0919f16ea158469f4e69a50a030cbf582391cd2314c83dc1e7100206a40d789e909ba5d0283cc1e7035206bc26f4f2fa77a10ec10284a91006102277fccb9174a383625c8cb69a67124415f977d1a53106477f48cd891e23325cac10f0a21233679388cc96f7113c1504b0f9c1a47b48c14a33857e399c5e38bd100562e52466ca33119a4adc587845b089e0bbc51986a1018a0a5c5bd92d3187e0ba40638f2e961f0bbc51988cd256e0b3c1508299011a11445878b7b857e28cc167801704f61a7cc0a8e4306422f1c5ca92c1096e19fa466c2ef146623342038405100608145bd844f095e2edc6994b7b946623342028205080e200c16782a108a212bc69448cd94660b3c5bd845b089e0a5c06288cc96f728cc16782a10532023422888cd919a2c3e9698b7a919b28cc167801704f61a7c721832125822eda1cfc39f09851cc6587911484132ff41048fa081db03b441243b5919a34441da8cac8adb20e42b68730860f0c1cb5050759d5235ba839d74316f141ae6068cb712da32b2834d0af21ae45e432d9176a0cf213c4e7830e97a32f4415f4815900220520acc08704f2056436d4e499c92418a547ca8f0751419622a903788ae0a82797c1cb004e1c14797476380921d8a6ccc63904f60a725e8cce706ca30525d1cc6706ca30025cacd2706ca30a21d8d749172a2f441d88ba28a57467c8d0919b233a138c2958d989c0f12a425588031c0d409e7699037176e072c38290268d8710f436184a8a08710f4254504187de0d2432e503d8e12047c8184e139c26451a81cd0cd10b244fa81bced3176e467a64dcc9b229140d65ad9715155140ce141828b05120dcc2568f63205940c6508902f93b622c2816c4a90956018cb86502b88ae0a6a55fc73702922afc2824f0980623c22813d027239a13ac8175029a2a2) (q (ReplayFast.packedGroup 6 0xa3c037868f06ba4dbc38587a587c21244a65470ba55e2c445988cb28caf136c97481552e61189e0468ce3258223045c0896b15cd0866313958b1b1506e6349814f137a195a076c68f01da06e410c81cf8c9a146422e837505363dc4aa081cf00d6381452f42198d1e2a320dcc0ed0c9a1e0c3b8851908ba0dec385868f037208641ec83ed0c9a146422e837505363dc44b68cf9266e11d41828a4887ff10645ef8cb084331a3c38580ed0c9a117428c87710f0606e43be837506f60a6c7b8896d2a8201ac99b8e05090a11c477887111b2106e6bc985f324121a8cb688acb0022198410c951c81db03b4347870b2ad61f3c3ed8cd70bde0d743d285210af6532c2d085130e56528409e963504021be437e82f725e20a2c22e843107fe5e2c1da81b88f4b03b4347870b2ad61f143e785ef002e1e9428d872b2942171437c86fd11fa0e047248f912cd22a8247ec68f0e1603b42f787a50e561bf437c85c5294255ac3e787db07d628bc2058e3f27b6081421d96690cbe0a0ca2a92088f4b296c293816103161e94227868f01da17bc1b992c315011e96347870b01da55ac3e285ef0e561bf42e294a10fb6335c1ae845d0c3a0a2c14887a52f164bbc7bb8f9f1ff65d7450347a59e365e64aad93ff11f903b6076870b0d1e005c289852104721e94b1a8a7d0af620e43ef83d70b42080c5f3845d08620d7480783fe97cf0a2c34585c92d6232a253ec0ed0e161a3c289852104721e941f0936f0ffe0f640d6823b0af25e4c629963506ba005c53e861d089e191403495df0cc251bcaf38daf09b6239447e4a7d87b20f840d683ef08ba002c22380b510ae23044cb91eb1333549414d485784e64ffa3d2d4cb108e1f7c42b40ed81da1c2c338835d14fa35bc3ef87a503162f9c30e844f2efa23f4671899897cf1e9428d8be68f4b35bc53e80ed002e0e041f785270e9a29346f9844f05161e944eb4df38d1e1c2c0768d6f0faa29f41c085270e9a0fbc32e8a4d075a19c41ae845d0a0e10ecb3487c11e6e55649464d6f81da1c2c11c851b1ade113c14884890cbe5bac2544d6f8e1608e45f3c373091225b4076869b0d1e4b0a53ec0ed0e160de495582390fbe296c6ad8a7d08ba0a4480784191ce52bdea16905294fb08e41f586710a1a141c21d928d149a30840e486a51c5d296e1bc85268cbf2edc46641cf85060a2c22e8a7d155903b60e7868f14b60f841ec81ad07da1c2c424979318a62bdc1b9851b0cbe1d3c56585e701da117257bc1cf0d1e296c385884917ce17cc2f3829b23d6579c6b74a5b8e16073c347979318a6005c11c83730a362a34540844f0c8a01a44eb95df1be6296a540c48912d9073e385868f18a6005c1f5836d06f208e47d1865f09222a04227864500d2275cbc08661039e12a457b4a8189221a3c38583eb06da0de411c8fa30cbe149c22e829b0a0e10ec134902118420724540465f98a617cc14886a32da2197c22e4857af26314c1f5836d0e9e2b2c2f985e7053633e422e8aad12da0c1442b8475266d2a5659a8a951ce24bd47c74bdf9a8a347c1de8f5a96632f7c5984be78d1e1c2cab595df0d465e045f34e4f8d16167a724c7a50a4e0e041a585109c7f0de42058f9d0a4d38be6a08bb91a7e08a49c74d93aeba56126c8cd1f196235141de8b1097cf1c2c347823907024104a264ba1887636ba3e0c1c90f8222442878d9a91e323c46c984b91b2125b65568e0305351f06b178ba1286225b43e08be69c5b3424a0c8d48990f125425d450f8462143a385c68f0e1620f4953864b0c7a117409697c115365c2c7b8470b8c961c2c14d868f172b18f4961470b8c96117430c814f00d62e541418c870dd259cc34a87290e1610ec293848920651c2e22e861900d63d3cb88870a9733005c0168b9901911c2e8f5870a81db0a6c0358527088e03b47b14e159c2a44a270dce2f1f792fee5fd904d1ff63cd48754bfba85a2fec82e4e15a85a415a6f9c661180936de27684e122ad36ce6569371196d367e5da9371177d2c4e6968b13177135be22e852709fa141c21d928d0392453c8298fc1228e43bc91b914a98730afc63b8c6d18de30e46354cb3857e32c465e8ba51966303462c97c31042088c99f4c55a51a35ba61cc8212f861cdc75e4b9d973a457232fc65f1b3e1972362c74b0d892feea168bfb1fbd30161468c551dad2bde5db864915ed24d649a8c04985f30bc61c4d9d89ca45f26b2cbe30e260722699cd5d1ac212e45e24cf9973e34cc22e468f85e21a84347473f94021cfc36247758b1e0a0234fc44909551a3e34795a51aca1a7c17790648d3f36cc3268d652b7e005c3ba868f05de36741508087011a1a7c37e86fb0dfe147c4e38491018e04f40e58cf89b671ca434747758d1e1ca43269385002e17bc4c48f491c7e1a646b2877505de0a8414c859d010e02341348281051a0c8496084ca8647008c19182cc9b3b18e413b82989b0b443c7fc84ef22313596729868f8d421a643474ba397460afa699c53d1559321ea1d86bd155d2e56bd985132a512d5e09f94f51729244e8a884e722b91a3e177902320ca34cc11c902301260a8400b868f1952148422782e927d6408c14b82cf0922031406380b709120c843f58b57204e244a5abcbb70282481c5ab8113190d34ce34c90230922147c06382ef059e41947714b618e7e) (ReplayFast.packedGroup 6 0x3fe21cdc0f110a90e6698c945b0732110c96385b5269a0bac02282530eaa090c93f810107363b344ea80bf01420f7c249847d167a1344a68475585d6578a1ccc44305d6591c93f92c70792516c12193191d9a5c740228253020227540f285b50736100c1b694b9090e16cc03a83df16620f7c53c81210732144c3aa4a798a2629e2598c57f0a4e13446d1450d80ea0f2471944438a1a4d3417580450506094ca2d931908862cbe121840301423b34555849288873f6403a80bf01620f5c3ce97b108861172285c50b14e9143698c945b258e16dc9a682eb008a0a0c1298075079215dc0588571165e090ca5c927f1d9a149cb8e845d0a1a1f5a597c1e507ae153c1ae807508ba110c28c84d718a9110e1c0852706260c742214aed8f6e13fc8b14aeba2b61ed48ae40798826015c03c4ae78bb6174c8b04a3d8fc24c4c51e4ab98c0609c2555c58913c21f82522c38107ae0f8455587e093a3516c7b648499006202c3f14075817e01d21cec0dd05920c1c2de85c50e9e0e7238ac1152a191c461198e1e80eb030403a408f8caa1c4203ac08f00e91b867fc911709d2443a2fdc7db2ad50ffe77c891c80eb149403a43f995da0a8211ec0211aee275451c831d2a0901d611e816101e20ffc22a80750202291493e945b01ba26cc02191dd15be3a2c08182970c1e0cbc1908acf1f4a0fe48978fbd209a30f487543f9966a4a3c7d34209876a2c4203ac379047a04041ff845503160dcc148828b0a42082465886450a36516c0bf80bb07f208f493e81010c4a05841e480f10bf65a8466f85c515722ac4424847709ae01d22fdd45b17ea21ec5478c3284130ffc22a818b06e60de4148828b047a040493e8ae70c72191428d852128b605fc05d820907f3513c38a94a10dfa2742104c23d020249f4312835d02c20f247d283f92d42337c05685c51572124c424854f0ae2135c10443f99f4a02ec0b083f909223ed4bae8b3087f3516c11e810102c25df41fc8d771e3629f41da43f981c6032c1e483ad10f60f841eb8b5b062a136c0a18aeb0d16114c1fc89f687ff08f41ff82a1053e146ca0293370dc10ffe11e83ff2fa24b0c2d99405165d0ffe290823d24fa0a6c11e940506f20dcc556851b266e09a4146823d091e120c080945b13fa1e4c24685bf0bf61bac1ff8b3b0fd2195c59b4b3b875a21ec06c8b09857e32dc65a8be918b10ffe0b080f108a63ed4bad840f00fa2c2443086d511420ffc82d4b319f6a188458c4ae7889e3d8a192c325064e00547354ae18ba61b540b2951295632b8494a4a8f951e195a550c4ef1b992a5612a806b0059291e8cc91a5148e41ba1ffc0332aa20ffa547d31f07692a0655884c294fb00845474a5f90f60e8a52dd17f08664042527d16b238a470485a8a41230127660bd8257098e290c4ec881c94931f8473687e88dd716cc375499f99aa330c66345618cae32dc2b0930f19590fe663e899f10660fe447d88dd149212cc6b64a499bb24f646b94a179a4e4c3c6ac499f9b36323c6ee8dd71ae208945274815902a144248cccaf196e12cc65c40759f4201d45fe48fdab3a130a448ce771122470c2ed91c09123174c2ea91c490ab3eec84f8055221e3eec7a6911a8f83201c69b47118bb6267a385cb191f6a58744fd465f942e342a03bc03529a601da2aac5551d09195e5988b4a8c4f178442a453190121ffc6d4450f87ae60bc1ef441b9f8e457cbb09058881f2c0c82d85d320b10ffe92597571c11046e72696a102350bde448850e8233224408c822917ad0a56896916321ee240c80442198426048450841dd84423992006d11922ba456c879800d21990466448850f187503de0fc80f681db46548e1916921c600348e0402b823200ac076828901261a3c22885190a26077401585130a3203b42288119051e0234043809304720864248977d29ea1c4210cc06f05120eb4338835d002e086480d831307021f0418e8fe084330d741b68d8e83bb17bcab594a10e561f6c3e783130df2086208cc02b01da0a5414781dd0d9613f414484510231086637e8e3e83bb106c82685d9225504660ee81192cb6227c450884d10a2086489b925b2151046608c905883bb4484850925b123225fcac5912a8373327cb2d4119a09e40ec796958a8057046417b80ed051e0a2414a84510ee2147c3be802b0ea2005c0dc8bb708321a6c751840f1016189c4ed41b9a29614c4898402b81da0a3c17b837b0232147c3be835d0d1e314c22880930ce20ffc32f88cd19c64b0477f8d331702230401583d914f24a34ae38a951f0100ae58883bd1a4a2ed4693802b19cd046634a82f706f61a3c32b83d907c203b414a877d0a3e04b441e92a72ce61ba41478093002e2334589869303724074bbe928d03ba15cc26c81190f862cea32bc2f701da0a543be868f2ce61ba41bd828f002e36440dc8627a03a15b6248977c85ef03b422880ed0512024c34785270e1615b42f7956b0fb61f3c3ec94a1255e1cacb1a86f905ed15b638580ed0126149c14782890d1e005c11c856d0af61f7ca65963507ae403c3138d69119915b607680930e1608e4293806f0d1e19c41ae8c530cae532cafd85790ad6135c9468d411966351461c856d1771195e04680870512024c00b83e12c6a0f649b7880117a6195c05a8b8112d60c745cc470b8d2a03b404985271086))) (q (ReplayFast.packedGroup 6 0x3a1c62449f58e4227d2522c80128151e0e010878293b31954aab49d18e4227aa33ec5df0cf9272e3ce965493731fa43f386eb0bee260a4dad77d17f526164148abe803f007c1c046358fc218d447e496d986e294a4a7ccb1177233a469e83419a820d0468949258a160872489cf811b6e244a333c2cb058a16f433383f10b1523f613f87e08acf43a4889910f222e159c88c485b8bc654c4925481d8efa52823f7c6d50c7d1cd620b87348d231fa4a4a97b08b0f05243f74535833e4e221c7c6f5020e1a420d3c22b0e6e0d947b941738e521f24540410b86ca20a439b86ad01a208a41f481490b0e2824a4f88fb11fe23dc43e894503fe25bc0b994bd013214d4085838f00e201cc0d341f58e6e1e3c26094bd128625144a7897103ea4dea3ffc78f24a51f36b2e813c86ab5b3c1aa86ff0b9d1e9e3328e408f0718d4505470b8caa0aba337cf23225d19ae4018b468693130c1a4886e86070c0c35945c182f604dc09a823504ae170400d80a7035627622e3c1610ba218840c48fca8b830b2c164884f10b515862e78dbd1cfd152ebe8802a8a8f122c53f44d1aa7e3c64140405b80b603ba232c20d0431106e7e9912c873f0d3447e439d998a12cc66543998afa1fa2119c233184e08ac692423d817e04ca041c0bf010604ce03a813c823719ac164408382361934041811b0266179c14582910792030405f8491091e29fca2d94db19be18e453e823d06da51fc62983271f4a5df45fd8b111c2a070c809423d81e208f493288e52f32443c84f8fbb0b82412a11eca8f162104ce08d80832632516c09980bf017602c414880c100420a2c03a844f1af200b411e824306da51fc205927f1002149c288811f08ca28e46bb423d80ea0e0480d831d062504ce05f80bb052203041ae8075048a4fbc957810124fa516c1c0823d00ea26d2041c41b01060f1c08d80c105160a4493f95050266121c24687df089e300c7508b7682674c64a2d8133091e4aac03a80f1089e403c1cf413388aa2cba041c41b06da090c060811b05160a441e481330bce16ecaef97930162020c05d80bf0922123c01683df0052498c4728fa501e2113c1cc41338836100c1b694c10182046c1458291017602fc1ef97cd24da1344243848d00ea113c1ce857f166204cc4ea439d956249fc1e480f1124a144c72e839d0a8e4a34385454781e232c45fe8fa113963fb2268c0bf24fe01d40788455089e2ac42498c9108ca403c3854465857e11944108cbc8837046c32680c102360a2c20d945b017e124424483e1272e4fbc03a844f1ba1106e08d80c108364c6426893ef017e02ec058828b00ea113c2a385711ba1151e98c8d7928b601d473c849329b626140568aab0ffe0e041eb887b0b8e2af2268c6390c8a02fc1458075090612349898e79070229141eb835b0ffe0c7c12c83950cdd106e05f8b3c881f25ac1c0439f9f4a0e6670d975d1b262caa178c83510923b0c50541cf947206b4a82411b817e0bc41cf83990182046c1d481ce873f0e6406082f102360e7a1d4c48f091a1fa21cfc0750536516ca3f91eb07024bc41da8bde87330e6408d82f1018253041eb879d106a073c24792a487330304178811b0732516c14d80750faa1f2c2c7839f07ae0e048f597b904e6337a1cfd45b048649fc7c5439982360a6c12a945b01820bc43d4839906da0d1413c827310f6028cb8980ad1c9602f432780bb005a26e47a7840f08350e6698c945b02360a6c1d680c105e201d41c0824308060f1c93f8f8b1d9a20745578aa90c2e1f343cd839f079203c458484532eb627dc6aa84d10daa0e621cfd45b048a3f6494b86130fad0bc608d82f10a9603041cf824306da102c93f926d0536516c3ff955f13fa0ea21cfc7a70ee21e0c1ba80c10a960bc408d829b12da151c556829b04ea0e7c3638a9a8a8f516c9318657091e120c246862f0a8e158451283c901e2356456d8a468ac303841cf83050ac125b63d383752c691e9e178811b00ea5c923aac5b30b6e2a9a2a5c2f1023603041f0829b068a090c93f875485e3046c2a582f101821224247811b0f4e0db45f347a796ea14644b642f187920bc41f0979304860db493f89d08a97046c3d3854b06da03045f3c65717bf0cbc8748fbb1ff2447c784904a8a97046c3d380c10a962dd4a608b7f8cae2c425bac075070249fc556454b8182046c3d38483091a0f242a594c10cae44547fc911f223247945a5c4f11a81152ea2d80750702090c957840b24fe1ffc51c85970a9635dc5bf8b088ac304046bb82450ac11e9e3d3836d167b03041f047a7875a046c06083df07c2090ca60840324fe040414d945b155227f43d38aad091a4e4c584864913ed2ceebc995df14f9107e20f907c873f0e7c9d54a798faa1f2c727498b94f2452a20dc0f1083629e426886d515c219ec7df904f131600cc62844d189a2416a53cd0531f825de4898441b9f8e44dc02b841a846708b41198c1c90ab41ac15f4755880640d2268cfc92ef244e21cdcc71024e309a1ccd7291ab1046ea928399008a0a0c12980750736090ca5c836d255e102c3ff880329b6516c98c810113aa0304be892090b6a16dc08d8a3b02410e6e1cc828309a20304be880bf0cae0e6a268c399008a0a0c42494db01825f4490485b52d1a516c97180bf076a0e6e03a83c907362dd4221d1e5199e) (q (ReplayFast.packedGroup 6 0xcee00181d103ae25940ef80432d0a1c1c5fb8501069e027c1d042ad95d21fa4aeb895c84db07844898a80838b051405a952500162b7c00186e500860624a7a814503a2075c02e8285051e077c0f097d128c6005c2d8850129225a140e290930c5e244cbcc41c58fd22ba44ae41459c8a002e175800b27d63c9a005c00b1e4d01de88c90f3070a4332005c18b001500a6482890f120e4834433833a8017031c09e80c700521c34005826528220b8417782eb059e000c02181c50f523a2c0a0925d0746008c08a8111012609b41569717030a2ad49eb85250dd60a0414f861d0a36148403b8ead028a3aa45c78f3d0972264c5cb8cfc855b0ab424d82872a7e1532156d11d218219547dd86eb05020a7c22a961f221d09b619093330e55071606380290016010c3948e8b24ba3d2499982810126126a074c5dd0c4100a6063804305d60b8401484f90746447c87490c12822048c0a08115222e03a427384e3253a123488c40e99a262ee468f8d4118d60e2441897a7045e5c62014c043204a0b8417583a3005102ce0f087e88053002c2c6826505c20bbc17580170006010c3f4969103c2121c09e83dd0312061455a84a92a7e2d1a005c2e115a20bd413282eb059e005c021800b1e4a0adc4db81c5061a3e1cb0b86fd131216fc00e811101d211f401490fb21d24304889909f055a0cc445a88ad2a1209b488880552e5e2d8c7dd40298016585c15b82e115a209940218f87022226dc2df8f250dfa03a423e8ed128220bbc17582cf005227642c6402980863e1c08889b70b7e3c9437e80e9003a0c3435286ed2c2e3b440e28c7515a21ca43d4866b0a9e078409e97170aee02cc5ac89e516522e3cad084b91ebe42e486a86de80170b84132941105de0bac1438f2704ee2b4400b8043001605047458115005214cc3a8851d266e27944ec81cb21d24474860911b222e444412886550ba61bdc3008d0d1ef1276600b800313060abc59384870d822a3a299c0170016010c0a0811104ee04540748e8b005209d41678c7500863a2c29987a9028204540118ad101661534b8b89d923c643ba4ecc9e504a227645fa8b5f162e1b7a5afd10916be433a5fad10b21a22d7e1c282bf29f6340236fc5d30dbd2c5e30f82be93b31bb437a86f70e56455a36fd24725da193c329847d218d15364f290e9223a430488d91172222094432a85d325a114ce0e5872921f6447c75497c30dbd03a600b87a316be1532059cad10126146c99b8533053d002e00181d103ae02cc4e9800b01d125767c28d1a9013446c88e911f2182443c88b909f0846180c39a89048b1b031c0e543a38b1a0e8a3f1c38105062f4a27cc04320490f7656389a8855f51dc335858a841f200440488111555000e1f5820f07de58d4001420f841e000c1f783eb1d76147c969420f8a42000e1578ec5041e2574730803b09f20f7477e81e104d6000c1468d5b0fc605842438b171d6a229c45288a3121a239c4c38ef71d6e3bbc75d8ecf1c72598c21547e389f2571c107c4f90e2a0784001880f100e083c24384910fc6592a27cc2af1d8a000c4ec8e611dee3b8427684f893b3257479f82af04d6000c7708807101e1f941f68ef71d6e3a6c75f87b72a412576157826b05d62fea157c2af07d60fbc4ae818b0701257622a82af06fe04f422b828d04d210b4063946105350abe22b828d04d2115414f400397ea000ca3182ef12ba571412988070ef21ca44dc844f090e3012001cbf50006518c177895d2b8a010c04983ef124653d475f828d08ae3b9c75b8e9b1dde3b74583860313b1000e146826917ea518c14f82ef12ba0fbc491824d07d6010c7738eb71d363bbc00186030ba619540b094f507023b743a884170dee553a001cbf528c60b3c177895d2b8a0fbc491828d1dce3adc70b8ebf1d363bbc3018055070a1954ac6897712fe22cc43282af000601ea5fec48f00552feea96820f07d6077c43d4bf5aa360a34134852a95d339ec8ba91710f6645ca40ccd2b07aa319a3b1c0c10d1d1b7e15f8d0f06c234aa2c6c3ed040208340d6876289ab01242fb95a90a4a52821dbc1c326a501de22d8fb908aa43f401a8779059e01dc88390fd0e52542c3d4910b247a194c243910080ef116c7dc844f21fe015c22a90fd0ef21874386854f076e3fdc567951100861ca488280c71ea2138409e814102c2148426a807719265e8463e43b7a1fa0b3c7dc803509de109448789091152261c1db8eb520910ede16795c505c20bbc87d90bf2ba2442a1d7c8191006204436f8ae8860f0c1c6958cbd075e346a183c7a91d5e0edc1de8d10814f029c183811b0b191c1e0d6870707452e66254830709551dfe0618b988edb1dfc3b68ae897cf33ec6f48ded1e722fb25efc5dd2b09102641d840896eb020c1504b47889e0a7a204c2430811284e4e692e283fb1ab433c81fc8b0b0f942c241f1898215440f8932e8b0b1e542c28a12967b0154078971a9663178c019924a893b3de4ac592132a021274ab84b2f8bde5e04b688a5d2ad512f6beb84bc96570bd40564abd830a2af210bc5d9042e539a584c5d9042e52fa56dc7430f0d2afe03a81351d392af603a8e2a8c7f177431f4aad851e020a555c4c30962523c4c44aa78bba1b54b824a8f8f32507a540cc21057e0d9468f4a7d94224ef2529c8491581291e6258b8b182e) (ReplayFast.packedGroup 6 0x3f47da84531aee0b3c070820d01e202ec05f837d2eb60a6c12a89d502060e344fd8057051a2c6424183b7049600cc2ec80792c1a1b54868809d22850e36150838d05350df607e8fb501e20df422a8b18876f114c6bb82cf01c2083482d903f20a20edc2f583eb29622dda1f5c00301c20374102820d04aa0a2c30789d5158e2dcc18e850e876f35dc16780f12eb60a6c15086d5123e27ec1c6c533144a21ea1bec28d00ae113c4fd428dae36572c2f2905a84d7243c2124215a8f21172103c759201506564ff8c2f188903a61be96b51269000e001848d01d2000cbe880c10d1e065440783ed100e0fac3f0820703960f6c75f420781d21c1c0014195840e065475f80e900065f441f683eb01821a3c3e0858c840f12340014195ab8a03a614680e9000609a481540e988aa000e14683ed07de3b1407482071d7609ac7518eb7000606541988e3b1d362ad477b95c51d7e0e146804207840e0a3c7514207851a03a43018ec50bae0fbc1f58e1700aa18c4a818620832b000c9a240e9876e2afc7738e9b2a5a000c06383f1071a3aec71d8215040e385c0b5819501d10e36148862481d30a3470b80551d7e3b141f683eb071a1a840748eee87e3031c312809115c90ede1db80031d463b9c77782ef1c760a4475d821507da081c1f882931c2e06540b588ea876f000c31283b705223b9a1dbc671157e08541f6820707de0fac7738e3b1d7e3aec14983b71c2e065475b816b25a6549c3c18ed8876f3afc76285dd051a0e141988107062e0edc4698ee1116e121c5098ece95c30214045802c957f000c7738ad90c492af603a92d2956b13cc06a4aaf820e04a2547c6fd29f1245e48b94fe94df17bc4de84b094db141c7084a5390622d3a384c7091c1d293e3ac8f7892eb05acad349038d2a294a479cf171ca65f44a0880c1091a1bec17584830fce19ac8a6883f11df2c3c5db48ed91721ca246ec0c12fa11ff650884aa8fc7030400547b18092094c0c5877d0f9a083c3f146b58f6e31da328c4f30bc23c7204bc4f308221bd4018810704a2240c7f892352ebe189c0b389051042233c04b8dc72afe06744d642f98bb61bd40188627246a5d7c3d887ab120a0be44834393807213cc31342f992063fc411088cf2afe06746e386f5020e0944279803908220be41c98655113a025c4d685fd0ff9025e028809710950be639c83e7028e041c1288039082223bc47988ed11ba269c0ff89751c4659ac06b85fd0d9a194417c86b4947f00c41c74a33afd2551a509c2d5070a02743854337866e05a24ecc4f313b126b67be89ad2cd527662f081070dea3c3a313c6272681271e2eb950e936f13f4ab94993a5c202b46158a6e92bb5dcc72c48f59ff20b547f948eb983630541528c0c916b1ab417f48ad8ca62b82404c5cf130619743f347f1806e27cc9168c99114d1c1e06397d08dbf000c57140b9846e02e2358c00311e917460108a128b8f000c55e45358ab214d22c8c2cf07690bde03a859081a70834069422d8aba08b208cc1190b260bda0eec22703b90b9e1e482e68b83010c06485bf83ae000c47545959b620a822b3c3ad1e8515361f78b7888c3174c2304533955e0a8221ac43517a502e612a80b889ff2f34833425d8bc609721d3c021074d13e612c903c872f000c1cb44d380062c0221bc021138d0fee67995ce87bb15dcbc243a38a761fc4a5e422d845a0fea1d0c04b240d0e26322843686fb0884111822517110b9e17396b719bd0b9e66f83f105ce01d43318257014654940489319010614ac2ce82a104ea179c3268ca90176149c01684d310290b9e04882e685d33bec1c042e78bde0ba4aef82e704ae0df466f934728b65b844e7437d85d217bcaef837d0f9e1f149f7952b00ea198c12b8a6c86fb095c2f788350cc61f1439f8cde86775a2495b41fd904607f218dc02f01910ab60d784711baa2772136c5ef0d1e1a8a0e2c31b21f1036693180d91b463c520a2c6fd0a1503b64ac8814809f39d45768aea801b23c45f183bd1751002ea92800b2fa2003457281e128c216d4b46830327fe000c2e0804329ea28fa006c00b28c216dc56f95252fa2518c00b8003008605140f081d103be075c3f4800d28d209b41c482ad157e0de40bd8a4306fa165495b80a1102e2844aeb804f074207146588bb903922f9c51980ed0b8e5a6c6a08f391a7d03b60768759225d07160a281d70006002c0ef800d0712005c156837902f6028440b804f28c216dc55f85952bae0df40e281e115be5494be8946306765f0c2e391bf232e1ee4527433b801605140ef800d055a0de495b826d28d2518ca9281e10fd20cea1d0c1450016077c00682ad06f24adc136946928c654940f087e915d20cea1c4c28f25bd0cee6ae8cf1178a3ce46b042ad828a077c006826d03ae1b9c957840b1002000c0218f111b4e55a429380ef08762d5a136c6b1038b0a0c96f400d8016518ca92814503c2077c3f494610ba22b7cbe88043001a0a0c0c594f5038a044cb428307122620220e2c00d0316395a006c1c5028a075c0e8800b28c2005c0018f9712ca003475889d2801b002ca3197d12a4a2b7ca3085b7028a07840ef81c51f2e0cec15695d7000607440eb8965037616d42d98017008653d4136827f1efe0e24016810f1cc60a04568847d12260034bcc911d09fe159a1c4c0b50289)))) (q (q (ReplayFast.packedGroup 6 0x236c151825b09360b0c1fb910311f20b646664a9995323082529ccc314a529de2be8e7881730eb405c8aa9155502e61f9979914ee02e4555ccb1077a351253bca7718d52aa607094db06160b9c4244a9986be34122f5c0e129b617ac1854a5396ca312251ecce92836347a40cc8b52512294a2efc51f003d09f62ef93d504bd050ea3b861b1011007e2bb8a1d0d4209f441c842d0e56201433585a104060804290857b027a2d743b28143040a4fbc9d280e92896005c3d48513089210bc10784571032007c5554819875a1cac37f870d06ae4b4c15f8d071e16347c40c8d111a423a649228d22943b28f454c9391040209f42bd93a5143a4b341eb4a99a7de15ec53ac42f0d0128f62bb8839147a123c3f34a3d8f2e287613e842d0a3e1caa271d02914ea400c271900a84fb148413e496d802e0a6c2268a3c84fb123c21693ef002e15ec2bb93a510721fa42c487e1262639e450e879d15322aa421793910402080c22484550a2625b430d83d7002e09f4555c0b700592aa62bd813c953311542bb8839085a4fbc00b8a1d1cf24c4c224827b0c3529e6aa8803328b129d681484e509e2455a537d00b0eb2401a531cbb91a82347c7b38d2c94bb3ca41504a4d943e3fda521c13d1ff11ec69d287288007000c3d8480980062022517c00314dd0636001818c828b000c0a2420f8006083a3b6c0030ed928960018da6855f000c15740a9800602a24b6c00312d905ce00181729447000c5554a1980062ab2509c003165d1e9e00187a693ff000c53c40838006020a2b0c0030ac10bc600182f08693000c1a4434780060d1a4fec0031ed5142e001850a93ab000c56a43f980060fe2364c0030d9126ee0018e8c933f000c61b496580062d3249ac003143124960018e18822f000c08b491f80062b2a298c0030a6124760018a7491d7000c6fd466580061992334c0030cd123560018a4c8b3f000c2cf47d780061f5a469c003148522de0018aa8911b000c52e488b800628ba437c00312c921ae001886a8c23000c30844b1800612c2434c00310dd209600188688cbb000c32e481380062092407c0031025028600180a08e03000c3804805800620123c9c0030f2505de00181768eb7000c3ad460d800618322d8c0030b610176001805c901b000c96a458b8006162a2c0c0030b01132e00184ca8987000c261421d800608722aac19f0aa9201e001892483d72c94a5b81eb2c0a378a3f9c0570c411f06001880d00463a3a1a0cce906822ee2067c003019d1e865d3899e8ee717cc2f8802b05411d9e4e793aa8c4b3f240b5900881df000cab480ef1b4d183e82c82d722bd17ae0488adc8bcb000c11a87f28b7b10c4ba64595802a0c745b9458d80061d6c2c7829e8a1f32c465b855f0aa2316474a8cb4898f2a044d48ea8884b2fac6f584b91bcd1016495902e87e3146c26d43ef865e498a1f6c6fd1e2d0fae0c594f4876f000c2f387730ece18dc32e8a011595029e0018043001601d4053813f027a075c263437d99c602b45cc43238042173c16687a10645073661683bf180103de11181cd1116223443e920301ee05b21a9c83f0b410aee105835285730aec15c8bf28237275c31640df800603f4ae28083000657141758253008a27540708205041a2b649a692c7023616cc1db8792814f037c06e80a681bf037400180fd0105029e0608003040a094c02289d50226037c07e80e301c20834be892c315be029c08d40dd8182518a053c5b30f26247499c407981c20b3c03c8253008a27540538283050e03741be934d076f03f422e80e3266e247418e80bf0a1d0e7e8a591032ade453a1c6d14b0c0244c216cc8bf05b10df60018205041a1e4c2d992c2858b13cc17c89752215025e8b09007219e43d404b912a81bb0b3c03c80a7050e03f406e91151f760a0c87d911d22364794be895af221e447c01a929f0eb226ea06ec205059e01e40538283080a03843a082c500060a0c129804513aa03f407180e101ba084c102820d00ea0f24be895af25860a1c2d9971d0f260df422e8f4f14c62dccad4928d15010df6731827f15320c7418342c5a2160b5485f42c38586359c61042c39aea313208dc0fd258617b408d40a780f20114167826701fa029c08dc003155a0a7a053c079059e522a03cc00302360b3c03c8e1d01c203f405380e1059e01e406e811b0516081410989fd05860d5c4009277123a398c10682c50b2e01d405f8dcb07c10b0e07082cf00f2387406e89fd058a037c16140a78b8a0a5c053944f01050b0e05d82c282370b3c03c80e101fa0374106811b20a6416c82c86d50ba60e7cb87837d276a27f21bec0fd1f4e416406f80dd01e240ec51180bb006214047ef411b851a03f4167807902363f2416b837d1f750a362ef85d922bd046e00182cf00f238742de80fd01c20374102820d00ea0e341db828d00ae015489c90ab02360a842ca853323d65c3a1dbc2cf01fa03c416b83b7222a046cbb190a4876f0b5c01982cf01c2037410680f10daa288c590839f2e1e444484f8a2505410e7e167837d8536046e0018e1d0b7a038406e811b01c6081410683c913fa0a845ba859506f90e3600180dd01c203f406f82cf00f238742de811b058a038c1e4915f05ae446c1ca828d00ae015489b90a9088e27f448e88d516ea0df61cf87d31d490a36078925680f3) (q (ReplayFast.packedGroup 6 0xb0615e809700ce06ec3f483cd05824994832839885834c4c04b80bf01ca005c73c87e906b60f341d68e9509c6253a15ec09701ca019c05f801725561ea40dd82bd151a1fa43198707079a0c9416092d32586076c0ea85b30f26024c7cb42c1a1fa44347fb8bdb21cd0af6a92809701ca019c05f801725561fa498986330e0e0f3455d977d25862b642db82bd21fa42fc883910d1fee442c884865500720dbc36a9102857b0af44d48a80857b0cac0aa8a812e664be204bc0b303be025a0e9cf5707f1025e0e9809700ce02fc19682b3081e005c11c8135026e2dea0e9c0e503a6076666f947a83a7039493a80bf2556025c03380170af655640ec81d30a5507663388bb70e6232e46528cb70e2232b20e9c68b0faa074c0ec87cb0d92172445b40e5818e025c15e84070afa019c05f80170c8639e416080e506190b06033857d057a190c3f4840725c215d40ef82c1012625e2160c0bf00ce101c00b857d057a190c3f4863325c2077c73f85b5058218d4551863725864aac472863a8c6f005c02380931d3d0af620382350afa02fc00b81ad28f60f3415e863703ce47844e94643a68e190c203857d05661a340e98135026e213c469468d8afa0acc1d6934715a202fc955848f152d190e2038067017e005c52c80e5861e09d410980e50126205a31dcea9120118d620382350afa019c05f801702a231d4a64934b0e8e1d2c05493130c6e1a34af544078afa019c063840710061b0431b86351cfe31d231ac067080e18d4326862c8c6b019c20392ab25a61b1c35e80bf0af63792203c0c70afa18d420386430c76493a321c0c70c6a1a5420346378f3a3c0231ac57d00ce32ec1399313065a0f3452c4633906a18d2203c57d00ce18cc203854b906a193447e44078a96077c95592d30c66152c1e68067018e1ea420381bb221644347fb90fd0bb65be45ed890f21ce22a419289f3209118ce2a580bf0af618cc00b869b13fe149a319c54b11aa02fc00b81e88a97019c2be80bf0fd20cb411c840f8c9a1e1a188c205046a59d4188435b8fae3a44560406786b60f3420781e5012e019c55580bf0af61ea40dd926509c6106451e440f94a60d6c0f28e79012e019c55580bf0af606ec207848311de414c877900119362c0c79a440f80ce2aac0dd8a5306b607941cccab113690d6e5298398812f1a5441b80bf002e025c74886332b81025e41b835a80cf019c41b8291012e0d6eb6f86e2812f1c1c55440678e0e0a0c0338aab017e005c955857b0f5206ec04b857d2f0e0e649898e79079a124c052804525860b1c2da977d081e0e041ad92651d2a111423e440f85220a3c448816106e60c9460482951e662f6451f82f18daa00d423042c7816a3a4c207402980aa180c0144097817e408c2a54067817e019c350854b0c9a019c1ba80bf0af61a5404b8bb70056115c22484810fd60a6a04bc57d0c9a0dd455587a90376326c51e914b229e414c80092630baa00dc1c790ee80cf02fc00b80670c8618dc3b7857d13a9019e05f8771012e031cbe8806705e215f441a8017058e25b2178ca77106a2ab41cc83ad0b6a019c49380c70ee22aac05f92ab0af61f5c73f8ad10e02298a033c097018e0dd453b82f10b660e64be8902b0502019c03188ea85e34aac04b8aab29c602fc41a8771002e162c2bd8399075a1f5c24187010d86298a04bd787012d0b1e13b89d4812f20d41ba809705e22d6c54e4097812e224455581bb0afa26d204bc835155a0dd43a88aab0f5206ec14782830afa0c94bd88691058e21e4bbe88911e6628fc38b8096947f3fec8978a3f21d51c5e46c80350b52180c38b90ac8d2339e4186831101ca1a42556c79d2d452aae52980b2955302fc0154a9d83ca1f8254bd77d14c51c0600b84e32efa123c73c87e10dc6326c3808eeb176e120c2168ba094a702fc5fe4a3da0a64004709914e945f3dec6ca978a8167077c05949d1827a15ec9428b150a4d265e15f85250c5525e611a92f91366054c407465d9e823cea323c37b0541085e829914b2262085c7e0412d803220f439183c9002e274200cc3c9002e04b43bc80190e421f1451740198c8e0f2400b80190d3204b42f7883d0ed2197424786470df6201454b95252d9a20f440286ff0df60a8414c805f2e1a49e454e8997060e2c42323c3c917f904b62478647079204b4015862c8a5f175c0b584ef038614ba06ec0dd0015236e2f787cf0d1618442e745eb8bc24d0497289070b5225e22f2d4ad249d15163ac956704c1126e6958d6119e2527c5e243f780ea005c04580850bc90c2e2bd872885b301e408042c58906151205cca3d029633a406080b905b20b143be827307e601d41c042d9858a02441f9807529b61b04ad7829b0bd21deca5093191bbd0b1604882c501c203c47dc82d9061617ac84e82e72fa201548858bdf21f90b6604882c505b20a1c22a9049285a43f216cd5af05410b161ae82c504e656bc2f542c580ea2a6205cca3d19d2030404880bf00ea04f403a80b92d6e020c05f82d904e6126c1e482c51aaa020cbd78ad1095a4f1c26d8483072a3fe487d911f221e445c7dd810912e90b1603a80b92d6e020c05f82d904e6126c43c83f715a212b417384831532439c8868ff71f7243f408382c48937294c88143f78792355216cd27d01060fcc03a8c0701c20f249ff830b0bd6) (ReplayFast.packedGroup 6 0x19e0a8809700ce021406380bf002e4aac2bd8313019e1a540be40cf8e4200641db80cf053106ae14c82a100be1dd204bc09700ce021405f8017091e172405a80c30056279c19080ce812f06ac03380850fb6054404b80bf002e4aac2bd848f0e6207a413b89e3176d09de3ed874900560b420f4c68b0bde1f143e780171116130c2cf80cf03d2182c015829883571a5404241518a4a019c04287db0fb208d404b85ef0f9e031c05f801703560dcc0a88c750696028409a81370b821a5450889fc8357019c04287db0fb2025ca3d80c7017e005c189834104ee09d40d5834ba60a5fac38d83f683573a4c0d54341862608d403380850fb61f64049930503a20fe2189ca53010909deb4393cf042606ac38d409780ce02142f787db0f8a1f3c3ec80c7017e005c9558cdf268e198c39f94a30dfe295c2b082770d8a0a6404b8380862321e44d642f990f20be20fac87903e90c3643c8990861321e46af42f790f22212164c8792ba50b1e43c96ca858321e444b42bd90f225c210cc879112907fe43c81fe83a721e444941a990f226320c6c87912e5054e43c896e81171f4c3e484c2810b022c7c98153031a021406380bf255615ec0beceff10a9054e0d4818d02fa15f404580c700ce02fc955857b03a61f2438d815306ba2e946568cb710a632e20a9c0170f3227d439182990542115c51484af02a5074e033808b096106a606395af00cd063606380672b5e02d40c6808b010a019c05f8017255615ec0d48d770fa61f240c384c3025a074c4c48723043260ac1a482890625086696981d58e9a149a0e9c0170b6a288a0d4c18d0116031c03382cb0f3212c4a47418d8afa022c04280c700ce4aaca3d83cd139624c40518835291e0b24188934b25a62c6a0bec57d0116021406380672556518c788817d031a06a4a4781d305960b24188893083a7077c6bb41a9818e019c05f8017106a1c8c3b5888d1396199c3e48d76831b05f4063806728c6021405f92ab0af6063414582890efa0e041a6834b035217d451d81d30a4d06a605f80c725560214033946302fa06342bd877d07020d2c1a6872b0dfa06a4293844903a75d0c0a941a98e561bf4724418d82fa0214063806728c6022c05f8017255615ec0c6829b011a56a418987230ed6162c30d844d087a054a0c6c08b010a019c05f8017255617a431c89350e560e0437c8043086905f60be818d010a031c03394630afa077c6bb81d7126250f20c6c0c700ce518c832417d818e019ca3190650afa15ec95580c7010a019ca31817d106a022c4dd927329e2143c790417d944e4194c0a4173a20640041c68fc1226253fc6e48f52825b0a8414d888d19fd022e2be812d0116182403385e91006204405f8017016a115424986651eea325c2e7408b811604b6042806702e616dc2fa812d031a077c0be418d810a04b40ed81d503ca02fc00b8067018e56bc4f186c72556129447596030c1a24742ba815d02b627bc1c083f882fb3a5405f80c70d8e5b34a3d86bb025a0eb40f28a2f129d05ce05f801700ce031c36396cd28f61aec4ed86fd0dfe3a5409683ad03ca077c0ea894f145e011c24182190d3d04b605f801700ce031cad786c72d9a278c955857b0cd635dc2a78a271b65022e033808b2b8a5292045c08b0542115c09680850116031c9558173144e60520b9c12d0dca022c150803d0532200c4088085017e4aacace947b305635dc96981db2d0602d43e08b72825b02fc04582a11006202c14c858f018e019c00b857b0e461c8409689cf2b3a49ec0a98d7703ca5bb20a9cba91c85022e2be880b1022021403380bf002e4aac2bd866b2cae571404586c114c20e0452e8273007a585c77d92651b7d022e33581db03aa019cae280bf02a60a6c045861282a719ac0ed80bf03aa019c04292ab007a01744129519002e0dd4163408b85365cfc050854c810b05cc0638153102206a41e6806703a60dcca9381d503be1f243e995af046a02fc00b817d01160214049829b1d2616b2045c3730d8e184c14d808b043206320bec17302a6074c1b981a903aa019c063857d2b5e08d405f80170dfa05f436389db0c2617d414d84a5031905f603386fd02e6031c0a981d303520754ad78235017e0214403819306120a6a042c3730c260a6c042817d104905ce0e9837f00ce54440e9815300ce192c05f81a903aa031c2be92ab0af605cc4098455094905ce0ef83ad2b5e08d40bf84550f8628bc0e484530f41054e0d480670f921f4c0c382350352075403380c72b5e074c3e988050f92130c0a980a1079a0dcca9381df017e05cc049829b0a1221bc3bf417380ce1f4c1b9837f02e5054e1bf837302fa054c305874f0c2e0a6a0ecc1d9160a41320ecc03b006e3fea0e9c1a903be074c04989b283a706a405f80171d2623aa0d4c067018e15f4ad78235017e005c3359477035207440ec81d305ee266c0bb830f07f1074e0e88137026a08d404f884f13a616c40e941d9831606a20d7c18b1e9506a62be8067018e56bc11a92ab0af6079c38d97eb035e06b40d483f7260a0d741bf9077291e39fc6bb850f1b65061e2c08964812f0a6c0be81870e36025a072d355006200a204bc3f70535019ebc3857d05821a5415e806720ca025c05f80e525560b040ec977d061a499474a8cb11a7a5e641a0430d812e0af47d281bb1369))) (q (ReplayFast.packedGroup 6 0xc40b580d70542414c0de91252cb6229c432844f038355c489841bd86ba035c22a82a081af3f0406a90a521de0a1c03e80d70bf205ac22491311ea6217c43188cf11ce3ba46e38369228e453c3a887648337112489840d781aa4294143807d21de0ccc19a810704a21124210914b1f8205ac018835d1daa048c0b9913108263d4c02b885f10c6212c426887311ce484c097812901ae066c0de84e5037f12348a441bd8a06250c4a5893d03a608940e0836b0eb213d203ed14b1f8205ac8778107024644942eb8e7d1fe213a4bcd914f228e1bf4028832f00a61fcc89840539e9e141ca9f9573095901468778107224a39f4091979b02d63fc48a784e9228e1bf4b93911509de00c476a8051025221cc485936880a305ac0188107037e06f4028885f10c6233c473831706d22cb41b3405180f601f40288053058103568778107066203547e0803102d601541ac867681ab43bc134835d01aa0a64829845906624494b2d857d113d0356149914b21de0354520914e81ab18741ae8269053e0a6406a90ef0662115c8928687063103562fb80d5050a4294147910321de0cc41498457224a13a48a386fd0b3e1d44a97857109ae13f428386152261167e892914b0bae43bc19886032c0215f690694130633114489840d58246035422b979a81ab0a3c881829322960a1485290ef01aa17dc8a4833104a657542cf857d214a440c8778331020e3a943938e290dda1bf46878319228e115c46b8939224a21d42ad8ad68b3f429488190ef06623d442be83558dd63aa4a47820f06a915f6bfe8d0481ab048c8a78c9b01a90e7e149828f0afa0e7c2fb94a08afb1d4414290a50526452c3018457224a00e44d042ed8f6e1ecc88a914d05da51c21dbc7d9076e55aa2bad77d2606244a2b0cbfd0fb65f4c3ed868b0ac21a6c345801713b6173c92f82fa8ac31a3c033837d0d361bfc96584890956084c57e87eb076a2ce217dc7c505f5154e5c98bc517665f0c443454d8c9a2b6a28ec45d1c0654fa287c6ab0d5a02e46308ca719ea4cc467b450994962ea41dd88f089ff04f47fb4117827a57d45138ff681fb0ed47fc4089811203f408b44cb8e525f0c805431f863e2452261c7330f161c3c41081532ac112ee378881a894b43ec0e191068867296c2198d9c89430a2c22a8287161511ce96983811fed119e5da8d2719ce3cf46924453994a32dc5d28f3d197110f66098b8318163cf4608440f8f664012203c20110f50fde4e289f28733044cad543959c0245621a3c34712490dfe6a08d2718522a146a5418d929206321b7c5310f9e201446d435b896e36e21acd20d119e36aca4c43518a3a4ba218fc653125e24844c384bb08ce154c33d42fb8f9e130a0d6d35b15f9053e048868f2911046609e900a815b334460783651989004ea08834f06ba2bbc325806706a2004c05640fb89e644aa056c3d9060e447cab7911a80270d641ae864b0dca1ba4422827b04d20d3c57783c9178e59cc9e98bd101a206b4a1c86890d260464733814f063e556c1d583ad0546230405682fb002623144659287241221b447b82a1294e01bc07d84b51a390d661a7835d15de4b4a1a8c34f00ce1ca21a7c019281d0d36bd9852686970524b3e4219a79a08621a4c4db0e8a498a1a0c2e727550cae2ea87f086270124bdd806702810a5e041829681c30f2407180e10995018e0638062856f0adc5f9417782ee092443542d1a2c60b4c86942c3a1fa412488689291fed09de4f4882480c705ec0c280a1002e171c2e0806313a507a6825910f1ff228c488b41ab8146526a0bec01500ea51fc40e85e90e4617dc048972482ab0b3c9618d76819f22aca8940158f921f4c3ee8015019e01d49c981550f02075404541558fa61f7406793930f921f6c00a80bf2b8a055403a813d079202440be85b50bd21c8c22e8a3b0a4e59a417a8a2f017105f637f825913b6273c40e8091263220441e483590b1e5b4a0aac5f5103a4192067c7db019d005637f8329002a549c1e58267078e0e541e689230fa61f6c3e48259019e01d4a8c815525a61c8c3bc87670355055603a9519305657d47fb415188e636ba067c6ff00ce033c1e58e9d06521f4c3e4825902a205543918b6c82ab054437f863d0e55054603380cf07963a74ad895c50fba09640a881550bd207a40be829a83d305443ee8067019e0f2c74e81550bd21bfc19495b12b8a09641a282a102fb27bc249415582a21bfc03380cf07963a7419495b10fba1f4c3e482590e561d0c3c089e3139e124c4f787a71535054603380cf07963a748ee86ff065256c41e383952b8a58ac3e987c904b217d42418a1d008e1cac27f90310f021494124882502ba0d3cb978b7702a22edcbb24151abea2ea480040cf80ce1bfc1958e9d07a20b941938155003a5714b15825902a217d424185df158e022c4ed80cf104a09241b984552d51054637f832b00461f74ba983272b8a1f4c3e48259092605440f4808b06920d440be41e9ab8a019c37f832b1d3a0b3c3ee84932ea6008c0f4825924ca56e43d48f750942276c2f48a2f03b23acc13b904d225a509c8904277954e54dc82d41e9a4ca56e4806417da89e0a620a8c7d30f921e044f18d7a82970f2400b89bc819f0bd40a589ce810b3f7c80482d71ff1019e042952500cd025e51782c3220e3e148808d832209) (q (ReplayFast.packedGroup 6 0x59c4a8092132b161bc43778757297a1aac0c6413f8892049600e9001229213c4739401da292007c06a801d024a06bc150829b02561c248a790ef0dea0374224912509da0142092c01d2296007c06a8003022a453c02491030eb2265a024c04907d5045608a812482631bd406e401d803e04548a48185050e00748a781258dfa0c4a00ed0a508aa449430e80d51f8213b400e410da26206e489240cd81aa3f048a590532aa2229c22482508137452c82985d9049603547e0913100ae104c018801f097e3b54aa8898b14f2227c45388a1045204940b1884d10ca2144425849d019a026c16040dd81aa3f048a590532aa2228442888a710ca227c42685d90066092c00f84bf1daa44c41c6898b08263de4909958b113a12743a987570d5e194c32c830c80fb453c02482532296007c224912509da01f48a44051a29603540018e72809713f426d401d80a2007200fd14701aa3f0400f914f0de6037482980330bc6012c800810909d6043444f88a7114a24cc43a890d131e133409897690ab645249a0848d22490436025900101ba414c00f89f3229d012e06a8fc101ba414c0a0914b2aa205048a5801f229e451c06a8fc1113e229c486804b2bd24492025c933119e04340c59147003e03740a0804b01aa3f048298033229e1bcc20b839921de3ba4af9813f22923d94aed88d1227a1ecc240914c827f062c1cc90ef06ba03548a590530bc6092c24581e3229a445467787b5070e09743ab8449203e085c3538342821b007c06e81412296453c82985e301aa3f048818111166244944508851149e066a025c0d52296453c82985e31f8200cc12586f3082e3b543018055027e012c0868f4722062cc43ac8545113e216c3538823241a227455c878d0ce60ce4186410d80aa180c8a790530bc600cc12586f3082e43bcaa8810d113e212c90688cf113a025478f95f30c9e0aac17a8383059a432209fc13f229d050606e801f228e453c22a813fa24a139c57b40dd81ba029c80040dd803e037422a831681bb007c8a7914701aa3f04018914b00061754246934d229216ac88a401fa28e007c0a080dd027d05060df91470282061622a88cc828303547e090530066440c8a58111224a17d422491310282528487782612ce2061453c41bf803e451c097813fa00213a427281bf2249007e06a801f200204bc09f845501ba0a820c2c3631d55050606a8fc100661d44b38413f825e440c892813f0ef217a4a16905304a60a1ca3183551ea21ca209fd12501aa452c0018110825f062c095401fa28e042406a8fc10062007c881816b025e21c4430813f229639f4ab8819b224904fe06a844f027707047e0401fa28e04e4892801f08aa452a00fc1090272449400f90530efa17d4a5090ef0dee03547e09551113e24cc2468483229236d489e401f8efa17d4a5090ef0dee0d7438680d51f820a4422497d11ca60afc060801f22620e340338bb91a7e245c63582232b4504e606a8421285a414c00182912295035622b80d5051e233206ac457220604e4800813b224a044414280d48277449409c9001073e044209cc09108ae44940058110825704f40338e5282232cd4829401d80aa452c1489103006a04448a7892321de0cc400e88af10ca01ec0b0877913a21ca2088c05522960a44881803526822414487920d10ce01ec088833106c643bc97286ed0e5d044600e914a80a342948928fc1006a0cbc9a08905241a0076a09844f2261000e8928fc10c3a1174218801d13820504482890f1216233c4998877131e000c80080510e1a04ac2a7811121de302437a959b1fe255fc4ec839305f21d5c1108d62822327044878867120a24cc906835d006a104418a8283022242948a3824d06320154af781091b8225547a6884b00f6034411486968257187422e8431003a05048928fc1138224144998003200201444878867241a0d7401a914902560c541418111214a451c18c80552bde37044aa8f4d00f6034429682290db904ae8a49001224a43bc37a804505da0e4a088d26305060cbc7c190a480a344948a783ed228e1df41ae85d70c3a3c5c376813909fa0144a8586e51a8242dc4c282be80a30fb48a3914900a2058409581c32b8a4452028c77d291e17dc40e82530a4e532c1a9838104062da2001c01d028201448a785f70005014600e8141031644947e089c11216263c2eb804907d6451c379813d03c24524176871c803b187422e8253224a01448008049003a453c27684e72292451c1f5807d8a0e045426c85430a7e3d74877914f0c3a440c52090a51e9e284446988b1027618b42b78526803b01241298a8f0bee135409f820f228e000c011801d0222043c5b984e1053e54fc8a4807d00ce28a43e8813d030a16b203ec72d0e521bec28c8e050961014630e845d1f82449427984e9229e451c1f68a6d2206047c877807d00a20cc48524141a24a3f0401a91031382243c43b8867028240040b5800100f5050630e845d22063f0489289c12afa429430c806b120a24cc01a825300920ccc8a79463151e17dc8a384d5041e43bca7b84fd027e043c406841d0a7904fe0a0813f066b019cad240d581aa4292199c7590bd50c6642e89c0862f453c8a3845b224a0c5c1488a3120a50c5e892914709d204247e08975220509468a5890d224a4da47e041bda46a453a06bc35d1f82) (ReplayFast.packedGroup 6 0x1c1465588e5022e355454086a881ff0304244802503c2124404b82b3017a10247ec861d00ea19c405f813d1ff20d040ef40978912078401284090042124417380750f9e019c3e2875b030e04f424792ff13ae280405d80b10dfa1bfc965832128ba025a012c1e101fe0f1c03a84911fb20f3460387db03ae0eb430e809105ce0f243388489091e4efca2d97b9179623940de8d41004a347a07fc1e1018203fcc1781e1818207845aa81e101820ebc1e480910bce5e041a085bb2a4a0b9ca2d80bf01760f8412181fb159a0fe20f0c0c1079202442f381e128b62cea0f0c0c12a4a37e4183848f1621077e03a82330792333c74c850f0db1075e03a935e835f0cb42488a4482b7056c4f64183835e389a0bdc4051885046e1e2893681cf122401fc68f091e00ac33884ab0952039c40888030d7e046c0c1806918a605ec22e808d1702024c00d84a90c5a077c40580eb002e00fc2b58c31164500fe254862d03be153c40188110956084c102803f17965d0c293936f1c1500fe25486a5102212ac1098205041a1b0c671837d002e11941ab84d70f260afc28981d7007d077e1d684a910161a9440884ab042608141068ce306fa346470384d30a4e14441ff8bcb0756253c15f864914d6075e545964511be590a0c1c4a90236123c347818283a32a2c15f4183800612ac10287df1c0e084c2698d6a82371a3c08d85f10a8d046e34780170056060c08d89d70472024c22e41838b6e124453f417b8be6247a0bcd4432c5a4f9a07dd16101f6401a089c075030605e41cb40ef934e0af2059c01704ed02be145864515e90146145878505d1010e0f0806301de010c56985270f0a05ea021c0c701de018c02885270af6394c0eb8043144a02bc0058a531e8e077c0f0936f1002211c8f38381060e10d414591f31aee18bc0278ce4815f03bc031852703be00840f081d7015e1b7c1a9808280a302fc06380ef0efa010c0ef802103c207dc0598483089210b461f8051026d02ce52981e100c6124c005877d01661e140218f4703be075ca7a8a252ad2044c22889931aee013c4898cd8822711745cf84a3022503be11e85130a3203ba0bdc0190dc903be0ef8043062a075c0bd80b508162004031802112b253d4ba180ee82f7077c00580c703a2010c7a383151472018c5fe8d770b2e019c01081e103ae02d4a7a956902f603bc2388b32862b010c7a380630a320c4c5fe851300ce04bc0ef81e103ae519c02797af17c6000a189cf91070108d6abf90ea82f70c1c39495ed0932469a031c18b00c504d669383b31a2d018e0318093053e192c2908075026a04de5db8002826b05ec09a8137046a01d400b8a110d610c367a9921b2b1509d6016827510fd0bb61a3832885a34e94524403b806a00ec7d342cd85a2417207ccb1f0b5e03e2160c035085106be2db81ae855b0dd42a6406380ea018a155c0352d3d09762ea8a4e84a3008c2ca410f8426043a069c04301a5092e33485ce842f115c5508f6883eb094c4dc41e78bae54520dfc5730559066e2ab81f48313175c3f7414584260512087c2030a1500fe7288e55166a41a200dc19b00ce062401f94f5037e115c228845b0d1e3c4494c810f03c216fc72384890036328466d823918a615d40e0c51f0832000a0cdc1890279006e00b86890d261ba400d881503360d320dfc457005506f647280b8837342dc88241af8b8a1bfc57d419b8792005c2588b60830b510c1df86b70fd905ce1ec80ff80ce0f5a044c0ff04b2022209fcead097204fa0a0cd2719ba30a209fc65f1a4d04b6112822f1725022e096808a827701ac0894139ae56005c3fe4131827a04ae0339384823308bc06b4115aefa150494641138a32111a040c451053d01763a189e680371af435d96928023006c00889690102588c02e4111a20250bc85f410d8986227206ed5f50231035e4138df53001035611d857903cd0336ad78a18813720844d287bc80fb183c88d405189521ff40898c88809736bc25586fd0dfe1192024ca4b024e018200fc6010daa28aa00ec6ff002a1cb2001c00308aa449400e81108007012400e8003003e03540d782a1053604ac384914f026243ba024c01d0892233200ec003003e012408a804b003a113c03e8050803b012c892801f000604548a78049220603547e09131003a0a1c85285b9069243ba00ec01f000604548a7804b224a03547e080492206452c1c687590c61000e00e801f20020354001910301ae136c283913109fa3f040b580310276217c0b9884d050e496c852401d81aa3f0400f90010006440c06b84db0a0e44c402b816b20a600745039124803b4194001c01d091a40040019053224a026cb2d88a7121a06f4892965b1146261c14590a50f0a007c00e86fd2aee3c149b1914d222a1ea416b9223089e44f44db810c813740040018e73019a026a001c0d50522452c001804b891a007600f9149003a400406e813900960fb4be8934d018e123c1d49115141a4532025c139003e1154224801d2002035488181730096035a09cc0dd003a400406a8fc1224a5e6c001914b050e0a448528e6f2205037606a80dd030a0a8206ec01d01ba4494bcd813881bb03748a7877d003e04962fa876481bb049400e900120a627cc4508851113e21342f1914909e203547e08031003e12fc76a813f226211548a580dd0656))))) (q (q (q (ReplayFast.packedGroup 6 0x2be0a686db005a1f8c9848b5c80db17a40ab8017089e014403086f90dfe338c31c845b00da02bc0638d5b027a49744d496d4815f0144227877900da1ca40ab92c100ce350a036c44f00a24b0422d84550056055c3bc806d02c2569405782cf06fa019c18d8fb5163227ec6bb9571257e219c0eb826a815f01b429085e902ae005c325844f00a211543bc80af03062be42578803302a5074001813f171d02be03695a50a42055c325844f00a2338c3bc861d06ba0de4033870d057e119c096876080db17a40ab8017089e014403086ff0b8a4b04781877900da030c23280ed095e200c9b7852681575914b2184b903a101b622780512582125422d8f0308aa00ac0ab806d051602bc05582cf06fa0c6c4f28fb5163227ec53d975d18f2573c253824d20aa40fc7ef891b02120a9a057c5e902ae005c227805100c21bfc2e287790f6258d439480af04064e42055c5e902ae005c325844f00a201842e292c119c63c0c3bc861d08a60314076852680db17a40ab8017089e014403085c525823c0c3bc806d0f6202ac06280ed03bd02ae028844f0ef201b43d8815719c618e4781852b2b625dec140406d8c96113c02884550056055c00b87790bd201b41be820b000602acc158e67028212e45e340ab844a6052036c5e902ae005c227805100c24b0422a8779059e031419092d3302901860a8838880a31de4a27806d00c2031c0e4813d018a02dc0aa82cf01563c0c22a864b02ae005c3bc85e90dfe1be4028832125a6086c2508a50843704f43348e2106562dbc18a8bb680db018406381c9027a031405b80ab08b63c0c22a864b089e00ac0ab80170ef20a1c56785c50df61bfc10d8a510cd23884249847d00da152210dc5c50df61bfc52886691c42283c24941c982ae192c290813682ab0184055802b04360f447a8829105e5018603080ab08aa00ac32581570ef217a43d88729107650743e68003175207240aa92bf03ad01863bc80610616192c0ab8136844b286c0c18a2680c302ac015864b02ae1de42f4870d0c3a082c030800284171cac394883f0df61bfc2bb9391080e1f9a0adc0a508dd01865f088f114962ea42848da5044a47d43b088fb06ca269c030875d0a361cdc0e4933117de37da055c7790e5202ac0ab864b0aee04da055c45b1e061154227802b02ae005c2f4815b0926171437d86ff01460c641728c5f08fa1524062820b041a5acc055432da0c650b48b7432b88663fda18cc37d0cd90c5e2328c4282b718e4538415784364fbc22780750ef217a4395948f0a4e173437e815702b6205218ac83f13f90c4e5db844f19c507b61e4801703da1602184c4b9000508c6118859a85f7262417d43058c56018c1d042e9875a0b743f242e78a42147c11c42dd876a1e7432b42b78f52132a15ac6cf2d8d091e09e8a4c84131cec303850481bb091c93b40a98ab23542020c9ef2dd90076af680dc800b00e443b8129001200142798aaf1152048c210965b056a082400e90f9251a13cc26d84fd0a0e0b9c4619095056e41fa00ec209007221dc0948103000a13a455780a9051e0a14020801d21e21bf42fb82b900ce1cac37e835118010ae637e97ba803b17dc1298675003a099c107972d2b6e3d5c15c85d0815322a4b2d80a910ee405400240a9856a22a4b2d803910ee04a40818009155e384453684fd0152418416e905e815321dc01c81290206082437e810f1c222dacb2095b704b2005403392e31802063c0548ae085cf0a3c142834884130ad4454965b007221dc0948103001200142748aaf10ce0b9c104803900f63ebc7d685d71c2229b427e82b71f5508264338877000a00e455782090252002415a82e7020613a42fb807b05d219d437f8e2700ce3002174cfcd1f9e384483b85190ae254ba173c4e909e600e487c82e700f63f6a173c03909b613f4283807b1fba3f5c16ec5d7056f180421c884d120a5be215ac8a92cb600e443b81290206002400284e909e62abc4338123084201ec22d82b5050e0a4415b90f906923e8215bcf030c0a3f3215ac6390c9a19142108fb11f5a3ea4a97907708ee4d6a159c5772a5d082627780048057192c32680250d1e55ac03385fb002e0edc0158d7f08aa0824159881113ae1bf437f8a2f098e3fdc2528c6a8567192c32680250d1e55ac3e789648413192c32680250d1e55ac3e78965004a1a3c325864d0bf655ac0158d7f28c611540338531002e20444eb86ff027a4974ba389a92e1a0c141d28208805711540154293828e0c220c2c19f030909de1158ef31e2508f6bb88fc68467148454041fb83f61b2c62084b70e4a0d946c641fb97d62e2c1b28bd483c316d42e286611b5d077e3bc852683af544451741bd891e00ae012802a832b2e1c50184b70329061e36a800281ff024422b845100060a4c8b19161225e44ec36a86010016281480540bd98ea0ad415b40258182009404880bb017a51c415040e1a85a0b7205ec091010602f4350877d017a1f6c01087d91fb205f43e287cf0bde0094048807507921a2c247845d0c22236c1b786f90a4e0384b3481fb062502f61e480c11425009601280ff2a2e02f207fc021004a01d405e877b0e5205f4a3f8381004a1a2c4ef80ae817b009404bc0910105009606081e109223f640128489012e0acc05e80ff00ce123c20482e700ea0f2409e83b50f3a) (q (ReplayFast.packedGroup 6 0x2cc2068789217e02d40ad91010856241448895350a5203143d4857f2f55031687e9109030e118205ad0bf21fa3174886910b1fee06ec03381e5078a5eac5ed90e7011e0c9c63a8d868167004417597d121fa02e400595c518ba4434a92910b15b244247fb8891008a0eb40598fb905820be448590e712b6092c85f8655016a06ec03381e52f56441c58f85690daa118c69540b5aa4a0044885804505d602e400595c52fa2317456c8173070602cc87e83ad1fee44347dc82f921ce092c85f865511220b0448388511216263c482891111662bcc1348039082244241f080c902b61ea404a811108c2483c15886d30ea6187c25d80da816702e400580111fee0bacbe890fd007254948858ad922120a1484e829b0005004617592c30b6e5f4456c80b9008a588c00595c501660a14008806701923a7457280c5016a21ec1948adb0e8a137c9468093150102d605c82eb00221ea40598285258616dcbe88ad92a4a002cae280ff027e022405a90eb21ea1d6438f40b58b8644ac52090a081133fac8038a411fe9004617580b3050a4b0c2db85b52fa22b6405c800b008a5714008827f0112591c1f085252efa0c6405a805c81131b9c42087891c7a0322008c00305d602cc00882852fa202e4022800b2b8a094c06781e52efa03b405a802d01123aa2076c2eb2fa202cc06781e52b8a02e4005977d172a03b2067c2eb050a4b0c2db8b95008a02e41f080c915ca0f7c2068bb72fc62044401880b2e6e06d2059c2eb258616dcbe88ad901720114b11800b172a571410e80b307c2032457283df081a027c00180cf01da4a34403823f147503b62068418819f223c10d40b3816a571417597d104a602e40228b950016549410e81e52efa2bccb1181db10de06ec74f802d019e1b9c20683c5264e200440180b301560c94b2180ed052a09d633c8d4481673a7c139896b16e602cc9328444819f094c05c804505d60874579962302e60c64139896b063a1d0406783aa843b0bac96185b72fa2549405c804500162e54ae280670192056c0018067018a3a7424984dd0aee338205cc25300ea0244001802506161ea418f95c505d60334c1780b929165f4457980df25a618cc243851c81bf43f4884910b05e23ee205cc30b00ce01d409e809105d60c2c066982f00ce0f5c57992c32fa2522c06f945b2632087412280452b8a0c7c12980b90e82092c051971304ea0c5409040b980ce0244a2d8a5f24c61d5417a928d0171059636a85a30ba6059218fc30b063e20ecb5f431f81220bac06680450616094c9618af302e616d413982790f3a5a34552430b85d60c2a18dccc1096632fa18cca991a3d0c5604880750a3228ea185c091017e037c93683e0835f06bc3c3410d8ce60432153d0592076416c826829b8daa5a7a14bd28d1d5109be18f899484c705ac57841e7a0e2079c836424b9786482210bd77d1a6a4a320bbc4f305f1053e00c940e8037009400d40fd8a4a04f2069c0190d45023600c80250ac2000c68186a1004a1584247868b005611740468093010e000c37580250fb600843e280670fb21f3c00c81bd0b9e092c37c86ff0dfa04f45db9209086e532c2d083b501fa080c10b83571d520cb2067ca9f07b1022658694908033192c34c8b95003206f42ce40198006122424786990d2a06f400c8843081a4dbc1f08b7e80330f24bf2848f08ba006c00c86950e5215b4589405f819e000a02dc05b109a24144bb929f227253f48af405b80b64a7c483885100be42a4a7e90a280bf573cb03913680b744e4ae790aa8027149402f912b0006004c36a95252259004e890805f08ba0a14850805b2256000c3a885a312ee213490695f11d4e448c19880a521d60224005801280bf016c1ae82a10ea2016c89591210c02098c7fd835d209a0a6402f80d3003618a41678b190d660c0c1be897a81a7016c1ae954522561d44890860104c63fec05886de80b744ac890800321fa06f489686d501a6413402d80f1164202447de40d3a1fa0a3c22e405ba25606f458391210c021d44001912d0daa188c4bb920d109a016c7fd845d209a06f489686d50c020a248508b0900b257c413782cf16322cac891405ba25606f458391210c021d44001912d0daa188c4bb920d109a1174144837b21420164ae795f104de125489182f501a60294021805b0a3e05da009c0131ff5033e0488bb68027117414b826906ba0a6404685190246004c16780cf29123b1a067d121225609a41ae82990006033ca44912c819f1b540678d41066243ac26d82672519004e890912b08ba149414b826906ba0a64001801305361b540a7912c853732e466787630dce44b4849832f019d0a5e22e8751225644848508601050a098a009d411002657d2131c12303b2517c82640bd84c6099413980bc84d7055c14d422587b6072c7fc421b84fe06d2105c6c7280d077e1cd8d3e83af014404141d18ba6487c33e41c9968a23ec4d387ba8307516c93e83f882af0244028829682ab113c1be414d808604f209fc0671ea260bc74e9612825b319c600835f18c503b6969840d0721035e2e286fb0dfe556a062c79b08f1030e4f1858a815f0efc06b406d9bc23f7a030d76d1fbd014603695af0ef21ca43bc8157002e00ac781845b00a2113c96085e900c201b4143829104c602bc2e280ed0a4e20fc2bb8ad903e9) (ReplayFast.packedGroup 6 0x94e00b8dae84a300846a6424f804256c2125c021076109260108be2848b00845cd424380422eda11fc021083108de00b89dc8467005c533421d804229ca10dc02108dd08560108ae48417008454341e98042287a0edc0171401075e00b89f883ab005c3d141b780423e620dac017036d06be00b89e8830700845e3417d802e276a0bdc0212bcd05ce0108baa82bf0084a4d415b80422f820acc0171305055e0108680827f00845dc413380422eca096c021178904960108bb4824300845d8411f80422eea088c021177d04360108b84820700845d6410180422e9207fc0170b9d03c60108bae81c700845c840cd80422fb2061c02117c903060108bd4817f00845e740bb80422f0205cc021179102c60108b92812300845c6408b80422ffa041c02117ad01e60108bf080eb00845ee402d80422ef200bc017004302fc01040258e8610d2010c0210122009404180c1019a00b41f087c902fa02c40eb807528b609ac43d9713011500b601280910106075c1e4927f29825f3420185330cd20852010c0c102660094066809101060084121927f29820db4a3f945b04d62c743c940218182009404881d7010606f4016848d00421ddc05c862f00f1008601280c1019a02440eb80752e4a00b401280c1019a0244135945b263200840418075024a0e04090827913d900b601280c1019a0244135945b263202c405d81d7010601d434e8a950efa00b4b928120805b0094048808303ae1df40168075147502e632b82dd0fcd00b69f7802c812f515c17940958f6a351203cc0750792333c521402d8a3e00943948096804b009405c80c1012200b4121982f2c165ba405f82a102ae060c2b2880113da09441ef402d805a03fc03c800300ea0f247338141096619fc07f802d00ea4b4c01280c1017e0f5c0618645012a095c12a8259057621ea04ac0e3012a1d1c5a040c3804a030404880bf07ae03fc03a802d25a602e403c93c5053a02542168f0708b902564ef81590416038c2e291e915f900b601280b91441009605f809501e203fc03c80750186075403a80791bf2030c733800307920504259802113be03045138ba3004a0d5c01688490fd215c45408bcb2662111468e402d8042277c1ab8f571bf2030403a95af0dfe51e405d80b12bf200b418e811f0b2207a2061c025004202443a1864d055a3d5c39181010b16030c157848d1535040606080912586366204ac0f1020237e401080ff018201e40018075079204b49698b67212606bc39084b306321c8c2af80e3012a34741dd930e81c7038c0bd41019bf203fc03a864d25a503c6088875102061254080864d223603c40868002822304446fc8abd01fd044601281030416038c6fc802101fe030403a81590222522c322864d144e277c0bd85c514d22bf48f493a11aed044608080ff0222000c1e480751bf247940a041118202446c081849500061d448f280f1800603c425e85a28207040407f800300ea0f240818025027a110a087d1e5199d043601291e4820701e46fc800300ea0f243268e67028212cc33f41019bf2030432b40ff81fe237404882a108aa03fe01280ff16160a1c87e8091213a442c59e8fb881ff024415080b9193a03041e48cb91bf2000c04880df05b243ec1e083bd046e320203cc0c101220094122810100f2147c2068075017e045a076c83d13d503960278d4481b70b7c12540cf89de08ca064c653120a2424488898708da488c29495b2816b0cc402c8ab881671b5445188a1130e214451940438086060204fc3e7052502560018075079232e418d850d19920d7c1ce40298172011417597d1258616dc008828f15b25494b1180c902b62b94249809f1d3a56c401480a105da21ec1bc836d02bd00a620083e110f615dc19483730491002e00882eb258616dcbe880b900160114ae2802908020254bbe928d03ca043c059409581720bac56c97d125860044147802906da16dca92800b2b8a0eb404a915f22c23f1c8959007018a0be40f290f51d3a0ca2059c0a10191025600882eb00520db405987a905060a3c96185b72a4a2b64ae297d1112202e40058045016a06ec0648e9d02b60f7c04a83290706033c06d912d1ff6428489190df21d6180c20a889a81b7104421189051166233c48880db01ca1bd4abf8feb1fe6180c40d40e59f6e43b485e909b2c720aac9648a152a69036e804957f21ed033e805912f1f96434c85690f900724d542088055049e4e5205ac01105d600a41b6840106f20a0c147835d2a4a2b64ae297d1112202e4005804501ca033c06d824d0c06402c8978fcb0c624d544e380b5120903960f280c92b623a740af80a081b70a0c96185b72fa2549400580cf049a180c06d84110846271c46c890d0e1e2264339900922b60a549a981030651036e06d912c80531ea4175801105060a3ca928ad92b8a5f4444880b90016591cbbe80c5019e00a4896912f01b71ecc89440cfa15642b43d990a6818b457c8b087b322b100a61268423121a2414208835d0c06271c46c80b50e1e226433990091f9200e401440b58822458c77a86cd021902ce175801105060a3c96185b52a4a2b64ae297d1112202e400580450f122b941258a7303765df414a8f33173a1ecc8059161225e039485640118172002c0088ff705d64b0c2db85b52fa22b64a9280452b8a442c62e90fd0072))) (q (ReplayFast.packedGroup 6 0xafc414873701ee14842bd8c1d1a56347c3c7855703365f0c1c5978881ef347c633814f0006349c09284b91a4a148468e814f0006349c09284b91a4a144c6908e891a4613042ac80ed057e067c1118737183a3a5c0a4834b0746252c3fb888303a603cc0b640ed829e349c09280030972147c69240a98d4a0bfa031c5250a3201a400c83ad002e20d403183f307a6053c1e381c100060a4c2c4811501ee153c054878501d904560f48111023e04cc0168e370f2a13049fc87fa81ef0a4c0ee83ad022a077c6a48c2700ca03dc0a483e5033a03cc10c4115897208c46148d4b033e161ca5a40fd996e060c08040ed802e152a031c0030c9a005c156852500ce00641d6821301520d3c07e806301da285a07ecb6700c502a60348017106a153c3f082e30f3602a414940ed8972082a054c3390151018e09e8069142e0aec0a184b903bd017e69f8d091aa213146a4401980ce005c136851f0a4a14640318a0b0fd204f4481879702ee0454224847f085a000c1298242802f014400b805f0efa0a8200bc06701fa0bec29280170f9209b42ef805f106a1d443d480ed03b6193c00c9007201205940014019803205dc0338ccf03d20c241cd40ed8efa163200bc2fb04da177c3918045003207b43908835029619ac3f382af0f3a1464775844901da09ec4348017026d0beeae2872300be07b439088350ed20c5417d87e70b1e266217dc77d0e46017c22e8a290101052e03380fc80bf017c258845703da05dc03385190a4a3bac09e8a2e80bf1c8c390817d0296147c02f42e7896e000a0f6c7230e4207b40be814b0aee04da118cc25005a354c09384b9105e08c20f6c7c7096100663908723029607b400c4177829e0702058c0b11fde04ca045c11302ed010e6e9808a80330064021427786ca09da05cc01901710b8e00c85e4822700e4328406384da1e0a010c02100c6044a0a8c5b502a10b2e0de88f28583018c2e3429d80325e020a2c20302890a5600c8c52850f0064171426d8a3e01a2135c5e1066d091e1dc849e8047008c191423f83861ad20cdc821033505462e281508263018c03381310e520b2c860980b060d08e60018213829e08fa0c1c4b91971056e290806881cf039c00c80030486147c2898521057e060ca19837f02b6078615f812d023e049409f810d2f86069a0c1c0190006090c07387630a3e55ac3d282e681cf000c00c81bd048615ec19d851f0a26148415f837f01ce056e25b8c1f1a3a34bc09dca851a59039e0c18246819713cc2f540c3803202fe17380688123197476540898bde02341a1406980061d8c0488343091e006404485e7089e1db422080692bbe02e40ad864f058244bc8d8913b228a434c04e865b08d642b4143905c8113032c05f876301220d0c2478019037a1a8caef80c30cc20a7c228801b01722ca4946824915221c4c0ad85190026136c27980888197024400c81bd0be6167405c8242818702fc3b180910686123c06180cb08ba006c2b640cb817e1d8c0488343091e0064bc981bd08a216740358f4f02765c44946955d0471030e3b1801901225b44aef80bf0686123cbc981bd017210ec18b8ad108a21674102821309a2030c2938e6309b6518494640c3837a030a05fc0bf1a7d030eaac97a2817f024405f80030032350425c80cd1aaa1d8c06195df15a233a418b821301961a8c23d843f08760a542278451037a0a7c13488b511964a1c4b388f70f3e0ff4122832704d61b9c29340c3817e113c228831e817f024400180191aaa02e607381e104d902463b1848f09221a6c05c80911a7d02e6033825906665df45178a6d011902460338091000602e425c80b08173019c00c8c72812306f4248848f00ce1d8c00c8333000602446bf977d047d02463b1806700060ccc2448491091e0c9400c809126625df451782fb0539024600c86711a82355425c8327095a155467480c3117a4f0405f4083810602e41af8090864b1d8c1a6810085f70c9417d434d8ec6006465c8e0d000508c68fd81f304610bee00c85ef2ad61bf40be868b05f50c9e06084b91b350c5e00c86a32da22bfa10dc3172fc6086c15043258e421f141928326869335846398e351a2d0d1e363970c8687006466d41c986c207220a1c143200d081e1038ff686830fa406881d2862f5f8c0af41439bfe000a076c66b0285005e00b83168087005c07640218042010a05ec017017901260108048862700841894339804228d2055c0210155078600b81e085cf008417341fb804207ea020c017008104de010813685f7005c17d42478042091a0e0c021038106560108194807f008401f433380423912073c02101cd0036010800c8097005c0254151802e0542196c02114e90cae010843c865300842a94327804215820d5c0210355060601081808287005c0a14325802e236a190c02109350c7e0108772863b008421240e9804203a218dc01717410c6600b8388862b005c404430b802e2732107c017041d09b6010826c837f005c0df42af802e0aba181c01714450be600b8a7c85e3008452342ed804234a216fc01719110b660108302858300846b241dd8042077215dc0211b3d0ac60108b12853b0084478429b802e299214ac021174d08e60108238852700847c4427f80423e3213cc0171fc909ae00b881684b3008474e4257802e24aa12ac01707e9) (q (ReplayFast.packedGroup 6 0x53c0838d4101220bbc02a802705c2029c16780030daa031c24980510286433c8a0912b013a00e4064842a820f053c0588d410122009c2fb804505de029c24180c7091a000c1228d550096112c0a181c3072902c60a78d410122009c2fb804505d60bbc05380b10906000c3178d550896012a058c14f05de015417582e1218219540538ff901220b3c88785dd007210ac0638905121224444c386830f5202c488c81eb0a5254d488984711aaa000a058c57f090e14a4a9a91128123053c177802705d602446a080510c5e0bac17080270a3e02c4289852101224abc38680c71a3e4bdc61081a71db6322a072c019016317dc0834091804e17dc17582ef0a3e144c0488b432a5d02460488027014e28bc2ef87288123053c17592af05de015401385f7014e1234290805100060244147851f01625e3462d86d5028102460138521091a0bac95785f705c20bbc05382cf0122147c05880c118b615dc72940c1829e0502058c51f05650246028800300aa18bc0a1823d0daa5e3489590cf07da1c142ee96f90caa3714b0f890f02d630d400240278122148401340918472053c063802705c2011417582ef014e0b3c04880b1009e5df4271848308920fc40018249092a3894075816d00ed02c605382eb05c2031c048811d004e123464293eb039502460a782eb004e031c17080a72e120ea4642928d00061c14b8b8b59097202c40924027818e053c17082eb05de02446a0810f004e120c2468003009e313c06684b9096e37a46dc92af0a3e381c2898da11bde10c413b8dda804f024417782eb05c2043c072814f0a9e0bbc17582e10122043c6a08055014e121c00186d504724abc2b580c10522009c88d40c180060b3c013814f1a821b5c8898ff9221e447c86090fb013a48d401c85c3120a243c87488b3122221dc5e5870b285e54d488b81a5096e48cc38180c0821f053c6a080550fd2212400c854f0aee121c0018245063a355436b8ad1095222c41788431041a081497192a9064e09dcb8f843b1b01024617582ef014e02443f48849091a4a340a780190aee121c00185270a0e12a41214091829e029c17582e1023a0bbc1328091021e5df4642928d03964abc2bf85271946133c001831b0485043e0a78045014e120c24684e30006112422a810f255e090c293825315060be203bc0772071043e0a781cb021e089208ec705251a042624684e281230b8417580a7117202442468c851e624a32048c003029e0bbc17587e904ca011405380910906031c292851f0c9a090c36180eb046607ac1ca8ccf200902460a782ef05d61fa417080a70122350406385670c9a4792048c2ef05d6029c0848090822722e4394883b03e9042617587e905c2029c0638566820f4b2c39540ff829e350205fc14f00a201a43b180bf0a4205ea05ac14f03f6350204cc03304be54e4450914110a21b540e8405580a6416c02a8fc908ae076a029c0a700a5015602980a700a6015402bc18b0299015602a806f0541015622a861d089e070489c405380ae014c02a915f00a2458c8969009052224a482d4055820e015c58380b5225a104402990091f9200c4b7c8905121e483445481090836554482d8113050642ac12680552c0e3e0caf794d5065e0bd4068816701fe1d0417b884b01324342089c057160e02d489690092df2243c4548fc90212458caa8905b0836242c4c781132ede002c88e41098e1a015c58380b5225a4024b7c890f10ce241490681070822014c1ae8fc900623bb4084905b023a42ac12680552c0e0aac7c195ef00f620a4197873905ea03440b1816701fe1d7c3a0884b1356434404c81fe823b014c084828320b5042602b8b07016a44b480496f9121e22a47e4803104c1041e02b912d1526014c1418057160e02d48968fc92c7242aa02bc05300ae0b2c8b190092fa24d3424683a9018e447411f915a81ff0424083915524c643da02bc0b520b61154146915f20123f240188261113e229c4508003109a21944288e81089244e2029c0572216014cbe89009016a3f240b58031225a0754487886700f6002413195af22c5014e02b9009016a3f24885816b006207b489681d5121e219cab8807b2272002402a82632156458c30c80510bee457c58395c505c24474297915b216e45540a286fd1d823d3c536850701fe095c0298e63023a5e744718ea483db07b422a915e83db402405a8fc902d600c422491392ae2217c4268003132a120c8a14057a216416c02b915f201202d47e4816b117629e489c88a7121a11240ea4057816a3f24804816b00a2458ca6c8057089e44e205ac457016a077682d81db966a44b205ad12d2012116c8af8b07051e0a1488590ab08a2000c89c80b5115e24340ea40b58c0600e405a941321ee0cbc931915509d210a44828907109a2144ae7956325ba12dc1b1937c83ab44b48048039246a458c028915f160e109a0e0d15f00ae44b401a806f00a2458c2f08621084e243c45481c12216189459880a720b507068968291152506760ea854908fe09520cdd05b20961ed482e4183851e3252040c1bd010105960b290fc82db202c73c829b03d5059622b8fb88297208439b834b03360e2cbdb89410d9a396a08ac14f1a4e03b41738124817b0dd413980bd053103de0fb82be81db053c69381251a3a000c25c8d250a263a246908d2301da) (ReplayFast.packedGroup 6 0x117403580db000243f47de8ffb006205ac072912f0eb205d4718912712fe26047a7887510ca23a403d836900120cbc09483470376086a000c04d00aa009c05980db08ba0114001800101be0014133910c800b1ed400590fa8003174c05380e501964da401a8905121e241c5158461119e21dc42885a90bfe17f42d188210eb2081c0b58621216e0014000800922ae158c163850709b60712065cf9f1f9600e43ac80ca81cb009cad740db814e009c7e3912b2212401c2ee816b0c42002457895af22c102ce02a8045014e009c02680031b8a08f40a186d502d644ac2ee862100122bc413391608117013414f40778ec60152026c03b011601dc0268fbc80ef02cc045803b037a01542e980030daa0a0c0268027014e42840d295af25863fecab19637225e16d44bb82f5119e392c86182a500ee08d2059c08b00760134895408b8076009c0598fc7000606f402a85dd1362242c4ad898f121e21dc01a8ee5084256bc053828322c203ec80390a9011658e4a6a90f501ea03cc0b180db0d9e1b5c25c80e5223600a400581bb03ca15a41ca40e5820a1ed431381d30de21bbc0d440db814e108407d9161037a015406d80e504d5036e022800b01b605a432a90ce8167000c0de80550daa0a0cad780a701663ecc51b8f9e816700d41558461215a002c3da909e8097169c515403b8166000c0de8055009641347d390590daa0aac81d803b253e241c4288e5f1faa0d742308a2b0b4620842d485ff0bfa054c38680f90f561c4c0cd90570352078c4708fdf1c46411c19f83450239054e4108e5f037a01541ae905d0ebe268c0a987ad0f5e415c782904a81672cd40de80550096070c00186d51faa3ef4aa888a110a202cc2d187a903961c4c07f41cb9ca644ba0e1c04b166a44aa025c003004210bc2fa8449025e120c025877d0e52177c0b641c1857e04546838f72829f053c1a440fd829e03f2024c14f009106c60a783128157053c0554137829e04da0cac14f032900fe0a7803e826b053c09a41a5829e32e2006c14f0019065e0a7832a8323053c667418b829e0dfa0c4c14f1b9d05fe0a782ec8087053c0214173829e0a4a0b6c14f0485059e0a7909282af053c48c414d829e5c5a0a0c14f02e504960a78c72823b053c6854109829e33b2083c14f1851040e0a78d4a818b053c6ac40bb829e3582058c14f18ad02760a78dac8133053c6fe4047829e354a019c14f0175008e7ac904e8043053c04881bd00aa2b9c0268003090600840c8817f0326008c02390591f8e026429082cf00fa5d6c3e184491c4a090a010c48d0906024402681bd00aa2b9c01084570046011c82c9161228245647e380570066401ca9c84f1059e5d6c0f7832d27d206ecaa6838f22a62f2c87a4047829e12340018091037a015436a80471f963f1402b8b4b1f3d011e0a78003012206f402a86d5004612342418ae70892350402380b1013a44d402b84f11ff902c689f805709e23ffa04ec6d50ca626544f8867a808f4514456913a8047053c24684830006024402681bd00aa2b9c06286d50162112404e8d410c02008c8d8914504de4572011c7b30e26084482b402188ae053c2468091037a013c1d4848300060134023802308920084083815704b235dc09c8cd3197212dc0814107829e1c6c34f82490a2608ec641880f09c60472011c14f012206f402682f3018e123402783a90906000c0238449085a008c12492af020e042408ecd4102270d6c0664107859e2cdc08380028213015c27140238272054467186c30045041e0a781bd05e60a8c1ae81070a3e3ca41904107829e092408e825301d613e418581b081cb45843da911a8123115c048825b0541032636a805481230244001848f00aa2b9c36a903708ae03247e5910d089244ec18680a72015032681b80a7029e000c048848f00aa1b546a0844908ae2b9c06480e5020e3fdc5378f9f1ffa065c12e84fd12ee25f426d884d131e3fd44ca86f51ffe1c6423f840e820f053c24780550daa350422484f1020e123489a410788ae041c2468fc4820f123c02a86d5061a123488340e5a20a3f0c899830d2005032625f810881633f2c3d98fc4813b44ec3d9913481234164026c5f9009a009c90440778c06483439a8f8307de449a013c2eb05c2009c08380e50032027404885f7014e1cac37e86ff00ee123406480b100061b841c2810f829e345c09984b91a2901de05380270bee027408382eb00321cac37e86fb021e1bfc17080e500ce024417782cf022628bc241800300ee3fe488c84e5222d01de0a78b59067201da087c571058a28ba083c091004e0b841758107021e000c063857f2a9223b408ec14f18f6362425c824a821f009c083848d021e0bbc02a82e105d6029c1678ff9221e3ae401c8051223606240014107821e009c33a809d01220bbc02a85f705c2011417580a7059e041c0638003023a3ae4028844922361ae4888411d829e000c03b87b903d6092436180eb046501de0a78077092a090a087c027013a029c2418487020f0ae451740b18162430a064d0eb21e213a47fa40b1a19613a47f9409d81220bbc02a8027013a02c40638487029e35040018d550daa11c40f5805122b102c60a7809d020e02c404882ef00aa0b8405382cf0f52019c2438003048a03240e19129219a00e4b0c40c99ff63fcc2ee895c813b)))) (q (q (ReplayFast.packedGroup 6 0xcbc0ca851f010500460018001051e0a240de845108ae116c02a80230306544c4c088a90022015c0ec4015809618fa008cfd50002097c153400d8bde039c3638302800b1ecc01b83f70b5e09f2000c001002a001400681bd00d2123c20680110922000c00d977d003e0024227826d017202d4161401f801a005400284510172039a008c015000a0b3c1a1800d8056008400080411aee0b3c01e81ab010e06bc008801f01aa0032008c1ab0256392a006c00d05120042006c2cf000201046bb81ab002a0154006867916364b7c008827302cd007e02a800d0cf2008400080411aee005400282cf025e0b6458d92df0e5200940b3400d804200040208d7701460a8c00a8005059e00ac01e81ab010e003428081af025e073c394813105b20e9c14c400d808200040158055001a0b5c22b8b10801b0004020802b00aa0034241844d08b24144001904f115a01f2006c02b000200840ec800d00a20a2400f400d80020104825801500aa0014043803d004201442ce800c805700a4010c001008235dc05182cf004200ac0db804f006100860108055002a001401d80410002021402a8c8505ae4d82020c021002a0b3c0bd800120260b3c02081e504b2000c00a804502f600040308b190356002402881550092144c10b4061859e010400a804502f600040ec8055253e13cc483885100c22cd482e4061859e000c0f280550002014400481ab08a227eca89975a80830054167804502f60004020806109de2cd482b4061966a3f7a020c0550082000c0f780a3008a0054167817b2efa014400081d9000a413489586d517f24284b8984b10e51010600a82cf008a05ec02a8001008227dc2778b18808b015400a8005007709d407f401f854e000a00ac521002a007c1588002802b00541678155001211441be401f8a420054010801f059e0114bbe803b0006113c1be816c808b008400f8051007628bc28d82cf1c220cd412c403b802a00ec10e803d001100560308051059e056c00080211632007c02a80410076011427484ef002a27dc0a281e50012057c0c780a0808b00040ad806100a25d6c022805480c300040ad80612eb6007c02a804100422c6416684f3008901860ad8001059a007c0ad8055008200040108b19246a243c433815b003e000401081d902c2116c2278fb52ae227ea010c02108ae00a2010c4550041011600186d501fd0106000806080770004022803b0542115c02095a500f100ee0c9803a80f3000c0ad80550002011403e86d501fe010400f8c8505ae066c05d40458002000c0ad8d77059e0554290816c8083000c000815b1aee007c1678067065a09640d594cd00521fa42b8800902aa146c6be82b08057000416782511aed007e16782c08003029c00082cf25860a3c2f6804c80234ffc09b4001aa4a01540158dbb003e0014000910d18ba004404a90fa803f007c015c2cf2b5d007e0498dbb003e0a44026401f82b601540b080011fee443487e85db1fe2439c1f881b88003007c000802980a20022000c01f000217cc2478069059e00ac0208005052a034c33080e70052113c129404186ba103428b85230482136c14b402b8002030c000835d00d210342f982cf0a420014143829d289900a6004801f800217cc16795d480030d740088045059e00042f692088003000402a802b005201141ae84570126021c002800d80060b54167801f03560df496f81af01aa003200fc8f52186433c8628039003d00ae0148ff92222446c0008457221e18bc01c8a2c805311442278008802b415416990ca800b00a40158067059e00140868107180201042ef93a500ea04543868017027a30841dd8f67057e28bc6c28c1f039201440a280151d123064bce874d2e620022002c0410bbe00ac014804100f2019c8078017057e0144386805500060d4ca65821f022a33744168761000a1b54037819102e101e602a8067059e03fc63593a500ea088408a870d002e337415f81870ec10106014802b00ce0b3c03182bf00821fa49898e79075a01e480797d108ae115401d809080f331ac69f817f17d22d2469e404180a2019c014802b059e093c12c8041001101d641c82d08053000c2bb8043091a15dc16780670302000c0158055042605cc09380292025010e613810d0972041a015c04300560b3c00484510111006e00d80bf0011010e021848f00d206f420680670922403c0de826d150213fa035c51f1501010e03481bd081a0454247806701d219c41678191106209b406183ad14aa403c54080e121f900a6014821511e900c601880671aba010c0018067097202ea021c067025900c62908067185a019c290943303ee15e49b7881f0a26000c0188e89092a010c07b80ed04560d940b88881024602646ed8035091e115c22a823c8087010c03781f700ce115402687290121010e0fb94330a42019c0dd85790a26000c0188e89008601ac07f8da116a62d440668def1bb609dc085843119c633a2035c067006a561c3948912808714840338c2c806b28bcbce977c8063010c01a806b006202c407184b7188d01ae08980fe806b02746cb8074806308ac1b28f13150a01e404c93231b85002e0c882b70175002602680010541001602690fd1f7200d48848593000601546e2929f0556241c22e909d125a321cb3d4001aa4a009cbe88055014e009c045804d0006) (q (ReplayFast.packedGroup 6 0x24ec09c89410b79004e034816d1a7e11c4249854f0ae615c40b98d5d04465f0c1238d151b461c5415b81df0a362dc426d8ac305ca004a006c009097205b400697af19d61ab41f48d51105234fc28d8c270036019c6ae878f002e2a24684873901de5aea00bc009002e0454006816d0876007200dc0090972003400b81150a36309c0b697af19d6034421d8d5102e6088c0cf81df003600761b683fe80372a2404f8d08802f002425c8d3f02da0034bd78ceb0876354400b81730ab2146c1f98d3f01a21d44613813d03be399c4d78473293e20641d682a304d23c3200bc009002b031c009400d8012004c25b84b9001205b46a88d49001a34fc00a8a850086130403482cf018e05cc2ac89c92716270c22f88591aba345425683cb19d6527c956835d118e024c4a2893f2e9a10c425484ab109211a44d9401589821cdc4a88953128a232428184c52e9a07e42188ce307f622d46754013800203f2006c115097200246a48d5100d220a43a88d3f0982003438697c31aba20ec0338c8d02e6043c2ac85850d4a1ab436786d1133e33ac0d891d4801b002425c8d3f1a921cdc6a88829001a019c6ae838b2f6e19e40638cb6801b002425c8d3f1a921cdc6a8882902e615640068d5d0026270c2c289510da25962009c4b900121d4408a80652676149a006c5590e6e20a43a887a907161ca42bf97b71f2a0ad2004c009001a004c7448513000a005400b8521184a07346008c2316fa30b200bca8518da353c0c28d46802b00340098e89000a351463598191a7900260098e890a2600144148751022a50cc290813d0e5200246a28c211a7631ac69e8229033e28546588763019210341ae836d245234140798310801300143a88009002a355c6378127056d00564238005002a31dc6a78737098205bc1ae80dc802b1d4415b97c3024e052c6364009800a002461640138a26001425b8d391a5e004c2a785790ad631a46988d2d0f1e067c26083a30a42307a009c513096e34bca658521022a04ec60f40118e6e172cbe186d50eb900360fb852110620f8c25b8005057e003428986d50d9e004439b8013150a069c04a87be802700146168c1f28123a24164878f1849004615f8d4f184634ec66e97c32f41003615f8521037620c40028513001a30b460f94091842308c74487371d7a3092006c2bf1062001466e8a0911f22674006973d150a09dc6a28ab7156634b4218810b19c65a6a006c0051a9e34bc69d8e892f865edc6a340098ea21ea4000801d00ee19c400480c90005002609e8751056e003474c80e903d25f0c00480110ac62e8c8864009827a1d4415b81e92f8645742b5800d1d3200448868ba3015e0022008c35d2f4100363a887a90002007409e82b7081a4abc1e180110ea20adc0f497c3075a1e44967839b06ba0db400687391eaa026a008cc1b024e3192006d67f183100261b28c24800b144ca66857b027a177c2bb8011107200140068051000e0022006c7e11dd62392002c5df0aee0044006801305ca009c16794cd0af64e4410293a5002a39e41878ce9000a01acc0a400580aa03fc01382cf027a1ea41ae806d1fd219bc0f48e99000a527c047904c802b03fc00b80511502001c0268c9c8027177c2bb8011092602942bd807502be00a2008d4cd0aee177c9d2857b01ce1a84744813d0022145400080351961004635081bd0021003600c94cd0aee4e9441c857b027a004c7fc800d0cd61fa4a3a896502860532006c0190d361a8417483b505ba003406b872a802753342bd801307ba0004afa401380324e4410085771072523c009879d28ea512c971800d1c95004e41c85df0aee0064a66857b274a4e4410180e900261a6c2fb8493067a1f9ca3b80a513c20054a9395b704b2215c04b401580a21c3400a95192e62013200ac35725a6144c0e0401380321bac028872b041e056437f87e7037a1a84046800d06ae093c14080808023000408b400788a2115c22d800700260a1400081a50042006c0538143007200443a8851f0006055c24a805a8023116c22b80070026008400d8001034a029c0a1803900223274142809308a2014c00180150daa4a7c20690a9226e007c4824015800e004c00081a50042014c36b801508a2116c89b82852152004464e809302ae050424a94a907f6065c19886848043001ca4480128037000c00080210349005600080c90349004e228801300d212242488e0701cd004e22b845b0026001c00a80012a6e00840014013800e004c00ac0010349004e001801301920044824801508a2001c0348089007e09b4049801108ae00040119051081a125c05640158026004422b8001209a0324c0a806904da121400d801520ae033c7ef401580d21214a65401388b64162003c45708b60b3c3b18027002654dc00181dd000e1b5482c400788b6115c2288087059e1d8c05b8027002654dc00181dd1faa0054012908f090e107c0039080804b0b3ca9b8027004a2cfc21185a70caa2424822898705ca16940f3402589de13847f381d72115005622b82cf0ec6009c009953703ba005401c8f2b1fbd004e3b1845708b6000c010801108b601bc0b284570006031c01387630126114400980252dda0304167840d1ea205b423881891e4100962438165018210342c1816c80430324895401f909a483402c86072b9e09c424a84b3096e) (ReplayFast.packedGroup 5 0x34246a486c306ee38b425f843109561174106842d0339006e00984b90022002415f816d001e14642568ceb07d21ab40318d5d1046005400b8d491a121cf44a3894511920af4956879105462b0c68a40179a92342439e8d5100be1e3c0c640158022002415f800f00c600540038017111e191c33a9278802f0dc40b6844f0b05003e00482bf002a00440b68013097212dc23a8471003625444a98957128a23246a88ac5159205b428c852500be3524613817706e205241a5822909821fe400b843119c633ac4df834104d2573c02c81a30342017448d802f001d006e0088013097205b42388d5108be002415f80630a3235746a481770c921ffa00ac01500120afc292801a802b004400a817300120afc00984b9022a05b422f84711aa205e40318d5c8037004c25c801100120afc69f80150736309c00d88f7250e23ec4a2887d11fe05cc08a822f07c62b14564816d095a33ac35680d1137e14646a4814926d60824ba881ff06be01cc03894990332593a00dc011002a05cc00984b9022a002415f9443276635741d68018802b004400a40179a9231fc6134013827e002415f8013025a0014031401380120afc28f8009057e1464009802d02da04442ae8471002e006c09984c91b462dc40b984db075a0f0c3cf8ac301fa25841518679117e0b6a00dc013005a04440b693c90aba03c400482bf03fa04040638173044e1e7c4b08889265614940f44017822a4c3c1d683b316e204ca009c009057e149400881110aae1e3c00482bf008608b44b1895f128a25340098519023e14d426289c302e6048408d8132802700440888043045a257c0b684950aae1e3c00482bf022a3a0c080864d0576082c1af80bd01e2004c28c811e8027253494384c103e214ec1fd81f311690046004800d8a3e0afa004c0090022047c0068005025a1d44290813f021a5f0c0a5802d0ad6532c0f040118a26003600a8009027e0444006802d0aa205b4414875102e60aa40cf822712c6257c4b08945250e2534444801108be12b407886ad038e07a428d811f0e6e13042cc8503086207e425480a90cb60bf2008c19f022215440b689c90a72047c25f843b0a363dbc02180ab2dae0482006c009022204fc0b6806910521d44238800d092615cc2b88173025a0ca41548da312c6258438a89a7133a0adc0f4851b023e2dc41d68010801b05b423880eb0d8604443a88421085e10b40da81bf046e09e447181730a9e12fc09682a92f86258c49f84f4801320a43a884b9001205b400684710d8603ac69f8013084210bc21681b5037e08dc13c88e30a9e12fc1828d5d056e5f0c0ef851b161e35240be84f500fe))) (q (ReplayFast.packedGroup 4 0xc0b68015003a007c21d815d0e9a05442888007147618e418c86452cbe0a2c0d6401f803200543a88526803b005400d81910026006407f81250552258c49f855f0ea2002c00b800302da01a421084fb09ee1c3425f8849148a111200dc001018e069200ac001034a146c00a80c7024900560dd8013002e000c0b680690206006c023847116e2053c00a857126f1006e00c873701fe004c154895f129a4a1c4b189450abe00cc00184b502da000429a89c3139213043fa845f10b2140c25681f905fa042200cc017057e006445c81148033005c15f8019017600cc0098003096a05b400083f300360efc09a83b30a4a04942648107008e03fc324878f25ce258c4af8945250e253428c8103098a13040f8834b023a14dc9bd83fb0ff2215c42c81f30602042200dc2bf002e006400e80ba802f007c00b8063057d005e009801b022a20cc1d68033002e23fcbd340178002069400f83d5024a005c009401f8176006c08a83ad003b004c9ab80fe803700040d2801307860f441e7814e802f259c15480fe801704f4005401588e24f5c2c4857128ba06cc6f88e1080270314007c0030013002415f8013097200440b6800f095a14646758d4907d21ab403180071aba208c00a8d09002e036400d83771c5a007425f843100a2190416f84a8803b) (q (ReplayFast.packedGroup 3 0x49400280bb0002147c15f96ff01fd0006003800d000e005c0038005002a001c29080090ea2001c00287290026000460081cd184250242b1811923a215ac61240178a42041a00ac5211859004e00381f7057e144c29083f3001e062a000c0010a3e001a000c2bf0026005c003800500320de40008101002a09fa00cc013081a001a00bc00706da103200ad22f000d004e0038521000a144c0f04007801e004c001816d002e0064003811d002a006c092851b020603fc0dd82a912c625142629419008e10c42388b711a3215c40a7401581fe001c08e8107028e00643a880030156004c415935d00360492003c0190ea2) (ReplayFast.packedGroup 0 0xc0008115000e532c28f8005002203fc2bc85210015000600780070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39366 : (runProg 6 (evenMask 217) (s39366,get4 s39366 0) p39366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h84 h88 h90 h100 h102 h104 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3249 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4032,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,(R (R Z4907 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u49 Z2597 49),Z5865,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3437,Z7269,(R u84 Z173 84)⟩,⟨Z969,Z4298,Z969,Z969⟩,⟨(R u102 Z1956 102),Z5145,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2777 u38 38),(R (R Z6238 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3619,(R (R Z7504 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1155,(R Z4486 u106 106),Z1155,Z1155⟩,⟨(R Z2211 u44 44),(R (R Z5509 u26 26) u90 90),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z602,Z3800,Z7650,Z602⟩,⟨(R Z1443 u90 90),Z4733,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,(R Z5687 u106 106),Z2401,Z2401⟩,⟨Z3115,Z6663,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3265 63),Z7131,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4090,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R (R (R Z4972 u26 26) u90 90) u106 106),Z1712,Z1712⟩,⟨Z2658,Z5995,Z2658,Z2658⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3489,(R (R Z7310 u24 24) u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4368,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2015,Z5189,Z2015,Z2015⟩,⟨(R u102 Z2799 102),Z6298,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z455,Z3665,(R (R Z7522 u24 24) u88 88),Z455⟩,⟨Z1277,Z4550,Z1277,Z1277⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5536 u26 26) u90 90),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z2992,Z6496,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z631 15),Z3854,(R Z7717 u104 104),(R u15 Z631 15)⟩,⟨Z1492,Z4765,Z1492,Z1492⟩,⟨(R Z2504 u104 104),(R Z5737 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3163 127),Z6738,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3297 127),Z7190,(R u65 Z64 65)⟩,⟨(R u79 Z791 79),(R (R Z4136 u26 26) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1799 100),(R Z5029 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),Z6120,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3531,(R (R Z7400 u24 24) u88 88),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1065,(R (R Z4402 u26 26) u90 90),Z1065,Z1065⟩,⟨Z2084,Z5348,Z2084,Z2084⟩,⟨(R u127 Z2847 127),(R (R Z6359 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3716,(R (R Z7543 u24 24) u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1364,(R Z4650 u106 106),Z1364,Z1364⟩,⟨Z2327,(R (R (R Z5569 u26 26) u90 90) u106 106),Z2327,Z2327⟩,⟨(R u127 Z3049 127),Z6563,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z684,Z3881,Z7766,Z684⟩,⟨Z1520,(R (R Z4823 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2532 113),Z5826,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3202,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,Z7224,(R u65 Z118 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4178,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1885,Z5094,Z1885,Z1885⟩,⟨(R u113 Z2732 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3579,(R Z7446 u104 104),(R u79 Z334 79)⟩,⟨(R u70 Z1108 70),Z4438,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2141,Z5414,Z2141,Z2141⟩,⟨(R Z2906 u104 104),(R (R Z6386 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z565,Z3759,(R (R Z7565 u24 24) u88 88),Z565⟩,⟨Z1401,Z4692,Z1401,Z1401⟩,⟨Z2364,(R (R Z5585 u26 26) u90 90),Z2364,Z2364⟩,⟨(R Z3095 u44 44),Z6608,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u70 Z715 70),Z3986,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1552 u90 90),Z4881,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2549 49),(R Z5845 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3224,Z7043,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3253 127),(R (R Z7093 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z4040,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,Z4920,Z1655,Z1655⟩,⟨(R u113 Z2621 113),Z5870,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3452,Z7279,(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),Z4310,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5169,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u102 Z2782 102),Z6256,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3635,(R (R Z7509 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1174,Z4494,Z1174,Z1174⟩,⟨(R u108 Z2218 108),(R (R Z5517 u26 26) u90 90),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2958 113),Z6438,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z606 108),Z3816,Z7683,(R u108 Z606 108)⟩,⟨Z1464,Z4740,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5704,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3124,Z6669,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3269 63),Z7144,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4100,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1736 u36 36),(R (R Z4976 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6004 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3496,(R (R Z7317 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1027,(R (R Z4376 u26 26) u90 90),Z1027,Z1027⟩,⟨(R Z2024 u104 104),(R (R Z5327 u26 26) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),Z6320,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3686,(R (R Z7527 u24 24) u88 88),(R Z480 u26 26)⟩,⟨(R Z1285 u90 90),Z4626,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R (R Z5540 u26 26) u90 90),Z2295,Z2295⟩,⟨(R (R Z3014 u90 90) u106 106),Z6522,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z645 79),Z3861,Z7737,(R u79 Z645 79)⟩,⟨Z1497,Z4796,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z5749,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3177,Z6751,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3316,(R (R Z7203 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z810,Z4144,Z810,Z810⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5038 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u84 Z2691 84),Z6139,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u70 Z294 70),Z3540,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u70 Z294 70)⟩,⟨Z1072,(R (R Z4407 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2104,Z5369,Z2104,Z2104⟩,⟨Z2855,(R (R Z6364 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z519 15),Z3722,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u15 Z519 15)⟩,⟨Z1371,(R Z4658 u106 106),Z1371,Z1371⟩,⟨Z2344,(R (R Z5573 u26 26) u90 90),Z2344,Z2344⟩,⟨(R u127 Z3061 127),Z6571,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,Z3885,Z7793,Z694⟩,⟨Z1534,Z4834,Z1534,Z1534⟩,⟨(R u113 Z2536 113),Z5831,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3210,(R (R Z6804 u24 24) u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3392,(R Z7231 u104 104),(R u65 Z129 65)⟩,⟨Z917,Z4188,Z917,Z917⟩,⟨(R Z1893 u38 38),(R (R Z5107 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z6194,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3587,(R (R Z7490 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R u70 Z1112 70),Z4448,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2145,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2145,Z2145⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6391 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z577,Z3763,Z7594,Z577⟩,⟨(R (R Z1418 u20 20) u26 26),Z4700,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2374 u38 38),Z5604,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u108 Z3100 108),Z6623,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z726 15),Z3998,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4886 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5849 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3228,Z7052,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3257 127),Z7114,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4050,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4948,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z5962,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3458,Z7289,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1011 84),Z4320,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 (R u70 Z1970 70) 102),(R Z5175 u106 106),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨Z2790,Z6272,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3642,(R (R Z7513 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R Z1180 u88 88),Z4502,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R (R Z5521 u26 26) u90 90),Z2241,Z2241⟩,⟨Z2971,Z6448,Z2971,Z2971⟩⟩,⟨⟨(R u108 Z610 108),Z3826,Z7691,(R u108 Z610 108)⟩,⟨Z1470,Z4750,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5728,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3128 63),Z6695,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3273 63),(R Z7157 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4112,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,Z4987,Z1765,Z1765⟩,⟨(R u100 Z2679 100),Z6019,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3506,Z7349,(R u102 (R u70 Z277 70) 102)⟩,⟨Z1049,(R (R Z4392 u26 26) u90 90),Z1049,Z1049⟩,⟨Z2029,(R (R (R Z5333 u26 26) u90 90) u106 106),Z2029,Z2029⟩,⟨(R u63 Z2823 63),Z6335,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3696,(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z484 u26 26)⟩,⟨Z1343,Z4634,Z1343,Z1343⟩,⟨Z2312,(R (R Z5561 u26 26) u90 90),Z2312,Z2312⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z3868,Z7747,(R u79 Z656 79)⟩,⟨Z1503,(R (R Z4813 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z5818 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3188,Z6763,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R (R Z7207 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4162 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5042,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2701 49),Z6155,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3555,(R (R Z7409 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1081,(R (R Z4414 u26 26) u90 90),Z1081,Z1081⟩,⟨Z2122,Z5395,Z2122,Z2122⟩,⟨Z2865,(R (R Z6371 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z544 79),Z3737,(R (R Z7553 u24 24) u88 88),(R u79 Z544 79)⟩,⟨Z1382,(R Z4669 u106 106),Z1382,Z1382⟩,⟨Z2349,(R (R Z5577 u26 26) u90 90),Z2349,Z2349⟩,⟨Z3071,Z6587,Z3071,Z3071⟩⟩,⟨⟨(R u70 Z702 70),(R Z3946 u106 106),(R Z7829 u104 104),(R u70 Z702 70)⟩,⟨Z1541,Z4848,Z1541,Z1541⟩,⟨Z2541,Z5836,Z2541,Z2541⟩,⟨Z3215,Z6835,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z146,Z3413,Z7245,Z146⟩,⟨(R Z941 u20 20),Z4264,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1899 102),(R (R Z5111 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,Z6204,Z2753,Z2753⟩⟩,⟨⟨Z353,Z3594,(R (R Z7495 u24 24) u88 88),Z353⟩,⟨(R u70 Z1122 70),Z4456,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2155,(R (R Z5430 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u49 Z2917 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z589 u44 44),Z3769,Z7639,(R Z589 u44 44)⟩,⟨Z1427,Z4714,Z1427,Z1427⟩,⟨(R u102 Z2382 102),(R Z5634 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u108 Z3107 108),(R Z6632 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4006,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4893,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z5853,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3235 63),Z7067,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3261 127),Z7124,(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R (R Z4068 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4966 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3464,(R (R Z7293 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R (R u84 Z1018 84) u88 88),Z4348,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1980,Z5183,Z1980,Z1980⟩,⟨(R u102 Z2795 102),Z6292,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3649,(R (R Z7518 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R Z1259 u26 26),Z4522,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5530 u26 26) u90 90),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z2987 u26 26),Z6472,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z619 15),Z3832,Z7701,(R u15 Z619 15)⟩,⟨Z1480,Z4760,Z1480,Z1480⟩,⟨(R Z2477 u44 44),(R Z5733 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3152 127),Z6703,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3293 127),Z7169,(R u1 Z44 1)⟩,⟨(R u79 Z787 79),Z4126,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1789 u36 36),Z5004,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6110,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u70 Z284 70),Z3524,(R Z7363 u104 104),(R u70 Z284 70)⟩,⟨Z1057,(R (R (R Z4396 u26 26) u90 90) u106 106),Z1057,Z1057⟩,⟨Z2050,(R (R Z5337 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u127 Z2837 127),(R (R Z6352 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z506 u90 90),Z3704,(R (R Z7537 u24 24) u88 88),(R Z506 u90 90)⟩,⟨Z1350,Z4640,Z1350,Z1350⟩,⟨Z2317,(R (R Z5565 u26 26) u90 90),Z2317,Z2317⟩,⟨(R u63 Z3025 63),Z6555,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),Z3876,Z7755,(R u79 Z660 79)⟩,⟨Z1510,(R (R (R Z4819 u26 26) u90 90) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z5822 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3197,(R (R Z6794 u24 24) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3326,(R (R Z7212 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4170,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1860 100),(R (R Z5074 u26 26) u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2717 49),Z6166,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3561,Z7436,(R u15 Z318 15)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z4420 u26 26) u90 90),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R Z2131 u106 106),(R Z5402 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2881 u24 24),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3745,(R (R Z7561 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1392,Z4680,Z1392,Z1392⟩,⟨Z2355,(R (R Z5581 u26 26) u90 90),Z2355,Z2355⟩,⟨Z3086,Z6600,Z3086,Z3086⟩⟩,⟨⟨Z709,Z3974,Z709,Z709⟩,⟨(R Z1548 u90 90),Z4856,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2545 49),(R Z5840 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3220,(R Z6863 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3432,Z7255,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z951 84),Z4282,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1906 102),Z5134,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2768,Z6220,Z2768,Z2768⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3615,(R (R Z7500 u24 24) u88 88),(R (R Z377 u6 6) u24 24)⟩,⟨Z1148,Z4468,Z1148,Z1148⟩,⟨(R Z2159 u44 44),(R Z5492 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2940 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z594,Z3794,Z7644,Z594⟩,⟨(R u84 Z1437 84),Z4724,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u102 Z2389 102),Z5650,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u108 Z3111 108),(R Z6650 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4024 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),Z4900,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2577 113),Z5858,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3241 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3250 127),(R (R Z7089 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4034,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,Z4909,Z1645,Z1645⟩,⟨(R u49 Z2598 49),Z5867,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3439,(R Z7272 u104 104),(R u100 Z174 100)⟩,⟨(R u84 Z998 84),Z4300,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5166,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2778 u38 38),(R (R Z6240 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z406,Z3620,(R (R (R Z7505 u24 24) u88 88) u104 104),Z406⟩,⟨Z1167,(R Z4488 u106 106),Z1167,Z1167⟩,⟨(R Z2212 u44 44),(R (R Z5510 u26 26) u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2953 113),(R Z6422 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z603,Z3810,Z7651,Z603⟩,⟨Z1447,Z4735,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5688 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u108 Z3116 108),Z6666,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3266 63),Z7133,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4092,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z4973 u26 26) u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),Z5996,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3491,(R (R Z7311 u24 24) u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1023,(R (R Z4370 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2016,Z5191,Z2016,Z2016⟩,⟨Z2801,Z6306,Z2801,Z2801⟩⟩,⟨⟨Z459,Z3668,(R (R Z7523 u24 24) u88 88),Z459⟩,⟨Z1280,(R Z4621 u106 106),Z1280,Z1280⟩,⟨(R u108 Z2287 108),(R (R Z5537 u26 26) u90 90),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3002,Z6504,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z633 15),Z3858,Z7719,(R u15 Z633 15)⟩,⟨Z1494,Z4767,Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z5738,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3164 127),Z6742,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u127 Z3298 127),(R Z7195 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u79 Z792 79),Z4138,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1800 100),Z5030,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u84 Z2688 84),Z6132,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3536,(R (R Z7401 u24 24) u88 88),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1069,(R (R Z4404 u26 26) u90 90),Z1069,Z1069⟩,⟨Z2086,Z5359,Z2086,Z2086⟩,⟨(R u127 Z2849 127),(R (R Z6360 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3718,(R (R Z7544 u24 24) u88 88),(R (R Z511 u90 90) u106 106)⟩,⟨Z1366,(R Z4652 u106 106),Z1366,Z1366⟩,⟨Z2328,(R (R (R Z5570 u26 26) u90 90) u106 106),Z2328,Z2328⟩,⟨(R u127 Z3051 127),Z6564,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z690,Z3882,Z7767,Z690⟩,⟨Z1528,(R (R Z4824 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u113 Z2533 113),Z5827,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3203,(R (R Z6800 u24 24) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,Z7227,(R u65 Z126 65)⟩,⟨(R u84 Z902 84),Z4180,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1886,(R (R Z5102 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2733 113),(R (R Z6179 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3581,Z7450,(R u79 Z335 79)⟩,⟨Z1109,Z4440,Z1109,Z1109⟩,⟨Z2142,Z5415,Z2142,Z2142⟩,⟨(R Z2907 u88 88),(R (R Z6388 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z567,Z3760,(R (R Z7566 u24 24) u88 88),Z567⟩,⟨Z1404,Z4694,Z1404,Z1404⟩,⟨Z2367,(R (R Z5586 u26 26) u90 90),Z2367,Z2367⟩,⟨(R Z3096 u44 44),Z6615,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z716,Z3992,Z716,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4882,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5846 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3225,Z7047,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3254 127),(R (R Z7094 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u79 Z747 79),Z4042,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),Z4937,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),Z5871,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3454,Z7280,(R u84 Z181 84)⟩,⟨(R u84 Z1005 84),Z4312,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 Z1967 102),(R Z5172 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2787 102),Z6260,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3637,(R (R Z7510 u24 24) u88 88),(R u1 Z424 1)⟩,⟨(R Z1176 u88 88),Z4496,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2219 108),(R (R Z5518 u26 26) u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2961,Z6442,Z2961,Z2961⟩⟩,⟨⟨(R u108 Z607 108),Z3817,Z7684,(R u108 Z607 108)⟩,⟨Z1465,(R Z4744 u106 106),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5706,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3125 63),Z6670,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3270 63),Z7146,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4104,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1737 u38 38),(R (R Z4977 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6008,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3498,(R (R Z7318 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1039,(R (R Z4378 u26 26) u90 90),Z1039,Z1039⟩,⟨(R Z2025 u104 104),(R (R Z5328 u26 26) u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),Z6326,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z481,Z3689,(R (R Z7528 u24 24) u88 88),Z481⟩,⟨(R Z1286 u90 90),Z4628,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,(R (R Z5541 u26 26) u90 90),Z2300,Z2300⟩,⟨(R (R Z3015 u90 90) u106 106),Z6528,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z646 79),Z3863,Z7739,(R u79 Z646 79)⟩,⟨Z1499,Z4797,Z1499,Z1499⟩,⟨(R u49 Z2516 49),Z5750,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3182,Z6755,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,(R (R Z7204 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4146,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1847 100),(R Z5039 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6140,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨Z300,Z3542,(R (R Z7405 u24 24) u88 88),Z300⟩,⟨Z1074,(R (R Z4408 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2107,Z5370,Z2107,Z2107⟩,⟨Z2859,(R (R Z6366 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z531 15),Z3724,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u15 Z531 15)⟩,⟨Z1375,(R Z4660 u106 106),Z1375,Z1375⟩,⟨Z2345,(R (R Z5574 u26 26) u90 90),Z2345,Z2345⟩,⟨(R u127 Z3062 127),(R Z6576 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z695 u6 6),Z3886,Z7807,(R Z695 u6 6)⟩,⟨Z1535,Z4836,Z1535,Z1535⟩,⟨(R u113 Z2537 113),Z5833,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3212,(R (R Z6805 u24 24) u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,Z7234,(R u65 Z130 65)⟩,⟨Z935,(R (R Z4258 u26 26) u90 90),Z935,Z935⟩,⟨(R Z1894 u38 38),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6196,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3589,(R (R Z7491 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R u70 Z1119 70),Z4450,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2146,(R (R Z5427 u26 26) u90 90),Z2146,Z2146⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6392 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z579,Z3764,Z7595,Z579⟩,⟨(R (R Z1420 u20 20) u26 26),Z4706,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u102 Z2376 102),Z5605,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3101,Z6624,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z727 15),Z4000,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4887 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),(R Z5850 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3229,(R (R Z7054 u24 24) u88 88),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3258 127),Z7117,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4052,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4949,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z5964,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3460,Z7290,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1012 84),Z4324,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5176 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2791 102),Z6280,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3644,(R (R Z7514 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1181,Z4504,Z1181,Z1181⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z2977,Z6450,Z2977,Z2977⟩⟩,⟨⟨(R u108 Z611 108),Z3829,Z7693,(R u108 Z611 108)⟩,⟨Z1471,(R (R Z4754 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2454,Z5729,Z2454,Z2454⟩,⟨(R u63 Z3136 63),Z6696,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3274 63),Z7159,(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4116,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1783,Z4988,Z1783,Z1783⟩,⟨(R u84 Z2680 84),Z6024,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u70 Z281 70),Z3517,Z7356,(R u70 Z281 70)⟩,⟨Z1051,(R (R (R Z4393 u26 26) u90 90) u106 106),Z1051,Z1051⟩,⟨Z2038,(R (R Z5334 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z6342,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3697,(R (R Z7533 u24 24) u88 88),(R Z485 u26 26)⟩,⟨Z1344,Z4636,Z1344,Z1344⟩,⟨Z2313,(R (R Z5562 u26 26) u90 90),Z2313,Z2313⟩,⟨(R u63 Z3019 63),Z6540,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3873,(R Z7748 u104 104),(R u79 Z657 79)⟩,⟨Z1504,(R (R Z4814 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z5819 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3194,(R (R Z6765 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4164 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1854 100),Z5052,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2706 49),Z6162,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3557,(R (R Z7410 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1083,(R (R Z4416 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2125,Z5396,Z2125,Z2125⟩,⟨Z2870,(R (R Z6372 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z545 79),Z3738,(R (R Z7554 u24 24) u88 88),(R u79 Z545 79)⟩,⟨Z1388,(R Z4671 u106 106),Z1388,Z1388⟩,⟨Z2351,(R (R Z5578 u26 26) u90 90),Z2351,Z2351⟩,⟨Z3073,Z6588,Z3073,Z3073⟩⟩,⟨⟨Z703,Z3951,Z7839,Z703⟩,⟨Z1542,Z4851,Z1542,Z1542⟩,⟨(R u49 Z2542 49),Z5837,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3216,Z6842,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z152,Z3417,Z7251,Z152⟩,⟨(R u84 Z948 84),Z4266,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1900 102),(R (R Z5112 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,(R Z6208 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z360,Z3595,(R (R Z7497 u24 24) u88 88),Z360⟩,⟨(R Z1124 u88 88),Z4458,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2156,Z5452,Z2156,Z2156⟩,⟨(R u49 Z2920 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3773,Z7641,(R Z590 u44 44)⟩,⟨(R u84 Z1428 84),Z4716,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u102 Z2383 102),(R Z5635 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3108,(R Z6638 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z732 15),Z4018,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z4894,Z1606,Z1606⟩,⟨(R u113 Z2574 113),Z5855,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3237 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3262 127),Z7127,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4072,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4967 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z5986,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z212 1),Z3465,(R (R Z7307 u24 24) u88 88),(R u1 Z212 1)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4352,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1989,Z5184,Z1989,Z1989⟩,⟨(R u102 Z2796 102),(R (R Z6294 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3651,(R (R Z7519 u24 24) u88 88),(R u65 Z449 65)⟩,⟨(R Z1260 u26 26),Z4534,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5531 u26 26) u90 90),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z2989 u26 26),Z6480,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z620 15),Z3842,(R Z7705 u104 104),(R u15 Z620 15)⟩,⟨Z1481,(R Z4761 u106 106),Z1481,Z1481⟩,⟨Z2478,(R Z5734 u106 106),Z2478,Z2478⟩,⟨(R u127 Z3153 127),Z6710,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3294 127),(R (R Z7174 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z788 79),Z4128,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1796 100),Z5008,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2684,(R (R Z6114 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3525,Z7387,(R u102 (R u70 Z286 70) 102)⟩,⟨Z1058,(R (R Z4398 u26 26) u90 90),Z1058,Z1058⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5338 u26 26) u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z6354 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z507 u106 106),Z3707,(R (R Z7538 u24 24) u88 88),(R Z507 u106 106)⟩,⟨Z1355,Z4642,Z1355,Z1355⟩,⟨Z2318,(R (R (R Z5566 u26 26) u90 90) u106 106),Z2318,Z2318⟩,⟨(R u63 Z3035 63),Z6556,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z671,Z3878,Z7756,Z671⟩,⟨Z1514,(R (R Z4820 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u113 Z2529 113),Z5823,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3198,(R (R Z6795 u24 24) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R (R Z7213 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z864,Z4172,Z864,Z864⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5083,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2719 49),Z6168,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3572,Z7440,(R u15 Z320 15)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4422,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z2133 u106 106),Z5411,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2883 u24 24),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z556 79),Z3746,(R (R Z7562 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1393,Z4682,Z1393,Z1393⟩,⟨Z2358,(R (R Z5582 u26 26) u90 90),Z2358,Z2358⟩,⟨Z3089,(R Z6602 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u70 Z711 70),Z3976,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1549 u90 90),Z4857,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2546 49),(R Z5842 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3221,Z6873,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3433,Z7256,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R Z4288 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1913,Z5135,Z1913,Z1913⟩,⟨(R Z2774 u38 38),Z6228,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z378 u24 24),Z3616,(R (R Z7501 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1150 u24 24),Z4470,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2162 u44 44),(R Z5493 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2943 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u108 Z595 108),Z3795,(R Z7645 u104 104),(R u108 Z595 108)⟩,⟨(R u84 Z1438 84),Z4726,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2390,(R Z5656 u106 106),Z2390,Z2390⟩,⟨Z3112,(R Z6652 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z737 15),Z4026,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,Z4901,Z1629,Z1629⟩,⟨Z2594,Z5859,Z2594,Z2594⟩,⟨(R u63 Z3242 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3251 127),(R (R Z7091 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4036,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),Z4910,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),Z5868,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3445,(R Z7274 u104 104),(R u84 Z175 84)⟩,⟨(R u84 Z999 84),Z4302,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1958 102),Z5167,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2779 u38 38),Z6244,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3632,(R (R Z7506 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1168,Z4490,Z1168,Z1168⟩,⟨(R Z2214 u44 44),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2955 113),Z6426,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z604 108),Z3811,Z7674,(R u108 Z604 108)⟩,⟨Z1452,(R (R Z4737 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5691 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u108 Z3117 108),Z6667,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3267 63),Z7136,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4096 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z4974 u26 26) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2669 u20 20),Z5999,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3493,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1025,(R (R Z4372 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2019,(R (R Z5313 u26 26) u90 90),Z2019,Z2019⟩,⟨Z2806,Z6310,Z2806,Z2806⟩⟩,⟨⟨Z463,Z3680,(R (R (R Z7524 u24 24) u88 88) u104 104),Z463⟩,⟨(R Z1282 u90 90),(R Z4622 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5538 u26 26) u90 90),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3012 u106 106),Z6512,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),Z3859,Z7727,(R u15 Z634 15)⟩,⟨Z1495,(R (R Z4785 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z5747,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3165 127),Z6747,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u127 Z3299 127),Z7199,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u79 Z793 79),Z4140,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1808,Z5034,Z1808,Z1808⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6135,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3538,(R (R Z7402 u24 24) u88 88),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1070,(R (R Z4405 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2089,Z5365,Z2089,Z2089⟩,⟨(R u127 Z2850 127),(R (R Z6362 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z512,Z3719,(R (R Z7545 u24 24) u88 88),Z512⟩,⟨Z1369,(R Z4654 u106 106),Z1369,Z1369⟩,⟨Z2342,(R (R (R Z5571 u26 26) u90 90) u106 106),Z2342,Z2342⟩,⟨(R u127 Z3056 127),Z6566,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z692 u6 6),Z3883,Z7768,(R Z692 u6 6)⟩,⟨Z1529,(R (R Z4825 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z5828,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3208,(R (R Z6802 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,Z7229,(R u65 Z127 65)⟩,⟨(R u84 Z903 84),Z4182,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1891,(R (R Z5103 u26 26) u90 90),Z1891,Z1891⟩,⟨(R u113 Z2738 113),(R (R Z6180 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3582,Z7485,(R u79 Z340 79)⟩,⟨(R u70 Z1110 70),(R Z4442 u106 106),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2143,Z5416,Z2143,Z2143⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6389 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z568,Z3761,Z7584,Z568⟩,⟨Z1413,Z4696,Z1413,Z1413⟩,⟨(R Z2369 u38 38),Z5600,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3097 u44 44),Z6616,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z3994 u26 26) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4884 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z5847 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3226,Z7049,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3255 127),Z7108,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z4046,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),(R (R Z4938 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2623 113),Z5872,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3455,Z7282,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1006 84),(R (R Z4314 u26 26) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z5173 u106 106),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2788,Z6264,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z426 1),Z3639,(R (R Z7511 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R Z1177 u88 88),Z4498,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2223 108),(R (R Z5519 u26 26) u90 90),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2965,Z6444,Z2965,Z2965⟩⟩,⟨⟨Z608,Z3820,Z7687,Z608⟩,⟨Z1466,Z4747,Z1466,Z1466⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5725 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3126 63),Z6672,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3271 63),(R Z7152 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4108,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z4978 u26 26) u90 90),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6015,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,(R (R Z7319 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1046,(R (R Z4380 u26 26) u90 90),Z1046,Z1046⟩,⟨(R Z2027 u104 104),(R (R Z5329 u26 26) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),Z6328,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3690,(R (R Z7529 u24 24) u88 88),(R Z482 u26 26)⟩,⟨Z1287,Z4630,Z1287,Z1287⟩,⟨Z2302,(R (R (R Z5559 u26 26) u90 90) u106 106),Z2302,Z2302⟩,⟨(R (R Z3016 u90 90) u106 106),Z6532,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3864,Z7740,(R u79 Z647 79)⟩,⟨Z1500,Z4798,Z1500,Z1500⟩,⟨(R u49 Z2517 49),Z5751,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3185,Z6758,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3318,(R (R Z7205 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4158,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1848 100),(R Z5040 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6144 u104 104),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3543,(R (R Z7407 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1075,(R (R Z4410 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2108,(R Z5390 u106 106),Z2108,Z2108⟩,⟨Z2860,(R (R Z6368 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z539 79),Z3733,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u79 Z539 79)⟩,⟨Z1376,(R Z4662 u106 106),Z1376,Z1376⟩,⟨Z2347,(R (R Z5575 u26 26) u90 90),Z2347,Z2347⟩,⟨(R u127 Z3063 127),Z6579,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z3918 u26 26) u90 90),(R Z7819 u104 104),(R Z696 u6 6)⟩,⟨Z1536,Z4838,Z1536,Z1536⟩,⟨(R u113 Z2538 113),Z5834,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3213,Z6812,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z139,Z3397,Z7238,Z139⟩,⟨(R Z938 u20 20),(R (R Z4260 u26 26) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1896 u38 38),(R (R Z5109 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6199,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3591,(R (R Z7493 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1120,Z4452,Z1120,Z1120⟩,⟨Z2153,(R (R Z5428 u26 26) u90 90),Z2153,Z2153⟩,⟨Z2912,(R (R Z6393 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z587 u44 44),Z3765,Z7629,(R Z587 u44 44)⟩,⟨(R u84 Z1425 84),Z4708,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2377,(R Z5625 u106 106),Z2377,Z2377⟩,⟨(R u108 Z3105 108),Z6628,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4002,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4888 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2571 113),(R Z5851 u106 106),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3232 63),Z7058,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3259 127),Z7118,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4064,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4952 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z5968,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3462,Z7291,Z194⟩,⟨(R u84 Z1016 84),Z4340,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1977,(R Z5177 u106 106),Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6284,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3645,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1235,Z4510,Z1235,Z1235⟩,⟨(R u108 Z2274 108),(R (R Z5528 u26 26) u90 90),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2979,Z6456,Z2979,Z2979⟩⟩,⟨⟨Z612,Z3830,Z7694,Z612⟩,⟨Z1478,Z4756,Z1478,Z1478⟩,⟨(R Z2475 u44 44),Z5730,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3140 63),Z6697,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3291 127),Z7160,(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4118,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1786 u36 36),Z4991,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2681 100),Z6028,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3519,Z7360,(R u102 (R u70 Z282 70) 102)⟩,⟨Z1052,(R (R (R Z4394 u26 26) u90 90) u106 106),Z1052,Z1052⟩,⟨Z2039,(R (R Z5335 u26 26) u90 90),Z2039,Z2039⟩,⟨Z2829,Z6346,Z2829,Z2829⟩⟩,⟨⟨Z486,Z3701,(R (R Z7535 u24 24) u88 88),Z486⟩,⟨Z1345,Z4637,Z1345,Z1345⟩,⟨Z2314,(R (R Z5563 u26 26) u90 90),Z2314,Z2314⟩,⟨(R u63 Z3023 63),(R Z6544 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3874,(R Z7750 u104 104),(R u79 Z658 79)⟩,⟨Z1508,(R (R Z4815 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R Z5820 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3195,(R (R Z6779 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3324,(R (R Z7209 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4166,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5054,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2707 49),Z6163,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3559,(R Z7416 u104 104),(R u15 Z314 15)⟩,⟨Z1085,(R (R Z4418 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2128,(R Z5399 u106 106),Z2128,Z2128⟩,⟨Z2871,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z550 79),Z3739,(R (R Z7555 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1389,(R Z4672 u106 106),Z1389,Z1389⟩,⟨Z2352,(R (R Z5579 u26 26) u90 90),Z2352,Z2352⟩,⟨Z3080,Z6595,Z3080,Z3080⟩⟩,⟨⟨(R u70 Z705 70),Z3955,Z7840,(R u70 Z705 70)⟩,⟨Z1546,(R Z4852 u106 106),Z1546,Z1546⟩,⟨(R u49 Z2543 49),(R Z5838 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3218,Z6847,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3418,Z7253,(R Z162 u20 20)⟩,⟨(R u84 Z949 84),Z4268,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1901 102),(R (R Z5113 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2757,Z6212,Z2757,Z2757⟩⟩,⟨⟨Z371,Z3613,(R (R Z7498 u24 24) u88 88),Z371⟩,⟨Z1129,Z4460,Z1129,Z1129⟩,⟨(R Z2157 u44 44),Z5456,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2921 49),(R (R Z6397 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z591 u44 44),Z3774,Z7642,(R Z591 u44 44)⟩,⟨(R u84 Z1429 84),Z4718,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2384,(R Z5636 u106 106),Z2384,Z2384⟩,⟨(R u108 Z3109 108),(R Z6640 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z733 15),Z4020,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1618,Z4897,Z1618,Z1618⟩,⟨(R u113 Z2575 113),Z5856,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3238 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3263 127),Z7128,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4074,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4968 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z5992,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3467,(R (R Z7308 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R u84 Z1020 84),Z4356,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2001,Z5186,Z2001,Z2001⟩,⟨Z2797,(R (R Z6295 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z3661,(R (R Z7520 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1273,Z4538,Z1273,Z1273⟩,⟨(R u108 Z2278 108),(R (R Z5534 u26 26) u90 90),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z2990 u26 26),Z6486,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z3847,(R Z7712 u104 104),(R u15 Z621 15)⟩,⟨Z1482,Z4763,Z1482,Z1482⟩,⟨(R Z2479 u44 44),(R Z5735 u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3154 127),Z6712,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u127 Z3295 127),Z7176,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u79 Z789 79),Z4132,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1797 100),Z5009,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2685 100),(R (R Z6116 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u70 Z287 70),Z3527,(R (R Z7398 u24 24) u88 88),(R u70 Z287 70)⟩,⟨Z1063,(R (R Z4400 u26 26) u90 90),Z1063,Z1063⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5339 u26 26) u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R (R Z6356 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3708,(R (R (R Z7539 u24 24) u88 88) u104 104),(R (R Z508 u90 90) u106 106)⟩,⟨Z1356,Z4646,Z1356,Z1356⟩,⟨Z2319,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2319,Z2319⟩,⟨(R u63 Z3037 63),Z6559,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z677,Z3879,Z7758,Z677⟩,⟨Z1515,(R (R Z4821 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u113 Z2530 113),Z5824,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3200,(R (R Z6796 u24 24) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,(R (R Z7214 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4174,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5084,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2727 113),Z6172,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3575,Z7442,(R u79 Z328 79)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4424,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z2134 u106 106),Z5412,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2884 u24 24),(R (R Z6378 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z557 79),Z3756,(R (R Z7563 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1394,Z4684,Z1394,Z1394⟩,⟨Z2360,(R (R Z5583 u26 26) u90 90),Z2360,Z2360⟩,⟨(R Z3092 u44 44),(R Z6604 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z713,Z3978,Z713,Z713⟩,⟨Z1550,Z4858,Z1550,Z1550⟩,⟨(R u49 Z2547 49),(R Z5843 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3222,Z6882,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3434,Z7262,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z953 84),Z4292,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1923,(R Z5141 u106 106),Z1923,Z1923⟩,⟨Z2775,Z6230,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z380 70),Z3617,(R (R Z7502 u24 24) u88 88),(R u70 Z380 70)⟩,⟨(R Z1153 u24 24),Z4482,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z5497,Z2189,Z2189⟩,⟨(R u113 Z2946 113),Z6410,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z599,Z3797,Z7646,Z599⟩,⟨Z1439,Z4728,Z1439,Z1439⟩,⟨(R u102 Z2394 102),Z5659,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u108 Z3113 108),Z6659,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z738 15),Z4028,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1630 u24 24),Z4902,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),Z5861,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3247 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3252 127),(R (R Z7092 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z745 79),Z4038,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),Z4917,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),Z5869,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3451,(R Z7277 u104 104),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1000 84),Z4304,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5168,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2781,Z6248,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z414 1),Z3633,(R (R Z7508 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1171,Z4492,Z1171,Z1171⟩,⟨(R u108 Z2217 108),(R (R Z5515 u26 26) u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2956 113),Z6434,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z605,Z3813,Z7677,Z605⟩,⟨Z1454,Z4738,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3119,Z6668,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3268 63),Z7139,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4098,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z4975 u26 26) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6000,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R (R Z7316 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1026,(R (R Z4374 u26 26) u90 90),Z1026,Z1026⟩,⟨Z2022,Z5319,Z2022,Z2022⟩,⟨(R u63 Z2808 63),Z6312,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z472,Z3684,(R (R Z7525 u24 24) u88 88),Z472⟩,⟨(R Z1283 u90 90),(R Z4624 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5539 u26 26) u90 90),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3013 u90 90),Z6520,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z643,Z3860,Z7729,Z643⟩,⟨Z1496,(R Z4792 u106 106),Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z5748,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3166 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u127 Z3300 127),(R (R Z7202 u24 24) u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u79 Z794 79),Z4142,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,Z5035,Z1817,Z1817⟩,⟨(R u100 Z2690 100),Z6136,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3539,(R (R Z7403 u24 24) u88 88),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1071,(R (R Z4406 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2095,(R Z5366 u106 106),Z2095,Z2095⟩,⟨(R u127 Z2852 127),(R (R Z6363 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3721,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u15 Z518 15)⟩,⟨Z1370,(R Z4656 u106 106),Z1370,Z1370⟩,⟨Z2343,(R (R Z5572 u26 26) u90 90),Z2343,Z2343⟩,⟨(R u127 Z3057 127),Z6568,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z693 u6 6),Z3884,Z7786,(R Z693 u6 6)⟩,⟨Z1530,Z4827,Z1530,Z1530⟩,⟨(R u113 Z2535 113),Z5829,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3209,(R (R Z6803 u24 24) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,Z7230,(R u65 Z128 65)⟩,⟨(R Z915 u90 90),Z4186,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1892 u38 38),(R (R Z5104 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6192,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3585,(R (R Z7489 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1111,(R Z4444 u106 106),Z1111,Z1111⟩,⟨Z2144,(R (R Z5420 u26 26) u90 90),Z2144,Z2144⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6390 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z576,Z3762,(R Z7590 u104 104),Z576⟩,⟨(R (R Z1415 u20 20) u26 26),Z4698,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2373 u38 38),(R Z5601 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3099,Z6619,Z3099,Z3099⟩⟩,⟨⟨Z720,(R (R Z3996 u26 26) u90 90),Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4885 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5848 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3227,Z7050,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3256 127),Z7112,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4048,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,Z4944,Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z5918,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3456,Z7287,(R u100 Z185 100)⟩,⟨(R u84 Z1010 84),(R (R Z4316 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z5174 u106 106),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u102 Z2789 102),(R Z6268 u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R (R Z7512 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R Z1179 u88 88),Z4500,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2224 108),(R (R Z5520 u26 26) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2966,Z6446,Z2966,Z2966⟩⟩,⟨⟨(R u108 Z609 108),Z3823,(R Z7690 u104 104),(R u108 Z609 108)⟩,⟨Z1467,Z4749,Z1467,Z1467⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5726,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3127 63),Z6691,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3272 63),(R Z7154 u104 104),Z35⟩,⟨(R u15 Z766 15),Z4110,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z4983,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2678,Z6016,Z2678,Z2678⟩⟩,⟨⟨(R u70 Z275 70),Z3505,Z7333,(R u70 Z275 70)⟩,⟨Z1048,(R (R Z4390 u26 26) u90 90),Z1048,Z1048⟩,⟨(R Z2028 u104 104),(R (R Z5332 u26 26) u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2820 63),Z6334,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3691,(R (R Z7530 u24 24) u88 88),(R Z483 u26 26)⟩,⟨Z1341,Z4632,Z1341,Z1341⟩,⟨Z2303,(R (R Z5560 u26 26) u90 90),Z2303,Z2303⟩,⟨(R (R Z3017 u90 90) u106 106),Z6535,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z648 79),Z3866,(R Z7741 u104 104),(R u79 Z648 79)⟩,⟨Z1502,(R (R Z4799 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u49 Z2518 49),(R Z5817 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3186,Z6761,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z88,Z3319,(R (R Z7206 u24 24) u88 88),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),Z4160,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5041 u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2700,Z6148,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z305 15),Z3553,(R (R Z7408 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1076,(R (R Z4412 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2121,Z5394,Z2121,Z2121⟩,⟨Z2862,(R (R Z6370 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z543 79),Z3735,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u79 Z543 79)⟩,⟨Z1381,(R Z4664 u106 106),Z1381,Z1381⟩,⟨Z2348,(R (R Z5576 u26 26) u90 90),Z2348,Z2348⟩,⟨Z3068,Z6580,Z3068,Z3068⟩⟩,⟨⟨(R Z697 u6 6),Z3926,(R Z7822 u104 104),(R Z697 u6 6)⟩,⟨Z1540,(R Z4842 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2540 113),Z5835,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3214,Z6814,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z141,Z3399,Z7244,Z141⟩,⟨(R Z940 u20 20),Z4262,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R (R Z5110 u26 26) u90 90),Z1897,Z1897⟩,⟨Z2750,Z6200,Z2750,Z2750⟩⟩,⟨⟨Z349,Z3593,(R (R (R Z7494 u24 24) u88 88) u104 104),Z349⟩,⟨(R u70 Z1121 70),Z4454,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2154,(R (R Z5429 u26 26) u90 90),Z2154,Z2154⟩,⟨(R u49 Z2914 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3767,Z7633,(R Z588 u44 44)⟩,⟨Z1426,Z4712,Z1426,Z1426⟩,⟨Z2378,Z5630,Z2378,Z2378⟩,⟨Z3106,(R Z6630 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z730 15),Z4004,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4890,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5852 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3233 63),Z7062,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3260 127),(R Z7121 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R (R Z4066 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4959 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3463,Z7292,(R u1 Z206 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4344 u106 106),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1978,Z5178,Z1978,Z1978⟩,⟨Z2794,Z6288,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),Z3647,(R (R Z7516 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1256 u26 26),Z4512,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2275 108),(R (R Z5529 u26 26) u90 90),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2986,Z6460,Z2986,Z2986⟩⟩,⟨⟨Z618,Z3831,Z7696,Z618⟩,⟨Z1479,Z4757,Z1479,Z1479⟩,⟨(R Z2476 u44 44),Z5731,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3151 127),Z6700,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3292 127),Z7162,(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z4120,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u36 36),Z5001,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2682 84),Z6108,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3521,Z7361,(R u102 (R u70 Z283 70) 102)⟩,⟨Z1053,(R (R (R Z4395 u26 26) u90 90) u106 106),Z1053,Z1053⟩,⟨Z2040,(R (R Z5336 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u127 Z2834 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z496,Z3703,(R (R Z7536 u24 24) u88 88),Z496⟩,⟨Z1349,Z4638,Z1349,Z1349⟩,⟨Z2316,(R (R Z5564 u26 26) u90 90),Z2316,Z2316⟩,⟨(R u63 Z3024 63),Z6548,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),Z3875,(R Z7753 u104 104),(R u79 Z659 79)⟩,⟨Z1509,(R (R Z4818 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u113 Z2527 113),(R Z5821 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3196,(R (R Z6793 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R (R Z7211 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4168,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5055,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2712 49),Z6164,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3560,Z7424,(R u15 Z315 15)⟩,⟨Z1094,(R (R Z4419 u26 26) u90 90),Z1094,Z1094⟩,⟨(R Z2130 u106 106),(R Z5400 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2873,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u79 Z551 79),Z3741,(R (R Z7556 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1390,Z4676,Z1390,Z1390⟩,⟨Z2354,(R (R Z5580 u26 26) u90 90),Z2354,Z2354⟩,⟨Z3082,Z6596,Z3082,Z3082⟩⟩,⟨⟨(R u70 Z708 70),Z3970,Z7852,(R u70 Z708 70)⟩,⟨(R Z1547 u90 90),Z4855,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2544 49),(R Z5839 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3219,Z6855,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3420,Z7254,(R Z163 u36 36)⟩,⟨(R u84 Z950 84),Z4270,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1905 102),(R (R Z5114 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2764,Z6219,Z2764,Z2764⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3614,(R (R Z7499 u24 24) u88 88),(R (R Z374 u6 6) u24 24)⟩,⟨Z1142,Z4466,Z1142,Z1142⟩,⟨(R Z2158 u44 44),Z5484,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2932 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z593,Z3793,Z7643,Z593⟩,⟨Z1430,Z4720,Z1430,Z1430⟩,⟨(R u102 Z2388 102),Z5648,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3110,(R Z6648 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z734 15),(R Z4022 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1627 u24 24),Z4899,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2576 113),Z5857,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3240 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3264,(R Z7130 u104 104),(R u65 Z26 65)⟩,⟨Z758,Z4076,Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4971 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z5994,Z2652,Z2652⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3488,(R (R Z7309 u24 24) u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4360,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2002,Z5187,Z2002,Z2002⟩,⟨(R u102 Z2798 102),(R (R Z6296 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3663,(R (R Z7521 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1274,Z4542,Z1274,Z1274⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z2991 u26 26),Z6488,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z3848,(R Z7714 u104 104),(R u15 Z622 15)⟩,⟨Z1491,Z4764,Z1491,Z1491⟩,⟨(R u108 Z2493 108),(R Z5736 u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3162 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3296 127),(R (R Z7188 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z790 79),(R (R Z4134 u26 26) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1798 100),Z5011,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u84 Z2686 84),Z6118,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3528,(R (R Z7399 u24 24) u88 88),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1064,(R (R Z4401 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2083,Z5344,Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R (R Z6358 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3710,(R (R Z7542 u24 24) u88 88),(R (R Z509 u90 90) u106 106)⟩,⟨Z1363,Z4648,Z1363,Z1363⟩,⟨Z2326,(R (R (R Z5568 u26 26) u90 90) u106 106),Z2326,Z2326⟩,⟨(R u127 Z3045 127),Z6562,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z683,Z3880,Z7765,Z683⟩,⟨Z1516,(R (R Z4822 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z5825,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3201,(R (R Z6797 u24 24) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,Z7218,(R u65 Z117 65)⟩,⟨(R Z887 u20 20),Z4176,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z5087,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R (R Z6177 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3578,Z7445,(R u79 Z331 79)⟩,⟨Z1107,Z4426,Z1107,Z1107⟩,⟨Z2135,Z5413,Z2135,Z2135⟩,⟨Z2886,(R (R Z6380 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z562,Z3758,(R (R Z7564 u24 24) u88 88),Z562⟩,⟨Z1400,Z4690,Z1400,Z1400⟩,⟨Z2361,(R (R Z5584 u26 26) u90 90),Z2361,Z2361⟩,⟨(R Z3094 u44 44),Z6607,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u70 Z714 70),Z3980,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1551 u90 90),(R Z4876 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2548 49),(R Z5844 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3223,(R (R Z7039 u24 24) u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3436,Z7264,(R (R Z167 u20 20) u36 36)⟩,⟨Z960,Z4296,Z960,Z960⟩,⟨(R u102 Z1955 102),Z5144,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2776 u38 38),Z6232,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u70 Z390 70),Z3618,(R (R Z7503 u24 24) u88 88),(R u70 Z390 70)⟩,⟨(R Z1154 u24 24),Z4484,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2210 u44 44),Z5501,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2947 113),Z6412,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z601 108),Z3799,Z7648,(R u108 Z601 108)⟩,⟨(R u84 Z1440 84),Z4732,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2397 u106 106),Z5660,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u108 Z3114 108),Z6660,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4030,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z4903,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z5863,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3248 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39366 ok39366)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s31842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 8117306064141126238228) (lf 57349)) (node (lf 516119) (lf 117658683621422) (lf 516119) (lf 516119)) (node (lf 99740291179273090748661770) (lf 819740901605031964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1062939679261188132) (lf 1957999) (lf 1957999))) (node (node (lf 40133315338247) (lf 3490139) (lf 7231970443788607258660) (lf 40133315338247)) (node (lf 58827831877675) (lf 10939662412) (lf 58827831877675) (lf 58827831877675)) (node (lf 1098999269451923604) (lf 1135017065582231596) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130803) (lf 1099000919389798492) (lf 16712130803) (lf 16712130803))) (node (node (lf 113259295359110) (lf 13086515216) (lf 120957688315946) (lf 113259295359110)) (node (lf 1499191) (lf 102258474074128) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 927851486481334344) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 9127264264) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330320810210796666888) (lf 819740898585133084) (lf 8707755023276515573828) (lf 10330320810210796666888)) (node (lf 516143) (lf 1116976278525018136) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1135030259721961548) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 6567788564747913576460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3473723) (lf 7305757411287486660628) (lf 1204363)) (node (lf 2214830097) (lf 138551552344110) (lf 2214830097) (lf 2214830097)) (node (lf 51132458639373) (lf 1134992876326453276) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723052) (lf 1004418177033715754) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1812045835) (lf 3260771) (lf 127554355527716) (lf 1812045835)) (node (lf 59927477723179) (lf 1117012567442522202) (lf 59927477723179) (lf 59927477723179)) (node (lf 2040033) (lf 138546787516460) (lf 2040033) (lf 2040033)) (node (lf 66528306077753) (lf 6051198663690790535176) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 107214866432016) (lf 12616958008) (lf 10134659219)) (node (lf 135252212596886) (lf 900819985864507408) (lf 135252212596886) (lf 135252212596886)) (node (lf 1585337444088922144) (lf 138550545711216) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9335178535360133824700) (lf 7453376393276635529224) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6107127827) (lf 1134996726765027356) (lf 129755660517446) (lf 6107127827)) (node (lf 97926681079912863791333380) (lf 8264979098121896673304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 1135043453861691504) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 8707628891700623392780) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 115458653700116) (lf 9463472261)) (node (lf 1400995) (lf 927848737836482614) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 109955994992684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 13153894463) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 846767993437749286) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 837753097467133968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 102259682132014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 6936714436824497684488) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243008891927830532) (lf 83565836787736) (lf 15570108472) (lf 1243008891927830532)) (node (lf 103916399648939) (lf 123151745384464) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 1008908578629353530) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 8560235080896750436360) (lf 2056415) (lf 2056415))) (node (node (lf 33537051025429) (lf 109955995164716) (lf 127558113624156) (lf 33537051025429)) (node (lf 98531217821735768159698950) (lf 9150593950447406153752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 1099000913752653832) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 8117414146134136815628) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 6936741473815424745508) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 107214866874426) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1810643) (lf 136351522422828) (lf 1810643) (lf 1810643)) (node (lf 16980582645) (lf 1062972121162809418) (lf 16980582645) (lf 16980582645))) (node (node (lf 10470137994) (lf 3187075) (lf 11408965674) (lf 10470137994)) (node (lf 103915996995749) (lf 85769423388688) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332555702301) (lf 1135024762163740718) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727732084845) (lf 9002758780282980319240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 963877532842246168) (lf 8117477222917199183932) (lf 5838921751)) (node (lf 68723570745373) (lf 6862891440528599253016) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564517) (lf 9150593976835685220424) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 8117234002149041668108) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 7516741676) (lf 103914654638221) (lf 103914654638221)) (node (lf 1477237857281671176) (lf 98966515859484) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 68727060930661) (lf 1004400583371014164) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326247) (lf 8707773006888699510796) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548869) (lf 3309875) (lf 8117315071340380995604) (lf 548869)) (node (lf 1319067) (lf 123158389325870) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212802) (lf 900805692481929244) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584210991) (lf 11140849702) (lf 7584210991) (lf 7584210991))) (node (node (lf 40133852209157) (lf 3293533) (lf 8707709969688055742500) (lf 40133852209157)) (node (lf 90068884478223274941366282) (lf 138551552344140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672278) (lf 7516815404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 6124949611188743929864) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224988445433233416) (lf 107212584452112) (lf 8707854088174666743850) (lf 1224988445433233416)) (node (lf 31339772698647) (lf 123151745138704) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 1135017069340753992) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 103363220307976) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893333) (lf 900827138327379996) (lf 115461874925636) (lf 10268893333)) (node (lf 1597507) (lf 981868287690653720) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 8265123242996786741326) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 91268860657676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 8117414150532183326740) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 109964250480712) (lf 6509830161) (lf 6509830161)) (node (lf 12249052438445024641036) (lf 981870488190664732) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913395) (lf 1004413779524010034) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033287691) (lf 3211625) (lf 8560280132286187012132) (lf 5033287691)) (node (lf 59926403915789) (lf 1117015865977405536) (lf 59926403915789) (lf 59926403915789)) (node (lf 2039961) (lf 113261777895470) (lf 2039961) (lf 2039961)) (node (lf 13872496543863466164280) (lf 6936642379230459625480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161207443) (lf 113262784528400) (lf 1062952873400696888) (lf 14161207443)) (node (lf 171527639580696) (lf 1135007169977434128) (lf 171527639580696) (lf 171527639580696)) (node (lf 876647) (lf 8265105215404137693238) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 8707754990291166740488) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 4496670764) (lf 8560280150977884684358) (lf 10537361555)) (node (lf 15369543813) (lf 8265042148516679974936) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642313) (lf 1004384089891045384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 97865930522636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 134150351650836) (lf 10000375941)) (node (lf 1315106069726666786) (lf 107214598438966) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8781650092016033906830) (lf 7516569644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1004423676336767044) (lf 2007157) (lf 2007157))) (node (node (lf 42333143932939) (lf 3178869) (lf 8560172046994641551398) (lf 42333143932939)) (node (lf 11289920815357025861650) (lf 83570400100368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 1135009369000722478) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 90169080578056) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147957909) (lf 83565971005464) (lf 1062970465587003448) (lf 12147957909)) (node (lf 138001394393259) (lf 1135024762163740688) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 9298276008120105762874) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 8707854069482969071624) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 5100822572) (lf 134155988795496) (lf 51129237020685)) (node (lf 8486466157489772093634) (lf 9298275989428408090648) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 1004410478438940684) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 7305793435686459179020) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 7748398213060121411620) (lf 9597689991)) (node (lf 1368229) (lf 1135014320964337722) (lf 1368229) (lf 1368229)) (node (lf 14832787653) (lf 1008906378532012076) (lf 14832787653) (lf 14832787653)) (node (lf 16980549813) (lf 14764703807) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973579) (lf 3416479) (lf 103365502009386) (lf 1140973579)) (node (lf 134702322573477) (lf 12079955984) (lf 134702322573477) (lf 134702322573477)) (node (lf 12839366271999406604316) (lf 1135030259721961518) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 70926889558125) (lf 7305676339897124077576) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 129754989428796) (lf 14429659287)) (node (lf 12685107381) (lf 702645112269930520) (lf 12685107381) (lf 12685107381)) (node (lf 15638241477) (lf 9298276015816687157320) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 6272631652368769122316) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 138549404860460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638012103) (lf 85767007617052) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 1004410478975811604) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309867) (lf 129751768203276) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 93468420816916) (lf 1106053)) (node (lf 1269911) (lf 13087146030) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 9150485866255372320796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1099000915765919782) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740205143286557491204) (lf 3440993) (lf 8707745998485074772004) (lf 9740205143286557491204)) (node (lf 128655344099490) (lf 1135020368882270286) (lf 128655344099490) (lf 128655344099490)) (node (lf 14430036119) (lf 117655261069356) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 13086588944) (lf 107764085456946) (lf 1204243)) (node (lf 65424633258023) (lf 100067638165520) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 138550545711180) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 8707709954294892953608) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268876937) (lf 981891931620196380) (lf 134153572876356) (lf 10268876937)) (node (lf 680003) (lf 1134990677302951960) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1008926170815397978) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 6567806579146423091212) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 8117450179329202356244) (lf 2483101701)) (node (lf 1319065) (lf 123158390014048) (lf 1319065) (lf 1319065)) (node (lf 1695823) (lf 9150593952646429409308) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1099000916571226162) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 3244397) (lf 9003056033251550101540) (lf 10403029131)) (node (lf 11068532865973856059404) (lf 138551552344176) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16711753881) (lf 12080513070) (lf 16711753881) (lf 16711753881)) (node (lf 16712130805) (lf 81372987424776) (lf 16712130805) (lf 16712130805))) (node (node (lf 7748434236364146507923) (lf 10939662352) (lf 990899676335603768) (lf 7748434236364146507923)) (node (lf 1531963) (lf 102262098051088) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 900822187572265018) (lf 1892581) (lf 1892581)) (node (lf 909407) (lf 8560199052099731406856) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 12080144428) (lf 127556905664586) (lf 12550627475)) (node (lf 56630687899719) (lf 981868287690899480) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016103) (lf 801715506838388744) (lf 16712016103) (lf 16712016103)) (node (lf 3490073) (lf 882782497342423052) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 8707854076080038838292) (lf 13221666949)) (node (lf 12148056197) (lf 900827140340645946) (lf 12148056197) (lf 12148056197)) (node (lf 63228026183699) (lf 102266661453868) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681444) (lf 13288333382) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42333143965709) (lf 3342709) (lf 127554489745446) (lf 42333143965709)) (node (lf 102816485367955) (lf 85764994203664) (lf 102816485367955) (lf 102816485367955)) (node (lf 1810525) (lf 1117002666804314158) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 8707601867903835865096) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 107214464548888) (lf 7305793462074738245692) (lf 1237015)) (node (lf 1126003273486450858) (lf 1117015860944044048) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7315726437) (lf 109958679593032) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 6051198665889813790732) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 119857706909740) (lf 9003056064037875679324) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 900805692213264412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 990868890009985036) (lf 15906726059) (lf 15906726059)) (node (lf 3260709) (lf 8560172032700990390284) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 9002776810074652622884) (lf 11208351879)) (node (lf 1351817) (lf 981894683016511560) (lf 1351817) (lf 1351817)) (node (lf 1810629) (lf 900822184887795756) (lf 1810629) (lf 1810629)) (node (lf 8121147495) (lf 15571083368) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239499) (lf 3539325) (lf 107763548586026) (lf 3154239499)) (node (lf 134702859460757) (lf 5100634128) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103322218715) (lf 837769598329110582) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 8560054936911655288840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7896026202252887867526) (lf 89620667007004) (lf 8560280145480326545468) (lf 7896026202252887867526)) (node (lf 139100906021045) (lf 98966247407640) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676901) (lf 981902372551442508) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 107214597963822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638012041) (lf 1134992876326207516) (lf 15638012041) (lf 15638012041)) (node (lf 110016824868412175078228012) (lf 1004418175557320724) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3457325) (lf 8707854071681992327180) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 846758097833099284) (lf 1597573)) (node (lf 1826967) (lf 136352529055790) (lf 1826967) (lf 1826967)) (node (lf 59929625469003) (lf 981870486714155036) (lf 59929625469003) (lf 59929625469003)) (node (lf 70926084186217) (lf 1004411579963850794) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13490135177) (lf 3539297) (lf 111061680865316) (lf 13490135177)) (node (lf 33538124898341) (lf 1117010368419266646) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761481) (lf 123152819290156) (lf 1761481) (lf 1761481)) (node (lf 66528440393785) (lf 8117197971152999383048) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570207763) (lf 13087703056) (lf 127555295051826) (lf 5570207763)) (node (lf 135801968418983) (lf 123157382692880) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922204) (lf 123157382824032) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513900345131228) (lf 7748515291257270468616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946378259) (lf 107212853608476) (lf 9003056050843736145988) (lf 1946378259)) (node (lf 1728707) (lf 98966247964696) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 9298276025712291807322) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 7305676342096147333132) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 8117459186528457113620) (lf 4630618117)) (node (lf 352291) (lf 138551552802940) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 9298275991627431346204) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 111830139851395719213236274) (lf 1004413780195098684) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624270987) (lf 3375473) (lf 6936741474914936373286) (lf 13624270987)) (node (lf 61026049777679) (lf 83565836697616) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626072694859) (lf 1008906378532012078) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712114409) (lf 8707529810309797806088) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182728842672787832836) (lf 138549404860432) (lf 1044943972181000248) (lf 10182728842672787832836)) (node (lf 67623924949035) (lf 1008916274136809488) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 1008908577555447866) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 127552476479496) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 102265520603180) (lf 120960372670546) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 8265123213309972791320) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016073) (lf 9127583752) (lf 16712016073) (lf 16712016073)) (node (lf 3440925) (lf 1044912086343680012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 91270471270436) (lf 1006706695)) (node (lf 56628003266567) (lf 981891933633462330) (lf 56628003266567) (lf 56628003266567)) (node (lf 12470512453668770955282) (lf 117659824472108) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675407239156768868) (lf 1099000917913403462) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 6936777505910978658346) (lf 81000834017453136196747268)) (node (lf 8929061901273753084066) (lf 900805692213133328) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718605901) (lf 7516815406) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 7231871349203642138632) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 89620398833688) (lf 8560172059089269456956) (lf 5838675991)) (node (lf 1548349) (lf 1135043453861691408) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 981894677446475848) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 7231790286609372577804) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186389) (lf 123151745310764) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259986953) (lf 1008892084880769052) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1004392886789505044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211559) (lf 8560181039900245147660) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 846766893926121508) (lf 13356032135)) (node (lf 127554490237064) (lf 1135017070347386952) (lf 127554490237064) (lf 127554490237064)) (node (lf 1613973) (lf 963880277192015916) (lf 1613973) (lf 1613973)) (node (lf 7986896951) (lf 16376389748) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301985295) (lf 3441023) (lf 7748524317148222898218) (lf 5301985295)) (node (lf 1098981675319574676) (lf 7516553232) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 139103053766813) (lf 1008908583192756282) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 8117369107938839773192) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759301641) (lf 107212853067804) (lf 9003074060844199149628) (lf 31337759301641)) (node (lf 16980091037) (lf 83567984345112) (lf 16980091037) (lf 16980091037)) (node (lf 9003074085041038983332) (lf 1117012562409111628) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 8560027917512914272268) (lf 3482023) (lf 3482023))) (node (node (lf 778273) (lf 10939367470) (lf 778273) (lf 778273)) (node (lf 58829174317131) (lf 1008905283047260188) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906717924) (lf 1062972117538930708) (lf 15906717924) (lf 15906717924)) (node (lf 3440943) (lf 9003074034455920082956) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 8560027921910960783380) (lf 90117)) (node (lf 516111) (lf 117660831105070) (lf 516111) (lf 516111)) (node (lf 99740291233316286277107722) (lf 7379535384781250838556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211051) (lf 1062972118612672548) (lf 7584211051) (lf 7584211051))) (node (node (lf 40133852209159) (lf 3178845) (lf 103365099356196) (lf 40133852209159)) (node (lf 58827831894059) (lf 13087146060) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 117653516156972) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1099008066416705644) (lf 16712130791) (lf 16712130791))) (node (node (lf 9346855575561) (lf 107212852977692) (lf 127554758180906) (lf 9346855575561)) (node (lf 31339772796967) (lf 109955994992656) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 981894682009878600) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245757) (lf 7231970428395444469768) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345598996) (lf 878301993364799516) (lf 111063828348996) (lf 10330428900450345598996)) (node (lf 1548449) (lf 1134990677302935576) (lf 1548449) (lf 1548449)) (node (lf 7449927751) (lf 136347495825484) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 747674507715854348) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3506491) (lf 7453331363877431509012) (lf 1335435)) (node (lf 6509830173) (lf 100067639058486) (lf 6509830173) (lf 6509830173)) (node (lf 59928551661581) (lf 8043744272225569259548) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723048) (lf 1004423674591936554) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885787659) (lf 3309923) (lf 129753378816036) (lf 2885787659)) (node (lf 59926403964941) (lf 1135026963804553306) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843353) (lf 1135043453861691436) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259515496) (lf 6124985639985762959368) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 109964249595920) (lf 945859281344233528) (lf 10403094675)) (node (lf 135252212498582) (lf 100060658843664) (lf 135252212498582) (lf 135252212498582)) (node (lf 1153045214564941984) (lf 1135043457619820664) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872510601273245884) (lf 108860778528776) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3959644171) (lf 1135014318951071772) (lf 134153707094086) (lf 3959644171)) (node (lf 11953940559313576148996) (lf 837753101091291160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 1004379691844468744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227925) (lf 9002776796880513089548) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 120956211920916) (lf 10000343173)) (node (lf 1466531) (lf 963877534855512118) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 5100650540) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 13154115652) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 3506545) (lf 103365233573926) (lf 1155085)) (node (lf 1466419) (lf 83567984181264) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 1008908577555300398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615707) (lf 7231862342004387381256) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147925139) (lf 89620398571544) (lf 15838576696) (lf 12147925139)) (node (lf 103916399648923) (lf 7516815376) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 9150593969139103825978) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 8707809033486695284744) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 109964249595948) (lf 129757136912476) (lf 18143888187405)) (node (lf 127007486189767) (lf 9298167903037351002136) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 1004393985764278284) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 8560136003903971360780) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 7231889378995314442276) (lf 4764852231)) (node (lf 12282290311) (lf 1116994973108994106) (lf 12282290311) (lf 12282290311)) (node (lf 1728709) (lf 138550545711148) (lf 1728709) (lf 1728709)) (node (lf 139104933028021) (lf 1099000918181838922) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85771370446980) (lf 3219847) (lf 1062942977796014122) (lf 85771370446980)) (node (lf 103915996995733) (lf 1116978477548142608) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725987057693) (lf 1135026961187029038) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 6567806576947399835656) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10268893331) (lf 981891931351760920) (lf 8707773033276978577468) (lf 10268893331)) (node (lf 1423171021246398492) (lf 702645109854011416) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 6778560549) (lf 9298167929425630068808) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 8559955859918876213260) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 13087146028) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490512069) (lf 819740897712652316) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930637) (lf 122605479067668) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162411) (lf 115458116829196) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 8707610881700160389140) (lf 155655)) (node (lf 1319063) (lf 7516569635) (lf 1319063) (lf 1319063)) (node (lf 981897982089117834) (lf 8043681221830785957916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960495) (lf 14966636582) (lf 7449960495) (lf 7449960495))) (node (node (lf 40133852274697) (lf 3318163) (lf 107763145932836) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 963883583041880142) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12618104422856248573974) (lf 136347495530540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 6272523563778688778248) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 89620666875920) (lf 8707908131370195288106) (lf 1224996691971784716)) (node (lf 65424767508519) (lf 7516569616) (lf 65424767508519) (lf 65424767508519)) (node (lf 778327) (lf 119858847760460) (lf 778327) (lf 778327)) (node (lf 141304224719037) (lf 7748479262460251439112) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893321) (lf 107212853313564) (lf 120959433146436) (lf 10268893321)) (node (lf 565315) (lf 1008889885857529880) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 8265123247394833252438) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 8560036924712169029644) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3309885) (lf 8707709960891962720276) (lf 1089541)) (node (lf 10805813401) (lf 13087703116) (lf 10805813401) (lf 10805813401)) (node (lf 12249124496039062568972) (lf 9150566931048665137180) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852679251) (lf 11946156082) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 3309929) (lf 8707854084876131860516) (lf 2885902347)) (node (lf 59927477723149) (lf 1135030264486920288) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711950537) (lf 117659824472110) (lf 16711950537) (lf 16711950537)) (node (lf 13872528070710259417144) (lf 7231790284410349322248) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013756563) (lf 117660831105040) (lf 1098981670956531768) (lf 12013756563)) (node (lf 171531867463734) (lf 900822184887795728) (lf 171531867463734) (lf 171531867463734)) (node (lf 942183) (lf 9298140897932261146678) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 9002902895471056437256) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 13086605356) (lf 8707908146763358076998) (lf 10537361547)) (node (lf 1026930679425286276) (lf 900803495874592792) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820872) (lf 738665109907603464) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375385) (lf 8560090967907697573900) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3490121) (lf 8117513229723985657876) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1116999922186387510) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728595) (lf 136347495284780) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1062972120760156228) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 3195253) (lf 108862791794726) (lf 15944059559941)) (node (lf 102816619602099) (lf 1116976278524854288) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675162) (lf 109956263641134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 7748371176069194350600) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147990677) (lf 89620398587928) (lf 1098999263142838328) (lf 12147990677)) (node (lf 102816351084699) (lf 1008926169741606928) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 927851479636213832) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 8707908112678497615880) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 13086851116) (lf 134156257230956) (lf 51131384569877)) (node (lf 7896134315035445444742) (lf 85764994334748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 1004411577950584844) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 7453367388276404027404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 8117333094534983532580) (lf 10134560903)) (node (lf 1368201) (lf 109964249628744) (lf 1368201) (lf 1368201)) (node (lf 16443400389) (lf 100063074762796) (lf 16443400389) (lf 16443400389)) (node (lf 9298276040563618513076) (lf 14764728412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1140973575) (lf 3441021) (lf 8560136020396645777450) (lf 1140973575)) (node (lf 134702322573461) (lf 100059182366736) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839492374438441861148) (lf 136347495825454) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558109) (lf 7453250292487068925960) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12282159251) (lf 1134996726496591896) (lf 134153036005436) (lf 12282159251)) (node (lf 12685107357) (lf 9150287705672744402968) (lf 12685107357) (lf 12685107357)) (node (lf 15638241445) (lf 981897974504865868) (lf 15638241445) (lf 15638241445)) (node (lf 3260675) (lf 738667308461096972) (lf 3260675) (lf 3260675))) (node (node (lf 8117288054694580748428) (lf 12080930862) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512009) (lf 1008892084880785436) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630956) (lf 1004413777510744084) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326251) (lf 134149814779916) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 8117333085738890510356) (lf 1138821)) (node (lf 1269903) (lf 136347495284771) (lf 1269903) (lf 1269903)) (node (lf 51132458688581) (lf 9298059818845317169180) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 122606955462698) (lf 16040911055) (lf 16040911055))) (node (node (lf 9740205143287027277828) (lf 3473761) (lf 9002893903664964468772) (lf 9740205143287027277828)) (node (lf 128654337392778) (lf 981902379597906006) (lf 128654337392778) (lf 128654337392778)) (node (lf 135804116066455) (lf 1008926169741606956) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 7305541231908302716936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 10939121680) (lf 8560172053591711318066) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 102266661453840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 117659824685142) (lf 1827031) (lf 1827031)) (node (lf 139104664527037) (lf 7305793433487435923464) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805780617) (lf 1008895937198424092) (lf 8560280149878373056580) (lf 10805780617)) (node (lf 1614019) (lf 837768496938434584) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 9150593986731289870426) (lf 15638257831) (lf 15638257831)) (node (lf 3162383) (lf 765688906225369100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 8560172037099036901396) (lf 4630585349)) (node (lf 1843361) (lf 12080930928) (lf 1843361) (lf 1843361)) (node (lf 61028197556295) (lf 9298167905236374257692) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332435) (lf 778296) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 3260781) (lf 9003074047650059616292) (lf 11476770955)) (node (lf 11068532865973856010252) (lf 1135043456478969976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1117015867253129368) (lf 136351522422830) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712130793) (lf 7748299118475156291592) (lf 16712130793) (lf 16712130793))) (node (node (lf 1220629) (lf 13087146000) (lf 1044942872669356088) (lf 1220629)) (node (lf 33539064487979) (lf 1116994970222805008) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 9150485882748046737466) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 8707773004689676255240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 13087703084) (lf 129755928952906) (lf 14698111123)) (node (lf 47833655336967) (lf 1008889885857775640) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257865) (lf 122604673761288) (lf 15638257865) (lf 15638257865)) (node (lf 3522841) (lf 9395699724) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 8707908119275567382548) (lf 13221798021)) (node (lf 15369412773) (lf 107214866579514) (lf 15369412773) (lf 15369412773)) (node (lf 12470512453668972421186) (lf 109963242962988) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675407239156768882) (lf 14966898758) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 42334217707533) (lf 3252619) (lf 129753513033766) (lf 42334217707533)) (node (lf 133603213615283) (lf 98966515712016) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555817037) (lf 1135017065582231598) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 9002749773083725561864) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 878301993096364056) (lf 7453367414664683094076) (lf 1677910035)) (node (lf 1126003273486450842) (lf 1135030259721961488) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7852597349) (lf 1117002666804346952) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 6124985642184786214924) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 119859854393388) (lf 9003074078436385194076) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 85767007600668) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1004423672578670604) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 8707745985290935238668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 6936777502612443775012) (lf 13355835527)) (node (lf 1908901) (lf 1008916280780783688) (lf 1908901) (lf 1908901)) (node (lf 2007261) (lf 1008908577555300396) (lf 2007261) (lf 2007261)) (node (lf 8121147479) (lf 15838576735) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 3359103) (lf 8560172049193664806954) (lf 5301723147)) (node (lf 134702322458773) (lf 117653515894800) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890977949) (lf 1008906384169500726) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 8707628889501600137224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1253401) (lf 85766403620892) (lf 8707854098070271393852) (lf 1253401)) (node (lf 139100906021021) (lf 819738698689380376) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 1135024762163740748) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 90169349013516) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 102265520603182) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044945627757707400) (lf 819754098697355292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623227781164) (lf 990873288056496148) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3522861) (lf 9003001976861882023948) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 9932570644) (lf 1138823)) (node (lf 999887088542466190) (lf 138546786975779) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132458688525) (lf 1008892084881031196) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 1004413778987139114) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 900803497552822404) (lf 3162467) (lf 8117477209723059650596) (lf 900803497552822404)) (node (lf 24741897609229) (lf 1135024766928781398) (lf 24741897609229) (lf 24741897609229)) (node (lf 2040023) (lf 1117015860944044076) (lf 2040023) (lf 2040023)) (node (lf 66528440295481) (lf 8559919828922833928200) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570256915) (lf 100066497314832) (lf 129754318340146) (lf 5570256915)) (node (lf 135801968320663) (lf 12080513040) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348640) (lf 1117015864970772576) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445872513900345131196) (lf 8560172030501967134728) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959660571) (lf 1116978477548199964) (lf 9003074065242245660740) (lf 3959660571)) (node (lf 1613893) (lf 8264961083723387158552) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1117015860944175200) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 93467883945996) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 8707754996888236507156) (lf 2483200005)) (node (lf 417827) (lf 878304194132918326) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 12079972396) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 12617244732) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 3408241) (lf 7231889380094826070054) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 83565970915344) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033349713947) (lf 100063074762798) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018089) (lf 6125057697579801018376) (lf 17249018089) (lf 17249018089))) (node (node (lf 1243008891927830546) (lf 138546787147792) (lf 13556596792) (lf 1243008891927830546)) (node (lf 94902964506261946789871642) (lf 109958679560208) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 102262098198586) (lf 1925351) (lf 1925351)) (node (lf 2105567) (lf 129751499767816) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 107214866432044) (lf 127557442535506) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 981868289167409176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 14966390792) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473693) (lf 1062926485121597452) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 8117315080136474017828) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 1008908582051905594) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698602707) (lf 119858847760428) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 13556768842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771370446980) (lf 3473785) (lf 7231925411090868355114) (lf 85771370446980)) (node (lf 8929043885775664726162) (lf 85767007469584) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398229021) (lf 136347495530542) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 7748380183268449107976) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175955) (lf 107212584878104) (lf 8707746011679214305340) (lf 3691175955)) (node (lf 33539064438813) (lf 702645107706527768) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 9150566955237920948296) (lf 7315693637) (lf 7315693637)) (node (lf 2105597) (lf 7453151215494289850380) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186381) (lf 123158389325868) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259970569) (lf 85769423519772) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 747678908379611156) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 8707754992490189996044) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 11006312484) (lf 7305658333200028598407)) (node (lf 1400875) (lf 117660831105100) (lf 1400875) (lf 1400875)) (node (lf 2007189) (lf 1008916274136809516) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 1004423677276291154) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370723237347941498886) (lf 3473791) (lf 8560181056392919564330) (lf 81605370723237347941498886)) (node (lf 1098977826827436180) (lf 136347495268368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980386013) (lf 102266661896250) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 8560090965708674318344) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143619751945) (lf 98966986522652) (lf 7453376426261984362564) (lf 18143619751945)) (node (lf 1135011022429913244) (lf 981868287690637336) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892455) (lf 1135026961187029068) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 8707601870102859120652) (lf 3383707) (lf 3383707))) (node (node (lf 221207) (lf 13086851118) (lf 221207) (lf 221207)) (node (lf 58829979623499) (lf 98966516400156) (lf 58829979623499) (lf 58829979623499)) (node (lf 16913375466) (lf 1004413778584485924) (lf 16913375466) (lf 16913375466)) (node (lf 3457327) (lf 6272631656766815633428) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 8707601874500905631764) (lf 155653)) (node (lf 778255) (lf 119859854393390) (lf 778255) (lf 778255)) (node (lf 99740291233317385788735498) (lf 837755297698627612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 1004410480183771174) (lf 7584211047) (lf 7584211047))) (node (node (lf 13745036271621) (lf 3244381) (lf 8117414159328276348964) (lf 13745036271621)) (node (lf 90067113590792198824411146) (lf 136352529055820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 65426781003847) (lf 119852807847980) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 107214597963811) (lf 129753781469226) (lf 10035172900632860393480)) (node (lf 31339772796951) (lf 5100650512) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826911) (lf 1008916279774150728) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 7305757404690416893960) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345598984) (lf 837759151358033948) (lf 8117477227315245695044) (lf 10330428900450345598984)) (node (lf 2105533) (lf 98966247424024) (lf 2105533) (lf 2105533)) (node (lf 7449927719) (lf 138546787516492) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 6936723446222775697420) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3522875) (lf 103364025614356) (lf 1597579)) (node (lf 2214797329) (lf 102266662314042) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468941) (lf 8265105201110486532124) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200706664) (lf 1062972119015325738) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033271307) (lf 3342691) (lf 134151425392676) (lf 5033271307)) (node (lf 33538124849165) (lf 1135026965952036954) (lf 33538124849165) (lf 33538124849165)) (node (lf 2040009) (lf 100067638165550) (lf 2040009) (lf 2040009)) (node (lf 113643749955258445950943288) (lf 6272559592575707807752) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 10939367440) (lf 990895278289027128) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1008906378532012048) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876645) (lf 8265042165009354391606) (lf 876645) (lf 876645)) (node (lf 1056887) (lf 7748524298456525225992) (lf 1056887) (lf 1056887))) (node (node (lf 6107127819) (lf 3087368227) (lf 8560235114981610897478) (lf 6107127819)) (node (lf 11953940561512599404548) (lf 9150422813661565763608) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 666607515869544456) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 6936777489418304241676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 127553281785876) (lf 11074084997)) (node (lf 1351717) (lf 981891933365026870) (lf 1351717) (lf 1351717)) (node (lf 1071978770998050958) (lf 117653515911212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 14966882372) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 3539313) (lf 8707709970787567370278) (lf 15944059559947)) (node (lf 63225878437907) (lf 981868287690473488) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439179) (lf 102262098051118) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 7305649318299359805448) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339658901) (lf 83567380365336) (lf 16375513144) (lf 99516339658901)) (node (lf 138001394393267) (lf 136347495530512) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 1116994970223247418) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 9002956938666584981512) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477269) (lf 5100634147) (lf 134155183489116) (lf 33537319477269)) (node (lf 127008023109831) (lf 1116976278525575192) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960491) (lf 765688908842614796) (lf 7449960491) (lf 7449960491)) (node (lf 3473695) (lf 8707709956493916209164) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 7305676355290286866468) (lf 4765048839)) (node (lf 15503646887) (lf 1116999922454822970) (lf 15503646887) (lf 15503646887)) (node (lf 2007251) (lf 900819985864507436) (lf 2007251) (lf 2007251)) (node (lf 16712114357) (lf 14093639762) (lf 16712114357) (lf 16712114357))) (node (node (lf 10470137988) (lf 3375485) (lf 7231970447087142141994) (lf 10470137988)) (node (lf 134702859460787) (lf 1134992876326060048) (lf 134702859460787) (lf 134702859460787)) (node (lf 68725718491165) (lf 123152819290158) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732019293) (lf 6936741458422261956616) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 120958896275516) (lf 10268893319)) (node (lf 1423205656064114732) (lf 8043483061248158040088) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15906709733) (lf 1117002666804641864) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 8707529812508821061644) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 136350381572140) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147973) (lf 837755296490569756) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 846758098034458644) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195179) (lf 120955675049996) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 6936741465019331723284) (lf 155659)) (node (lf 1319055) (lf 10939662382) (lf 1319055) (lf 1319055)) (node (lf 1053955576127045770) (lf 8265042150715703230492) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927727) (lf 1004423674323501094) (lf 7449927727) (lf 7449927727))) (node (node (lf 9739988966106397196292) (lf 3375457) (lf 8117450188125295378468) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 113262784806990) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134471) (lf 138546787221548) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 6567671468958578475016) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784712) (lf 107212852920336) (lf 846774590507515954) (lf 1224996691971784712)) (node (lf 65424767508503) (lf 136347495284752) (lf 65424767508503) (lf 65424767508503)) (node (lf 778319) (lf 123157382692940) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 8117414143935113560072) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88520954912905) (lf 927848736091652124) (lf 127556503011396) (lf 88520954912905)) (node (lf 581699) (lf 83570400280600) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1008923971792142422) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 8707610877302113878028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3350935) (lf 107762072190996) (lf 872488965)) (node (lf 1319069) (lf 119859855130714) (lf 1319069) (lf 1319069)) (node (lf 12249124504285601153036) (lf 9298140883638609985564) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679219) (lf 1004423675128807474) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 3342697) (lf 9003001990056021557284) (lf 5033517067)) (node (lf 11068532865973856059428) (lf 136352529055856) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101141145) (lf 119858847760430) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710125199416) (lf 7305577260705321746440) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161240211) (lf 119859854393360) (lf 891820483057057848) (lf 14161240211)) (node (lf 1405189058262908952) (lf 102259682131984) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942187) (lf 9298276005921082507318) (lf 942187) (lf 942187)) (node (lf 974959) (lf 111059801817096) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 12079956003) (lf 115462277578826) (lf 12550643867)) (node (lf 1630279) (lf 9298059816646293913624) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 738665112055087112) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424537) (lf 8707664920497642422284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3539273) (lf 8707809040083765051412) (lf 13221601413)) (node (lf 1315106069256880132) (lf 1135007172595253302) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63228026216531) (lf 138546786975788) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867109) (lf 1099000917779185732) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 24740152582149) (lf 3277173) (lf 111061815083046) (lf 24740152582149)) (node (lf 100617462112403) (lf 1134990677302771728) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029609626) (lf 1008916274136809518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 8117306057544056471560) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147925125) (lf 83567380381720) (lf 1062977062656868408) (lf 12147925125)) (node (lf 138001260109995) (lf 1135026961187029008) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 981894675969966152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 9003056017858387312648) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 113262784528428) (lf 8707908153360427843666) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 98966515843100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 9396019212) (lf 16846266603) (lf 16846266603)) (node (lf 3195173) (lf 107761535320076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 8560054952304818077732) (lf 11208302727)) (node (lf 1908903) (lf 927851487487967304) (lf 1908903) (lf 1908903)) (node (lf 14161584277) (lf 1116992771199516716) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 14967079004) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 3473789) (lf 8707709972986590625834) (lf 3154255887)) (node (lf 103915996881045) (lf 102258474057744) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492374438441746460) (lf 138546787516462) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 70926889492573) (lf 93467615510536) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12282159239) (lf 1135014318682636312) (lf 8117513251714218213436) (lf 12282159239)) (node (lf 16980091067) (lf 9297861658262689251352) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 1008919572671742028) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 6936714439023520940044) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939732) (lf 13087703086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638012101) (lf 85769423536156) (lf 15638012101) (lf 15638012101)) (node (lf 110016382146554406048989228) (lf 9932890132) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375405) (lf 8117513225325939146764) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 8707628896098669903892) (lf 1204357)) (node (lf 1826971) (lf 136350381572142) (lf 1826971) (lf 1826971)) (node (lf 59928551710789) (lf 927827290380402716) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877774) (lf 1004406082405629994) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268778631) (lf 3490145) (lf 108862657576996) (lf 10268778631)) (node (lf 1053944578863022218) (lf 1008923977362178134) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798001593970114710) (lf 119854284357676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 76974940848136) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 13086605328) (lf 108863597101106) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 109963242962960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 1008926175378800730) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 7453367386077380771848) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 720660063086346376) (lf 1008913529384468508) (lf 8707854102468317904964) (lf 720660063086346376)) (node (lf 1630403) (lf 98966247669784) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 9298167939321234718810) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 6936741460621285212172) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 108861583835156) (lf 1409392645)) (node (lf 303139) (lf 13087703152) (lf 303139) (lf 303139)) (node (lf 43435743043599) (lf 1116978477548830748) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 1826872) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 3342701) (lf 6567806593440074252326) (lf 13624254603)) (node (lf 25841409253391) (lf 1135043458626453624) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794139) (lf 138550545711150) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 8117233999950018412552) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496403) (lf 136352529055760) (lf 1062957271447273528) (lf 15944596496403)) (node (lf 67624059232299) (lf 1135009369000722448) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990885) (lf 9298059835337991585850) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 115457848393736) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 100066497314860) (lf 134153975529546) (lf 12550627467)) (node (lf 56630687948871) (lf 83570400526360) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 1004410478170505224) (lf 16712016101) (lf 16712016101)) (node (lf 3375389) (lf 945832893065134092) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3260747) (lf 6272640672762163413028) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 927848738104918074) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12470404365078690807826) (lf 12080218156) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1675405039932162148) (lf 1004423676470984774) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 42334217805837) (lf 3408249) (lf 8707908129171172032550) (lf 42334217805837)) (node (lf 133602945163411) (lf 819740897712504848) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 119852807847982) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 6272640657369000624136) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910023) (lf 878304192119652376) (lf 107764756545596) (lf 1677910023)) (node (lf 1126003273486385306) (lf 136347495825424) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7047258181) (lf 1135017065582264392) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 6272559594774731063308) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 123151745122339) (lf 9003074085033454960744) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 963856087935975452) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 1062972117002059788) (lf 16846250155) (lf 16846250155)) (node (lf 3326245) (lf 9002893890470824935436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 97867541135396) (lf 11208417415)) (node (lf 15637717129) (lf 109964249923656) (lf 15637717129) (lf 15637717129)) (node (lf 1810581) (lf 102262098051116) (lf 1810581) (lf 1810581)) (node (lf 8121147447) (lf 15839518828) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239495) (lf 3383707) (lf 8707746001783609655338) (lf 3154239495)) (node (lf 846776247694688404) (lf 119852807585808) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980353243) (lf 100067638640694) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 7453286321284087955464) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13745439023113) (lf 107212853051420) (lf 9003002003250161090620) (lf 13745439023113)) (node (lf 12685058205) (lf 837753097467297816) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 1008926169741606988) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 7748371178268217606156) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 107214866432046) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 98966516105244) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 1004423673115541524) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359023) (lf 8707908114877520871436) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 990873288056438804) (lf 1204359)) (node (lf 1318945) (lf 138549404860462) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 85769423781916) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 11409285162) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 3195235) (lf 115459727441956) (lf 1138699)) (node (lf 59926403964965) (lf 1008926176385433690) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761433) (lf 1135030259721961516) (lf 1761433) (lf 1761433)) (node (lf 70926621122665) (lf 8707493781512778776584) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 107214597963792) (lf 8707908135768241799218) (lf 5570453523)) (node (lf 100617260679318) (lf 136351522422800) (lf 100617260679318) (lf 100617260679318)) (node (lf 12987084341976450695200) (lf 1135030263480287328) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345000124) (lf 8707745983091911983112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107144219) (lf 1116978477548462108) (lf 8560199086184591867974) (lf 6107144219)) (node (lf 42336097181701) (lf 837753098675372056) (lf 42336097181701) (lf 42336097181701)) (node (lf 15503777959) (lf 1135030259722092640) (lf 15503777959) (lf 15503777959)) (node (lf 3522835) (lf 8117333081340843999244) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 111060607123476) (lf 4630683653)) (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 100059182383148) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 1004418178241675324) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 3441009) (lf 7305676356389798494246) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 98966247243792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 67626072629275) (lf 1135007169977434158) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058410315284712) (lf 6272631650169745866760) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1243006692703223812) (lf 138551552344080) (lf 14093533240) (lf 1243006692703223812)) (node (lf 94905178124558541550665754) (lf 1117002666804314128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1116994970222952506) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 134149546344456) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 109955994976291) (lf 129756465823826) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 9298140881439586730008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 990866690986729480) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 1098955282677432332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 8707610890496253411364) (lf 2617319431)) (node (lf 10847144912193109418018) (lf 1008913531397734458) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16309248211) (lf 123157382692908) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 14966931530) (lf 16980549875) (lf 16980549875))) (node (node (lf 85771370446980) (lf 3506553) (lf 7305712387385840779306) (lf 85771370446980)) (node (lf 8929061900174174208146) (lf 981870486713761808) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605853) (lf 138546787221550) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 8560036922513145774088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659603) (lf 927848735823216664) (lf 9002893916859104002108) (lf 5838659603)) (node (lf 68723570860077) (lf 702645107840745496) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 9298140907827865796680) (lf 7315693605) (lf 7315693605)) (node (lf 2105593) (lf 81373255860236) (lf 2105593) (lf 2105593))) (node (node (lf 88521223348365) (lf 7516553251) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477237857281687620) (lf 1116978477548273692) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 68727060930667) (lf 1004393986301149204) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260711) (lf 111060070252556) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1044925280483213348) (lf 1122313)) (node (lf 32438747504683) (lf 119859854393420) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832672917) (lf 109958679560236) (lf 14832672917) (lf 14832672917)) (node (lf 7986798647) (lf 1062972121699680338) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706443) (lf 3506559) (lf 8707755008982864412714) (lf 13892706443)) (node (lf 9002857884217955877012) (lf 138546786959376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101304989) (lf 1116994974249844794) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 8707664918298619166728) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 107214464581660) (lf 108864805060676) (lf 31337759285257)) (node (lf 516155) (lf 1008889885857513496) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 123152819290188) (lf 7449944167) (lf 7449944167)) (node (lf 3408135) (lf 9002749775282748817420) (lf 3408135) (lf 3408135))) (node (node (lf 221199) (lf 113260637044782) (lf 221199) (lf 221199)) (node (lf 58829040082955) (lf 1116991674104348700) (lf 58829040082955) (lf 58829040082955)) (node (lf 138554371817700) (lf 11006631972) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506479) (lf 7231862348601457147924) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 91269397528596) (lf 286725)) (node (lf 86441664369572614215221262) (lf 123156241842222) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 8264979100320919928860) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 1004413778718703654) (lf 7584211023) (lf 7584211023))) (node (node (lf 40133315338245) (lf 3277149) (lf 8560136017098110894116) (lf 40133315338245)) (node (lf 90068884532267570048622626) (lf 138546787221539) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 47834326425623) (lf 123151745384492) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 6051162634893771505672) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 138551552344099) (lf 134151828045866) (lf 10035172900632860393480)) (node (lf 65424767508531) (lf 117653515911184) (lf 65424767508531) (lf 65424767508531)) (node (lf 794719) (lf 109963243290696) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 7453331357280361742344) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84122774184073) (lf 878304192388087836) (lf 8707773037675025088580) (lf 84122774184073)) (node (lf 17181409440) (lf 83567984361496) (lf 17181409440) (lf 17181409440)) (node (lf 7986798663) (lf 1135043453861691468) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 7231871351402665394188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3178813) (lf 7748479269057321205780) (lf 1597587)) (node (lf 6509830169) (lf 107214867431482) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285601153092) (lf 8265123215508996046876) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1990771) (lf 1099000916034355242) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 3178857) (lf 8707809048879858073636) (lf 2885804043)) (node (lf 59927477723173) (lf 123158389456992) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646745) (lf 12080218158) (lf 1646745) (lf 1646745)) (node (lf 13872528070710259515448) (lf 6567707497755597504520) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013723795) (lf 13086851088) (lf 1044938474622779448) (lf 12013723795)) (node (lf 66524279136281) (lf 100063074762768) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 100063074943030) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 8117459179931387346952) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 10939121708) (lf 8707809067571555745862) (lf 6107389979)) (node (lf 13490495621) (lf 9297996766251510611992) (lf 13490495621) (lf 13490495621)) (node (lf 66527500738633) (lf 666607518017028104) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293461) (lf 7231925394598193938444) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 129752305074196) (lf 13221568645)) (node (lf 1315075282931302404) (lf 1008913531129298998) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1071978770998018190) (lf 123151745138732) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 1004418178778546244) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740152582155) (lf 3424627) (lf 107763280150566) (lf 24740152582155)) (node (lf 11289920813158002606098) (lf 1008889885857349648) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 1116994970222805038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 7453223270889304653832) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537345173) (lf 107212584615960) (lf 1062964968028782648) (lf 10537345173)) (node (lf 103916399583387) (lf 138546787221520) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 1135009369001164858) (lf 1925283) (lf 1925283)) (node (lf 1153058960071049438) (lf 8560280116893024223240) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 33537050976269) (lf 10939367468) (lf 129757942218856) (lf 33537050976269)) (node (lf 127007486173319) (lf 1134990677303492632) (lf 127007486173319) (lf 127007486173319)) (node (lf 8255266859) (lf 122604942196748) (lf 8255266859) (lf 8255266859)) (node (lf 3490079) (lf 9002857861673805905932) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79187223900077411688054791) (lf 3195219) (lf 93469494558756) (lf 79187223900077411688054791)) (node (lf 1035927981061849222) (lf 1135009371618508858) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728661) (lf 963870381587218476) (lf 1728661) (lf 1728661)) (node (lf 16980549861) (lf 14966997074) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 3391869) (lf 7305757423382114566186) (lf 1171471)) (node (lf 99517816152213) (lf 3087368208) (lf 99517816152213) (lf 99517816152213)) (node (lf 12839492374438441861196) (lf 1117015860944044078) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727732019261) (lf 7231889363602151653384) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282175639) (lf 107212585173016) (lf 127555966140476) (lf 12282175639)) (node (lf 11658900734477227884572) (lf 8264843990133075312664) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443580645) (lf 1135017065582559304) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 6125057699778824273932) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730829) (lf 136352529055788) (lf 121508719730829) (lf 121508719730829)) (node (lf 110514274869385) (lf 900805692213280796) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 1004406080929234964) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244331) (lf 127552744914956) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 7305676346494193844244) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 7516741678) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 900805694897848348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1062972118746890278) (lf 7449731119) (lf 7449731119))) (node (node (lf 9740205138888510980100) (lf 3408225) (lf 8560172045895129923620) (lf 9740205138888510980100)) (node (lf 102266058326154) (lf 1117005970372755534) (lf 102266058326154) (lf 102266058326154)) (node (lf 16577650887) (lf 113257214492716) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 6936606350433440595976) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971768328) (lf 10939105296) (lf 1044932977064607794) (lf 1224996691971768328)) (node (lf 30239992635415) (lf 138546786975760) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 12080513100) (lf 1843423) (lf 1843423)) (node (lf 141304224653501) (lf 8560136001704948105224) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805780629) (lf 963877533110681628) (lf 129755526299716) (lf 10805780629)) (node (lf 614467) (lf 1116976278525034520) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 9298167937122211463254) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 9002758782482003574796) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 7748515297854340235284) (lf 1409359877)) (node (lf 15100813469) (lf 123157383241824) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601103884) (lf 1008892085954936860) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986896979) (lf 1062972119552196658) (lf 7986896979) (lf 7986896979))) (node (node (lf 9597722763) (lf 3178861) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 138549404860528) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16711950489) (lf 123157382692910) (lf 16711950489) (lf 16711950489)) (node (lf 136905775554793) (lf 7453151213295266594824) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 123158389325840) (lf 13153894456) (lf 14161436819)) (node (lf 171531867463704) (lf 1008908577555300368) (lf 171531867463704) (lf 171531867463704)) (node (lf 106994141370981130044981282) (lf 900822185156345914) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974911) (lf 7748542312855034740744) (lf 974911) (lf 974911))) (node (node (lf 14698127515) (lf 12080930860) (lf 120959835799626) (lf 14698127515)) (node (lf 47834058006599) (lf 927825091357147160) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 747672311309844488) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473689) (lf 846753699786588172) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 8560280123490093989908) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1135014320695902262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033618214931) (lf 100067638165548) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 1004413780866187334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 24740957921293) (lf 3309941) (lf 120957419880486) (lf 24740957921293)) (node (lf 133602945179827) (lf 85764859985936) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956382669815962) (lf 109958679560238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 8560027915313891016712) (lf 16980599003) (lf 16980599003))) (node (node (lf 6641530511650192507012) (lf 107212584632344) (lf 1099008059235991608) (lf 6641530511650192507012)) (node (lf 846779546229620890) (lf 123152819290128) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876069) (lf 1008916274136842312) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 9003074032256896827400) (lf 8658067553) (lf 8658067553))) (node (node (lf 85835946946058649289785356) (lf 117660831105068) (lf 8707908158857985982556) (lf 85835946946058649289785356)) (node (lf 8486466154191170060422) (lf 819740897712635932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 14966423564) (lf 15906726091) (lf 15906726091)) (node (lf 3227941) (lf 8117450174931155845132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 8707628904894762926116) (lf 13355786375)) (node (lf 15637733513) (lf 963880284506996808) (lf 15637733513) (lf 15637733513)) (node (lf 16443400341) (lf 1135007169977434156) (lf 16443400341) (lf 16443400341)) (node (lf 8121147507) (lf 15570108511) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 3506557) (lf 7305793452179133595690) (lf 5301739535)) (node (lf 134702859460773) (lf 109955994976272) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101305051) (lf 1135043453861691438) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 8117333079141820743688) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 85764860043292) (lf 8707809062073997606972) (lf 14429905047)) (node (lf 103916399665309) (lf 83565971079192) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676933) (lf 1135020364117164108) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 7231862344203410636812) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 100066497314862) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490495625) (lf 1116978477548290076) (lf 13490495625) (lf 13490495625)) (node (lf 110016824881924623630434348) (lf 14966489108) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3391789) (lf 8560280119092047478796) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 8117369114535909539860) (lf 1335429)) (node (lf 1237135) (lf 136347495456814) (lf 1237135) (lf 1237135)) (node (lf 42336231399437) (lf 963856087936237596) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 1004410480452206634) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268778629) (lf 3514795) (lf 8707755005684329529380) (lf 10268778629)) (node (lf 1053944578863022218) (lf 117660831318102) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843415) (lf 1135026961187029036) (lf 1843415) (lf 1843415)) (node (lf 66528440393833) (lf 7748263089678137262088) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422724115) (lf 12080930832) (lf 120958225186866) (lf 3422724115)) (node (lf 100617327796375) (lf 12080218128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 1135026964945403994) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 107761266884616) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269787) (lf 89620667564060) (lf 8707908145663846449220) (lf 1269787)) (node (lf 1663171) (lf 1008905282778824728) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1135026961187209306) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 7231889365801174908940) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 7748524305053594992660) (lf 2483134469)) (node (lf 319523) (lf 138550546030716) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 1134992876326748188) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 122610311200824) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 3285391) (lf 765703199876530214) (lf 11476787339)) (node (lf 61026049810471) (lf 702645106632753168) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398278219) (lf 900819985864507438) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018101) (lf 8559955857719852957704) (lf 17249018101) (lf 17249018101))) (node (node (lf 15944596496389) (lf 138546786885648) (lf 13288128568) (lf 15944596496389)) (node (lf 32439015923739) (lf 109956263641104) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 981886979388571706) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 120955406614536) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 107214597963820) (lf 8707854105766852788298) (lf 14698111115)) (node (lf 56630687883271) (lf 1134990677303197720) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241481) (lf 1004411577682149384) (lf 15638241481) (lf 15638241481)) (node (lf 3391773) (lf 990868890009927692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3293515) (lf 6936723459416915230756) (lf 1105927)) (node (lf 1368103) (lf 963877535123947578) (lf 1368103) (lf 1368103)) (node (lf 12470512451469747699730) (lf 113261777895468) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407238955417700) (lf 1062972120894373958) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 801734195918815274) (lf 81000834017446539126980612)) (node (lf 6863008549520194945170) (lf 837755296490422288) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555816989) (lf 123151745384494) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 6936723444023752441864) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 900827138058944536) (lf 8117450201319434911804) (lf 3691192343)) (node (lf 1126002723126591642) (lf 138546787516432) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258149) (lf 8265123239698251857992) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 666609714423037964) (lf 17249050873) (lf 17249050873))) (node (node (lf 86322065875085) (lf 123156241842220) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 981870486713892892) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 1099000914021089292) (lf 15772246187) (lf 15772246187)) (node (lf 3162407) (lf 108861046964236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 9002812838871671652388) (lf 13355901063)) (node (lf 1908873) (lf 1117002671837872200) (lf 1908873) (lf 1908873)) (node (lf 2007237) (lf 109956263641132) (lf 2007237) (lf 2007237)) (node (lf 7986896983) (lf 16375513183) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301723143) (lf 3408255) (lf 108863060230186) (lf 5301723143)) (node (lf 1098981675319574692) (lf 123151745122320) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832853149) (lf 102266661601338) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 97865662087176) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759301653) (lf 89620667023388) (lf 9003056046445689634876) (lf 31337759301653)) (node (lf 16980091061) (lf 900803493190008856) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 119854284357708) (lf 15369543845) (lf 15369543845)) (node (lf 3416479) (lf 8117306059743079727116) (lf 3416479) (lf 3416479))) (node (node (lf 270351) (lf 109964249595950) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 981883685282988060) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371817700) (lf 1062930883168165908) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408175) (lf 9003056020057410568204) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 7231970434992514236436) (lf 1597575)) (node (lf 2214830105) (lf 138546787147822) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468997) (lf 1116978477548535836) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657386792662171752) (lf 14966669354) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1006739467) (lf 3228003) (lf 120957285662756) (lf 1006739467)) (node (lf 33538124898317) (lf 119859854573658) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843401) (lf 136347495825452) (lf 1843401) (lf 1843401)) (node (lf 70926621122617) (lf 9002641686692668473352) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 82814444134824463330082835) (lf 102265520603152) (lf 882808885621522488) (lf 82814444134824463330082835)) (node (lf 135252212596902) (lf 138550545711120) (lf 135252212596902) (lf 135252212596902)) (node (lf 12987084341976450695200) (lf 136351522422896) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513899808129212) (lf 9002893888271801679880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3959644179) (lf 1116999920441557020) (lf 127556637229126) (lf 3959644179)) (node (lf 11953940561512800755778) (lf 8043618169236979400728) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1908841) (lf 9298276029010826690656) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 8560054939110678544396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 8117477200926966628372) (lf 4630814725)) (node (lf 1368227) (lf 107214598144054) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 102258474074156) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 1004411581708681284) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 3457393) (lf 8707628905994274553894) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 819738698689216528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 900822184887795758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 6567779555349635563528) (lf 2056315) (lf 2056315))) (node (node (lf 1243008891726479364) (lf 878287699444989976) (lf 14764703800) (lf 1243008891726479364)) (node (lf 94905178124558541550600218) (lf 1135017065582231568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 1135009369000869946) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 8117513223126915891208) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 109962102112300) (lf 134154512400466) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 1008889886931681304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255283307) (lf 1004423672310235144) (lf 8255283307) (lf 8255283307)) (node (lf 3522845) (lf 103363488743436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3440975) (lf 765702100364902436) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 102265521045562) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 12080513068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 1004418179181199434) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9463480452) (lf 3539321) (lf 846770192461004842) (lf 9463480452)) (node (lf 8929061901273685835922) (lf 1008892084880637968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057741) (lf 1008923970718318638) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 8707610875103090622472) (lf 2072701) (lf 2072701))) (node (node (lf 5838659591) (lf 963859940656201752) (lf 8560181066288524214332) (lf 5838659591)) (node (lf 68723570860061) (lf 810733705034432536) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1008916275210747976) (lf 7852564549) (lf 7852564549)) (node (lf 2105569) (lf 7748299120674179547148) (lf 2105569) (lf 2105569))) (node (node (lf 103914654638229) (lf 10939662380) (lf 103914654638229) (lf 103914654638229)) (node (lf 1477237857281687560) (lf 1134992876326191132) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 68726792478797) (lf 1004396185324437524) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309863) (lf 8117477196528920117260) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 1062939679261130788) (lf 13745036271623)) (node (lf 58827026571307) (lf 123158389325900) (lf 58827026571307) (lf 58827026571307)) (node (lf 16443285653) (lf 1117002666804314156) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 1099000918718709842) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 3539327) (lf 9002902914162754109482) (lf 13892706439)) (node (lf 1098981675319459988) (lf 12079972368) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 139103322218653) (lf 109963242995784) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 846751500763332616) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31338296188937) (lf 819740897712562204) (lf 7748524331441874059332) (lf 31338296188937)) (node (lf 516151) (lf 83570400264216) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1117015860944044108) (lf 7047274567) (lf 7047274567)) (node (lf 3457287) (lf 6272640659568023879692) (lf 3457287) (lf 3457287))) (node (node (lf 188431) (lf 113262784528430) (lf 188431) (lf 188431)) (node (lf 99739700883462732043010058) (lf 1135006072613863452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16913375460) (lf 14966620196) (lf 16913375460) (lf 16913375460)) (node (lf 3522863) (lf 90169885884436) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p31842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40d212dc033047a00bc015825b205a463c2b8912f04aa0bcc17382692322444426190c68e47200447088c889871a8490142819f0e1f5a12dc0330f6a00cc017802b23fe096c3f04203a40a47bc1404007840603b4043808501de001c2614721854241aa003c007006200bc7ff8007006200ac07280df03ca078c05980b52132427c8419067028e10641508b788b8f1c8439a87228013090c17591dc800f00bc2e38775000e00ac06f80b3016a09a4803903d0b8200248084775806600bc3ba902c8ef3059c0ca40098aa2002400185811f1e1f5c3ec87630ece229c3f288510b5a3e042f384008eeb00cc015877923ea0bcc13491910eea431a3bcc5750066464401987790eeb15442c08f8f0fae1d8c45385af0d4244ba222c5150889171e01787750b8e001c019802f23fe00cc01587e18fc247d4179827323311f862b585752331171e01785c70eeb09cc82245c7800e171a215c7750fc1001e015842a8003002400380010b16097c1de90c98fbe210e44588428b8f00cc017802b23fe171c12dd1f505ce44cc0038005000209cc134911304b643228ffc2732065130e90280ed23de130a8fdc7330c4623cc8fcc8f5117147be016802f08f23d727eac2691f111dee470884e8987021c0428281806600b414084c30ef510ae2bb842b23e93e9e179857523e920f63b1883c9f1f001c000858104bd10ae0a5842a9f0f2384453442b82922d6c5b185e716d10a06140842a9f0723843f1486b806600c48454203837a481c902886b04053e0600380030b860a22435c1bd240d1de60198778900f2054196477984d2431a3bbc76d10d5080e10187770ef2201a465c57f07791de6015857723ea0214016802f04d23d4c7c182f305ce3e3c7c085530c5a1a843bc8654907f1d9c4544807806600b43bdc2691f0d1de64658767102e0cba3bbc2030eee00c4850826d20b11dde139826921a1171e019856b231910ae016842a8a531db4403442b84d209cc7c542858ece20fa101c1bd01da021c04280310056080c21581bd050a481c2c08001000e097c3eb8763102a00ac261857723ea00b40178f5d1f660b9c8fc8fa889870004003858104be1f5c3b188a7006600b4017802b1eb23ec429491f51f4e0bcc26192028a53153c2ba85af09871a847ea4285806200ac142842ba40a036c0599066850b00ac14080db016609cc8814281805a00cc11e802f0056001c0028001241247bc1398f6305e63ee47fb825b860618b412d82c70fb2238c401420381da021c102820303fa07dc019802d005e001c0018001050214a42c0825f0fae1f643b187671106229c3f2886705120a14292852d0b8617142e385c90b5a16bc3a88621117222ec45f877b0eee1de443e88f30f6e216c4498733039e0744215867306be130a294c1bd0a52481c90245298a5247fa7d3cf5905ce3e9a8f8c74d0c45227647187d88a530a040768007000214a412f87d70ec62054042803123f247ea3dac56b0aee15c48cb4529800e000c000852905121f943b387d904b60c0c01891fa850303b40438205040607f40fb8033005a00bc00380010502482c2c0825f0fae1f643b187671106229c3f28867113a1ed4292852d0b8617142e385c90b5a16bc3a88621117222ec45f877b0eee1de443e88f30f6e216c4498733039e0744215867306c2130e8f885210986139a3dac0ed040607f40fb8031005a00bc004800700060a341ad81cf0f6a1eec3bd8779103a1fc419e82b30d8e154429751ff837a47fa904c23d241247ba905c281037a00c4016802b23fe03947b951ff806600b4017802b23fe481c904c2731f560b9c7b1520780560392902c031005a3dca42bc77110ad47fe8fa856b0aee46328f6c7d911c61f92140c0ed010e02140fe81f7006200b40178009000e00048f6825f0fae1f643b18767102a229c44e920506660a040e791ff0f6e1eec3bb877911aa1fc48fc82b30aa214bc2d685af0cde18b43a886a6a40b200c3f28007000a000c164852d051947fe8f6800101da001c12f87d70ec620540de8085006200b401591f901ca47fa8fcc303065147b607681fd03ee00c4016802f23f247b419982b3039e1fc446087baa3db03b48fc83390b1216140de8085040a080c0fe81f7005a00bc15081cf0f6a1edc3bd877711e623548f68732a3f741ec1399140a26709cc89951ed8b0200cc018802d005647ec8f69203800e0004181832d23fa096a900c8e10fad47fe7b582731fcd47ee2c48581000e00048fd86a90606096c19491fd8fae238440a51fb806600c4016802b0d3e47b60728f6b23da47ec1c983ab07da3f9a8fdc2731fa147e62958529000e001400182c9051a201640291f791a61f9a8fac23d04a947ce2c085aea3e300240028456a3df09548f6c56b0aee3f428f5c10f23d3224c2ffc8c10f2d17ee2ff85330bf5479e0b6816b00514796076810ca3c7080c0fe86c5067e1bf440e88f511c9478630487550a1203b4114851f111a224c3bd877910fa1e5c45f84c1021610743104105819e04128efc23f051d4776092864105b5476e105821103dd47660d581af081d458e39d8739072a0e5c2245153872e0e4c8ec91630846454a8ecc41d082e456a125c235049501d639a81ad06a501c603880750435475e8eb91d9005a00c47a851d9a3ae3a8401b8e84a3af00bc01a803b1d0d) (ReplayFast.packedGroup 6 0x3ea033c77d00cd1dce3bf8066801f1dcc007476f8ede003a3b5c76b001d1da63b4800e8ecb1d9400747618ec2003a19dc37d06750cf61be833c867f0df419f44bf8a1212fa244c50b0911122e285848a8873143421c43ff871e0ffa201c38f080511661c884588a3b141c28e45198a0e146228dc5070a354a8e12092a28eeb14443ba529184824a4295bc2290a3d49b62e4926ca4870e5c921440b872e102a924c647249148ae1cb922aa2270e2c889424f8aba093a910c37d244148e61cb9238a43f0e4c90f47e187261f8222ec51108b9112628a8448851f0904147429384820a4a148c24105210eae1c983aa898f14442634411872e1042204c3970811110e28a84428883145422044478a2a111a133c23f04cd477e05b91de85af090c16b42db84860b6a22fc39908bd0f3e1ca83ce892b144c24a42df84860b7a16cc24305b10b7612182dc852f090414b43d1872a0f421e6c39507990f261ca83c887970e541e5440d872e1032207c397081d133e28884ce8997144426544c98a221322266c511099947661cb91d88a47143c291529f872a4a7a14ac241052907ce12181f2a56b159c33552b383064ac644887ad91b21eb2957c03d07454ab608c9292a55714f43354879912e21e2407c8d9101d4aa632a92a787464a9641c88cea54702dc14952a18f4e233a2cdc59b0b261af294fc0790b3a0f4294ec2430da21b2c16f43a387160e8a94dc19b03a54a66111889903a61efe41787bea52f1b441a845218a0e148294ac16706393c3644888d791b2235a754cea91e1a072c0e68e849e1b3ad40e38e989d533aa474781c91e194a4e1c5803d027a49841d15291872e175c2a6528f809217ca946c2090422065276bc5c3014614bc14488a50fd720b43f54ea39dae3a8c0e38e88a517083c10c8194a5134a14115821103d94a1e2cd85970e8d0b1e11d82c6a50b08ac0ca52838da20d4a940c75b070d22ae2bf805f0b5e0244455878791161e1a93fc23123f30ddc1c347f5a3f21fd2318c0ed058116262c48631062214bc130842b114949f63688354a4f706b40f742958bae02fc14a4255847a15d41748254a4f315542d752778472028c1454fe1966e30240678c768ec70a8c3b14fcf96a2033c6184fcb9f963f847e784151fe13f867e58fe108263f4a93ac3db0aaa0e8a7f0c4191f973f847ef841f1f9549ce027814ea4e335dc6c284d51af9465620d8417232949be01c83a4a4db08e4056828aa4cb08f493243a58ab60e923b1c4230ab6170c1c58239014600e43b14839911620e2935c5750cd549a608c803b1f1e499e428813c8f4f222c3d3526580960952931c56d0e2619aa90ec38b08420724889921d24c320ec3d4c82d0f51497e29d853d0db949763af8233070d1f9e3af85228f2f1d6c38f467984521d542838609070203b4198888d112623d446087c10fea23cc3cb88bf24b60b04085810d0c42188c13d858100ba028c01685c30aa20a2c3f487e71116234c3b7889f0fb6003c297826102b619e41038733032e1afc1aa525b8c120e0407682bea4b31d3436185e309b21bf431088e711d222ea92bc6090bca188228fc5070eaa147a92ac5590de217c2929c55d0b8608e4051824f05123e0c3e55251815a0a22400c8e11001493e92785e50bce3602927cc870bc63272926d24d0ac215748cd524da1221564849524ba496463c2af91caa49715642ad9190a49304bc22f431386fe0c4a923c7831065491601983a085ab00a48f382d50641102e05a840aa48706bc0d5840aa48323d43fa523f8a0e147c0e8923d911e1ede47487b6a4771b34365854c81cb135c64240e181c2004c0725239816a1032917d237231e48bc8c15237a46e105c20a8fe8a46f46cc2118fdca46b3c5c79d84151e5948ce0fe810aa4630674260522f883a10547e6522d8c12188a915c0b5081d1176369845d099548a678b8f3b08463a52913d227231e10847f45227883e10947e652259fca470c211918aa44715942e785f8912b225c44a52218d92069c19e521f80a20eaa0f9c647025e0b6a0f8c1f1041207ca907c52f241e17c290ec117027d486e2ab824ca433023c454c7cd0f07238c3c1476790620e8a091c8330ece22a4091521783ce038a90ac8b10f9d484e37784250be1484641e8830873f0e2c1cf520f915e238444d520d8dde195a127c235006e0aa4127520b8082037a904c38b0749481e1d085f1240b20d4458c8d31161480e0f080daa3bb1bc432b47e3a3ba1f8a3b8c8390ee247fe3e9824a8edb1db446686568ec70a2c3f1876310620e928f7c69102de0c82427c84f23bb23844185133839203620c6c84f11c21f2a0c3c18d030e086a889c55f007a0e92803c119027d3e3e2b0824e9f0f088c103851d0f8223d44464f81872218ac08c845890d704fc428c7d10f4b22dc3d247e58d5e1ad43a347e1809a0eaa3ecc1590ce606143ebc6ab0f6b1ec444b88dc8eeb1b3c26545f38166036a2f7c6b30d761d1a101c3970405130e2f985250bdd096e2e084190be1080e2eb80bf0819048e29585ae824302cc14940078246048410d400181de021404380ed000e080c12d8031000200bc0158fff01be02d405880e503ca11b40a38dff2132427c84e84c9096e2e2212dc20310d60006017825b005603940158577072608f412a814b075609a4803800107c6)) (q (ReplayFast.packedGroup 6 0x21d44484bfd84f60d5258ecbfd045a2c7468d875f25f52c7668f8b1d18c24d8c6594bfd9a3e4dfc691875b18c22c745fe80cf04424c5c65980ed2642042c67e87952482496c13d927d270708241c3538188de1dd29bfcc61163a2ff4067931706c203847df537da3d24d0a43fc87f111d4dee077810aa6f34c941d153778c0e03bc91253758bc64d129b9c871111a14829b8c8950a391dae0aa8153058e14a43b5533b83364cea9b7c7f50c414db60d481ab00514cee1af933aa6d7055c0c2484d835e07ba3cdc79b10994da62ff879ca6cf22e43105365909e0e8a9b1c75504524d8629093518c1203b44468893248217fc45f925b26a2042a47ec1a70d9223f29afc7370e7a1c7a9aec79111691a263448746a6b70fdc9acc60f086d4d5e36a83530c87190c3a353558c1e0afa9a9c22d24f54d461518620a69f013c8fa534d8b5e4d2e41f87cca6931b641aa53478f96092a9a2c0ed0c12489233ec35f0cf94d0e076810aa6831d3c28e533f84f6496a99ec19b26771b1419f53398ba20a42424c84911254cde13e833ea66b218c44f533390ea122a27fc75909fd4cc6045810ca62f4c5c1bc8d231a3e4c5c1ac836b18c233f49678cb2a65f08a4045932d8a424ac40c25317a62e347a995c4650e314c5e58e8bfd04424c5c5fe836d18c232cc67e9329819e4c82993c2130ee94c963ea883aa647022c08791e90a414c86076827d02164c7e92d92410f294c7610b8194a6371b241fb84c0a63303e421c531797fa348c6308b1d1966347c11080cf01da18243a685e524494c5627192e4a6271b6c26752e58446033c95b92e5112607f42ff810aa6230ebc987c67f02c2122a33ec6c503360df4271874f0446141c446888f103a1edc45b833f067a074c0ea86fd0df63e3c05185c30c5a045c06885ed115e3e0c40087c505120b1c33e860d0f914c3629a82daa617012406e530983721332478c6fd0f7f1efc478530785523e6a982c1a70d920cfa963c1d5258e042a22ec45d24554c0e0d384c0a603059c19152ff8e9e137c2f492bea46748cc0ea52fd82b2061297dc4fd0a454be60d784cca5ef16741e752f5833a1374979c6c309814bc6154824f25df48542f852e584464b92976c22b028e07aa96ad2d50c414ba63a692e9256d4b3e36288f90c1209f445c9241103a4b3c15f51e38d8a1bf48f188e524820afa312c1b90db6133230fc6250e4e187a975c2230a394ba64478893116e22fc973c6fd0e561882969c8950a4113fe27f92d2a5cb4adc91e81d4a5c722543fe52e18bfe043296fc19b03a94b7605a80e2a5b7075496cd23d0a394b5e27d8522a5ab4b3429052d3845e148a968c3af07bd4b3e0fe833ea59b225446152cba45a487690e810ca593043c963c5ff0f754b163bb8836a5871b0c25f52c1882e422a95fc51d257b1bf495dc8b7111d4ae695b92a9a3d2043293ac8b70df949be41c87c0a4d31f2444652578efa2232929c3d107e547ae11480d323d61472928c06900d6086a922c76f0f8148fe8f592b6a463081c44f52258216188490ec79b1189486e2af92a8a4271b0c460520d8e9e481e271851ca40722fc31051e1904a22628cac12f0c8e0b727c7c6fb0ab21bf23b3c55f0ecd3b5e11c8ed69f0f141c7c348ff8716481a47ec4d323c1162611b858891570f6445548fb844648fa47cc74d24ad23de2ac920c91eb15848ee48f38ab2484a474d22724490416110810491cf10748ca48e3884649ba470c03324e918c61c086308fcf143c3f348d9846a49a21d2c38b0749234e1549252919b0e2c92248cb807a4872463c5c924a123062849230912f0e34465488b80763e3a440c235243520be0209202824309040904247846a091a15fc381057d0a1e11c8286851708e4145428d84720a32144c239051110161c7840487730e341dc43bf871a0efa18ac37f0629098611b826084bb08dc12e425f846e097a160c38105810aee1c082ba88030e3c20042bd87020af2126c2350499092611a8248859308ec16443a187160e8222bc39108ad0eee1c683ba877b0e341de43c1871a0f02229c39108a511561c884548983142426044378a1a10da3c9c82f0f25047e417811e904b20bc4124813905e204a3ffc82f0ffd1fce41787f28f6720bc3d9479b905e1e6a103c897040d1ef644b87bc90c7225c431484b912e22023ccc8970f3120b644b884a8f63225c3d8400f905a003a3eac82d0fa91e4641687908f1320b43c4480b905a202a3b7c88b0edd222644588888f1f222c3c7486d911621b23b9c8c10ee522fe46088be90c323044304849918221223fdc8c10ff51fc646087f08c73236431c487591b221d2423c8d9108d22de47488e690ff23a443f485b91d2216a40fc8e9103d1fbe47487ee8f9323d43e4477d91ea1df243ec8f510f921c647a887090bb23d442e481d91ea2072406c8f51019229645b88cc910f22dc4434829916e20a240cc8b710312216469888490a7234c429478d91a61e3240bc8e3102d1f1647087c481f7238407d476191c21d82432c8e110c91cce47d8732914723fc39948a191ee1cca44fc8fd0e65226e47c87328f9323cc3994639918e18e2297c8a10a5d1f1e44f852e8f8b226c29747c3914a14ba3e0c8a30a5d081e3e382068f3b1f1410347938f92081a3bfc7c3040d1df63e08206823f1e7408f40fb8f26) (ReplayFast.packedGroup 6 0x53f419b94fb05121e8c45894f191e63b362388ecc8f470464315839110d21e8c3e3876908ae401c0af80f504b20edc0e194f0a9f714ec2de83910fd247dc436876f0f8e115c24183b729f553f61648805299d53ee1e78ec4a68f533c7c19346a9f3029408c81c9083612dc09f879f0ef6219420194f78a5a1162a7ac0471e7947fe3c791fea9e71744a7354db854a536aa78c7730f3953be435824ea9db18ac08c81c9096e401c22c88650f3d3ab61e78eaca9d752dc404c86d101110c621883cca8af515c22954e9854a092aa73c341052d53960e39006a9c71b3c26354e18ba217f2a6fc5d10bf153762ab824aa9b7071c435824aa9b3173c20654d7846a18ac08c81c9200e1e7c3d288650fa2116444584b5096e0a6c7998ef30bae103a9a5d34b049510c62188400a9ab0e4408d80a10ec1100605285c10801534e2bf83d900be0ef2a68d1dd038e233c3d39006a99f170c1519276a99b1b4438d54cb8b024eca215c42b0f8553262bf83d90b5d531e44e87648803107420054c58f5204f2a61d267049d530605e80bf06a94f7634893dca97f22743e654bd8ac652ee01f824ca96f0474a5b54b98ac600fc12547718ee24822a5bc63708b152d6a28889ea96710542e085f0a9630034164480b8592202c3e154af885620eaa56c52b058d52ae0de80e2a9531d843cf54a791921942949c17d07b64a4aa52c0150042037aa51c01b01bd510e0209442a9430054a4fc02101c5477631591dca93b50fc468549b8a6a52662a185fca92f178c91254958d421952a49c2a9049552462e188f2a91f12dc201548d8faa092212dc0d909ba096aa45c57f0b59511637a9444a913093499283a0a90f1ae42dd548588c21332a41c8430f81520641883a2a8ff1db4420547d81921d82a3dc033107620cc3c4883f01220c9c93c54498522512414754718f0e51c23bfc80f0efd51e629d85f4a8ef14c429d85f8a8eb049416f54738f6a060aa34c03f28d20932a38c05f012151be3508b1ca8db00ec0be9400a8d7150c33554698f9a20fca0e54678bbe1f12a32c03f26f20932a31c05f02fa0242a30c0a301ad517e2e187c4a8bb00441d552d390f2122a408d3e325a62042a2dc1190c56115aa2cc45728af1ddc42054558aae4d3444048a99152092aa29c33d24d9514628680f9040d513e3e587d30ec21e9c064813ea89b1dbc3e9544b8b3a01e41334851807605f442854498a76006c13354478b9e48aaa22c55d0496485412d54438136510600d80dca87f1f54126543d814a1f4c3c780d8877315fc1dc543b891a50e603783cea86f499c12547b190221ec40c154358fa222943285433825e191c16f54318b9e17d2a17c047075550b62b483ed0fc150ae09e92a10ca950a62b89264a84f028c06c542581660a3a428c13d10a22202a11c3d90afe0efe02f83bea84300ec09e941f90a20932a0ec3d50afe49e2a0dc591079d50664528654a82f092ca0ac655282722943e854118c5a1952a07c6090c4150361be86c50f910e7e01f8771073d190e3228642a8171b1437e54098076091aa03c6730d4550163bb852e90ef19cc0ac848a90c3347c37b472781de21dc4388861111a10e439393f4a80700c42b09401812222a412653ff8ce605643a9822703061eac3d8887111ba122c35583ad0b3e0fca9fec1b90db6132a95dc74f25754fee0cd93f98d8a0cf23f3c2330fcd4fde3a784d50a394dee114937aa7eb08a429043158cfe058418a53f386c209f499e53f189c607529f7c1590ce612229f6c4e511e14fae161864905f923c61af88f0a7d3224444988d7117e1aac396861aa49f204c44c4d7d9afa493c64c53e78446067426b92daa30b0c9c8c253e5903a4cf29f1c32702ae19d418a4d7da49e36742f48d7ca7c34f7c64b84d717bd4f7e26a84e317ad4f760b78494a7b713545b653d9844e06128dbc6730d4d319e0ab815918cd46160ab932c825b3f2c4739185084646da094c12d0252086a9ebc5e70bc6328a616c4df09c2134c61653d5829607a2996c753044e4cb29e9c1ad04354f460d68354a6d7022c9b553cf8eaa179436184d50df94f361169280a72705849c9530584fa4c129e5c2e7269d4f2605993c6a5af4b5c1d053c78ba20a4a981c6c926054f160d69282a787084c9518354a7371b249cd520389ca178c3a68223241a480c95f53c184421d340689374a6cf1f249b3523384421e643de9232a77b03449de53bf81de4ef611093bba41a4ee68f4810aa6ef1d541149376a76f4da408553b58082036a964d2c9039d495e283815924ae14829d9c05d04c14ec60458184a75f175414b53ad8d861bf29d5c04301354ea6076921d11f14e9e18e868b05b94e9609282d6a74722dc3fb52bb8a3a4aec37d53a188be12029cfc27d23c54afe3a792bea73b0e641cb84c8a73709f492d938b067d4e6613e925aa72f06b40f6539583fe04329c9c67f06254e460db84cca71f00740a753338e9a08842f280cf2449217e999885ea71b1efc0ea538b903e1fda9c4c60904ae18c2478c19b0d8a23c40ea52e98bca4ba2901c8930e56480a9c3c05d0b0249129c2c37d103a1df419e815105860c829bfc21309994c5e0cf833ca6130a2c02e92fb8ede1fa296bc5af107e20ca691c04324a200a268fd2bb0a39346e2cc83ce99fb1d6496b4cb385260a3c2eb930898c3))) (q (q (ReplayFast.packedGroup 6 0x18fc1778dd9053653846ef543f896e52da31fc71310ca1dec1bd84651be212dc45794b70b9237841a08dde84b7029420d8e710a2614442a885c1292237c4235863f1bd2117c01c9209002a20c441d88350ef61e444588403287e096c6f382a91bb2514e2ba9452a92317041c788af0ef620c4471948f88ee37a2a29c2ef23e9513e320812505d60b7212dc0a504b550fe37a82ab2965507e35188d711354f96032858b07794f6e3158ead200d4d5611387530a3a4cf678686aaa5ef0564113874f25661472932c22703061eb4924c8910a413c1e34a84b29df310542e088690eee214c41b840300060e9277ac05d0ec11db63b688369ddf34345fa84d71a15121e20b9208886b0a8ca484433a98a20ea208c5110a2a02fc2eb841081ef121c2428435086648c2079c0f301ee1d82775c57524c93b36a0f81389d8f144c288851507920f2c29d801b08211dc601f87709d7f372c38c4eb588424822757c6690e393ab69508656859f0c8419182cf04ca1532033c0671d5a2ee42718bbc9d5b135c26e8bc29d4f03e49aa4dcb809e3e9a6d6c3eb0cf5369613483229a97088c479851c96cb0464315924491eb1d5495b88f3a59a188a3b4c78d0ed1212e1cc92488fb315c43d1c2ed269d1cce28885150b9e102237fc5130a2a0f4c1ed83d51b46372c33dc06f079518d63a786fe876f1b6c0dc8354876b18d436282c88753137c3538f0d0a390c5603c92f684b30dc4941406796ca4f6c5b3405191e653d4315802b046a158412c83b729b60c54161806700a20a6c44587cb0fa61f447c188650f4e229422c90070cae19540df81c90e961b0c37e88ef11ca212c40e94530981019e023802b29de07242388f3680a300ac12c94f50ac20edca6d82350c56011c1c88051111623643e587d30fa221943d388a508b2115c80386570caa14240ac81c3037e07243a586c30ce61bf447588ef10ea212c24584c1014a1dbc031820708e236f2028c31500560964a7a8561076e536c033862b075201340238051002619ec1da87a7200e1ccc14b834108e23aa21dac5610fa6233c32b86df0bfa36b4a738f10862b00ac12c94f50ac20edc033862b0752011c009831505520a6c1da867b8552158431581c929ae04fc2fe87a70dbe233c32b43b58cf61ccc14b83310592200446486570dbe17f41da431580561584a6d82350c56011c44588d90f961f4c3e89201100221943d388a508b2115c80386570caa14240ac81c3037e0724361874b0ce619ec16482c706fa0c9c0c287ab101a2074438877d0f920c5499e848b056a16143b9c06504bd19ee2388ef8876f0964a7a856100ce18ac1d4804700a200ac00983b7055217e475c43b784961f2c4328459096a103c75784b708e23ad212cc051008e0962033c04700a2019c12cc1191d61019ea7a87730c560e9c023805300a200ac00880671d423abc11a8561014a0edc3e58258876f14ec2de839110ca1f143b0845709060edc7564259849e092c75c829b0ba23a92033c04700a63b24a7a8067047616f4315802b07221584a6d8259049e53bca6187cb0fa2070c40088650f8a229416482c708b2115c32b86550d92058419385090dd2061433d93e50f550966a7a856100ce08ec2de862b00560e4412c888b11b21f2c3e987d1100221943e287a7114a0b1c22b90070cae195419387a303861d2c2bf87d884b300aca7a804700260a6c12c94d7076b11c47a44259808e1744776406791ea23cc2b08053008e019c12c87730a7616f431583a7005600441c8886f0f86115c24183cf0f460edc1da83b1049a513c6a5861108811e8e1d380110a76120c1e78773008e00ac79094f90f4523d601588f30ac250fa479c053008e3b22457c0a50836523a12cc23504723b442e88ebc80cf1dcc02380530056019c11a825880cf15642de862b072222bc03387c4915f00ac3b9804700a61f2c0af82599d8e53e4766415f8552222a033c06700561564a6887730a7618ac1d3804700a600441c8886508b2115c24183cf02be09643b083b71e4253b43d1c4711e4d09660528ec71dea3c1c7758f2129de0d041d880c91a5d057e284877b06fa488436481a71046212c0af8761014a3b1c26081c929dd057e0af83b71d8a3c84a778401038603dc103406780561564a6885bd0c560e4411c82a304b2019c3e24259854608e42de87cb11160962033c0a304723e0c93b806705111dce2de862b074e011c0298051005600441c885cf0bae1e8c16187731d423b4475e81190ab20a8c11c80a329a253ec93b828904b2019c3e2425980a6011c45794f080cf0e44432876108b2115c0af80f504b20edc910881f00cd1dce3d182c30056014402385d70b9e16f43158391046a15843b98dad0232046c3e587d11b4e369475c8ea51f061f1445282a911ea234c93b86570caa1834362874b0ce2228440f833c8f47011c02887a30ee6047408c8ea68ee71584008802b008e0e9c31585cf0bae36b43e888a50caa195c3a587cf116208d42de83910f961f14432853b08b2115c28484830d860f3c75f82a911e619ec399c4711ddd19ee33d82350146234c3b083810c1a057c07a8259076e1dcc3994ebf9de63ca405183b70ec136b6127824b1b570a6c77947a3802200ac0288053008e0e9c2eb85cf0b7a18ac6d68ea11b563b4475e8ebf0232156415182390146) (ReplayFast.packedGroup 6 0x4722713c58104bd38961ed83d7233d388e79c83d51e45387e32182dc92c3135c28e495f92be25842a64e19910a21a270bc6110a99384e07693b9256d384605982969c1f08b41c34e0d833a380a703c22303a5381611493f69c07088c0ea40d781de03cc3c580d69bf71d4c8db4df980764f6a1fcc38d107a1f141fc94d29bcf18b41634d718ea6089c9b993ee984b0f549574c238a26144427084d71ae1305e28785130a22305c61184d31849378e26a8bb69baf07244354dd5823250826e9c6410cd521ae01d886b049937260f1928e9b8f15b493187132931370e3a993e69b7f0d04a1248af896e53dc4574db789ba30926d6c02f28c5368e2ab8851001651b26cbc03b29b5362638985f69a5b078c9854c978076093247fc4791bdd22d60e586f327b51e463c187a08dff00ec09e46eda4021e022f9c03100ba500223ec56f0fc100ae23a802a882308a491f404f84721544a2f402b8e821cec23e8def1d7e37bc23e802b0822013c6e98dd50dde372c6eb404f84321d1413483230e76083c3768535070e013c17685f28ddb1cec107934f0dcb0bb41c344119bde013c23e802b1ce21cec3a28fa70d7a10447408e370d4209a471b82190e8a0c8c7068d2d060638b4337c12505ce4c349e544118e761d140278fa70d7a39c410c841105da4d3c2a785350aee09a413883230be637546eb8dc91b86368c20f86ff0b0201744668dc70d4251ec69645f38e8208540f1837b261617cc01082db06ad17b66cb8c3688fb37bc3ec84118e76083c1c342f3823a18dc405402b80561ccc6f7847d1bfe22d4015847508f239c42a8841105e617b47118e170716119c71088e3106e20cc452883f0cde18ac327466f882239c43729279283a0f4c7638e188c9f1bbc32745ed88f239c423385ed0cde11ec726466f9ce211e423385ed0dca1544337862708f639fc31b87631c620cc409282e705b91b9673885810afe11ec6f1466f8716170c11c866e8bdb170c11c85510bda0e2c6fd8c971cf618ac337d26f11c517b62e182a3047215447238de70bda3922179c4791ce21544208846708f60bcc70b8e471bce392472682390546170c2f6c391084a1bbc315920e85e71a5420883f50cde0bcc71386a11c250bce21180390546380c2f682f28cdf143c28983d307aa0f6c76384b3032236da2f6c5c30546028c21180390aa2143c28285110a2a23fc6d683a10dda1b943378831107620d47c187911162533c144942728c217b41be84dd09c603b430b8d89266a4d62179c6951d0236fc1798df89c070a8c211803908ce1a546fd8e7b1b7e18ac6d64dfb871610d490288e29bf3170c34a855111fe36b436f862724d536b62e182390aa20e2c1d08831106a1f1445885a10bd922d67388df9116a15542a98dfb1c9522d6738802b1bf211f470184671cfa104471288b51b5a144428a84090b7a14cc23c8e4b007252041c882390f8a18dc9e58e2e9bf711fc7414deb8c56195223ecdfb08fa39d26d6c5130a2a16042bf8dea916b0f4c7638e5707aa11e4725447d9bde383c0158dfb0822381473888b5084a108c736847d1c8922d62e180370aae143c2888e070fa61f3c3c788391162509c6d685f1037a391436f85031169365e6cb84d71b3922d601b85571cda22d421a847f1cf1383e707802a916b22d43ea94929c1f104470f4e07806e155ca494e0585520a6c7124dfb8e6600aa6fac125029d37c61ed88cc9bd7395c94f8e0e9bb30f6ca3d402b805611d46f74db38ba20a5a6d6c3a11aff0f6c1ea8e531b5a36ea543d369021911463b084510f8900ae0158dee82bb307c26b8d7e805711e4736802b1ce21d0439d84671c8a0e2c2aa8039084205746d98e5f1cc618ac90488311bd61f1411a823b1bf638a46ec87191cc21bbc5434deb8a2614542c0857f1c0e4a7c7274db39ce215546d98421007222bc427920882bb119c0ae8e669b67119c733415d82ba39726d6c5130a2a36b20aec02b1cf214b47368e45084200e47388555241220c443284b708b2114c0ae800b106e22946f586550aaa482441d87890d4237c40b98db307b602426f8c6a10d2a143c28984b30a1e14446ba93ff176137ae287851100fa064432a86a11aea4cb45d84de78a2614542c0857f1c0a4a7c71f4de38a261454708929f1cb1378609282dc9b7f143c28983d307b612cc0c88dbe9bb315c49e54c978a2614542c0857f1c1a4a7c72a463f84b6146a235c75525a9096e96686208057030c738820f042a11ec6fa8deb03d6106c052825b1bf200ac6ec8c9708d637a42aa80391d6a20c441d879101b2073431f8de6992f37d4061820f042a07ac6f884b70a1e14445eb8c93039a4f7c6f38713192d3766052841b291e2194a488dd90aae00dc6f187d30f1e20e406c9209039a37a46f3846b05ca37c4a1f8de0a923523c43282e91bc250fc2328df0a91f029420d878b0f96378c6ec82ef1bce073406c8039291d378e2ab8ddd806e092a015c47b1bea37ac12d8df91ce200ac4188df504b637e4738838f1bba377e38985fa9bbb15b46f3829f054a377c6ec94b323ea09c40298da911c237a2015c56d1bea37ac20d92012922379c14f82a51bbe3764a5991f504e209a401580531bc636a46ee8de907b601742c082610aaa51ec90454b38ba215b433485f6a92315b4061820f042a07ac6f58df50e26)) (q (ReplayFast.packedGroup 6 0x380e1118e02ab0708f41288028ab030dc41aa52d58eaa4b52876cfc521da0a6c844557f9fd245a414f9104aafb005c01180e2a5ab179c96a557ba9de16a447955798b52188a703c19d09ae381a6fcc561039237e2abbc2530bf15536339954c873f158c1cf55758cd21c74ab9c47505fd55c6a7692cda59a187a15ec27d057955be1eb8fd8aadb0c0c19d556b82960bfaa98c22708d51ee643a87b8aa4b198c35e54558b025152167d525059d47fe14d91fea5074a5ca98928283a7074c37e556990b6223a8f0ce6123c24ceaab3c417227549a63399268aacb1d4c9918dfaa30f13d438c4fcb84525592473c4e5168104b67e5812d11ce10942109186aacb034427092daaac701941305561829607c2903c74b240d21c604585a90ce60564438555f916e1bdaa30d4610a394cf63a98673267955768c891a307ae3cf2aadc1452509551e165954706a50f0603283c0aab3010404d48a991520242aabc20b0645380e0cd8e029a3f138c68f484990920f7a9b4c37d26d15216a4284ceaaab178c95f55538c820b6aaa8c02105b9553e2ca83c885ab05b416a551f8aca547aaa6c6751a5146a627284dd1ae9464e2d48f4723520f5c8c9526b8c8249aaaa5c0b1015e086aaa4c5d3052506ae05d821a835308ac0a2928903da025c04a81a9035600a411e824305e948861619220aa8f084419055458e96550e26f851ca6d3141c9b48960a4d349a42904d0b89be1354685554189ae06747c3553f87324ff4552553d864e329296cc4e325b23ce2a9dd3150d5154e62e98290aa6f17942f38d10aa6b24741938908aa6714f42a18614a4c70d449318352aa6306d4149552f90460cf2a96c13303a154ae024814eaa53172c2fb5527835a0dbc1658352aa4b08fc121831eaa47174c0905521832e133aa8fc58d0b7554762e585f89c2f184c70b44bd897a10da169c2d306a54ac69588180a33b006401280e293cb0e641ca89cf27ba26da4edc2430732191c2a649439286251c2a6472593ca279c2a646ad93ae276c2a646a98d5a1c943544f219e4246741ed917aaa371d3c26f85189c07380c28d47bf844e055c959443981f2058421c41d38f7e074a68fcd1f281510e61d7867f0871116e22d84b2a26f450489b83d5225d546608c886a88b7116c9ee52f989f24be23b4c76901b151cea3986a6aa2f0d04148551581a6033c5f455138ea61482a88c0d117a1543e58e9185189d4ace959851aaa1b440c1ed90f0864b05bc192550b88c2133a31ac21f0e96138c68f8634aa13058424455078e2e1f9aa82cc9b064e31a294cd2990a39380e91e8e02aa070da416f82faaa033f9c3508feaa9ff3a547f383db1f9953f639c87430d79217e1b6837705b910e642f8438a9f738b485050f7a1ee0f548784e299c524642716ce2d211553e61658258a9ef035427094f0a9eb055c189408f811e1d963c18764a9e3088c96fc35b25bd20463a98227102153be3aa8520a9db1d5428c54e5a53e0fcaa6ecec921160f6c85054db8afe5152a6bc03f2411001e0038170a9a319d419386aaa2971bd4378914aa98b1b843e443c18b160f02a61c11908ad1ed60c287b50d4d52ce0b78322a93f007404d482d905a230aa4ccf3b238e0f648d0549587ae43ea8d5cf4b232e0f5c8d55461a3d2041a3b9c58b0ee547fe01b91ff28c14e360ce938d275906360c68402a92712cc2308494a9232c7455e83271621523e58e8cf5064e2e62a3dd0af1da20f6c84853f781624fdaa34c0470135518e0358494a48f1d4c99e48c58bca179c6aa47f38fe62312049d24701251f5e20f8f6e8b5b19d43eb8f2285030a042d652d19d924b44845545f80ee12441e754518cea055c91854418ea650061138520a7f70044a2047e98f0e1fa29fbc1db01b54d6e024935aa59f004c96752d187ae4252438c3af25a2122c422c871108921264248520a7e300bc76153e781e623229efcc630bc631529e6c12505b54dce0f380e0a6d71404070518187b20f6c8c053698d9249a29adc1e3293e053a9accd7118b14cf699e85208fb71e343ed53358cea1aaa996d24711994c8e7868520a637186c355931591ae22f2986c0b301bd4b76a54813ea59f006c04d529380de0f3293fc62d022e0b2293cc13f001a0362937c1171bcd498e05d8292a4af2b3c576835f15f91d9e1c5876685e70e44179523f8aaa4a4a907c22724ad483611293229daf0a8c76b42d58a920b52902c5532929193e2ac864e9f4f1554a344f3984464fc2791c22526d53b1e1ae92ce9c631634718496184462582709c2291c25383626b8e0c9b1315b46c444878072121a612c5551849057e11a815e9d7f00d4a724eb580723ad2741c38128a13a0607c935a9cff069c98d4e5986c24c52712c5631cb10a26151828882db05b47124e7d8062537273dc35f27f5398e1ba93cc9cc3088c90648e38716238a470c38b11c1231e11c88c6911708d4445402b826600aa72fc75b24fd396601f83a09caf15fc2c090ca9be315546f84e55809a4b723b8c5630ee10a2605185c30511393e2aa94ba9c9716342c78746862719d41894e49835e132a723c53f0a6e16ea71fc077079538de108820b03d538c62e585650a9938be039821a9c4b098c1914e239c5e388c71283d92319388e7118f169c5f38bc7118f129c5f38948be4e2d87aa4252714d1a307aa) (ReplayFast.packedGroup 6 0x2bbab2bc0bf0bae0a4ab2ac53d0a6a16eab29c62b282d519e2ac862b28ce5652a38d4710fa51dfe0ab877f29e9594611080d12689584e0cd835f03a94e3626e938c90ff1d74b09451f8446135c28f887f097d1a262898688ac9f190c16f54978e9a525aa74c19b067550ae315811928550d0e24983d083ef0d0c16f410f8ac253a2084c10903ee043ab26c37f02ae1e4a2f0c64d0bc21bdab25c21106a5130626983f70a3a21fc26056498bca5702169c6d505a51fce3688796855b0ab43f9861ca59b4b3495b53a38bca1b1413e86f92746496ab00c75d1c1d4dc63aa937083df06bc97c84f903da58040f741ab851e02dc0d556478c1223ce3aa88f32bb14d863aa9360a6530884994495b89fa1f9a4acc95b12b200a2b22c26b278957ce08e95f2ac87155c12452c1a5824262b20d18d0846471a7fccff50d423fe2b1fc5cf081d58f62d885b50a99001e003821aaacf3eccab3912eac773dec14c8fa0ac730aac7b556378ab615542af91d4a163155485856358846428a9ebd3d7193e17a46d056338a8e14e42fa56318a7614cc2dd562f8d0e0c82166c2cd063943d69b681e89edb3db487a909105363f4ab16c0532c5715dc1d554c7a98e097ab14c035038e036221cc60f087117c62e185f0858f160418185af114e4804400826100160b1ab13d35d284d589609e87910121491611b9244a54b121c9529594a93b1584a4e9594ac4715942fb56218c561162b0fc4e304464aeab0ec1af045e13cc0f6561b81da4eda96dc22325b558662c883c8836706dc0d955fb808257eab0bc2e906a55856369960b0999499ea04803b022e499ab09c231070d582e1cb856d2c1506ce0d98028a67f490499f44cf842610f426745ad864e16b29bfc44108861d0c10b8494a6271104221873f26fd1b5e0dc93128da71b4c36b854cac2315843799594ac1f157c75a55fd8abe57f2b06c04b01b5582e2e7854c909f00e41ff884f074121b643688cea8770faca1d40ad8a1a142405685c9080916ae29585aaac1302d4905560787d6581602181910135580e1539254ac0302d402480deabff02d406f4767877220f43b343ff8a1a14241ff55fd87464b14229c62b0a12142c2294e198a12142c31584e71c32114a273c5090a0e139aafdc0b500510e96284850b0c5657ec1d244e78dde139aafdd2c508a557e605780b508890ee6286850b07710ffe05283feabef072427444558a12142c08c845491070ffc3bd8882abeb3e0c055828b033e1d82af9c637058d57c62e084029bb3160402e88311bb248049d955ef80a615dc8fa4c61a9de318424545eb8de215642f544f189e21f9aaf6c6870e8d57a603c95e8abd71a1435e5495802e008c06f407180e2099a879c3db292943be87790f307b23b9aa88c0d32a2157a62ce83cca75f0d249d754178ac2505a31ec21f04422b0a31dc63d0c761d1aaf3c22106c2033c0ea55e58aca16eaaf1c6830d021532af0c72b0df1577e3ae95daabbb19cc35555db86ea383a9d8c225276154963ad9524abb31d549fa55d78ea24fd4448889311ae22fc351872d0c4557561778eeaaba70dbc9e8554f8792553cae8c5990e8d573e72585baaa7716a4a9d9578ab9b1824abc53158b52182498a9406ab97182416087f52af1572630486210fea0b02abcc7512af140d681a90449d9b00ec76655c784ee0652ae2c6090f91570e0a381ec937f26fc4e18028a8f314c4a3c50878542421a98ad3150c4501ce1e483cf00e61112ae0c22106c2033c9c655bf8b9a17daadec6610d7956ee28085c6aaf71d44abd55b98a0256de33485c68283158c6ea413b8282001409d544da89a091a6a5c7551a9540d681683d5206956d66c88d9d09ba30ba8eec55923b956762b1959cab13176cac455818da25602935c2e924d553d619394f4a633183c98c54b38062220297cc6cf25f14f1634894b286e70dcc9e244518722114207bc50d01ed035e04f80d687f315fc1fc480b8476202a1d4c74b07511dae0ab876aa8c701bca315585ab0a53baad9cd5f1ab2135c60755b18e2e1c4417f55afa2863ecc211912eab1f0aa482f54ed8ea61472958c22725614c1e7d990e1053641ea6bcc4211f6505760ae8d78a1db3da48764f97a60e53b47f4829b21453db67b682a90546418a7b6cf97053a3dba7b4cf691ed94186857958f1fe93da615582a1054e3da27b6d0611eda0a747ca50618552418269ecc8b1a7a0d6c60f55ad8b1a1852ad5c59508764a4a41ac4e7110a20d27eec4131fb956a614d90e8a913158c01f9488ab4f00f401f8ffea54f157c01e92a70cb153b6983910484b71d5412d94ec9a53055c0ac8d288c7f1d5431f5307ab4e0a7498355a79ee60a8c83355a5a0fe3eec14d90e2a0c30a8c1559060ab23564415182a91d794ace11392b29d273a4c1ea8e9aab4711d438e55a18ade5472922c06524894de6a5c8563007e4de2858c55f2161567e2ab91d4ab3b156c2aa90aeab37155c2ae8563232d3abe1bb8eaeab3300cc90d55978c5a195aacac62b0cad54368978f0107b64502776d50d1dd9564e784916707b64552ac8ce8b053a3a1aac7c29b221536ae74e8dab1da148662ae803124320932466d09121ea0a648ad4093919a00cc049558d807a486a328c62b0ca13aae01d8eaaab17157412655898ab64932ac3c05f00ba432aac2c75511e5)))) (q (q (q (ReplayFast.packedGroup 6 0xe0436195c48dbb0ed44ba83b50c9218d41ac80250a8a0d7c1c3829313761b0610483548b0f145c2a485450d824e74b4786dd128e192435f858706b21cfc39a85490a6e151429f897503821c943a78649044e147444888d7131e1a9c4c6817d1b7a5adc135964a931f19cc33a89e4931b089c28e889111ae0e541cb86a702ee0e1c7c3820d089227323b1c395073219cc33a96908d831cfc35f873d0e9e141c1ca83970732065c1088213092a112436084e3127e267c4bc898f131a089c1c0860f82b219cc30746c184121cd435f86490b0e0d641c343b58c9200942a286c1076a0bbc17482930c6a5b94390c34f2dce0d42360c74f0a2e141c1ca83970732138cb44893f133e1b5c9ce84c7044e261c0cb821104261cf435f873f06fa112424a898d131e056433989790c1f183ca5a43b58e9e00942a2839707320a4c31a83610e425b9449f85db0dae089c4c8851d0d860ed231ac393072e0e642c386bf0d8a1b0c36084c714b22a844c8896306d218d409a915722c245b477c845885e70b24324847302660bcc6f2967709aa1d3c5029671035a2964b4e835d27462a7a179c1330e9e0bcc28c96770e9e223c45b9671035a5b7c2f296dd0df60d745304583835a59c2179d6770266152429b80250a8a14fc00c894313a6089c36192bb06b2037c0f842c98c9211cc179967702960b243b18de520520bbc2c14de5acee13544e94763acee00942a2876309aa28141ba9671035a296413e82932019262e54993dd14891d8e1ba9028859359dc3a78649004a1514164835d052659c40d68a5912aa1b0c26a82272026147415083b5aabe223a164c3b52cee00942a283970732274c26a904b207e405c31b82c90526404a1dad6770c9249ac1da85838e9e152429b8545072614fc1cb894313a6089c36184d50a3a40c481f9001111e1dc445b84150ded0ed6b3b8537004a15141ae82932ce206b42fb8a5909aa1c82179c6490a2e0e6423d82f306b20b942c1968f2096405c08e85870d8653ac1da4587ac3e4aec113893e8b071d3c1ca839707324e7426382110e7a1afc24a83212c3e263c4c1893f133e05643398327044e51ca179c74f0a2e0e541cb839905e6408c8108de5204e40a42719689127e4e742638227032e0844109873d0d7e1cfc24a8449131e03dc4c642f38e9e192428b8393072e5ba4b479031207e1d8c19882f3127e264411386c30a3a223c45b86f7082a262a179c39520720e5c81f839320620e64825874f0c92141c11183610a3a223444788b705e61bdc36189d285e737cc37385c10ab610543b8900105d2405c11d82f30b06161c3e447638726145cb4790310e9e192401285452dd625544c38a59044e06744b0888f052e1edc45b901303a21d8cb6f56ebadca0e5c28b968f207e0e4c818874f0c9200942a2835f127e267c11394ed052e223c80988b706665b7c80b841524d61dc480056e9872e0e649ce84c72dcf082439a8386adcb0d841ae8986a6e34dc446156e38c6e0b22b70c60108815b7e37b96dd8d8a1b0c52c56db87022822b6cc60914115b5e07689faadab13f44cf56d382920bd2b68c98b0a022a22b29c0372ca55b3e0688e12a4270fdc90956cd81da4ccab65c38113d92016343831e8593047419982c9100a49b2243c77b1062121ab64c00f10b21012a46d48d11a15b16b6289ecad8f1d3caa056c581da2462b61c08b124d592e165831f063a1cf4b2556c19bb237c2b5fc60913f54cb69968090aac7162cab156bd8d7a5aee39e871aad73293c9ee8a9aad3b134427184d52d3927364e680f913555ade1bf838113e14b5630492d4a9c713d4a7156b581da5ace114810aad6308a49dcd3b90a395abe1ae939ead5b08a431f46fd89a21bf2b55d19d245d5a3eb44968f13455aa627b9676ad4f17fc449851cad4b0e5c1cc819d0336274c36b89baad47258c36b8954a71b28e4516874d0bca0d849c65649954e2aac54e874d2c915a8652393dd15295a7e2f2940aa33f24cc49185a91252007c1c98019072a467c71183af01361274495569d921a59dc496569bad362aa43aa8aacad371d443a98aa6ad331794ad25697845a0de49405695a386462cb49c415235d5a3eb478aaaad23260c9ee898ead1f135c55254e3872e0e64a71568d8c0e11aab45c67d1cc15a26b4484dd09c62a72b44c99509aa2642b43c0250032037ab42c0d12c255a0e0f18480ad030b2c17b567f89e659dab3ec229021a59ee2ff88932bb14c461af940a9e8312dc7a0441181a21042393c3af0e4e4c42b3cc211041607b2390d6790e4242aab3cc299054e4422b3bc1af273959d612c86d105d61c72b39c2cb2c5d4a962af92a4ace308b41ba81ecacdf178c31f5207844e481c92794f4acdb15b42fc566b8e1a1c143a35669864616643489438accf066c270835b01aa4b6a424c7550b522122b32c4e304464afaadec7572b7956762cc86852871566e2e585cd0e8d4f660ab832727b151ae299946a8cbf566cace90910aa2423a32dc65b0cbe1532a66c75b2999598e149828f0baa0d4ab30c5990d0a0f42b20d6411fcd13162628502acbf00f41d0565d8c5a0b22b2dc1c1022a04faa58c33329620a2aa32c56328c9147e0ce851eacb3179c270863eaa2708a4a8942c78c5a0b1a192c6910649515e1188778a847515ca11459d8b3a47bc1335511aa22) (ReplayFast.packedGroup 6 0x4cc1fc857d14b226ec1b0862e876b138c3a781bd0a2e0e4c1cc84810a06183c1ac862f2d4a0ed2317c2230e9e0e5c1cc92ff01aa1afca9092d88c1f138c3a782230a3a224c45f888f116e1edc30789f514c223e44dd460f86be584c98885db22a5146610081a10106138c3a782230a3a223440e8397073214644fd8a7d0dae294c9f989ca8c1703b449645a786d2169a2c3c4e30e9e088c28e888f0f6e22443d68395073215f452c858703064bdc0ab898a8b0f0da41938a450596592c13482f68afb0d7c94d4519833a138c3a782230a3a223c45b87b70a320d849e795e712651466271874f033a0ed21fcc74f09c60674111851d111e1edc7038361076b2444179c2230a3a226428389ab070203b47c3964d02b22792164c9ab070218244c7889e8403068404181c1004e007c012801912b2138c3a782230a3a223c3db81bd0a2e0e4c1cb839912125a1406889550dae258c281819d2a5a1202041c1a10e9e0704013801f004a0e4c00c8399010624fc0a5848109a213dc4ac89630d8608044ae8519111a2174740894e840325a428385490a6e151429f8395072e253c1c082010932257c484867304521474164888c8403253c1c089690a2e141c1ca8397073212cc9ee851912a6223444986750bfe1f24300844901ce2424114810b01a6251a041c1a10e9e07042838393072a0e5c1cc82270106267c0a5848109a213dc28e8a851542223442e820115320bcc54783b508922ab4300966e876b0e541cc93dd1496055c1bf80e7041a085c3be8495034e1cdc532836f070d0bce7408a188403089c3a7851d111a0564100872f0cfe292c1138507143224d4076877d034e29941b785a68403145c24184b30e9e147444888750d8622342838395072e12242268201151e28641c082c9adc21f22100c3d307ee0e4c1cb91b5207a56348c1408381061eb44489440810706840e082010105097ea6988768403089c0e08201121a25e44ba9361133108060a5837505fe576c39b8375045a009400c826901be0c8c10893d48107089c041832713e22924a9a9361136d020e113874f0a0e0e241c983950732097c24084d10a3a224444688d7010621f49ec8185130624140a881fb040205640a984f7148628fc52284950d864bcc961866d0f920fec16486a70d5615f422b864d2809097e099814b0306055c4c14083844e1d3c283838907260e6440780830592097c0ab867529ea53449f181830d4e08ec08b85530b020174099802f200e12043cf84d1240220043e2851d1c4e0ed4446860b2819097e3a78083059221d4113838907260e644c1890502961204268851d147e223c42d825f023200bc09f879f0f4a1e9c4328837119e115c43b8dfb2bba15fc612864d28ce0fe421342c98c5e192c353425fa5ee290c24c81a5947a022c48e4083901e21d41138393072a0e649f780830306055c4c18a4302961264817903707ae28f2041c2270e9e141c1c48393073204cc017848109a21474446889904be045409f879f10020bcc16481a7034a0ed44828a430ec212640418a3c876b19d4a7a965d0d4d0bce1c4839707321b5c27b89871206260c0d18ef527c5097e43e84d1005e0e5c1cc92c305921b5c27b89870ec6260ca0686ab29ea59349f182b90afa045c02c825f027e1e9c3ef42c987260e541cc8a93148a1264a688a7107b20f6c8bf41a1838225b455a82270ea60bcc268851d112222343d68875101e235c2c389a32da213dc55283b51346052c0d38a6906de068454d93ef0592293c2d3c2cb05f10b263078753044e0c9c9ec94d10592060c017855327b506860d381a10ea60e241c98395072e0e649ee8499149e29e419394f527b253442d385a3059218b440583d907b60fec8bd4587872e0e642c3819d03362a9436b8a688b0f25b41138ab50ea60bcc268851d111a0ed64b6860f044e141c51083810c690bce4b6860f156a1d4c11389070382145c283838907260e541cc84810266052c4d194411122223c3d688750f6e0bcc1da81d10b0e060c0c08327005a293c51093dd07022a6c259954127de0f4c07880ed01ea113c047460f872a0e640ac81572d71161e1798395072e0e64552953f273a131c534821104261cf435f873f06fa12542248a9b1522183c51043b5876a268a179c197033a4e7455241c183822ad43a982f3029611cc2c393f51279161e44985ff06ea59c4aed81f10426458c0618a9126f624f2179c1c1156a25b432489a308e61d4c1138507072a0e64510838105e623741648327149e4f7454d81590b0e2234354954101da24f2354c381154a4e740cb8635927a03b43be45878ea6089c28e83b589c22a22179c753044e0e541cb8399112a2584552939d098e4c4c0cb82110e7a2a44741849502b22a6a164c753072a0e643538dfb0cea5ae20e0c2c905e611cc1da8517072e0e642c384c72d1e0e641cb84c7076a1d3c32485070c6a0d6436e8737038225a44b1893f129e259c361896106be0e04304888d0f9219cc33a8a5512a507061ac8399072e131c3a785070a9214dc2a2853f044e1474446898d06be070439282270a3a224446b8737148237ec35486a70cea29545218a49093216a451e4a55872a0e649ee954714ad290639b832702ee29044fa954713e1290639b83811f0e039c07c916314aa551c520498d933e25e44c889990ec6)) (q (ReplayFast.packedGroup 6 0x5642858395072e018c09994411ae2224444681a10f5a21d443e819d09ae23ec94c818110ee0d643ad92810412083423a871d2cea1afc39f88c10892169caa080f7020624a22d3c37d070227d2031c2270cd2056428583930732120426894ed00c60686448880f111a24340d085a70efa03b44bc45a7832e069c4c3825929f20b0ca7a898283430e044bc4063844e0e4c334839909021344a76889110ea4fbc227844d11321d4c0ac850b033a018caa0964d06fa0e044fa85a713e1018e11383930cd20e6424084d129da224443a88770ea61b7c31a8901124e018ca9a85a71222599c490406380c6089c0ac867307120684ab2933d026e154c30793e70cad18d611394ed112221d443b8063112617fc3a986df2dae03bc06888fb0c6a5594307933c8c6b05f4084460f8aa651fc44b420182b2161c04194e3004e0064b65814f12fa28b41008a310ea65b14aa0420181060e4c1cc84fb0902127c3248a2913da080451a4587ad2e020a2c1c49f12ae146600f839300320e5404d8e471c4512ee06789428593026c71142018ea24c520d0c39307321d4c1139473030619243d6848111221344a764107843e08944864083810628e404189b30726152429b80830cd60e6400c8107004e0b240a7848109a200942a28293034247d41cb84bb06f61b5c2fb858312a2080428c8b1c8b07020c2f28a348a335b2c4f68a3512fa28b4304821f0a121b0c9d6938d11ca23b406187c9117e569434d861c897714dc0418019059200942a28293034247d42fb919d21d90b2601285450526020c0d096a9045a0b241c3925d0e921cd49e889b313da28b45138a31146a09f426a86090bca478a164c5370106152433584bb059228ac1c98397245d0b2629b82c889770e4c1cc81e72d050ebe1139544859315142fe41a1804a15141ac829313660d741b08a2712fa4f4439a8e0e820f06840418537004a15141c98019072e17f4071810683835a3c2a485370a8a14fc356892f2c9226520d0c0830a6e00648fa8147094e391c0d0801f0a7e515c1338278834314dc04185450bfa00941c983972416041e9178a2a8107020c25181a10106129c0838149004a151411883af0a320e1c0e087350e720a4c25d96a92ba65b743a7850727ea22344498895103a22fc16485831422298454f81a706ba4cda2c1d3610bca28642c3861e8593152429b85450a7e1c9416489e2897700942a282930e9e141c1ca8397073212ec9fa86d727860d54446888f11265a3c4c68449032e4a343db85ff00fa579c4e6810c8a330ebc1ba8369097712ec4cc8a1114c2278c13e91e089771d3c28385490a6e151429f94ef111e224c44a88b7117e12ec39289bb0d8a0b2225dc74f0bca23e44bc89f509c64c421d7c229038324d4491969d126624442d485e52ae1068608381a1045224f20d0c083094e29e455a810714422ac4304957a820f020c2538aa9020e29cc0d0899515561d2c1c98395154e391c5048e2300fa24bc11083f9259506862d48aa6820f2aa455596a9153a0ebc3a58a7f03822a9a041c0830342041c4ca84bb2d522a7225dc083020e2a9c041810715520ebc555874b038229fa1d7c395073219cc33a96a083831b0c28485e32db25b6c3e488b9281e2822083c49f0342007c1c98019072a391c04d81071c462622083c3af003e006404d84970382391c1008393072a0e64b3f814b09fa120408384bb044a24cc491892d2326136449344bb87260e547118956875f125c0e081a104020e4c1cc96d512d2267c49a814b044a041c24042018e9a1d2c5564107acfe0ebc1ca83970c6a084c083860108922a3430489fe820f59fc10085830c1e192408384bb0a32507c35489330b52248a354c0ed0b0f28442d489f6897724d40768a18820f59fc1008635032e160c30784bb0d5207c4061851912d229dc54c893502b2022c3be8795020d146600f80190136391c2a485370a8a14fc1cb867312be24ac54b8a6f0b0e1462354c5370a8a0e4c1cb81db0bee48bc542867314f518d611780250032037c0f5462f86de4e5a2c1c37d0702160c4fa460f8a16142454942018d7e1b1436196dd2a4e0804538892d153e2a8452285ad8b5216b225dd67f075e0e541cb9671032e084c918844312ba056454543af803e006404d8e470a1a0ebc4ab8a7714ea29bc4918a7102b21d2c339860701de089436183b5113e48c443c886327de12ec21b43b5870227da1d7c393072a0e641da8587075e183c31786a9011624cc31a89348d530e4c1ca839912d2259c31ac5a9232612dc8d2462f872a0e6479384b71e49183e4968a9f12c621c455045878a9214dc2a283930a7e0e541cc895f153224ac54b8a93011616a47a09192876b152429b85450a7e0e5c1da83af12be2a644958a970a33022c2d48f30876b0e4c1ca83971e4107060d0839307322ad44d1814b09fa1204324849f092e29e454d8ab10ce61d442d486a311b622fc9168a20834306f40e081a11511070604181c1076a29fa1fcc0ed14110ed60e08497150a29ec4e5874b0a1619cc4fd838124ba0da452986c527e6207c45096bf150508061cb83992d4507060de81a18a6e15141c983970bfa5aaa041c393072e0e6428b81c10342020c0de8201076a1b5c281848102660fe42c38aa0876b146410081a101060704271874f0446147444787b7076a) (ReplayFast.packedGroup 6 0xe640a786d709f614640e04025804a152429b85450a7e250c01289671212253c100895526523b1c49f969712d90806012896700c624244a780ed0c121d7427d851912da4ccc49f41a58952018a012c3b50049053e2a485370a8a14fc52e892f14121ab455393291d8e2654b4b8aaa804f18241004025829e0e541cc85a7034a4f74013802514a2248c4fb8a6f09760894076850b02b22a1a012c027072a0e640d28301004a053c2a28297003e00640b9809b00c60e241c9839705921ae413682730b0e3b6478c8f131e2a3b9c7618f1f046e01942c582610c5617242b0842a8b0f0e542c38f2b1da63b8430595628b0f018c34a83950732157c2c386550a5618ac76d8f251d960194130860ba97e52f22c3c8c911a248043ea94bb1d76558c76242c9872a0e4c00f801902e60b2215dd5911b55022640b87cc804f009c48a808b13ed009e044801f003205cc04d8027011600940a78545052e248415d827d1221160e39f871c857709b41c9839521e643ba0bfc3db21f5009e044825702f205fc1ca8399034a4f740a785a714a2248c53780ed0a1612ec10387fd004e007c0128019057609f44df44bb834e066c53896a91311022603181a50d0e053c00f801902e6026c2a48027100a0b74044808b13ee12ec13c82e90eba1af225dc59f14ea591c1fcc4a114e502260a78063034a20140be8301004a151414b89211246245404489110a92009c16e8537072a0e6413e83f90976403c87c944f27960b8c87f906521ce0d74a4e44bb80c61a54ab187dd10320caa1fcc393072a161a0d2c025029e151414b801f003205cc04d8549004e0e4c29f839505be099c0d284bb1242248c48a891104fa0fe42c183030b0f42ec1eb90bc8b070e4c1ca90dd07ae436a25dc14f034a018c00f853f04ce009c2a482df003205cc04d8025097627b44fb95df011625e406d8583135512ee112814f034a055c031801f0a7e099c013854905be00942a28297003205cc04d84bb0116294451495df1312036c4e1827d019e3e441818f7e8977018c3ae80250a8a0a5c2d383f90976576c513827d136512ee012801901b612ec4c389bb0b07033c74483031d1912ee076827d12ea066c25d8daf150d12ee07683031b622a1a1fccee306063b520d2c01f004a151414b801902e6026c51d81a5123a27c41fc898301b626dc13e80cf1d150fe629b85452d2e293c4db85f7149209f42f28ef2876b129403142f38942018a100c2570581053e1cc83970dae0cc4031875d09f614642c1925d070e5a3c10e8201029e161c179893d097624bc9a0888f122224cc45b8361279d0bce0fe925d01da0fe4510874f05e63964508414f80c61d741c3820b0a3205cc013802500321a1cb3985ad029e09b413586bd01b611cc25283b51d525b0c535458789f6018c3ae85190b060e641cb86d724ba5a3c10085490a6e151429f96b70b0e055c305892f2c921ab2305c399072e1b5c198860b0c6a2a94aa08755156118d6b6389d31cb22a7a305c93d2d8e12ea2c3c587148d16b634383228b0f018c5278a452d8e126c0ac8a428403243492e8995040225d22c1c399072e1b5c27d80630eba14641b4897d043e26cc48c8a35019e4e3228cc36b1c1d13ee031875d004a1514368836d070e08241498354897b00cc99644bb872e0e6449686d7124112e62d4964683f712240fd92c2876b14dc0128545072600641cb85fd01be04b21b9c73d0e390c4e3b2809083431d442d640ef8452544c069937c8107182448a40638106018c0778aa901ef13ec3f340ef80c6286449a8aad26c6279a031c0ef094e018c0d080f701de12745378a03152e16a41b940ef872a0e6418993dd034203dc04194e3072e12e4723937f0ea6141c00f839300320e5404d84bb233e388c446822912ae29d453883b5147a29b442e81570cea181c077877d097a1f2225dd4412a26242225cc49906250dceb23892a8627018c54b81a101ee273c50193631255096639584368343018c2518497093e146453740f780c6020c54a849d12ca0e541cc93dd148e0c9c0ab94e3153a24bc11280f70f563c8c24c8a7281ef24bc1fc85092db620343be80f70626069c161837314b9018e04180630946068455396d92d365b6ca718a9d0ce6142c1cb8399094e29cc72385a9236246ec25c91fa840326649b1897883431d4c10093f5112617fc0d080630106397c1148a2b01a64d0c4f6420180c6020c72f89188343068404186df004a0064100850108e603741e98393072a0e5c1cc8e471c5244dca8086a12362463495291ba840314dc2a285f907260e5cb43812d13950686013801f004a00640d08923137e27dc9b18a748343129c031c0830b0e018c0d08965127e242410085490a6e151429f84ba84032424a718963127e041c44985ff04464d0c4a741a180c6160a083c75312c1018e04194e30402018c083888d125a0ddc92e8a9f2bb22a72083c08329c6161c0318991043e08040ac850b101a041c50283810efa065c0cd8a5929f2096452282c3064e0c4a083c08329c6018c3058a0481ef2654b6d892f033a0fe43be406380c608042c3808302b2142c1bb925d06ee041c2a48537004a151429f89952db624bc504819d07f21e743fd928105261ab41048aa72b02496c13e8a5c80c7145c10085870906020c03183d30965018e11387530cd2))) (q (q (ReplayFast.packedGroup 6 0xe2606985e724490c963aa83888507497414182430482018c94b853700c6090c11e860a85070c944eb850712e2088c121824100c64a5c4dc819b0a8a05141c0823d047e0a0c82b9073056e0ad44ef875506220fe44da4283864a25c42a28023002e036c0a2890f01da275c28382230486090403192971372066c14186df13be1d541fc8fcb136a18d433195c90cd71574978466387f226d4031875b0eaa051430480ed0a0e090c120929713720e04188866306124432331c7550a0e1df4103888d1172208c95b8621067a13442ed86bf0e3d18d60a280ed0702090c11f8f851f4a0c3c9db43258a8a090c1208063252e0514011801704fa296c19286350536036c7df4635864a08f48414325848609040319297028a09f44c282230a6e0a7c150832514c61d4c48f934514bd15162a28063028a243c4b889d713be496c30487550ffa490444a88b9256e258431084d113a2176c36787968a8b090c1208063252e151452d82430482018c94b8145047a008c00b80db123e3da42e48a5e8c1719a417b45458482051411e8023002e036c7b485451326242c4cb85c98c121d549b7925a8a8b090c11f824106b642e486c8f95019e0fe448d83030a8a245a29fc1af09ee4bb21a8c22b2b85018e11e824300c60bdc23d82f480c7018c51981450486090448b853f0e6a0d445128ec7135d14fe92e8a2f1c1e25ec72c89ae80c724e41fc8a4d155e018c29f8a3687f3090c11f834f863e0c7439b819784160e1a031c96b044a1724559814501da018c53383f913d1018e3a881450c120e04121824100c60d441a78aa30d7e065c284945087f325ac2e48ab3064e08943a88145047a09f492d87f907f228da2e4c325146d169e116884c8b130a0c2c4458784624a0229fc243047a5b4a192c243047a0c9229bc9af144a0d6c4bd431186720c3c188923089f7470c84f829d22010c9633282f685fb3e5c4e341d3ab523efa0a2c9a7064a27bc0a2894b05fa08f40118547047e090429f8a150cea0c9c2d389eb06ee0dd40e98a1d0e9613ec46a86a50b3e09e46c48a0d276a5a6227dc5a713d60ddc50e84fb13e61b1429b82fd116e161a2d3c32513de05144a5853f142a0c9c29b89eb0a8b090c11e85390a8e090417b907921be19a414e85f7225114fe19289ef0a6e090c011823f002e1d74489853f1c1e25dc06d80cf1f0a3ebc1818fa48a7f244c11f8a0d064a27bc12185390046151c00b853f13d60ddcaef8a1d0bee25dc06d85e5019e3e341818fac8a7f27ac11e8a0d0a72008c2a38241002e0ddcaef8a1d0bee036cb4c41d3828a252c29b837706ea28740e98976864b090c11f83251402201418f831d0cda1cdc3a1820b042e0e1c29f8a1d06ee27aa29fca150a6e0bf427d89f30d8a1d2c506853f0a92269a29fc1451296142c27d89f306fa23ac47288750f9221dc30383ad088e27f20a2c243047e051494a89ee828b14dc17e84fb13e614fc4f58e5f028a28744bb89a70d8a066c48985450f7a23bc2c3ca0d0a931d342f286f88a8b033c79c84af140d14fe4f5814512ee13ec4f98e5f143a1b1450a8a0d0ea214dc17e823d0a72151c11f89a70bee179437c88e5103a39ec29f905d060641fa29fc537142a28343a882fd09f627cc72f8a1d0d8a269c2f286f911ca207447588d70a72151c2fb81450cea14fc3534145848608f40a2837505e914fe4d384fb13e6008c11f801712ee39ec99d83030536036c7c6453786b213ec4f98243047a27ac17b82f50cd228741af853e85fb14dc1ac864909f627cc121823d13d60bf44d3835b0a7f052c4bb453793d614dc4bb8649048608f41ba814b05f914de3248243047a14dc50e89eb06ee0bda29bc4fb13e614fc29b894b043e152409989a70b0e15f43de88ef0a8a28322c3c4e30942281a2a4c649048608f417d89ea8a6f14fc36f86490a6d15163a6969e8a6f21fc27d81bd06f6090c11e85368a7f1924121823d13d6074c4a5853782920bea0e9c1d309ca27e20e9c21f142a1d2c27d89f30d8a066c121823d05f604cc4d381d30bd227e227dc243048227ac1b4872080c706e403143538e7a1cdc1b4938306a512ee1b583b688571d4c99a43f98cea055c3d6880f11ae060ca7a86a702664faa1dac3790f2d0e660d386c9067e0ac41cbc7f110410e4e246831486af0d4c1a785d502410bce35886b70e8d0b260f280b5261508066b18c0d09ba355a0d2c5810aae16ba0a7c58b2489020e7df916503924092031c24304821b6c1ab402582de1a44a49401f803e3c0c1ec9158803f0f5c1ea8f0e8033007c00c80630a9214dc2a2853f09421ab200fc3b50032007c4e1401980c6129400c80630106009449189f726c60fe2041c083029e06941c940838032018c257925d12a224244a795df06d224fc9948954804b0bcc031875d003200940a78755044e53bc44985ff117e0b240418919040211ac311893d0bb6167c1bb86632d7654921cac55f07450e4e00c894f26c624221c4c22926890b26114808b272a4cba00fc019004a0e4c1ca89ab122203b4b2395d90452167c44985ff021a0b241ec912c80330e641cb8019011624ca00cc39902e60ed400f801901360e221ccc0630952259a1cbc3b514e90e260128f00859300941ca83d707b644e2100c0832d3a179412d4025834a00920e0c0e70891053e031875d072e) (ReplayFast.packedGroup 6 0x256410c873b0e8a09cc1348e710d7a00ac1918e0b2bde2c74a47894f0d4216a42d28dc11c9a37641d14969842a39b423a928a92cf0aa4211839e8fc71f8c1d1496580420a5a4b1c011271d257e6ec88e092bb085423a8e6c92b308542398e6c92af19948fa495587b651924a9c117027925461388dfe915f1dec43288ae8867444c4188801022e18b4937855f222610cc41b83272831253e4a7803d006636a24a7cde9005e36d249cc037282d24a662d8c5d09aa318a28ad5f1001a5882289c5130a2a0fa4b0c49258ac2565a48bc0312939243e5728add09aa2b7a485c555007a4822219d113007a10ca3a0d4bd0ac64c94a6b473380b60c4a205c14b2ce10856205850f0e661d0410a814b1a191d0639985110a2a1d044858d6b09aa5a5c6b747418e66143c288874124e1242e48587330e76144430387550e82243c28282270a4211ac44685e50a32383c40e8d7b1a7e0d649828cdc8e83085426887410e760de423d871c9217051c10a46c982b24992282cde31761102e49484d10e82245449242158e6613443a0873b041e085420581eb122e24a44a78939183a181c4a887190bb61414a988b628a0b1d04494873b09a2245c303875512a21c7428887331832242c282895306da30141be86c9095249a460f49538e6608a456d4951925219a44924939881624e46f7494f9bde134410a820f081607ac399850f183624e60e48dce92531ccc287851111fe36046ba84dd183523fe4a58c2109aa3062205c8ff09a2143c2058929127235f473a493989a223fc205892912721444399894b09a208544a784d52ce230624a7c2152ce230824a5c4d709c635ea49cc7330a1e1444498c1451a2124a63a0873b2655102e49485110a2a102c72e492991fe399c3998511096e35dc64289291af6179473a492989a21d041dac3b501c12496399850f0a223bba487cc8509aa323247fc4d10e821cec2fd88ff0e3a0de449188ff09a2144c28894a108be1204a1688ff29421444289892308be1454205890e9247150c29a85f8921f37bc738890f1cb923fe2fd85110a2a102c39984d10e82144c10782150ada1c4c2fc81ed0a861744a50835508be37bc47f8e391c36072c49248ff92461d0410a83550e6623fc25b84d71c4224966028bd304fa2fa2491c741042a0d5439985111832321469b8cd5039609f470a49178e66143c28885151ad635b426b8c1491ff1ccc28785111aea306c25b81cb1c791cce47f87331cb923fe399841b0826245c2098e4507da1ccc72e84131c8a11dc47f8e710e663974231890f9cf2399c25b81190c56588443288c9240a38d2399c733121d245e48b8e4508fa373a48fc0112945245e73a84191cb9243e2888515081639d42128dce9217308c60b467f8cfe54221a9ce7f10fa2234a8d419786a6551c1908735032d17d63ae81972c5d0fe61779616861318b42ac86f10b86195c4648f83100252c217ec17d285505166858d0d09b23452011c06305fa008c49c8377122d036e3e5958a80470bf40a2838100c6090c011823f0482005c0768309135e28dc1b6837907f228944bd80db0336088406785f51f2237141038f9302a20c1418e8a228613018c1bb82fd00c60c24110890a86130bf4031830906d2299a184c2fd13d2018c184819b12170dd44d04309828a09f407682410bea38740a28381048608fc103815106120c745264309847e09041848305061e42da2fac14504fa018c1ac87fd10460cee15f872b266d0c260318359028a0e04121823f04820cec85a8823040e0c2486b42fd85fa2494498890f0bca1d340a28609122e018c1ac836906ea247c48584e5273d0bf617e86df2c6652540318145047a09042fa93c112523e5c1ba89ae85fb1b7c120823d292a58cc17e45f5946614e42a385f500c6277ca4a83691245251e06793ba92870f3c711493f8f32042a49ec74d0bc6503a3c5c78b284d24d615190b29267030c7cb492f81da241a496c4e12d9d24ae304846a9253018c0a289711d8e26141b4897a924f1edcaf34923828a09045408a5f155e17a4069827d1f41248603b8e2e923b1374ae0491b8eaa4baa48cc0d1246524563ad8eae8f571eac0f54913902e07aa488c22b251a07a20f7c22d06f207ba486c4512901242607f802886a313dc0d78350920f08a495c4905ad2e17ea481c561291a4812480c0b5009a037a472d4830779116608c845891b7088cb2c48d5846a5132460c4df2cdd2286112808b10e34874abc45958b2a574232dd0c90ee5006600c865a90c70064b1e484f80325852426c0192bf51b4e00c86d2836700640d94821803243d240bc01926d9203600c95e2859f0064167480b8032560a0d4c01903511fe600c8e168fe3006471847ab8032348a3cbc01924751dae00c91e680530064014454d803215323b2c5a9280d186e30d872d0d45130e37784c28ec700eca1b472f853a0aa47bf47259ece0a8c82a4721a17e0a6c7c64537844614da36ec74d26e91afe26c92128b3b01e42ce46ad882e213a2a5c6cf230d0b562a582d4868716641a141f7825607da087c037021d1aae2b190b08d53155c64b46a58eba47e2166c16b0599198e05993ae8c6b0dfca28460b84464a622a2c22928c114de3a78d1e8753089c1d4423b84761daa16ac68b05a90fe60a28a2504fa26ba141c1a72735018e141969700c5)) (q (ReplayFast.packedGroup 6 0x2ace11c95f48bc31d442f04ab18c5a3b5a404d4b7101257ca213c4272ad21472557d1af1fca105c8c54aada35e427c8c58fe5082e1d02554c4df15512aaea85850295531d3c95e951a90c31d3c4304aa79e6e462c1ed91c0954b3cdc0be90428d1b1a34287453786be14da551c4e10a350dc617d837105bd04c6230847502612a8662e8b1d26b22dc254fc4b308ce4f7254ec6cf0a1d1c7e39f871e953719cc63c4a998b2a28ca54bcf03223e05f480f420187b23b220dac201036a304c26b8d5c952b120c78341b3836613223b5c21101821daa36dc6db29092a4e26d84d71a9d2a4601e8f50951f4b047b94a8d9af244fa545c56f285d2a0654082a715020a748754a7194e23b42544c29d1d490a062c08281299529c65388ef294db29b414e82a721d12a1e86f9079053a44a2390c72120b92a1614e82a91f3d009601284b295072a0c75e82a11d812a0e14e82a71dc92a06843906c94ff11dc1f94a7d85ca374a53dd0ed2c760a7c152906e94f33fa485182a522d129de7b982a71f7d29d67c982a11f5d29ce8d0918f07aa471a17ec02f05f929c614c8f1094df441414c916894db419c150908294d7431c20a90cc94d3438c14c912894cf17541484a6594ca0aac1508f9a94cb3efc15190e8829f0e340a74a638baa143a530c2a51f75297e15382a91f5d15ce2b983aa94bb3de4151906c938f00ac4e3821a944f274caf588fe93eb27d4155829f21c527d689482a321bd05fe513817f054627d200fca2713ea0aac00f43cb87920f2c298945c94b7569452d82a32b1d296e7b5829d1f25296623c82fe94af05a43494a558c8a0bda529c7072b7d29461128ade949f123c22047b182ae1ec49f14a4d8aca28fa525c5650bf129263a9874b1b391b662af85632b1242ca0a0c17d028117b62f684e309aa30a236ac6d50db2218a0a1c14300511c8e39188f6947b1cf451e4347868e06aa523d12f0d424642522c9bf259d290e88186a1220d290680d913d228a44bc88992c528b528fe4b585f68b37166c35e868704cd28e62ea8a38947b17643454a0983c2282251dc56d28d617da500c01b140128e61a48290946f033c5fd49798eba25e251ac75d0b3528ce01583ce9463144c0384a2f8d16143a513ca271d260f6cab74a2d8a06118436b4a2b89c64bda514cf7328ca3f32513cfc91fa20f647484a258b9a1b542a6468d8d121a342a64a2389c62fd2510cb97064e33ca50ec04b26190d4e26f835294330064a7e468fa3961a848e3468b8d1e1a2c2a64a1589321a4a508c297141b150c16f4a09a94a037c0b8894e940f4ac4a004a059fae3f341ea8fe6940717442a64a01804205c21a3c347043527fe383870f0a1d05ae03b816a820302dc08049fda78a12ca4fdc6a122b927e6756813e93ef43dc88149f5a356460478e83d51e5105fe87789f502fe3ba24fac3d507ae3bc24f9c5fd0d9615324f8c48d079527be40686bc939f03540698ad8803f007c4e7915093db54047d949eb888a57a471142c78d42154c16349e989220fca4f3d27d05ba0c72101c203245d0d5e0598357051d279605e94d8937726ec7e149e38c860c644b5854c93bf084c4ebc20d03d9274e39e87350d79274624c93a0939f457c1ed8f04939b1c2431d49cb805e22d24e3c4910795270ea9987f0937f062c0c9821a93771a847e349b9929e037a4dbc817043526d6092802893672c74a9e8b84935f269c3e949ab8366132a263c6d3098d1f1e3e39432934f00d43d3878f24f1268e2d683230b1e16ea4d0c6f50de6472a4cfc561192d130e90a84c2933318aca0a418d8b8206324cbc64305b526564ca89971fb60a6c87e4997853a0aa47cc48afa146427c37a9082909704640e48035115e1e7c09f47c78c4a212a28ac5590b820e3c25b862b0f8e14bc42987770a2926567b8909705464192249d06b1eee0a8c85541b589c6135460541b1836a06c4014416b8926346a098c16b0261264e106931c857b182415e419785960da40cb49918ac6535a308c213248647643088446931f017c1ec8988931b00d40e490069317154c8f9498982fa00bc04849878abe4aba4c2c1d70435260e6928327175125f6368836d0e3925ee05d821a92f31a1c35e49778d8a0d7cb0f4975845a06b41b581e892e3231463e8c770bc63202462c8c51aa217a46b3496d86da33e2490c55d049100ae01589208b2b00ac2ca47ab80561eaa179c02b05e525ae015959a92d300acb3540078056001a2f7c02b0bdd06ae01581aa92bb00acb2749598056387a4a8c02b2b9d253e015954a8c7700ac31d48ff8056553a038c02b00e11f9601595ec830f00ac0c347478056392a321c02b0c851d1601593d2825300ac094473b80564d5a33bc02b24a1144e01592868a2300ac3f2450f80561d1a10dc02b043509d601589210799086661688fe842b04540df813e805725746f782151cda11847338119043200f4015851104ea37fc4ac8e79293a1b7c287451184321cec6bf8e708a1f08642b182151cda143c288851310d51136226867709111cee015895128ca086610a8e6d08e23912015cdbb042a39b4238802b043239c472289551bfd144e0de8502843337fc10a8e6d08e23914289946507ae394a015c02b1c69083e316830324de1c8c902402b80560854736873b0a1e083c28883872bb60ddc281402b92d2) (q (ReplayFast.packedGroup 6 0x224cb1f8875117e32ac654c877075a109cb46846b125618042248ca8884f2c6c65880ef18bd030693e8b1d18421d4c18086df00460b748f78321063a0dcc131826b1dca2e1429084d123ae01544498029117e030465583f51ae2109ca3283a3106220dc40088a52be6565483b49e78ae247d42fc94df002a25ac50a92810412082c13489e69e3b09cc1f941d39e3a3c7c0e94f23819e3152790c0d315a53c7e15282991f353c767b99067053e420a78cc26b04da53924c5c6a1131539b62698bbc97331cdc7364b85973224ac5c24f15a13e47147f296532371364e61884db1b253c4e09d92a10a4d104627084109e1f13842698c2a99eb329ca078d0e944b28941aa4ca5994a24ac67a468b948e4632167c68b059d3c1e13693c49e0b0fcca2582789b2b46a46ca4e4d841a39321e1c3c30c2611025fbceef09a613845fb46478c8e04bc48440dd93be0372781cad309c22c62484c9090ff2111277acef5006a00ec7b94ef59ffe00dc7ae4ee98aa64282041cee901053bce88990349d130054a4f46ab9d121aac8498553211d1ed633a81570f693bc6a1a82489dd7155c6cb484d804652844264eada05a41141ed8eb08f531ea409d4d959b02136c6ca4d138ce63ab2655ccab281e344a774c1cb039a3d72773c7010e1225424ebc4470c22275a0a6c14d01212fce395863e96bf2fcc5af881117f13796116882099e337946cf4b9399e22e4c4088cf89dcb3084687892b194d308658e8caf17f234646868c2116313b8e3a986a69dc32a7427a83729d4300cc01e8ea08fb71f6ca134edba95e532a0f4c213041a07a244fc609113d3b6621d83f29daf1bcca4e4ed594921d3c3aa8da09d873b0c287490981fa2422769d4130a4d3b2e8c59379213d160e39c85829d8b049c4ae43738e6e0dca761c5130c293abe2c789689d5b1d4498d4ea58c56508a749d1b107b63cb21c5c38b07224622746c7970e39191632293d09d17071c7f74e898d5615842ab91989d0b420c9bc91549d07051468e4e81835e132273fc3812c3539e606881089ceb0cc41b2482b838e20aa738c0391ee539b639e87430d19399e2ca854c9cbb051c9424e5383ba26e24b2c5d5069a25944ae4e4d84262a62725d5011ad73f347f592a71eb91b6eb2b9484837306e436d41bb9ad6006c00e81ba8ddb1bb4a654e4795ee03445ec4e459682033c60d49478452251a71ec75326461d4c3514e398bd2195a13ac7970e3500ae015821b04ea03f40144e358d164c024bdc0b712f538c60c4894f26151b5eb2b86d69c5f273c7f04e278d42154c17e4a75891e29d24e7c9cf2a213886b1f84448d0b1a0c3424e1f88e607c2504c0e101be006c5044e1b888a269c07f83ce9c2f022c11492a9280138568a5914f0de64522541ce8505563ae2538ca8314e1295652a8dce9c170c0c5b94e078cea4d5232dc65b27c9298e5318e109bff137c4304dfb8f2e55d26f9c4751fc91dae18f831d0d16085c2e7876a9ba70c8c94e4aab9ba62aac210842322912aae7dd841f1f6d28b623a85c6836f2aac2818a2d036e0a3a555ca2d14ce2aaa6f7c221158d37a61148223156d2aa62f486c51551379626e8d92950f11d423982fe94c311cc38d4a5f94be29845434de38cca3baa5d7cbaf26322e1a1b8c37105fd199e32e86670a99374e89a9131084a3ec26e7c2f728ea0bfa261c55d0986092a6e2c6f127b537068a1913f084a3eca39dd2910e760a52197c7110bf50226197808904990f26af483c89b7b0e1451c850e946716445194dbba0d23dd415190a69b6b03b495443c9a78a0f2471f8599064501de18f807706391a1634283ce9b630c7c0b5831c9b5f15c4a6f4d7ba5020824ac04a758a1e165434949359efa24d483846c18ba21d741c38c850d822572534c62b2b31298615082a720bd27d64fa8a751f75297e534907e8ca7194c6bd8a6120fd1e461c2838314725124a9c91df0a1e0c6c1a34659824e0b7a0ddc1bb0055194e6bd8a5f2c71149e32c85270ca505363c8813a828705340a14daba6e2187a6d4c4dd169536262f2861e9aff049c16e4d7b9f5e41e41549128951b2a3489749079a1a343c4838b16934f1fe4220482b934e20ac1b14d6fa22a44441ea91189ad735bc1e74d0b86ba4afa557caaf1ad6342a6bcd0a11fce0aa48e34a7997b2066c6394a7794f229dc15482ab210535de2b091d494f73da453d4d75a37244048d796e3222d35be92f85949adb1c243808a2e9ad710847ee4d5d81aa0ac25e9c21117a5132e36984ca83b707840ed821a947b1d0c51e4d578a624aaa605cc0b0bf534de62e950f16e134962b6896b0e0217da095c557269a092a093c12b024e086a691d08b2c6a3dca68fc7570d792a763ad8a9c9a3746d420b8fea9a173f3420d918299e706942ab934a9853463461491b0990b1a1c4b54c19807e306263cc7570e3930b68b28fe5038e410a614c4171fcd308e8638f89082e4332610c7512ca12a4601c8a90983300dc01d8f58934f071c4d34c178c1254c260ac7f9088d302e2b6870912d617e25e9c20b03d117b628b85ec9043018c4104bb1aa6e4f7a10ac0350429252e270894a8ecb1d443b24a498ea229224bec1672ab50d0e3ad897c80ef01dc1a14ba985c20d0429a85332aa20a5a5cbc02300512b761c796c895b308dca634ab58ea24fa23bfc37f0efd) (ReplayFast.packedGroup 6 0x3b430488a0979b47945e5493d89522d6a421d40f0aa2089c283838101da18c492d96b3021a01742c085c3005a028c04585af114e48043b08ab32766056c3c9425f97b6097c21bcb5b159e08a45e586092af6129c5e8425f8ea65104448880f11ae097c0ab83270cea53d49328bcd1dc60b0c0998649127a0be41bb8bde84bf2f2c5679441112617fc11380ed021a01fcb598bcf117e223442e9241112221d43a9940f0c12591c20e84370582168412b8261278a1f7c5ea884304bd24f656784df0e9e08a428e8893117e24f45e54f758b9e59b228ac5810a2928a69d78a289ee33e5c62a4f558b860a2a7a8cf551eca0a747a84a9198322a42778c5611de13da6a828b7c81b7480406d454b8cd2152a7b3d18f230610648c54f57883e5a4a38fc7390e3d324ea0d8c929e8347a408448a9806222a279fd2a308893ce6017814c80a33cfc0288e989e632d6c5ec8bcf10222f72796c1a118dd3cae11080d103a13ca62139662861305141844f1f8ea63c7a793c5d505253c968ed927b03553bde77b911907b6444278fc755193d3c7639692469e1f15a41d541b7acae06da729cf3d23920f648d1482da14a472c1548fea87bb16a4abc882d07b90f2e24b83ca8e8b2f4c0d58bd30e8910e621c8c529b0f4f5c6c385e51b05364e7298d929ddf13844b24ee58b020982387c70f0bf53b862ca83ce8893595c2244ed59d8a0bea03cc07907d209e25d7d695175d3b2ea8182fe8db31b649264ec3a2aa459c78490c32d824482512c063144934363878d0c9d830aac7604e85817a1032038c779251a01c2686c96b1a193a0e2b885f89a1b1c3c3838ec299e30aec7b683db14b90bf62ac82fc973332642d48c9a942302ec093834b142112565cc849494c31cdc39e8a6126bd2fdeb1b8bf7233215648cb4bf78aa2154c8cd4a23944633c45fb4a239a22288c6864e67883e1dc26dbc04f1061349615d8f6d07ae26523b6c55f0ed9315e39e87351a4910e662b8c59189e10e461d4d8f828e363c2388e369b1f11e40ca4d8b94ba0aec1ec899499270c5413c4a0d86822834a8b4bff8aae154c2a890b297ef2ffc2708d1c92cb324c4b28c8689b72fdc26d8eee950b17eca3b8e8c94bb41845428a5c9aef15bca6f4a85950a418268ac24d2b1635da276c1c909d930869f08c209263363c6db8d8a89b724c426d8d149ca7145c787815c9c8f185ca624def843e37ba6fdc29d1f4537a62cc83d09ba71d3c2904d95853a4392532ca652afd35ee1128e7e9ae32f6464e835f18e50c268b291c52386445c18491009a7b03840248e529a3725ac7334d17819e30e2685c6c51a1529d62e68a7512d505160a28e8299eb138c2708b46984f2b7c56d84df15c9252e289826692632fdc5fc46f78e961bda0a2c931028a134c68b42199296086460d8c3309b2309a678c4df09ca2fe2655c0b9182932a63c3800b0121145620c8514909b4fec426494b92963652184c2a1061132961b59352985b145c76a4c2b86da53322e9c5d3254526d612189b494070904501431186fa0c424f5c3d313d5239611092c6871b0e3447249e38486278a427c56d109d308e30186050f89308664e8c9309ba2f62213d549084d1f763ee8c31187213546154c0782660be25ebcec7180d2ebe8c59489213d2e1616b81cd03963d5a55ac2711e3926ee4dd8fae948f033c5fc4a29aa92143a4f3d4a12a551f7667884e309ae3662041c083185919162e892a285af406489281c91f5d030609293cd0c8a0b5a02bc4a7093e015ca3b85fb004603042b887970eb6568a060c057018217ec3ee875b25020bdcaba826b0416049439e8dd28fbb0304a3b85fb00461d6c3ee85651bf51f762fd80c1250208243ee80e100ae11e47828467032e4ce423a877503a6038423c83d30bb6279c7428ecb1452391c0e684d317ad27ee4fd9158948703540698ade92cb136c5ec48fb8ba24a0c99c47dd80ae052c060442792ca143a10ec70d0e0a29d44b4405781820bfc13980c105fe15c4a3b80230bf61e5c02b84711229015e06082ff04e2030417f85710bf2173ca3b80230bf61e5ca6f951d0dbe248c1e985db2d2e1d6c92e8d7b250225ac070871d04d2087410684d1088a0fcc1d6848f0d26494c230830100ae109c4f387dd227a451489d912f254a3eca3eec0e11c96391428d888d10ba2ebc3ee902502fa3c223eecd3d053e290a213d5671852308c2c082610fba480440c88a70656262c68d8a468183176c2fd8905018204cc24f8b1d2502087461087531dca109c47d892b17c22bfc27080d50261279e6218c8719121824348846a8183129c06048fb95d2315461d9651179904c647d81fd2d6103062fd875b28ee248c4f385db0bf6241406081308d23089c6f44131963a4a0492e821d18421d4c7728b850a42109c6528327156a4614408859f00fa095c13c40c18bf62414940925d043a0834098856f018104c658e85db18421d4c2fd875b0bf254742e7896b1dc21a445fb851d1122224c43a88bf0261030658e85db120a497461087530bf64a04106821d01824ce4b2b834309a21474448889310ea22fc24c8131963a1d4c67a8cab19522e12060c54f24ba17ec940820d0416082410e85db120a038449183d324fa03040108d71064204c41b94d71963a176c61087530bf6465424c84811dca2e1429084f51122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f9c21284712381241e2ae886f10ca1f5446489070495244e0599216921700ec4cf942119521f4a483c5e92b2910568d88419238246c420a8471231923ee2ac862b1f0221bc43287d5119238e444544c98e2613220c6c55d031921261098ddc87970f8c1e547f99e4e32ca1f3c04707cd1fce1b687f28f630e6c54846c1844637ba0eec1dd13090cde2e686c086230cdc18847ab87363bca36dc7f91c35191e53386da8c2b0c9c3d842438486191a309c35d155109d603182748bef15b46b644f183fa3f2a207c97b052510262078cab08110806850820121290b5e5c282d71f6e071c80e44c98c8223ea22fd50724b90a0e141845f0bf61d6c6a88b3724ba383c6a78e2f0992384c66544c989a249746a784c909e23024b4b85a71aaa13546a644f189a249746a784e3152635546a6875b25021b3c10493810e39133e23887e6899307c40418c08850717ec63b8b3706b2176c1bc836d1c5e34bc6658d51064a0a0c6a784f11a99117e06185fb0bb635440708b3709fe353c1928cca878f1d345ec43c58b9618521e1c22b12250b3e209890a842b00c401d8eb0822b0454a548214813751dc04d4143828642842aa908a8287155c2b1918c8137026c3098441078e0f0c0a184a92ab1050e04d84a9078614c43098441078e111407e942f245e164404d807d01ce0f142cc93ab1d121284ade814309a2241c3328461059e274c2678502859f577c48341438a6250bc2a0820d0426164429e87ab0286274c23284c904322ab20a1c2131c9a133422f86b70901026e680809b0c26111407e8441078614ec298807d075a50bc90585f9245e3e5c5788c8b18ee321c64482291091026e1e1861308820f1c04d844501fa085c2a085f70286128c29d85310a8214f474482cf0fce11cc765409b808e128c04d45f78786184c22083c7088a3414680820d0a7614c467e85f7245e3dc2682c4a32ab13406309853b2cae3cfa58ac56d0bed19ae1158d8e831b1074052824f031a170420e82a90b7e137433549658aca547c2dd8eaf28f1160e27784b281cb097c4b28eef01c913ee1938e0686133ecc0e4901a82df47bc4f193c4800f001c07040c188ea1f9a003c0c1000e13fc2fd40078182176c02480df028e13ec9678475123e34f410b814b03ba078c0eb847b08f2030c0b785832bf2271ca3b8309000e126caf28e231a0e2c5468093771a090c260a3847508ce4f74736416f8bf6030623d81e32b76012406f80b508ea008c233891f03664c3469e814b1dce125c0b780c106113b9e0f184fb08ea051c736d6010fce12ca27dc04901be02d423a802308ce247c0d981e3028e052c23d8499093e129402b95bb00924c34695811b028a13ea2f6c5ed2b6936a62718da89a5734ac0704e158d7616c47468e309b6f4a7c18f4d2b829636da5decd2b177936de6db934f0a6604826dbce1504e2051c2338e1503c609a46e5942903ca171c9a7853504e657bc061925d2c02383c39b873527a239246f0831f1cda3b9c891912b224e447c89490df1dfe43041c8862b11c216046db4ee7a922523c4d98b1d1442384c9b189289cdb171c7368d992922523c4d98b1d1442384c37a83249cdb34746318cb5163e4d8c6904e15a942063c93945058a0a137c7364d999c2a44ac89286ef225134ae6cc83271a551b1e36382c5262d38d61328e349dab00f409f92612411391e2b68ee69c631594a3c8a4d0b75110e22085d30885293635d86b31499377610883469b27470479b909f12aa462a4fdc9fb223d314e89091670d4245aa5efc08304bd2f765ee82a9054e3e125eed0c5054a3e32550c5cf1541046e58e8c5d023631625edc75d29fa25e476a4bd98c121794b574bd18ada0bcc4f9c5cd13e516762ce8314979f159ca434bcd838e097a5e5c561006209325adc02f29392b3e0de93b487cf01bc1f3809a954315bc2fc418f831e38c24ebc879040e5354244478d8d0e347a2f8c1c90275036605191f70f1a22c4a6780d906be17c205ec0bd14891a363468ee092e74b8c92d45b580c61d5c2d885b504e925be4eb923891531cdcb5d471980ba22a2319c7190c661b3436588628c67274c38c45bf806e50f46ee44f98ac250d4126414f89f21b3c3ad83790e39046e62f869516e230ec304838102b219cc24182270ea6145c283944115423184446889324821f242ff88bf15d218cc3048381044e503c076964724b60434b5982c10b7e483c2a880a3010a046c0a7493d963a2dc462f8c5318762f5457448438442033c96447db9b3e4ccc618443784fa33da0aecd9302b9097e12f8b5b09462f645ed87db17ba097c21b47db927a097e7bc8bd9044e2f6c56794ef112622fc2ff888d2482226412f8bd117be1d3c4b9896f17961824421964684bf3de45ec8bdb17a22f7c3a7850728822244446889311ae22fc12f8bcf06fe0c9c33a94d10d4e391ca078bca84bf3de45ec8bdb159e510412f88930bfe2234920822706022f2c5e6860924b618c40769647010a532c3ed810a9eff224c0ff92e097a32f447c88bdc97a33de45ec8227159e2f6c25295d917a2224c0458f7e9f231b7c7bc8bd9044e097ca20888d112649042ff8bdb17962b3cb23925b125603b45e685a50be25acc042962693f318b408b89f89eff17fc5e64f7d82b24ec27bcc49f17a23de42508bdc9ef32f2c5678bdb17ab) (ReplayFast.packedGroup 6 0x89c3d6880f11ae060ca7a86a715d204cc161864905f20ddc1ba836915fa097c5768af915ce39843628895113d08162b3863b0a9902f66408afd01162e0a056c205017a0fa405683a58ace1644a43428582fa3752102ce6f050a02b46fe82051bda1aa43e5886508aa106a142c3b9015a10640258285006609a46e582551cde38cc6f68e091c560f6c0be805d06061bb4048428584e236e2137c1f901bd02f605e8e5083bb0774389826f00c61fc20eed63328f20772137ce470e0214420eec7f10ace57940ee854c83f302bc0588a44817b02b420d83a51c8602f422a8452817b219c14281f907760f0405680bd1cde09bc23d8dda817b02f41028da683f3219c14280bd1b7207e44338285078238241378e6e88331064229c2051bd910660568419083711947324419815a11cc1dc845510d222141cd8dcd0a12141c39495f71cd50ffe069825e87ab0bbcaf743b9815a11dc72143a588ee02b2102c47b015907e61ea81f9184907762e68510821f01ac03481dc815b08141dc8dcd021e39cc73b83a51c8601341ff8e6508a621a443288531192477471d891303ce38740568e551cb50ffe10283a508d2390a1d2c2051cee043c73983b91b9a0ffc6fe86f3007e142422983a51df223ec72d82c91bd90ffe10283b91b9a043c7398e7708c23994025850908a6219477c88c91cb6477405a92171c75081673b810f1ce60ee46e68e6b07fe390c20f84e7110e20dc10243ff9cd6043c7398e770772373420c8ded0a12106c2bb8dfd08da23ec1ff446d9c320ffa20dc7e1285a0fbc73787e10a12142c6dc846307c639947528e5088330ee46e6804d1cd6043c7398e770dde1424283846d1cca3864229841910d2396c44280b5295613aa1dcce77021e39cc20d8e65090e39ac37788351c861cc41dc8e5b0dde109428384ed110e22cc21a8e1d017e175c44488cf039200d42ac88f713f214b471586af29ce38ea0afc1c9135e057a243ce77021e39cc379841b8836390c27f84251c31106e01c842307490f06286850b07810ee6052850d0a12106c44185fc829f0aa473e410f9cee053c08783b91c8637341e980392bfa39942af86ad1cb6173c5258e6f09d21b7c23088351cd50ee608783d31cee14241f683e31cde39441dc88410eee11e46f68f8107ff118c732410f87fe043c0a784871ced17f62848507083657da243cdcd1cb6390c2af848687ff043c0a78e771b9a396c1ff84ff88e239aa1ffc5090a0e106c3b383fe821f053c73b8dcd021e2a84721410fa44639bc27486df106a39ac382870d0e2e018c71d80390b9e13fc7288d910fa220dc08788e11bfa36e42b895ab00de1a32274c5cf09d239ac2fe85711bfa00e46c887d1110136463bb84530de7118473244e980721424283960f084220d441d88370de61f544438e3b09d207246f687d9110237f241ac5090a0e583c21088348ecf21543bb888708a613a473281c90e6311b46f64487882e121c1ff41238abe0e54091921a8e53373473584211c8513fe1ea876683f348441dc414f829e07e2102c991222637f46958dec83f3030c2ed80e10bf61cc428481f9040a1ca428384ff25f236449128b4a829f511c2fd814f01c10eee1ea83b8817b1434285805f07ae0eea05cc0b901793b9e77390c694af0a445c281ab0a76150c0b38a569d6717ec6058d1e9d2f13dc7244bb19762317c68785e91a41249637789248edb3cbc7a28f431d663a5c3b68f0a9b6729dc6d981d2882b10548e34f3f835a0dac0f649b78046025c04a89b68bab13443f341858116089444888930f5a17fc0c281ff1cd90bce2ea82f29e4f1d349f6463f8bca18fa78ec55d25de092a77fc65305ae097a779cf5105460aa47fd4d15910234526ebd01b227e375c83d4d79a96600c4a38482d93da35e441686a120f64c1c15483411b66450a416c82d214a0a6ca7991069af335e4850829b29e6440a777c3ef15153b9e7c4842321a5011602283ef2c553b8e9fd8266980f0b0c3248c069dab138c1118e61247a584a760cc7f182234cc6b28b3d26523342757cb810b522dfa745cc7d019e303a736c225266138e6abd85a91e3926de11589b69c37045c76a46b584562082357c2ab24a9149641388291f061f4412482470a4a000c14540198aca1ad435785b112d6006451f494387a6250a209cf572366104c8e14443acae110a703c095032937c63f894fc913f0e0444f4def812a025c0d84ddd8d521f4445286a10dde149a6dec6a12091242e2b0890a8be305f42f84d958cea3b8a6c7c095012e00a26b6c55525ad04e608b813891c70aa42b1803f04961f4c41c88e29aab51641df4d4f8d425322654cca9054e0a6480a4ca9a00a0a847fd48cd9952233269ecd3d20563d940e690509a9b11cc3f9476d883a35320bdc17b02ea48c23b0c03d0ed9029e02c80a70ec1353615585c1014a49549ae96289a7b34f40e581c71fe134f67e281c922e534be69781cb03923f0a697ce8b22e1340601a802f007a3a4267ecfcd038e4552659c1cb038e3fca3b6c76d072932ae37990508ad715ac02983ed07551d1641c85e71be107a60f48744995332a41538d949953418c150908094df29bc8514bd9842a3ffc0178ec8970b54e46de4aad9d0e3b047684aa984fa442a263c56f1542118c26342c18c120b02549d21f05fd2a4634a8526930b)) (q (ReplayFast.packedGroup 6 0xf8c00b87e10a62125c1e780ff0036517c2998471009a11e407181db045e5874291922b11f50146231806107c6005c23e962d214e11c404f401788e20f8c054856f0756004400b805114a61c3c770848f1246346a028c0fd07c602a4b1684791dde475c473846300c211dc028805901f63b5c8248cb3023204fc3d287d1281222041528ff681f711dc1f1962d08f2239c0548eef01fa0184231805100b2409408c86f31f8e45dc0e4855710d50166852908323ae0164801855301f5016677488b480a307c41c8856f0756004cb1691d700a201647bb9085200242b48548ebf038e046431585530f3e12b44328f8108ae12d4241963f062a426c82d80a507f6241a02cd1d7075a0164812917522e204644cf949d0c5615843e587d1284221944528f8108ae37ac36188770d3a49d4439405980b241248e88ff302323baa02cd1d7075a158409e811900b2365c3d28fef0fa252ca09ec62b1ec2413c15289032035016631583910232401c75f965b027a34bc0e28dd102ea52cc5ad87cb06c22194a0b8f8108ae12d443b963f10f63f7c02c846881fb118c8dc84631fc60f8c054962d08f23bbc47384632376427479a904129661f4c3d385f1227902a603083e32c5a428c04fc8a300c30f9c1f1962d08ee027c8528471013e0f8cb16909f07c601843f0853128be013406b846300c2027c05483e30fc2153c23c962d01f72f647ff88b52105035e48f83cd01be038407e81da81530f8cb16909c813f0f8c03088e708e211e42318477013d016602c80a911a9027e04f9041237e46e48dd8ddd2279027e04f904923923cf408c88512289027e1d680c30fc2153c04f86ef0de6245c758409f842a3cdc8e29043049a2d6c315811910d61f2c3e886f12842087c43288a51f02115c6f5819d10ee1ee40ea406191ce11c423c84630bb60f8cb168477075a475c2d1815f0722130c8e0909f1e6e47147f290431cd22ffc0a7823505522d6c31581190f9621ac46c8f150dd21b8443281bf038605d434b84570916120c43d8875062a11a427390cf0206027c03080d7057203ea261c5df23ae193c2618ec921423ffc713907a89871bbc31582a91bf23ac426190448c9f429482491c91e7a157408c88511bad130e0a787d109862294417864e920f08dc9c3415f88e2118c8dc847707c658b423184790b463f8c820909d02be46fa2d1c47108c6168c8dc84251fc5168e23b83e32c5a11e48eb84710722241c2d18497062a3f9484f8235049e1f2c3e987a7219e3cdc821900700ba0464a3e4907884a177e7ae8feb0de63dca2d1c5db08ee0f8cb1688e7130a2ffc23c91d708e2241c8e2909f1e6e18ac15489390d2a08d41c8847108f20f8c0a787cb10ca243c2418315293a177c3e284b30b02168c0b9890b2011243e22b81192085241e2ed8bff23ae3a647b08ff31eee04645ad862b0bd25084483865da82e05cc32e43e787c60f9c24e942f0a6250e247dc7390889057e154815e91cf0f8c2b485911e1e16ec008849b283522ce8ea86f320a5228e23b91cb2386118c23c91bd0de6411a44fc2e32799226e2fd832f865e1c5c02b431f947a0c7a444c5590a4e1954377862b2371221e84486f322dd221681286f11955220e8b486ef22c921a6017830302fa045c43446d58daa17ba434c13d10cf208c3cf485f86820a3a411d201100252b49d9433f8336081c411833e90a72f245c78ec717491cbe39787208b7f157415485be90834524379907e8cbb2a5422b41dd83ba1974a4d4835804614c429d8e34905f16a463b4811845a3cfa16bc2d7095916668f783d10b3236da3e4d1c30de247123ced62d15250dce3308d1f0a020dca20cc02308310cee0cd827d067512b63ce84ad16c62b6c3e48c1d17d22f5424f8c088f931f2460d479d95b6204460e879d04bd204660d84a1183d12b63e484ad18351f2612f8c1d15b61e769b18be8895b128460f84ad183a302456d8be92b9a22e4920925b0f3a301413e825e8f3b1e7492e836917e91e7660d8adb0ea64fd444988bf183a16a49168be8830f362412f404380864d6c69693f7015e061a3c9c7390e8625ac525477f9e82544a3bece9d1d0e0a9c74747678ac2267c126803115123ae21dccafb15d60ee457b4731883e427a394c0311d551bce01d86f28e173cf43778f3a8e07243c6d48b4d09ae2d4a379c99f0fa61e9c3e58865293a3e0426e90068ddb309c67a88e716a51abe96780412ab219de9fb882f0ced104e2098f668d5b2ddc63f8c65102231ea137c04104dd1a9e5748c5d187608a46da95128d1b54e44ac8021051d18d605993b485bb0b9432082dd0aea47d400a885e85bb0db438a82e50e26190416e802108ee18d4474828f1ee10c26184913e8c6b0db432082e52d2e528416e4141a37a428c8a19047231e050479d4633acf60422056c0ad113d05ee056817a8bfb02b44eb454d815a35ea296c0ad1cfd0c4605683108a2302b4918450d815a4d9a285c0ad0efd142605691fa8a0f02b4b2644ff815a18d2276c0ad281913ae05693b689d302b49c244e7815a226a243c0ad0f39081e056820688db02b43be4469815a1e4a22ac0ad1145114e05687c888371c2c381850e83d708ac0f58e37042626dc94644198eae18ca1e0c9d318f10eeea3b85652bca27cc2f743b98ea62ae41139249015a19d419381570ea6) (ReplayFast.packedGroup 6 0x8560ef9281041a1d6c01185b90b66015c10a85cb0ccd085622285cf0409077e3ad802303be085400c8e46842b15940118a8483b3151c29c85f882df05bc2cb83c482df09b4135826902de512c0ec85310a6615b42b7826700361034782969701c2388c1418e2f151e30a44f68fd71f4e3f320ecc16f2d2e09b4135826904ae08fc3ad81d9042a49742c3928103aa082410681c5047a1c0431d85131296280cb0580e1144a004400d8db3075627ac356423d8b0e4974b4b875b06861c7452a8b1d127a2d7c5c9835b18a508560ec816f2d2e09b4135875b0e2e1c1c1c18a311296084c00893fb13ca0eac4f58aaf050507660b7875b03b21c1c4ff8513094a248c50a41d982de5a5c136826b04d21d6c92e8587250208240ec84a511350766252944b04ae015c380863b0a26252c5018ee3144a006c6d98f3107e611fc041416f84d609b43ad826304ca009410a85330b9a25ac642816f06360f440ec823d14fe1c7211ec26b04da00941328263042a14cc3ad8c8512d60c6c1e881d906ee1c4c135969704da08fc24f83f308f2131c23184db01f50766b4b80e108be08f4389836d0706076490f8195096508f62c384b2842b0f14b4b823f0bee25e41a182150e0e1e5c2b7805701c257a40ec4215847e17dc1a189792d2e1d6c2878a2f063215bc2cc80e107e60766b4b8e231c5e27b476041d588ea077cb4b80e1004a1c5c38687050e221b7c9409477041a075434a94fd2bd611c427a821503b2388c4a188ff003638820ecc7110e2e5a5c070870d2bd6347c13892cf2b3a56c49e3963f0882076210ace2f1ad5075638b81df03aa5a5c07087110dbe085411e8e2f1c9508562b7942f0f3a085211ec71724ba248c0ef969701c2009411e94ff1d5a564c711821d2896071c2e582792aee0782142c0d107fd08f6b4b80e10e2e01f413892cf2b624f1c0e98d3683b3074c21c4025804a076438b8711047a015cab9925d04d227f2012c1d90e2e1c4411e805703aa5a5c070925d2502082c012821580ae25942388475163a5404629821503c2071c756402584d659a4012423d8e1a1c14388878d0f261f920ecc7170b0d0756280847103b2075438886df08ea118480d80e11f7a3ec47da862b0ec1076614281d9047a1c5c1b94285847a07542528e2e847b075438b87110a02085602b8e2e83c312b4790825e83b3077c0ec832e83bf1c3438287470aca16eca8e85ee83ab1c3438283d303aa077c2b2895083bf0f4c386870508e244dca868595252651dc1e987110dbe077c2b78571226e5434a1d9439090611d48a2912f227a41ec520839d2939077e49194770e2e018ca8e85f912d2173c52786da83ab0f4c0ea81d98e0a1c5c03187110bde248c6f841d58e22347c238950d2b3a44da0e5c6792bb1071633083c083670bec58e417b809657fa0afc3e928bd053e0ec81df0435053601f8ea0827f00f401d93f0827b30ec62e8ae92c8e317a07ed25f0e8d03765bf8ab916de591c5be40d79de63d44802829b202902a61c086090a1101ee4bd842680c357bc13482e10ed501667db8fb51f7a1bcc7b54051894a03f2026c04d07de09ba026c04d0152014423b805900f603840f181e700c250b423184a7093e126407d8a0901ae5a5c0a2405988ee04f406e847900f603840de801707de2a2c23887e12b76118c2a7853300b204fc3f38144827f3924740873f12dd04f606e8479285a01440548471093e129423180fb028a03f602b85c681bb01ec52c40d781ba0bea03dc0e12bde0dd407095ef008a09a42388479047a013400b80d72cf201ec40b967081f7410c89f91b91e6e470471391c481c7143c1a2895881bb0c5c13c40d7815e0372054c47101ae118c05440d7809a55f49fd8e5508c606ca054c9011d0101668dc90432a32427a028c47908e2038402680512cf208b44dc405188ee11c4070805900a20dd45d8409f896e40f202cc47d06f2171a028c0e10fc2153c231847d08f211dcb16942d037a027c02880590dbe2f6482393db2395027e23e942d002e526202cc479037a1f842a7846308fa58b4a16805100b23ae4a8c8ed080b350b4b16847708f211f4231847100a2016485788b3239d0166a16962d08f211f4231805900a20e4423884792cf206f43f085330a9e11f423b962d002e027c1b78e11015240148558e012166425c8378119005e4f6c31590070afe017c11c86eb0dc635543cf814d25ba121405387c5015617140bd40a9806252cc3e587d10f9a20f4452883f2a3241246fb9051207618aca4e86550afe017c1de948b0dd61b8c34b86070a19027e23c87e10a9e11f423b962d013e42cc8248285229d027e238847908c611f4b16809f200a389c420409f837a1f842a7847d2a32414467f8d0909b224047408d0280b31f842a7846308fa11c423c84772c5a50b4026801701c206f403080fb234e47347a183d900b101860f089b880b303ec028d0a7209a47347a18da3228d005e1f184772c5a0184231847911ce005c026847108fa1f84298854f28be014402c80d707ce027c8e9904922f2072c054409f813e038c09e80fd200a072c855413d9d72072c7a440fd813e038c31580311a2a52743e5888506c2219408c865d284103ee054809f01c7038c8028eb9110a245a071d5192156272c76840a9a1665464824409fa2e6221c81240598796))) (q (q (ReplayFast.packedGroup 6 0x32440b08b7f043e05644f089dd0dbe131c64a819d030a327c78f86730cce53b4959810726aa223409b81350f5a21d42a9885d25fa21dc226865700be0f6430788c907ee13040798258830b32640d38c8909c205845bf821f15f2146c252818518f9069e12f81a70892327a0d3c25f034e256c64c41a78e0e1d4c0b08b7f044e1c3c6488c8902b2137c62f8375034e31ac19386eb2566301c33341a782c22dfc64483af0e1e32444488c5f10ea21dc1d6888d10fa137c1138159032e576c63a873906fa112c64a83532606069c64783f5038211b2225c70f192205845bf8c89075e224462f95db0e6a21d49f7844b1d2d0ede3878c911cc2224443a874f18ea317c1b4819718d62be41bf867f08961c3c648816116fe056462480ed2a82325436b83b68893577c62f439d9022001c65241fb89ca24620b0c4a30dc6317c72f8ca1046207ec3a28af9193208a4a89888d112620742ff8351070e1cdc0b08c6b02ce515c0cb832100fa31d416185a70219058662f8af91932397c650870f19220d443a281fb204a544c44985ff112221d4446822913c227741bf8161261e129c63e83b3189203b4b59846d021a00b4050435198be0dd4377825e83f70d641188c5f070e1ce439a8e5f194232643878c9110fe3c7c3a28af90452008c4f089dd094e31f49fa8891112621d42ff81fb0cfa31d40cb8c6b0e4e4c3c64783ad0b32084410b844906a907ee57c8c990e1e32441ac887f193e3c7c25393f5111a21f4448887518be397c65086730e8a097c1a88c9509aa07ec227839d2ac24a24061807d0efd0e7663e8ca118be326478f8c9f06b22be43878c9108e22a1c2398c890bf609cc5fb868b073a1d1c80d91451b8a450a3a3d3f51122235c34786f10846501c824923f0efd1d160a48c5e8e535a9c73c470f8e1e12745bf470f89322be424b8c9909363c7c1138c7d01164fd444985ff021a03b46244707ad2e3282380c3270f69041e4488107098e3252377c9e113ba317cb45836918e91bae9c9924f29d91b8e2548c9e8b33065403e8def021a039c10d4597850a033c64441e183c2165c2cc46db8bf623a2367c9b30d9e52449b1948e8dab4d8c65a46cf94422c7235bc6b70d423d2c0be90528d6f41240be8f4e8a8f4f5c2a346ad844203440eb45a783fa4fe20f6c22d035e169c00381ec8d4f18c498482be89e31d3c27893bc8d3b138cb4580cf2c25106e35c8bcf1aae163c2c6841a8d2f1fc42f741eb828e07aa0fac8790f3212240ff81f5021519de441916a8ccf46dc78694ec8927190432c43cf89260f3c14e82a91f3919769d393008c9f472c12a911a8c7b0aac5e6463b811639b43cd83e08c6b32245788c7718862f5464545bf8d42429220ec41d0b7d05960b28e068c2b154c6a743c58f620f122fbc0b7051d17c616e8a7c8bbf00fc39445cd841221222e2c2130b89172617682ef209104562b28e148143028408a40d9854203622e3c54314e90cde2e5833680f301bc03c45c58412284215cc2b91679168e0678b430bca2d1a2cccf23162d165e2a781e08adf0a1457d80d515c5153e14280d515d110de653843718a9151e6c38c8a8a7332345a38d3f1b0a4ca466e452386d24972289c9471cc207f4493888e8a0b53dc91e891a89cf06747e544c78d9e13d448a44c389be5552245c74f2a8511be3a793f4874f2e1c5bc846f17660e9c5db8bb51586396425685e50c12172476396ad04f62e7425d8504890b0d8411184e30bca18fc3959664890713bc7f8447fa5a62372237cac3176a0e9c5db874d08de12b431e8b790bca033c9a28b8688df1d7caed8b9488af488417c43a7976a2b0cb4b84ad0c7a2de407080cf170e18249949343173a1e541b6924124ba3efc1d3925b1766134415096ac874f2de45da8ac30c7a49745c380cf17660c9499085db0fe62e721b9c05f28050dc65148f2882df0aec52d817d01ad03ee04181f103a6097a028c1f106e5005e2fd8471002e1284252856f0046248ca3b89f32a3a17bc5e8878d08f23bbc1d5962d08c6131c00a80fb2d2e0dc426d4017954215bc01180171246269ca8e8eef00a258b41dd816e80a3008c2b794771542005c49189a72a3a01347778d7700a2018660589ff00ad01461f680230ade11dc02883a709321a4c030816f82de09e2220c77d155a0aa41528f1088734ebc00983aa884f29b453741d78bc63c9a087c0410c6a372408781d6881b1744931829087ff431c1f3d56322f9009e07696472bb2167c4469241004e09e21e8c8e928622aba1e7cff1053644221e6cafd170632046508f2d19450f2e1e5803f006e3f321e5ce71211503fe07f843d01360f3a1e2cc191ede00d47fe433ba482207419d43c18bf60de407043bd8d621adc51f4373810612b21b7c01b002219da140c3db0ab6532c14087450fbd0d5e0c293f4868b31a430a8c9a865f1aec36a86b314c50c6eb2a92b4836b17b40da85a90fb9075e94780b303ae26d41ab412b8afe04aa18cc999133d002e40092010606379c0058ee4862f1a9c58e42b99ad235846088e591ac9099e26e880884c71a84a6d415f8b22057a11fc6a1024508f676d88e0842b16442dd4205890e1fec15f41df842a077c940820924ba5a5c3ad802304e616e42d989c300ae08144e687110ba2173c9a4884f01c2074c12f80e501064594237944f1ae9) (ReplayFast.packedGroup 6 0x167c08a813d14ee109ca91832e88b7079c0f282f48837182432d44098bc6137c96641f183e23bfa1dac8b923e10e96654902486130e7c83d42d7816a5832117c2171326125425941dd906a116a09fc13f1ff9017e55582d68033006435c805f08360bbc2b3827703ba2f3c17885f108e6164c1d2847706ea038447484ad0612169c3a092d10979017e02f8019179e1ae41da822f2d2e355a117c567179e15041d286b92c6214f4239847b2cf2119424a82730b2606a4259822f134618bc32c82f4876b11cc23d89de80bf017c23d856708e611dc07083d100a1017e00c8bcf0a821ae4b18853d08e60e9423b85671c8e11ec232805f134e3054993840880bf58c402f8e850eea102202fc41301c2014200cc47307da017c00c856707a217ec35c83e90826038405a861101be0ed40249670876b4ad4a35845c8033017c1f680230ace00642d988e90f2e0ed2307cf1702fa40b22dac7e70e2a49722d3c0db231d12f6a4490a31d923ffc2ad958702fa12f22ccc6090ea2188a02fc3f107d20f4c2cc85a704e6017c2ad847b17b20e8441d878929123b2484a8dad1ffd017e13985a70b320fc41f483ed07a645f478b908b00be1574a36847b2059169e00c83ed07a6463ca4482732145036e78b908b218e4444018830301b60ffa2ccc01907e20fb41e991431e0244bc019855b074220ec3ea8273297a41ea2cbcd8f0329153e11494011efe281a2a6c4df23d514e63a784df27710e5e1ae827d27e60e5c6ae4513844e5612260d0a1239246ec37991c0890f051c35a4459863617ea227c6f31fc511366208c7b16ee2bbc64080ed044e4aa46e9444b83e22f7a224c06f1dc10f96360869114a108562b483e5042910a636686cb10c6274a115c14704560594488809710410ff63ab85b52d790fee3858f3687ef128c28143f5832625ec6c7431bad2e038200cc0190cd217ea00cc3f500321ae418d40199c8e1c4c031801887eb16e46e381df14750f0e1818823100d09861818261077747f419643b7923e34121d4c5652a3a0eea1a9c89b12c90d461108e61247a1a7214dc4e30a2506c6640936319a5043608685ff090d0406011818b0326025c04a81ab036204044df404fa26e0ea4711804f0d2a0a6c0b9827129f6050c1e5808885370f4c7118e89009e1d7434a913707520a6c138826b29f6050c1e5824d0fa22064195830106a20c0c6b7955329fa265a1a8d0d1218e3e9c865429b809e0f4c7118e890d2a44dc1d4827129f6050c1e5824d0fa61f4441c88a510320cac180829b0cca1d7435e86811d950a6e34a83a908ce11d43328e2913a6195448a862b0db626448c4404fa26e0ea471183d304e253ec0a183cb009e58140c884750fce12cc54f846708f6518c714873d049a1f4c3e88839114a0a6c48a86db13221a2c16ccdeb23110a6e367893c809f388c135827107520f4c14d92cf009e0b64334893d06a20db4389828f1f2d0d4653b93c703a50b66711827104d60a6c027814329f640d464b87d310720b6458e831786ee0bfa16cce29226e0ea41e9868b13da0d4c3508eb52c8207548e0404f87a6388c744903529f644dc1d482d91c520edc7149137028653ec81a8c970fa2206445287cb163a0cac0d98deb05fe0c0450683691d9627dca19862729360e2c8dd8a731cae013a16cd137028653ec64b87cb24020ea416c83170bf6151c5394317864e0ffc23986db0e810b661d484730db60e9a14dd1371c4609c40a194fb206a325c3e888190fa620e41d483cb004605cc0c58193012e025404483290cea0fd41e187e70536397c36d83530c9217ec53984ad1afa020c11183691c7a06ac29c85a91f2e0d4416c429b8fce388c0c9818b075201f418b829b0db60d4c2fd946b081e3e5a14dce230326062ca7d83a90b0e0db40d589f71f2e0a6c6e389ec87eb44dc711827102860ea41e5903529f605cc0448c970fa620e43d383f52d2e397c2398e290d1627b409d854f0f550fd689b814307520f2ca7d8173011211cc71483b78d420eda1f1c5750be10ede8c687410bf659021d7c1f323110ea671183d304dd0e36b2194b9281240ca1a9ce290f561a2a16cd4fb028627dc8ff8a04834f069c8e542598c6a0e9a0e0c19b0d8a14420d3c935055237ea0c2c75d2bd505862ae959e829f373c16c410780c63a32079c14f12c503262c895e480a7155c3b140458aee014c8fa804508f23d8a022c0c9008a3a6a064c0c91f563ee40be962d07a60f8c079805f1fb103ce01781172c490326238857705c209c474d82691f1601747dc817d00a634bc79c83d30755029e0d381bd0e1e32440b08b7f02b2029c57c85970192327c1938c5f18d6065c63a8c4903361532064c1a715f205845bf821f1912129463e808b1cf217fc44984a115463262053c0a7034e32240b08b7f0e1e324457c849f18fa022c7be87af0bfe39e2053c16116fe069c10f8c890e1e32440ac89e113ba326427080f3194239843a78a2b112222344478137026a1eb440e88b725fa03241db837d0d8a25dc73d933b03360d7c7c38f8f2822029c46440c9843e398444887ad25fa223c42d888d10fa235c43a8a2b026a04dc3a784e10ce60ea4325864d27de21dcaee805f07b215fc083845910de1ddc00788370a5e03241d183fd0851041e97a86bf07f60e32079cc5f1932069c64484e10e1e)) (q (ReplayFast.packedGroup 6 0x170c14e855d0de204bc7c1828b0006027412587d110520d9c0de930a825f1bc441383c906cd02ae07a808d21160a742ae80aa808703d4046908b053a157402180ab9f9a0f2c9a3404380da3c5c006808d21160a74021912f05c60bc40e1911080db003403680071f9901b6046908b006203d414e855d268d003607a85c3011a422c14e855d205a00ec036912f0c1e092c3e58f8305160034a10406d811a422c816803b01ea170c14e855d225e092c3e587d31f0648043d394cf05160a1c9368fcd001a0274055918300da04e48aa93b5025e06f45748ecd044a05dc2964139827206f44264139811a422c816803b04961f444148362825f0234845902d00760b949da9111037a0a7c09c406d80460104046908b205a00ec12587cb100248048c881e524fe4624888812f005201bc03683ff060207cc1b782fe81eb0234845829d0aba0cc407a8fcd031e06940f181e523124654a198301011a0bfc8459191205a222c3e888190f9648048978289065a05cc30781bf0d5e0fac1ff4289811a0c048459191205a222c3e59201225e1a2c13b8f170c1e09b486380a72766558c2c283dd0e310796046908b232240b444587d1114a0a2489741e3834a4644046908b225e063c19885c3053a157411a8e41024a07949d2943305be0b8c1c5862722aa0cd437889211de21f2c3e788b103c617aa0f2c18f024a03d47e68049034a4644046908b225e0cc414e85db05b6378431382d503ca37d40b3865d120609b48c641e5816a0794209843685b7023484589210fa22294171915523220234845847508ce462cb089188834b44bc046908b031e0cc4a27902d0032463432080f51f9a1aa43e8881905b606f40d283290602528416f41a5a05a023484586a90f9a20fc3e5920102e6183c0df81a528850b6e0c78331289e40b4046908b0aba5464163c4652311069686383d307d6069419383fe831f03d47e6808d21160a742ae9111066645540c7902d0076092c3e5920124ce0a7e89781730c1e09ac35790c707d60c0c1f3418f81ea3f341999155011a422c14e818f00623c5c02182f1225e070e8c882770c5a070a0c7c0f51f9a0ccc8aa808d21160a742ae824b0fa222940c79191011a422c23a89252315078e6118242831f078c178818f13cd06fe135860e81eb03d48c881bf205a028c046908b053a176c12787d30f1e11cc046908b006e030c8c588e9226506fe23d919081eb03d4816808d211600dc14e855d037d090e34c869f0d4214220e1c903231906fe12587cf116210d414f40f5811a422c2ae829d0b8600dc05188d3048606fc0e180f511161f3c458843508c2462a07ac08d2116222c3e888a50f9621943ea87d3046a39041c591890c56236408c8f811bd61f0c3b795950d861d2c338860d02aa03d4288428991b237ac30782770d15090e046908b053a222c3e788b1086a462c01b87d30f4e401c09dc461231102361218fcd027644bc046902d04e609c46e587a305da1f648c68f1704d246443458535231e431c14491110cde2ea46f0830121e20cc4a6591ed299d0a26161830300160b1c58e8815100a0cb40458b10811b090c7e6912f026609cc1388269231a3c5c30790c705124444181808d10360ca2144d18d027644bc170828907860ebca298641002a0b6c18083bb29950ebe8c6919112f2389c1d743c382760b84897946f07c64642144c13b0d2a0f8c345408d80ba00d43c3808d01221e9c08b83c3027216a406780a684c3028c97d8288848704ec89782732baa1a2c695824305c24444816811704e209a478b860f0786431a121cd2b205a09cc09d95d50d1646448c6912f04e251bc1348f170c1e431c713858100ba4624130911112f207ca09dc13b1f9a090c695902c853f11d48c54243848609c478b424382763f34139804b225e4554017817d0486463c22e8269218e0a7c897817d23221a2c3788f1288bb04ec1e48fcc848704ec7e68243079306f4070424382763f3413490c70ae205eca14912f02fa09cc017804b04860a7e12a9111022e0c0c433813884870174897817d231a00bc09991910d160be42a98e27115646248be8243091a118479c87c707a60f2209dc27308ba463c2b8912f231a04ec8c8868b053e40b49e582692222431c0058303102a0caa14fd18d02761a2c22e918f04e23c5c061912f22aa04cc67e817d1b5e43c414f825f12222dc4aef8b808277030c22e918f04e23c5c2b8912f22aa372c816860f19fa04ec62b87a10f06263c8be85fb2d2e1c2412f8595053e43c42648a0288bb030c8979155055609cc1388269218e1174816860f0c7a2f4c115969716e22e0c12886f123220954888831d1c1511768c68551225e372c8c8868b0de21174888866f05ce2c743c68c6288bb18b400594a687f70b8c816412ba2fa4634027812a866f25c42d48546865f130482241b787b235e209ec4711e8d045617f82fb06d250ca031d60124ba018c00c827305fe0cbc1fe82730b3e0454213813c822b06dc08a432f8b72077c718406384e6001c00c832f05ee049419b8a2d00320cbc17b8125066e577c92e806310fe29dc12f847511d20e9c5788c8d190e09dc27183fb115e462c045839e866f077c19b9622865f0cbc0ef85fa865f21fcb0089e724ba167c53b813c822b288c5d891c280c711e4238827324ba006417f85b900c6) (ReplayFast.packedGroup 6 0x2348458f170062002c0a1912f0d16183c0444043800643c4055808d2116002c8c68f172966036c2eb80430fa22294006918f231602cc8c888f70c5a36fc88840b3800643c405980ab01b6175c0218d2d205a462c8c1808d2116002c8c68f1729661f2c43280f505ba4444a1f82c681eb3c5c006918f00164634046908b17620b9489780f52221010e046908b001a463c8aa82a701563c5c0189183008651148c54043801a463c8c185c122aa010c07c85e3011a422c0558f17006211cc8c8808d2116527409d40f9811a422c006918f0156002c8c68f1729661f3c458960308e6464206dc003024243c2055c00321e20276059920a8087000c87880b324160234845800d231e029c1539155000643c4005918d1e2e5094b2b833106824444a5987cb100202741b48042813b11d4239902d24fe4642021c4131a1d0036005800d0d1615b400194df21e1003606d8043001a002c046908b000643c404e8b1d0156455407c8fcd054a04ac0878279081a0b2ca25410f811a422c055915501f23f34152912f013a003458e800b231a036c00190f10c8a09ac863964b28aa31b41e983032222171452293c681f3000c9e490f081b7000c878808d211600c401d902d0796043c78b40ab813a00341b48b1c813b000c99c90f080870034005808d18ae1a2c00190f1163a4ce41a6834905ed00360058043001a315c4e940438e86302ca7e400d80164634046908b225e000c87886450ba209043ae93c9278e595c28783cb0036111440696610ada45f402782632321002e00190f10032002c34a800d0aca0274a70400d811a000c878800b231e003484582a91f9a0a9c8aa9523008500368c7808d2116000c878800b0032464400680b3015618b488889210fa2229454886f110be4552055c01923220234845800b0d2a3bc400190f12a46002c00c91910de24554021c6630bdd0036053918f00324644046908b00161a547e683cb001a1bc437486e122aa505c00c9191011a422c12787cb0ef6167c00190f11c8218b431491110a120d0430382950802460a006d18f00324644046908b1f9a093c3e888a51522002e13b800b00324644006853b0b22164c021912e80db39d40a7400d84da3c5c046908b003246448978bcb0f961dec00685330016463c2db8043000643c4b2b82930242460c00d84311f99010e78b808d21162f2c3e788b1231e000c87880db0886595ca8b8121230629dc8aa82030b824952006c08d21163c5c018800b231e00648c88003046a39042dd826d07a6431c02e912f2432500c5e5822502f21f2c1f4883d240245f41ff858b077e4f943b9830b1d4e03e43fe85fd127d002e00190f10ba2292a001c08d2116000c8c7912f001a455400580192322158403680432bca09b413b83d3218e3c5c2f98bcb0c1e1f2c90083e907fe0c9c1818b1d05c64442021c003231e00348aa800b00da09dc021406d8b1e16344ff947880873c5c001918f011a422c005801923222f2c3e888a500621a542b08565149a1aec35986df12d613e4328862d2312276c888400b8006463c897808d211646340a1800b0d2a010c8c880ab205a1aa418c87cb0fa24624900881900da0c043c6832d0c1e51e4a1d826b07fd01b6036918d011a422c055902d0d521f44452800b0d2a050c0219191063246240f99411222101b608e912f231a023484580ab205a1aa43e8881900161a54180832d0c1e09ac036411d808602ac046908b00161a540a19191205a0c6408a918880db4634046908b015640b435487cd107e010c03682788157119c8c48043015644bc046908b231a464444087d1114a18ac90240ab811a001c1e540438006463c00691550e2615b41de800b8006463c897808d211646340069155001615b42f89111008602ac58e82f104d640b478b80f5822e2142055c003231e44bc046908b001a4554005856d0be244448c684652312047423d902d0d521f2c3e988010f4e57cc19386fe8087000c8c7912f011a422c0069155001615b42f89111231a050c11a90c70b020c0c232838b231218dcaf988030a5222743e8852f04ba09fcb21400ba25e0234845918d028600348aa91910d162c7402190c704f201b445388ad00161f548888c9707f501b6006915506ee463486391910006463c897898b009e1a2c046814307a601b48c4800d22aa51e4a1c93c50156444400588c9282102ae171811480db4634897808d2116050c0069155063240b41719111001623246f54043811a422c8c6868b2322050c1358f1729661f4445282d9225e4644345808d211646341358f1729661f3441f861522fa1f444529205011a46340a1852b0b5e0f4c1c9400d811a422c14c800d2322010c36f806d231a1a2c769964280db010c006806d013b1b7c8c8808d211609dc78b8ed3179501b6046908b053200348c885610006463c89782490f963e0c72080a700da488c8c1406da4da231c19a86090485010e00185fb231d0036001918f011a422c14c800d1f9a010c0368019231a590c3e58f8324ee16f458a406d811a422c00c918d2c861f4441486df0e220d9c0e6918a80870034046833106664444a27835904f611cc07d400d800611648c74003811a422c14e85c301ea00340368f17008645540558003232200648c696430a4a1f2c7c1828b24da02748c182c923161bd456783668007)))) (q (q (q (ReplayFast.packedGroup 6 0x155c15e86a1227a1bcc89f42bda37e4714a8c81bd039201b400541839b7a406a0a6c5bf20f503c61c080ed08d1023e15e808f11be2264594814d16b22d4c0c18acd085603c42d48b5683072d4c11394ef16ad023e58f82bd16a60dd45728b29029a2d64111808f159a2d5c71c80f1894e2cfa047cb59057a2d4c3d98813165205349ec815727c653d4113818300ba0b64017811715ca2c7c1b48b350336141c49d8937161e2d5c0788e39011d0af6594814d16b20af458742d986ea2c7a15ecb570c122bf424f8497167e2d242d48d130bce2d1a0a6cb59064e2b3458f814d16ae0dd45728899057a128c5a942bd844653ba0a6cb1f06d22cd41ba8ae503362d5c57e8359161e20943ff827d2ada0af209fc14d0bbe04fa16ac4db1b250b2662e8e131875008e01184ca845f008c11742c780460fd2154c0230b2d0a9e0118d8e854b008c21442a380461a5a14fc023063d0a7601189f2852f008c5e84295804626aa149c02312110a2e0118a188513008c4f7428780461b4a13fc023102d09ee316872324dd09761e38d4280eb0dac03a8518849f11c4ad7418d86fa0632125d3c50b5a12ca11ec2e9002a554a032c30300ca3b92101ce9b05563d2a0efc0d30a71071663e827b04ba303c12582031abe08f46ac824f16763a2c68395b704fe077c69881c506b6370c6b2427f8cd20d0a13dc27b047a356412e8c0f06b2080c6af80c31c1a1edc44782232b66146a13dcb3b047a097410195b304963a2c7f242639ec23edc0be8e9884bb0974b4b8d6684bb31f4125825d1a0e0dd40d4425d8406357c5d58227047a356426a86c3045a092c59d8d0702960dd43178d311c0a0d7444692bb103a192422b424b8496093e6b382031abe2cec1148d51199e03b429c80d3014d092e59d8501181e3544068824181c2002a101c95b047a3564607820301ee359a11ec23d1abe093c6b3874f04962cec1148d510916137c278888f181e22dc120836b1a6225c4a05424b8496359c127c4c71a0d092e1ac8b3b1abe0904607829b014d090627b81ec847b13bc3f34205803209e20ecc48f1bd1074e80582ab1ea507363a094dc822307641d44101ac8a12ca064c6250ff2299c9c840b989da223204cc23114ad02361a0868c8113023433b406d83f24ed202ad2ad08ca427201fc4730e6100ae9bc8002805311d4474400b9f66081411e8f730ac60e6c1e5800b007e02244f6827700163fac01f8205047a3dcc2b1839b0796022412687d110320ca418089ed0d2a008c4148e9504823f5ca2583e902be03242c88f892caa3fa41818fa900523efc1c1889f03ee3d7402a802b02225082014c359054e1bc4036400b840a0e6c00580290bf63dd43888aae80530404102823d0ee23dca005c101014e3fa40e685e3040a0e6c913824b04ee00fc0058b6f15722e0c70985b516f9002e102823d1ee6008c91b803f012a025c04c819101723d7401481110015073608080a7049609dc7f48fe70c3201f40e68f9b0b8608141cd823d07963dcc01f8c43074e2bc4076839f1cce3c742a285a90dbe321c2578546839b08141cd827b2cae48bc6218af1263e0422080c24b040a0e6c11e803f03a63e5c53b96571472173491783a702020e144df84430ba607320e9c23d0ada377ca6f81d2849708f47b982051d2a00644aa8fe684830f5c1b9423d9f6609cc7f3820504e209a474a895f1f1100fe01f8fb3064e0904102827104e609a474a8fe7047a3e22120c24b007e27b413b803f1f6627b41028f730ac60e6c1e5824d0fa222943e59201064e1a5474a817d1eba093c7f593b32ac615ec2958fd707d257947f488f71be500fe1208271007e092e7b98205073611cc3a088e91eea2aba01fc24104ee3f9c120803f04e23dca01fc2051fd6157c1cd803f11023e9c3e987d11fae20e4452825d287614c42338f5d2226118429386df07a10906102839b1d2a09047d9817d1eba098c7f394ff040a00cc091824a84c73dcc102856300323fac5e587d1114a119c12ecfeb1bd63f8a127c26d1f11092e23d8fea848309041398fb31fd63a54102839b1fce53fc7ea8205006637641ca42419d2a3ecc0be847b1eb908167e684791f9a3d7423b8fcd1fd608147b9856b1fce09c474a84631fc6389c7d942059fd63f3423c8f5d1f9a11c4231844f1fc907962b483ed08720eac2f7801303c9080e59d80a709ba06740de82212bce3a2c3dd85ff2686333a0f9c38104090796b18829683c713942414037a972091cb2180371fa107361f5850f091e11220e1c3d328ca000a0dfcb1b146e029a0d2d043238a427c8dc818f8ac20c620b0c56102c105561cd804282a7054c0aa876e831b066c1034177800656bc184414f8736492c2ad85550032471a09dc741000504e65f98860825f179c6d5412b8a6e398444787b709c653c415191e0824319b4276411d9bd621b4b10410fa1563ddc211908c81f32a1cadb40f59ec23d6c28a8f5e81b73b1c5d040b3a1563dec210909081571c843978724814b022c2a7408d93421f22029c5690b75010e23c8002801700ec37f80530f4a471c3e8855d0495000e006918f011a422c0058fcd07960aa412787cb0ef6000c8c1922f0b820634052841d08063c748c581bd096a1b7c28183f7093e128412c40038006595c878400b808611cc0558043001611d4816400b8266) (ReplayFast.packedGroup 6 0x25b40a6d2410da20b720a1c6c503360df40a1830d060e081ca9741438d8a0df422a8127104a0c1473d40a38c620174051802d033104a691988c2824f08840e0410f96263b1c57440ff92f2257204eca550e35026e08784250fad019600992cf28a6081202ac5fb238500fe61a80cf16a900e68a191cb237a1a3c6f5403380c20fbc0018033001600e41f583f107a6053c55a826b007e0e8441d88330faa20fc03289672142425483d905900aa16fca0e4065a97a428a01fc26b07de0fac55a8003001600e41f883d3007e23a421195af00ca11cc3474065ac82348c6798ee680670fbc00183d304e25194019403f807e3e5c213960926e6104a01fd657013a48ba01dd489000500ce13783eb212a00ec00c804d0286000c1e9803304d641ec82c805508b200fc8514055803242842bf8d6d074220c490080652ac641d41808327001201547ff40418032013a019c0331d9200ec23d95a68077049c852800704ee42842a980ff1ffe01041cd95a700760f4c71685a903f201bc5cb955902e6064ca15909d287627c4094843d013500ee00390a504ee428401d95a7024503fe07f8127809a000a07fd0a504ee42842a98fff073603fc4c388371066229441f836720f503fe13b804107a6013c03781f92ab22e5c254849d032605340d9867b01fe049a0f3c1e700150d9e90286a10b550d4e82391bd238e3cec71391428127597c41d835301250d8e57085e515c90d4e06787a8869b2db42f28b6886932b342f28ac88687291c58c4315862a2eb40a984a31ac50c5668481531ac62cfc0e2925d19020da41ba831483630d640e74153967e06c40e2405b8eaa258444988bf0bfe223440e92411132067426b82290702182449680ed01e20b0492d96b5125e503c47a805b0b02028c065855102a6036219fc60708350cee53590d2866b1bc48b3432f81da0894285432d9946345c5ac4321814e321c6218af1138a0bdc1d342fd9fe63fb417e8fb6863f11ec70f431b89c21ca218cc84b1e91076e070891f03b612446494315844a304c69a80cf2642334a189cf0922ce44948ba90251c4e45b2184c42300150bde30480ed070208a4a77967d26c624acb238107111a226403f80852482496c31885c30146054c0cccab303321e2a0a9c50708da532c0a987de833303b40cd81990d4d03662e180a3005a024418987810f0a3e0c3e280d90d8e3d52178c877108a0f7a073c0e72cf909863398c6103fe041a11dc4e3256e223c45b87b7111a207444c874f06fa4c4473d819b2c261b148f080c50df618b411d80f108da03ac13042ed81c20a1400541e185da0a0cb4b800d03aa19841b6841909a207846578bf9163233e49948d1883c307541ac82f705e22c4c0f08e0285ef2b4c5fd936317c10bc606792e51c0633ea176c2832d2e003462e825f03aa0d64330836d014e314420c8755033613440f092da85070ddc0eac6610eae0ff4152800d05061c7425781d480a323a402842dda502496c1048bfc85b319e428e42d58abe5652163c18b058d0b3e2f48396857b1d3c2a642a3828e4a2214ec4f303d90a5e0379606851705cc1f24283895600320e5d363039502861be833e806b00d4050425586b60cea10ec0d50b450766b20800307b648a20e6c22304422bda0ddceed21c2441c11f9102834b022c381418f86d20e141c181ba83070dd4ab54107acf65aca07dc6650eba018c144407985362fea012c0e1004901de3ac85fa80c3003402bc45f0bf5005e0c18f6280231d4430e400d80220034137800b0bf6015c00b827728ee2414717804f287250ec037849d27560754240405784e215b4239845929be1c4c23d80fa801b005c2fd800d08e611643898f75155e11ec028402583c2002a006c011094a015c1e083d3002e09dc13885fb001a002ca32814d2d2e0472008c5fb124651dc22c80110aca0a74151835300165a5c48a81e08023063c23b85fb031e1c4c008820d2501004601285fb031e15b42fc810728ee0a5c7ba80610e6e0fcc22285c7091e076478c80770022095403c418f804a12942fd9697031e1164005418f804a015c2fd837703c101867598060820f00943c995a10e86302ca3b85cb0bf60a2c02b8e8304f2343476c889b06860ddc1c196970e7e248c1f98f05087e35fc1908211099a0b52012c5fb0636005c2fd80250222063c3ec8dcb08ea51dc2b8875b020d063e74185cf001600340c781a52d2e38bc2568ead03922a9a0d2c7172d2e38bc2568ead038e564a0c7c4171d265a5c71740258016044400b85fb031e09e400b800d0842105c0d2804f154e3a4caf4831508e61c14386802508761a24af5821c834b5a5c4e7418f801a0734141411d8ade12b464580cf1689046606a8e44817702ec52240c9acae032204fd4411122235c4078753064e055ca7a8d95180e499201dc277029900161388005065e053416c8182800b09c4002803b213e429484e90a10aa637ac1c8862b02322324467811d0f4e12d425b898d2132002c1359059046e16043e285bd245500ee13880050982155c1388005034a0af401d88810fa222943e988390aae063c44491bd013e002c75a80170005027e020847d2bfe000c16791ac800b4124821904520823ffc2a98deb1192234443287d51102393c0028ef500065884480809e85b7060c822414d829a428216cc271065e)) (q (ReplayFast.packedGroup 6 0x3c407041fbacae07be0308f9683db31ec6388977062903fe3ae94fd01fd079e65c8ce503423332020c041038101b6019806c8377053c0d6c0e1035a146439a8355143a0384003881108e6070201ec0031d86078c1509011007a06ea0f1c3532395070617f8024837f2fc40d9cc3326c630da0ccc1970049053e1b4802482370f6c319410f874e015602a814f178e043c5df811b09c2134c5b481ef1775046e02a814f178e5a5c02a814f178e02b40878bbf001a029c0698b6901c2066408d81d51f822f1427a875309ce2eea08dc055014e02b40a78bc701a60db45d1819b023623920ccc35b004a2e8c0c9c6691855053e0568055021e2efc11480a701a614e408dc0ed1719043e0568055014e034c07b85fb178e17a42508bc50e96256c5b480e109ca24747f884ef1775036e3a684e506c203660fd88c311de4b9a02ac0ad05da036c3a8810f0bce02b402a80d901ee046c5d38b91281e1fd49cc411b81b213f41ce40d980aa0364b4b8bc280ab043c06c805502362e2c0568ec711f22e8445c933f0975046e078829c80ab043c06c805517721d7c5c48ec70a322e7a02ac6df0bf6036c08785e7015a034c06c84d9023604bc02a81e722d104be1ac925c82371b0c3a885e717160e043048ec70a1a2e8433a8025032e2e6a06dc10f01b2046c1bc836b10a612845e180db1715046e06c960124ba2f02087c0d912b62df2078c3750049036605680f101a625044a280d904521d545b7860911822e0c1bc81ef16f6134c47e82d916e903c605680f10bce0c9406c810f2d2e2e42087c0ad0bce0c944a689490452122c26f81df0c7e0af409c888f025e4ba401280e90c0a180c2a987ef06ba577c0d98b8f0c961f0a078c0ad045203c45c186dd16dd03c6b4b80d985da02b601a8ab7074e2ae407080d5001501e607b8acd06922b243a68035156e0d840568ac509ba4eb447688bf00f102b655c80ad01ee0d245668035156e0e9c07085fb01aa078a056c0ad159a13d4563800d157200d455b8ac9074e038406a85e709c23fc2056cab9006a2adc5638485159100d601a802480f323e455d4035806a0dd492e403586ea003401a95b9159900d60a58ac9074e2b1c3aa8ab90bce577c565807906ba2b040cb8811157e13dc1bf8675158a1b0c01a850c80f32b1c56484df001a179c8b984f7158a496401ac6091575009601a87e709fa009202dc05b026a182a02dd2b7111e1edc114823b026e15f201ac10f00f2016c5b88193029e02b458e811b189e0c9c3df815715d2036403f92b7113208a44d689b118760b2401a80f0823701e4087814f15d2016c056811b03264adc4469241278a4e2461d40d980f2043c0a78ae9032624bc61d40ad83c22ec40cc405b895201e402d8c5b163a06640b9814f15d2043c0c992b7112622fc446881d248226b44d88c3b05921824497925b0c621664ae680c30b0201742d2853f050a036202dcb1d029e01e4574810f03264adc44988bf135a26c4056825f1876573402d4199829e01e4574810f03264adc44988bf0eaa503c61d40ad80f25a5c63186c3163a053c574810f03264adc44a8755093a316433980ad1875064e03c819303325a5c4944199832601e40a781ef18c6137c62a419380f2053c12f84e100f231520a2c6610831047e2d086051a95043e0538079823e2c6c0a78cb100f22c740778d0e80f3047c58d814f021e07543ae8d211c1e01e208fc145023e179c0cc814e828b047c2f38b16820300cc080411f829e051408f86d5163d047e087811f09a200349af871f029e064c2c38aff182e2af20c9d3632d2e2a745f084d71959047e0a78193256e08a43aa9351023e329a0c9cb17023f053c0a28193001f1d5411492b72d5a4b3406991eb11222234447889926a21cb439586070c0a180cb58881d10fa1fbc42d81fd03fe03a40758001085a10bc1c783db0aaa047c0df84bf080a2b7442c885703661f0416286c7001e18e20dfc90d26ca101208fc23504720aba007c55507b60e3c0df87d5036652cc15782390666003c0e0840510aa1dec452883105aa261c08f41c1897e114446482d4837f2164468840505aa12fa0d9c7eb0faa0a34a5982ae828b053c3aa85e5036608a40a292b725d25ab49668139111e4d441ae86030aa61fbc42d8ca701a60af40ef842f01d200041ed81bf12aa0aba0dfc7e30519051636f810f09a2288c0f681448367053c58b84df0bca064e12d860915fd043e0a78359021e06f40c9848503662c7c51192e4836706cc58b836d03662c4c0c9810f037a053c78185048367053c087835903264b942708199a6c6329a0c9c10f029e32c458d80ed037a06fc111829b268634843ca836d04aa33ea087c10f1636053c5fd96971a420d640c9410f821e06645699697163d0666087814f0eaa06640129697196a182407683891a21043e1ac814f0dbe043c9748a2306d6053c1ac810f25d2137c67b8ec7194d043e569836b021d06660a7822916362b4cb4b836b163e043e0878afe83270dac67d86c504524bfc687414f995e064c0a78d1d18ba346458c860901da23e47639333117233e45fc92411c1e06b492d873517f9064e62e8d19029e34742f2874d1632064c67c836b17f20d0c1109345195d064e62e8d19029e34747638cae829f32bc58c969717f2088462e83431a324d0c990879519f2) (ReplayFast.packedGroup 6 0x7c9e2868704ee28cc0708b851a49007e00981fb006a0094aef836900360e0c3ae80c100c2019c10b815f1d8a54e413b801e80cf004c0fd803500360094359875d070601ecaef806100ce3b2ca508f9680cf006c0098383006a09dc022821b00c21b640fd875d0182189c2a186432b5a10fcaae92d1282a1d9a022c01303f6018401a80252bbe006c0248211042616b42e28277008a076c7cb40458182018400fc0e11a49006e0098383006a1d7406089d3030a1af44bc8681003607ec0fb8a99009d006e0128271006a1d7435e8683030a03041298289128600d4aef801306d20e0c352818513a653f43ae80c100c2006c9fd828f02fe17640c78407144d004e05d803503aa0304250875d10fe018cb0083870412004caf7857708f203ec3328471009a118c05a801f01fe008414781de803f15dc29d802304e24d24b2b801f008a019c18982ab05fa3a62033c0670e0617b404585e51d5206fa022c0610092409482481d3055608dc07a8044803f09c4030810f003e41440d28eb8803f34f4138801f0eda3ccc18c8e9c803f05f40458d9915c9004e02480350eba0e1c10585ad2c02018c05d80131a5606eca50801f29fa257405a401f817600d46f18013809200d43ae8387041616b410480bb03be007c2ba86b106e2004c4ab401f818202ec138803500c61d741c38061003e274c2ca8a2729fa077c106820904061cec22242038176094c01241df80c229920b7c061040505363328024817700d402b80bb2c0201b205dc057006a053406040b7816e02ea066c47701990536026806100c6001c0dd82391c2254e417981c0819b11e40e040798296009202bc06114ed00fe23a8f24806b015c01f803500f22d4458680cd15c5045e1bb8024819b182446d8b4480f300d40608057007e01e430480ed019a4d8c3ed40cd8182015c01a8079007e03347e78c3104424ca49a18d430f2a0db40a640cd8182015c01a807926c600fa03cc03f19ce2fbc3aa8485019e48346778b8f0b0e0d6497284e119b500d60608057007e5a5c03c8035019a05bc6778ce7171e1d3490640cd807e5a5c01a8147018e03346638cef19ce0d7436282290986336a066c0ed020e367c7638d42806b2c345ac80351d8e051c59980c7837625d203cc0c32d2e06f40608057007e01e401a80cd018e05bc6778ce71426285c5c7874d0bca08a423780a51c2e2234235813303fa03ac40e872b12ea331c1ae833d022e4b720b7c0c1006a03b4087808b044a4ea46cf87551c2d00d65a88b0d16b200d42f28c1680f3030cb4b8057007e051c0f5897509a201e45868b59078e2cca03cc0c30456051c4ba81eb09a20d64b4b8057007e01e467792e919cd01e69b1825d1b3d00fe6cd8b5519d608a4076803f2d2e36840ef8d82807f2d54076822900c200fc61a96b305361e542ff8da104aa224c6a287f309a2146a02bc95b00ae33ac01f8c3516aa088407693430f2a095414e8d4480af03044ad80570bca128c03c816f17de036c66d416f8c1223e407688c326661e647368b6a80f3128c060895b00ae2c3403c816f053b148c012405781ee368419680570376002a0b7cec71666022c11293a88183071406080f7062a12843af816f0a3234cc668828d8baa0f1a0b7c0c109422cf407b8315118a071460880db1aa50306060823d02dd096e139802e847b577c012423589523a220b7ce2f048103264e78240818303040e28b3d1ac208a418a88c5057203240b7807d27523342064cb3d038a167c96684d109aa356c66880c91d8e12ec699416f82de06de024827882df09cc01780c19ac22cf411481c50eaa0304b4b8d61182213846a940c1a56e4d44668409385c20092017c271118a01840248f3b238e434c8a1805d0126532c1808303223619bc823817d005e02443c488ad1316472c11e864e812709c40308f3b0092434c02e87df24021e1c453898b2396372c4c4904680ef09f415882550fd9015e6778c391a924ca45ac4049851a03dc2fd80490c9209a412d8093018207ea024c28d01ee17ec135828d24ba012414e8269046a069c23d816f004a0b9424f829d046a09a413582bb04da297414680f70b3a26546c581b7118a3dea024c269046a012402b8077053b0a3414e925c80af015c14640c181820a3203bc47b034d0126157804900ee024e146809324b901de320828d01ee128424b84a304d60a842b6947900ee54a451f89e30d250a86134823505410abe0248269051a03dc11a81c10bf6069c049c3410f210126134823b004a0af415781fb04d6006414680f70bf608d4024922f01250af61b48790812709a432f823501ae33c415d816f01263db2157c269054711dc0fd42a182de043a14cc97905d217d2146c299051a0a760a78790853308d4134800d14ed0a36006825b846a09a47cb4235840e06eca12823484770bd40124235846a09a413580e1045a49740068007074a297c0dd8a7102fa043c4c982a328ae0094249845a847329c446683db1502459c885829928f508d61348207000e07020fdc2fb004902c606f80e1016259c205ac2f90049012613480612cae01240708f96809303c4134826b03f60184b2b8a7114f6297c05a80df00920e940be810f1326018453d8a5f2c12038400381bb004a29c411683a505ea05f4249897d021d07ee13481fb016a037c02481c1040f))) (q (q (ReplayFast.packedGroup 6 0x43c6458c8327fe321a06fc4791e0e12cc23a80de81b711e40038475001a036a06fc00d002e036e47480d993920c82020c02502920102041c0a71946327457e84b91899010601283d324ba00342c38231093a065406c8e3f00820134238866b08ee020c2254041808209cc02740d98462264c1c38739088e08c40ca816302ca1de41e9849d070e1cd4a2f8c930a6214f4405825101b20b7ca60829281b30f4c118925d093a05946498251032a4a3451983ad02a21de41c387350e92161c17c864908e611dc23281a9052a2a9c3ee81b50e0617b4aeb954d126211fc35140bf87a601840bb40b581da59f2058c74d0bc6139406c40af84520c6a046c10308da05d4089873280b7066c3a684e300b502264b995d8802f129c04681bb007600f40308033094a02c402f801708f611cc23287f327fa022469e80b5004a065c5de84d7021e02bc1558262802f017c058803b0a2e129404681bb007a0184615801708ea119c9fe8089016a02fc38185ed09ae4d8c67140bf80c230ac0998089021e30b4348851d111e1edc0cc8bbd033a0744067832d064e2ca205ac06106c2138c8b9821d1f81022608780bf064e00940cb8c0115aa4d8c5f14017894a00ec0468061185630b402f80b1007a1a4401983d3016a0b0c04484d108e2118428e8891101e005c0cc810f017e53d45f18c01130225fc0e58ad4817f2fbc571899d1336072c61a401780c230ac61686910a3a224440781bb038209cc05a82c3015e0d840128197021e02fc82480db01be3d7c00b8a691eb1037e067832d29ea2ca206dc061150502fe68081c702fa05bc74f823f1d2102be784902502fa043a044c0b1011a0184615803b0a2e06ec01e80838112020c057405f816200ec28b808d037600f4030805f08f211dc2388089010630ac057405f816202340dd803d017e11ec239806100bd02fe05884990076129404681bb00c230ac61680bf026611d45468d991ae61b2408740bf816202d401e803b011a06ec0588061185602fc28b834b004a0b4c16896570372140c4e840bf80c227d2058c14f011b02343ad8061004a0ddc33495b70e364dac5338a64811b00ec01e84a7094a1a4404680b1017e30d45708bed018303bc25640bf86c23984271888d111e20743db80bb019e13c496f8d3a81772cc49f98b0a816f04ac59840b1811a00ec0588e5926c600f45f28613095902c601d803d094e1a4404685e50a2e02c456b86ed1a1502c62f283610a6e480c596408d807602c404684a5185a2cd4b338b46811b00ec252803d185a02dc05895d926c622349208cc9185a599c04640b7986e351cb338d848163145c01e80af837e2b92050cad726c62f9201dc49f0075023669f8cdd168e4e646c2403b894a00ea03bc36d03a900ee01d8077161201ee067803d048100ee24c807b00ee129c360835b007600f4030827d021e02340768b4f01c204645a085e71f423f141cc85cd0c8e2d2a046c27d06b602343958609014205646c6408d84fa066c1ad8049057e07cc3fb81511a52207c18e82c329d101ee01d80771a822cbc6a18cc304421d4430480ed071234e201dc07700760184253807b0d82367c5a98ce901da367452486090712360203dcd4d185501de01e8adf17d603b46178609094e12945b38c3105161d4403b403b807600f424f8adf17d603b461786090e9a129c5b3828b00ef0e24256403b893e00ea035c221043e02b201dc03b094e1b0201dc6df1afa00ec5a78ce501da033c1b0806100ee35040dd814f1f8900ee2f2803b161201ac1b0803d00c2290c16780e11f8a01ce0a78b2e80d72d0401dc06b0bca0d8436f849900c2012401983d3019e036c253803b05661fbc45d80730b3e0fa4139801120ba0cfc84b4073807a0184024827900e601ec7c68e9d1f763fd47fc96c107aa3f4a03dc38300c201249fd94a103765094b0682d706f6253c1708253053e05c2039c06100923c247e290c52252459c02696c122b500ee0248033048a09e41e983ed007501ae2f2874d094a00f46738b511f9e4d12033cc2b25021b4410483f8807f2da4056936316cd00f6078803d045a00fc078803d03bd012e01e80f1063e060c012403f807e07a201ec067007a08b401295db0e72012c13983d3009a247c0bd80df04fe02bc22289c7009d00f60dd9425000e0134116969700c20124033827104e6012c0bd802501be26e4058837504b6000c4f48461094e11cc500803d03c60c0419d8415050248d2033c025037650940308375084d011600c81c0806b11e40fd401b96a617945a74013802600d4060875d0706006c02280670dca372c13986bd13a60614027868502d6393425480f280cf006c00381ef003611ec01a80670eba018435e86810d0601142bc9291018253f40c28073009d019e022801b000e004c1c180350eba030403082770d6628a44bd80bf02be11d409692d10e82010a022c4790037006cb16801b00260e0c01a875d00ce01140fd808d068217dca9c81e517b50116022806980920812033c01b009a07ba022c013070600d400d84a900c209c4a3486af00d601a41a38f9680370114033801b002600d43ae86b1016e28a2022c067008a00d411a801300c23e5c35781f9054d019e00d8019036e011600d8013003f0bbc012401b803609cc01a80252bbe004c1b48383003603040308049008a) (ReplayFast.packedGroup 6 0xd641b5836d17d602c4674400181a200ec0dd8c471612003402d8beb019e3f141b0802501aa064c00040d1988e33942f38cd680b700ec03c80c680030004674403b8076016c5b784a901ca00ec02d8b6f01c600042518c468003000406840e396de03dcb4b858704be0d6462380a715ce066c3aa8fcb1885016e02d80e50076038c075ce5f0049038eb4b80f700c202b45c68b8b16ba003c1ad92e509a2051202dc03d00b600ec07180ad171a2e2c5c88e5916b9038e02d80e3002612c40688ce681c703a402d80e50d2a00040718ce9161233945f58cb906ba088406785e5033619d447884a7199a12742d48cdf1b1222f446188bb11ae1ef40fa87ef0eca073c37982b281d308c40308049252a059c98081ab0e6e0e1c1bd82e5059a0b8417182a92b8e253c00b8a5b01a7069c52e86a10025016e01d84a3021d00ee02d80d301aa03ac6778b0f19da313401d80f3197900ee075805b01ca034c06a8cef19d23134587875f01fa576c5f880cf033649741ac80610092089450f8ced06fa4f1467081590076334c2d4808b05e213ac42183b3076203a409b813515b2337407085e71f1903f6075805b01a633a4626925d007a0dea079c1a100760c52075c0d301ee311c06980d501ee339c5848173009203ac4fe81e681d7034c01d40d58d2a12840758c4681a7003c02d80d301aa003c34a80131899003e000800f01a1034e06980d585060092069c05b002e313202dc05b01aa034c58480e500b60d7407980fd17d602c60588cd681fb00f402dc0d300b6311c11e80e680b7097c07280d301e6311c1af89a9134a016c57340f399ca029c06ac0e70d2a017a069c0e5094203545858ceb044a1d2c0538cd901a617a49f6803d17d9035625080d51896145c075c03b0025035607e80e5025e1d7c0b9849f022603cc06a80eb02322f9a075c2250e9a1b142d4808b0c3e22f446188b911761eb44238799103a22dc1f08e6d0212502c0fe80eb11960cf206acad115ce01ac58280d503ad03ce24b849f0e9a04bc36286f901e623ac46b8103160e1d9458141038e9a04bc36286f9020604663568cca8227576c012410391da22fc47588d70b52186a079c51704be04bc2a4803b11da2f9c45f85a91b1103960728be5007a30fa072c0f3197e03946638001007630fa079c10301ca331c0798001198633246628b010b5230fc09780cf02523622081c0f31992139466040f381ca331c07b8001198503ae0ff81030301039634a805f187d03460738cee80bf005c009400f804a000473180f301ee1b7c67584c719b6057462585e7001d000607980e700be1d4c62680d117e2033c0008b91241a005c18a400180be039c62680f301a22fc40678ced1436287c11495d9020e1dfc448888f112607f40ff80e901d601f4000887511ae1edc45f849d19c219cc1308489094e054c2d4957b0eca01041d8861f0c0615645b281b081a3039c02f803d1899017e0128e5f021e00943a980f300be0c9c068804906ee4a041058e630a2e003433488a92a2a0c8c9068017196d034673183771cbe145c12f80a701a257640cb888f187e1edc0cd84c701b20394208817d1e5503d61bb928104160034530832280bf00941bb92810416397c3a980f306ae03d428b804900be092c04f8cb681eb145c00680d101f229846d240f3804a2c34585875101ce2c3c7318ad115ce145c0068669160a30acb338b0081cf039c573803d1616121456840e781e6039c01e8c4a81cf03cc08980f502e608a43a780e701fa5764235968d1122223c449872b10ea22dc2ff88bf0c3e16a408c80c32d660424075807d0002024472e878102d200f441e8c3d188a534c9874119845607ac1ac86fc81cf051c0b3945700fa039c4db4113804a03cc0878517001a04640899142823303d4a20888d06ea1d3c08c811b0bca1bc406895d7032e185c34d84ed187d046ea208893117e223c45b82290e9e187c31086a10e561bdc6ff84d109aa102c0d78cd4823303d4a208893117e223c45b874f0226187c31086a12bc1044e07a80fd8bc6179462140f5807a029a079c0f317de2fb407a8be7002e097a07ac74f0b524fd444988bf030d03ce01280f5053603f427180a713524adc08f888d111e207445b8113187e0da425380a7188216a4020827701e5044e271874f0d8a0d7c76a91e10a6e39ec37d85e1156103d601280f5022639645b789a9134a30fc1af805a8227282c5078351198903d61b48197037603d407ecceb1cb2312a07ac0d10092396406783611f0a2e3465d8faf0606481a068c0f516dd02be3a780af277a000407580e901a24efc27181310452122c447885b112221d42f184092d5a04e4217842d02361cac3018987106220ec091883d0ef621943c4864b112e101404888772986147a071c7510e9633b206ec229044e02b200ac3ed0029014e1b48098802b09cc00c81550ad209dc0e081fb002a085402996552c62133c0128383070a0da41bb846301fa08bc0ee8658802b12841cd86950026009400a85ef0c02029c2cf84a901ba577c145958518f62bdc62380ed0c7500562d8869500261acc35d8155003207ec02681c10ad21cfc15282870756005407184630942576c2388c211e2903ee6378b83193a027c65140f5813e30f2079d2cd066a575a077c49f094a1264003847508f2005c0198133151a)) (q (ReplayFast.packedGroup 6 0x3ce8a680a70bc60962073c08b1d5d03960aa804e8063093c6e0402580620092071c0f50049037e07d802480cf019c0124003800641d204ec09d0049035614c8024813f027c01240d18b920092067c6e5004903367658024817f152c01240b980060802059c0031b7502c600182ac815f0b4401240a585ce009204dc0031d750246001907c80ef000c75e407184a20092037c0031ffd01a6001907e80c7000c159405980063b3a02bc00320dd014e0018ed080a3000c801404d800642aa01bc003211100ae0018ec88053000c04d80b28043000c83d40098006348a002d0a3000709140018009000a001c11d4005840e000e0308003000a005401492290006005409d400380c200841e98245000a09e4024802b006e1f4c41c802924523894001402180420914002827900121672010c02b005200149148020806b02e429040218042000a015c477048a002401a402980c201440158007009a00a2028c13b009b05540154031814e000430480ed06ee18c4ae59241076a328a015c02b00625192015c02b000500c60158245000a00240fd80190062081402482470fa61e9ca868ef71d5a05f44a9402b848a0024151402381162d5a005c2b7062100260128009048a033403082e505c6002c1ba8009048a005400282790092097c80d8463009a11c402c81c9227d002e1228009002a001413c804905ca0b8c0298383070a0da41ba8377022a0144000800b0056127c0538005048a008a015c2e5005601da005c24500120054002827900a2002a011cf69004e0ee2005c245002a001413c944b0002012412f84cf048a005400282790092058412487d1114a01bc0f1800b08e2008c44481ec80a70b8c172837500120054122800504f201240b082490fa2206418083290656097c005c04d002a11c40058aa503920b6a028c99300e214f432c402b803a166a011ce5311125262004c0250012052c015925d048a07040348019019e00ac92e8245038200342328a8701b20014122805280130094011826d014a0244004802b000a0914003806324ba003436c805102e6033c02084410be62f72028c001000a09140288017014e0ee405880be80a30034000824508ea03e402b800d000a091405383b9079a009c7b48d98804700ac92e8245000a09e4024825f039a029c12b8091014a04cc00080cf00de008c1dc80270689008e0158245000a09e492e80a5012200240068579024a075407f89d3146a1d741c38467041211d41aa80232cae0142048c0250122029401580ae816b4a044549556815f0064122968104da001c031925d01be03d407480ce8123029404882eb0049024612286ab000a09e4132804906020294000802b004a5a0412487d30fa220e440c925d000e00340538579016a024405740b58eb609d2057c00522ce02bc19589bb13f616a4350896722f102be784916711c2447a052c02b048a070400c8069004a497412f80a7071a1f4441480af000a000416180cf00de02d405286df0cc20d941dc819b004e31a41978c9a819f029c0008005048a05cc43f803b0082032e577802718f502d6015802524ba01bc0528091035a00340538245038200143328a87077207c4058c0271ed101a6002824500d102be165802b048a070400c925d000a515c12281c1040a0124000806f014a19a404840a5800a3c248b38955152d02460538005048a495c0138d7080df029c002824500bb02b40138b7c80a3003410c805080a70504001841f1b2501460028245154e2eba015c02b008f0b8c012402b8056010e17280248057081c001802b07a6005c9bc402b805604440218003048a001409f86d9049a1f4c41c88e91321010e0018245000a04fc36c824d0fa620e402183091321010e122800508c20502015c061000a09140db802b0006001412281b703b21dc2002c025000a05240028479038609dc00293ab00de013ca32804280430e6c0104005806600142678005094609dc122800501ee17ec32f83b7078a09343e98839094249741e280f70bf6197c24b837501ee17ec3f38583031e013c4b88e2f07463f4a01cc22500b900860279488800b09dc01080470ae60012010c245004219a418b402184de091401083750071008612280210073014417f402180060034010847301210086057800d04ee09140fd8039014a3e5c010807700a502be13b800b1c5e013c135800d00fa4b3c087828b014a19241728db10cca0474524870108e623a412c84ad019e2c8a052c24503f600e4416801280a30034239805080730e343e888a500060034048800b00060034122865f0ee2238c91784c5007102464748740811b0ee47b480b5014d01de1b480fe80bb0e04076810c800b118c238800480b709543ca403b894e043a016c4e300760d7c016403b8eaa03b41c084e31cc200b449796b1111a066c06580c5011a182a016c60901da5ab44978e13256e1774016888d24820b0415f805d24ee1fa4048400fa4b64e2c99d400180020a7401d40018076053c01d802500b601dc0998001001e039c25280e70d2a1d3c0098c4116de029457340778662000400780e700b61a543a7960100ee199425281c1002631041388b6f014e2b9c04580a5241a02bc4158f0880ef039c34a825f094a004a02dc001001e21fc073400f8076003c34a807700be3132007c00f000300ec5848ce50002) (q (ReplayFast.packedGroup 6 0x29c002800100161d3492e80f104be0a74250801b008e167400e800d0055007605c8aee801b01ac053860901da18c43fe9241117200345bb8c7102f2063200dc00704f2095c002800100164974078825f053a128400e801b005500760538afb15de02b42d480508037029c3a68609070203b43189241117200345bb8c7f18e205e4028869b024d003605380e72459001e03080050002001c005c0a7094203dc57e8ca317062f5418a4007800a497435780f104be029c25082590012178c272847100990016002800d001609cc00c826d004e09dc000804b002e004c34a9631003a006c01280ad000e053c0168b3116ae04ac5704007846201140038189081e29ea016c695004e053c074808f1d8e12140504025802e004c34a82730096167c000817309663c1c0128b5715c22c9c27184fa804b089c0b98013001a1824abd8033118a01a200dc00d169e2d4c00d8adf06c23b1c0398036803b004c000807b004a00fc06080130d2a00740208c0c800b00340058273003209b40028027822e1d6c05a8c2b0139001600080a70c12002c13b859f000a2bdc013802f015a00ec5779585005a0102017c0a715ee18242cf8512804f029c2cf823d04be0734ac24005814e002c2cf80010c1223cc139800d1afa001200ec11701e2053c0138c328017000400e827104d2002c00b803d00261a54018803501d600bc0208093029e026494a808f00aa00e405b8ae0807300e41118ec715ad01560068b4f00362cbc2d48aa8806b005c0098695007a12cc01f93c5051600d401c8b27064e01545ab8117013d015601e8ae106c23984890888d029e207405d40398026182496a957b166d00d60098b39164a2d3c19385a9228100c6005801700261a5401e801d04e2000403d8025007e03ac01781b30082053c060802797ae30ba012c0ed00f6004c01293630ea6385c0e24025981a2f54617400b803a09a400080a70c120094005803b02e6009c57b8afb07721d5406e93c50332038c5798aed15fa19cc01a4027807605cc01280a701da089401381071256030c01885e3050a044cb4b80f10e6e037c1a78323014a2f4a018c17301b1009e0128c9b13aa276401d822501da05cc053860904e20e0401381bd2d2e32740188f6918d23c04042807f007231cc063866f00e900e633a80a70ea2089436284ed09fe14343ca81a3033e178c3b4810a8063044c39b80f101da029c3048071069e05b40528de50186525c06c4027814e326c3a8803b044a03b4304800d004e045c071806718d229e46398157065e13fc19c81f2804f097c053803b02e632749e080d880170004053860904d209c4013800b15ee2bec57780412af600b607881cd04bd002e0758001014e09a400582292c8e0cdc495400b81da03ac053860904e231ec64d8c9d00822924abc95cb01e2024c0a788b904be4a54639881d039a31a473d800b001d009e053860909664f141dc802716fa2ddc5c080dd2af5009e07680a7001a009c63d89bd138231fc632810705ee0c9c0618030804f0894045805c804b12a4252823d014e00945bb8c7b137a2bbc06489c105ed009611e825f039a078405386090702009402a80ad128a25045be8b8301da1d54a7780891256138cb3e8107111a170c04380c52482207431880a31f0e05441258b73061e056c73d86a6804b07840538609004a022c05e8af70e9a5004448888d112621d401388bf01aa2bac8f8808b07b24c3c24d8af2804b08f412f81cd03c2029c304827107023c040128af715fa1d54a00892b112222343d680271e12035492b86e715d606ec2298157061606040998ea2804f1d7400f814f0d7a0484576402584e23c0411e825f039a07840538609070203b48f2967d0f2a1e6464e924111861d34318940f004a3c2406a86e718d20c2c2294025847a007c0a7818512f2319c01c401d801a00740b9823100760094024804b036e01b40c58027035629ec52d80d30156010c00183030652205440095f308ca02ca013c191009601b40a7823b14f602bc1634025804e000400e8173007603ac0538609005a09e402f8257011a020c02091f101e20094461825f15ee22540e694ee805b05cc01d80eb00fa025c04a802d04be03c41378486805b029c01d81cd00ba31ec4de8aef138200b418a405d814e182402e8af72af62bea02ec0a70c1203b4b3e88711935009e254801d8002003400e80270092005c025827900264b3c036810100b200fc1938033164e01ec600403f815a01ec01f40338c12004c1458327006655ec5ea8b2480b3194c52d814f051d00ce009832713064d8c5904027803a0004019805900f200ac13c825700ba029c304828b017e02440bc802700dd02fe02c802b019609e412b80ef04be01740538609001a05e40138af707722bec3aa81990d361a84576897726d22bf457a875b017d009e02e828b04be029c304802701da18c47b487fd0332063463940cb80ba029c304805f00f20234045828b00df561457b405980ba00ac010817d00dd00e657b8a7900710146048805902fa0142046c0a7173216a40138afa80bf032c0534033814e01f40808033011a0ee404880ed2cfa2e6463d401d8d2a017c072827901b6053400e405d80ba029a00ec75d0b36007406640e583c201f4019844d01ea0a5c07240f580663a240a680cd8eba25e435e86810199) (ReplayFast.packedGroup 5 0x50946001c00b8001000a03dc001831500160024011810e801303dc14e8315001a09f4009925d01e20d6430487510b52002405885e726522d1a006cba701162cd2005c00501ee001c00b8003062a004c030804900024974078875f04660a74250800d0b52002c1388273019e024c00f8f011e963b7477d8eb71e9a179c181843304f604f478d400d96ae351c61b80ed00b60412005c3150026012400086090b520024035800b04ee58c404d829100ee09f415a88711669002e030804904f21abc967828f14b900263048ae516da03b44504003800e005c000800524ba03c43af8233053a000c0058273019e024c004800f00260a742f280110b520032008c28d0c125b34595400d80c201248a690d520a621a488e400980120a340e2810f01162b82005c07d002e128407b81b72c620a44005800d001f0714087808b16620b3c5a1400d8942005c0db96310522167c009806124ba0d6430485e5002222ec3f7893300c5002e030800904fa015c462836301160d32004cad716c2022c6014003800e001492e875f0466000c13980cf0126007c1388f01002e004c02480f7001223142f285e9021e0c9cb168d271b62013a004c06100923bf47a58edf2396083c75c40038016001c00b80610092001492e829d0012010c10280650d5e0a3c02c800301560c0c030847308ca0f3c13380b28013001c00b8061000a4974078829d0942002413b96310522038415d400b800e005c0098061000a4974078875f046600341388273019e007c780810f00161ada006c007002e0184024800524ba0a74006801908f6010c23b820500ca11cc32f86af051e00a47b680d71c36000a006c00700c2001492e80f1001209dc029800b8bd212b2004c007002e0184024800524ba0a7413c86af259e0a3c0698058800f0014251800524ba03c4003849f04e6005425080f71c6209640708008800f001424f8061000a0004005925d000e03c414e84a1001a006c002829d24ba03c400382330ebe033c00680010016024c05384a12036003c57d8aef0b5203ca007c0a700161d34304825f07021284076801d170225145bb8b750b5254ec04086c5001e572c054910f0c9a162200ec0a70e9a097c250808b02ea31fc6388127092e2a6a00dc0a70c120e0400d8afb015a2bb40be86c50486034200dc0a70e9a03c412f806b0c120e041ac80ed00362e045bb8b752b9a16a43628143033602a445c8b730cda13a200dc0a70e9a03c412f808b02f205f463f8c7101a21a64093400d84e21284b16825901c248a2003c005093e0084003827904ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31842 : (runProg 6 (evenMask 217) (s31842,get4 s31842 0) p31842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h84 h86 h88 h92 h96 h102 h104 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z7049,(R u1 Z3 1)⟩,⟨(R u15 Z736 15),(R Z4346 u87 87),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1894,(R Z5124 u120 120),Z1894,Z1894⟩,⟨Z2806,Z6225,Z2806,Z2806⟩⟩,⟨⟨Z148,Z3739,Z7238,Z148⟩,⟨Z1032,(R (R Z4610 u102 102) u120 120),Z1032,Z1032⟩,⟨(R u106 Z2187 106),(R Z5381 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3045 127),Z6700,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z3894 u72 72),(R (R Z7470 u40 40) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨Z1341,(R (R Z4801 u72 72) u87 87),Z1341,Z1341⟩,⟨(R u106 Z2393 106),(R Z5543 u26 26),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3208,(R (R (R Z6822 u40 40) u92 92) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z587 u44 44),Z4139,Z7739,(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4950 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z5813 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,Z7119,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4368 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1942,(R Z5164 u102 102),Z1942,Z1942⟩,⟨(R (R Z2883 u24 24) u40 40),Z6328,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z199 1),Z3771,(R (R Z7275 u40 40) u104 104),(R u1 Z199 1)⟩,⟨Z1085,Z4704,Z1085,Z1085⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5416 u86 86) u120 120),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3086,Z6731,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R Z4004 u72 72),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u65 Z434 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4828 u72 72),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5585 u26 26) u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3228,Z6848,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z631 15),Z4186,(R (R Z7780 u40 40) u104 104),(R u15 Z631 15)⟩,⟨Z1735,Z4998,Z1735,Z1735⟩,⟨Z2652,(R Z5872 u120 120),Z2652,Z2652⟩,⟨Z3413,Z6944,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R Z7152 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4440,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),(R (R Z5317 u86 86) u87 87),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,Z3830,(R Z7332 u92 92),Z244⟩,⟨(R Z1154 u24 24),(R Z4739 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,(R (R Z5445 u87 87) u102 102),Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z6753,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4057 u86 86),(R (R (R Z7670 u40 40) u92 92) u104 104),(R (R Z485 u26 26) u42 42)⟩,⟨Z1478,(R (R Z4872 u72 72) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2533 113),(R Z5702 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z6871,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z677,(R Z4275 u86 86),(R (R Z7827 u40 40) u104 104),Z677⟩,⟨Z1791,Z5052,Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6028,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,Z6988,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7191,(R u1 Z100 1)⟩,⟨(R Z941 u20 20),(R Z4504 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5338 u26 26) u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z3003 106),Z6624,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3866,(R (R (R Z7427 u40 40) u92 92) u104 104),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1319,(R (R Z4765 u72 72) u120 120),Z1319,Z1319⟩,⟨Z2363,(R Z5498 u87 87),Z2363,Z2363⟩,⟨Z3182,Z6778,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),Z4100,Z7708,(R u15 Z531 15)⟩,⟨Z1520,Z4909,Z1520,Z1520⟩,⟨(R u49 Z2550 49),Z5784,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,Z6897,Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R Z4303 u86 86) u120 120),Z711,Z711⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5088 u26 26) u87 87),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2764,Z6120,Z2764,Z2764⟩,⟨Z3506,Z7014,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3560,Z7064,(R u1 Z7 1)⟩,⟨(R u79 Z742 79),(R Z4356 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1918 u102 102),(R Z5148 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6267 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z156,Z3747,Z7246,Z156⟩,⟨Z1046,(R Z4620 u102 102),Z1046,Z1046⟩,⟨(R Z2212 u44 44),(R (R (R Z5387 u86 86) u102 102) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),Z6715,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3976 u72 72),Z7484,(R (R Z376 u24 24) u40 40)⟩,⟨Z1349,(R (R Z4809 u72 72) u87 87),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5550 u26 26),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R (R Z6832 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u108 Z595 108),Z4152,(R (R Z7748 u40 40) u104 104),(R u108 Z595 108)⟩,⟨Z1659,(R Z4961 u87 87),Z1659,Z1659⟩,⟨(R u49 Z2609 49),Z5828,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,(R (R Z6925 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,Z7124,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),(R Z4384 u26 26),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1946 u40 40),(R Z5184 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2914 49),Z6420,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3794,Z7287,(R u1 Z207 1)⟩,⟨Z1095,Z4716,Z1095,Z1095⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5423 u26 26) u87 87),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3095 u44 44),Z6737,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4020 u72 72),(R Z7641 u92 92),(R u65 Z447 65)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),(R Z4837 u72 72),(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R u49 Z2514 49),Z5639,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),Z6854,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4255 u86 86) u87 87),Z7791,(R u79 Z645 79)⟩,⟨(R u106 Z1758 106),Z5017,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2664,Z5960,Z2664,Z2664⟩,⟨Z3420,(R (R Z6964 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R (R Z7157 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4460 u120 120),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2029,(R (R (R Z5324 u86 86) u87 87) u120 120),Z2029,Z2029⟩,⟨Z2965,Z6556,Z2965,Z2965⟩⟩,⟨⟨Z256,Z3842,Z7359,Z256⟩,⟨(R Z1260 u26 26),(R (R Z4748 u72 72) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,(R Z5453 u87 87),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R (R Z6757 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4061 u87 87),(R Z7683 u92 92),(R u106 Z501 106)⟩,⟨Z1482,(R Z4893 u72 72),Z1482,Z1482⟩,⟨(R u113 Z2537 113),Z5707,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,Z6879,Z3264,Z3264⟩⟩,⟨⟨Z689,(R (R Z4279 u86 86) u102 102),(R (R Z7831 u40 40) u104 104),Z689⟩,⟨Z1812,Z5056,Z1812,Z1812⟩,⟨(R u49 Z2719 49),Z6064,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,Z6992,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,Z7196,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4512,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u106 Z2167 106),(R Z5348 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3010 106),(R (R Z6637 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z302 15),Z3875,(R (R Z7437 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1323,(R (R (R Z4785 u26 26) u72 72) u86 86),Z1323,Z1323⟩,⟨(R Z2370 u42 42),(R Z5505 u87 87),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3188,Z6784,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z545 79),Z4116,(R (R Z7716 u40 40) u104 104),(R u79 Z545 79)⟩,⟨(R u96 Z1527 96),(R Z4918 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2570 113),Z5788,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,Z6902,Z3321,Z3321⟩⟩,⟨⟨Z718,(R Z4310 u86 86),Z718,Z718⟩,⟨(R u108 Z1852 108),(R (R Z5093 u87 87) u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2773,Z6132,Z2773,Z2773⟩,⟨Z3524,(R (R Z7020 u40 40) u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R (R Z7075 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R (R Z4360 u87 87) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z5155,Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6292,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z165 u20 20),Z3760,Z7255,(R Z165 u20 20)⟩,⟨(R (R Z1071 u86 86) u87 87),Z4648,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u108 Z2224 108),(R (R Z5405 u86 86) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3063 127),Z6721,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R (R Z3988 u72 72) u86 86),(R (R Z7590 u40 40) u104 104),Z406⟩,⟨Z1356,(R (R Z4813 u26 26) u72 72),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5558 u26 26) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,Z6837,Z3220,Z3220⟩⟩,⟨⟨(R u108 Z606 108),Z4172,(R (R Z7753 u40 40) u104 104),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4965 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z5863 u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,Z6933,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7133,(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4408 u26 26),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1977,Z5188,Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6448,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,Z7291,(R u65 Z225 65)⟩,⟨(R Z1100 u24 24),(R Z4728 u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2288 108),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3100 108),(R (R Z6741 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z455,(R (R Z4038 u72 72) u120 120),(R Z7648 u92 92),Z455⟩,⟨Z1447,(R (R Z4846 u72 72) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z5669 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3244 63),Z6860,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4259 u26 26) u86 86),(R (R Z7800 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1773,(R Z5024 u102 102),Z1773,Z1773⟩,⟨(R u84 Z2682 84),Z5979,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3437,(R Z6972 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7168,(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z4476,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2102,(R (R Z5328 u26 26) u86 86),Z2102,Z2102⟩,⟨(R Z2987 u26 26),(R (R Z6575 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z262,Z3849,(R (R Z7380 u40 40) u104 104),Z262⟩,⟨Z1267,(R (R Z4753 u72 72) u87 87),Z1267,Z1267⟩,⟨Z2348,(R Z5471 u87 87),Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z6762,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4068 u26 26),Z7688,Z512⟩,⟨(R Z1495 u95 95),(R Z4899 u72 72),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z5758 u102 102) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),Z6884,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,(R Z4294 u86 86),Z7850,Z693⟩,⟨Z1817,(R Z5078 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6085,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3493,Z6998,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7201,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4572,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5353 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3023 63),(R (R Z6644 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,(R (R Z7446 u40 40) u104 104),(R u15 Z314 15)⟩,⟨Z1333,(R (R (R Z4790 u72 72) u86 86) u102 102),Z1333,Z1333⟩,⟨Z2377,(R Z5509 u26 26),Z2377,Z2377⟩,⟨Z3195,Z6790,Z3195,Z3195⟩⟩,⟨⟨Z562,(R Z4126 u86 86),Z7727,Z562⟩,⟨Z1533,(R (R Z4938 u26 26) u86 86),Z1533,Z1533⟩,⟨(R u113 Z2574 113),(R Z5802 u102 102),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3326,Z6908,Z3326,Z3326⟩⟩,⟨⟨Z722,(R Z4320 u87 87),Z722,Z722⟩,⟨(R u108 Z1864 108),(R Z5101 u87 87),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2778,Z6148,Z2778,Z2778⟩,⟨Z3531,Z7032,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7107 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R Z4364 u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1932,(R Z5160 u102 102),Z1932,Z1932⟩,⟨Z2870,Z6316,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z187 84),Z3764,(R (R Z7265 u40 40) u104 104),(R u84 Z187 84)⟩,⟨Z1081,Z4688,Z1081,Z1081⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5412 u86 86) u120 120),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3075,Z6727,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3996 u26 26) u72 72),(R (R Z7615 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z4822 u26 26) u72 72),Z1382,Z1382⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5581 u26 26) u120 120),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3224,Z6842,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z619 15),(R Z4180 u120 120),Z7767,(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4976 u26 26) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z5868,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,Z6937,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7141,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4420 u26 26),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),Z5192,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2935,Z6504,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z233 65),Z3826,Z7296,(R u65 Z233 65)⟩,⟨Z1148,(R (R Z4735 u72 72) u86 86),Z1148,Z1148⟩,⟨Z2312,(R Z5439 u87 87),Z2312,Z2312⟩,⟨(R u108 Z3111 108),Z6746,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4046 u72 72),(R Z7657 u92 92),(R Z480 u26 26)⟩,⟨Z1465,(R Z4864 u72 72),Z1465,Z1465⟩,⟨(R u113 Z2529 113),(R Z5676 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4266 u86 86),(R (R Z7819 u40 40) u104 104),(R u79 Z660 79)⟩,⟨Z1786,Z5047,Z1786,Z1786⟩,⟨(R u84 Z2693 84),(R (R Z6003 u40 40) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3454,(R Z6979 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R (R Z7181 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z936,Z4496,Z936,Z936⟩,⟨(R Z2108 u42 42),(R (R Z5334 u26 26) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6600,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z272,Z3861,Z7412,Z272⟩,⟨Z1283,(R Z4758 u72 72),Z1283,Z1283⟩,⟨Z2356,(R (R (R Z5478 u87 87) u102 102) u120 120),Z2356,Z2356⟩,⟨(R u127 Z3165 127),Z6769,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4086 u102 102),Z7694,(R u15 Z519 15)⟩,⟨Z1500,(R Z4903 u72 72),Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R Z5780 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z6891,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z703,(R Z4299 u86 86),Z703,Z703⟩,⟨Z1828,(R Z5084 u86 86),Z1828,Z1828⟩,⟨Z2750,Z6104,Z2750,Z2750⟩,⟨Z3500,Z7006,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R Z7227 u92 92),(R u65 Z130 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4588,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5376 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3031 63),(R (R Z6652 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7455,(R u15 Z320 15)⟩,⟨(R Z1337 u92 92),(R (R (R Z4796 u72 72) u86 86) u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2384,(R Z5528 u26 26),Z2384,Z2384⟩,⟨Z3199,Z6814,Z3199,Z3199⟩⟩,⟨⟨Z573,(R Z4132 u87 87),Z7732,Z573⟩,⟨(R u96 Z1542 96),(R (R Z4943 u86 86) u102 102),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2593,(R Z5809 u102 102),Z2593,Z2593⟩,⟨Z3335,Z6914,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4334 u87 87) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1874,(R Z5111 u26 26),Z1874,Z1874⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6164,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3539,Z7036,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z7050,(R u1 Z4 1)⟩,⟨(R u15 Z738 15),(R Z4348 u87 87),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1896,Z5128,Z1896,Z1896⟩,⟨(R u63 Z2808 63),Z6228,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z150,Z3742,(R (R Z7241 u40 40) u104 104),Z150⟩,⟨Z1038,(R (R Z4612 u102 102) u120 120),Z1038,Z1038⟩,⟨Z2189,(R (R Z5384 u86 86) u102 102),Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6712,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z354,Z3902,(R (R Z7471 u40 40) u104 104),Z354⟩,⟨Z1343,(R (R Z4803 u72 72) u87 87),Z1343,Z1343⟩,⟨(R Z2398 u102 102),(R Z5546 u26 26),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3210,Z6829,Z3210,Z3210⟩⟩,⟨⟨(R Z588 u44 44),Z4140,(R (R Z7741 u40 40) u104 104),(R Z588 u44 44)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z4951 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2606 49),(R (R Z5814 u102 102) u120 120),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3352,(R Z6920 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7120,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4370 u26 26),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1943,Z5178,Z1943,Z1943⟩,⟨(R (R Z2884 u24 24) u40 40),Z6336,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R (R Z7276 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1086,Z4706,Z1086,Z1086⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5417 u86 86),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3092 u44 44),Z6732,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4012 u72 72),(R Z7637 u92 92),(R u65 Z437 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z4829 u72 72) u102 102),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2504 u104 104),(R Z5586 u26 26),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3229,(R (R Z6849 u40 40) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z632 15),Z4188,(R (R Z7781 u40 40) u104 104),(R u15 Z632 15)⟩,⟨(R Z1736 u42 42),(R Z4999 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2655,Z5956,Z2655,Z2655⟩,⟨Z3415,Z6945,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R (R Z7154 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4448,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),(R (R (R Z5318 u86 86) u87 87) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z3831,(R (R Z7346 u40 40) u104 104),Z247⟩,⟨Z1235,(R (R Z4742 u72 72) u102 102),Z1235,Z1235⟩,⟨Z2321,(R Z5450 u87 87),Z2321,Z2321⟩,⟨(R u63 Z3127 63),Z6754,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4058 u86 86),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u106 Z495 106)⟩,⟨Z1479,(R (R (R Z4873 u72 72) u102 102) u120 120),Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z5703,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6872,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,(R Z4276 u86 86),(R (R Z7828 u40 40) u104 104),Z682⟩,⟨Z1797,Z5053,Z1797,Z1797⟩,⟨(R u49 Z2707 49),Z6040,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z6989,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,Z7192,(R u1 Z101 1)⟩,⟨(R u84 Z951 84),Z4506,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5339 u26 26) u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3004,Z6628,Z3004,Z3004⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3868,(R Z7432 u92 92),(R (R Z298 u86 86) u102 102)⟩,⟨Z1320,(R Z4766 u72 72),Z1320,Z1320⟩,⟨Z2364,(R Z5502 u87 87),Z2364,Z2364⟩,⟨Z3183,Z6780,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z539 79),Z4104,Z7710,(R u79 Z539 79)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z4912 u102 102),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u49 Z2551 49),Z5785,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,Z6898,Z3318,Z3318⟩⟩,⟨⟨Z714,(R (R Z4304 u86 86) u120 120),Z714,Z714⟩,⟨(R u108 Z1846 108),(R Z5089 u87 87),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2767,(R Z6124 u92 92),Z2767,Z2767⟩,⟨Z3517,(R (R Z7016 u40 40) u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z7066,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R (R Z4357 u87 87) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1919 u102 102),Z5152,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2821 63),(R (R Z6268 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z159,Z3756,(R (R Z7250 u40 40) u104 104),Z159⟩,⟨Z1048,Z4628,Z1048,Z1048⟩,⟨(R Z2214 u44 44),(R (R Z5388 u86 86) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),Z6716,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3978 u72 72),Z7486,(R (R Z377 u24 24) u40 40)⟩,⟨Z1350,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5554 u26 26) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3216,Z6833,Z3216,Z3216⟩⟩,⟨⟨(R u108 Z600 108),(R Z4156 u102 102),(R (R Z7750 u40 40) u104 104),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4962 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z5853,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z6929,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3603,Z7126,Z35⟩,⟨(R u79 Z785 79),(R (R Z4388 u26 26) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1947 u40 40),Z5185,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,Z7288,(R u1 Z211 1)⟩,⟨Z1096,Z4720,Z1096,Z1096⟩,⟨(R u108 Z2285 108),(R (R Z5425 u26 26) u87 87),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3096 u44 44),Z6738,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4028 u72 72),(R Z7642 u92 92),(R u65 Z449 65)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),(R Z4839 u72 72),(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R (R Z1416 u20 20) u26 26) u32 32)⟩,⟨(R u49 Z2515 49),Z5646,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),Z6855,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4256 u86 86) u87 87),Z7794,(R u79 Z646 79)⟩,⟨(R Z1761 u102 102),(R Z5018 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,Z5961,Z2668,Z2668⟩,⟨Z3432,Z6968,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,Z7159,(R u65 Z67 65)⟩,⟨(R Z887 u20 20),Z4464,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2083,(R (R Z5325 u86 86) u87 87),Z2083,Z2083⟩,⟨Z2966,Z6564,Z2966,Z2966⟩⟩,⟨⟨Z258,Z3843,(R (R Z7363 u40 40) u104 104),Z258⟩,⟨Z1262,(R Z4749 u72 72),Z1262,Z1262⟩,⟨Z2344,(R (R Z5464 u87 87) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6758,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4062 u87 87),(R Z7684 u92 92),(R u106 Z504 106)⟩,⟨Z1490,(R Z4894 u72 72),Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R Z5753 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z6881,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R (R Z4280 u86 86) u102 102),(R (R Z7832 u40 40) u104 104),Z690⟩,⟨Z1813,(R (R Z5073 u86 86) u87 87),Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6068,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3488,Z6993,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,Z7198,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4556 u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2170 106),(R (R Z5349 u86 86) u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3013,(R (R Z6639 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z305 15),Z3876,Z7441,(R u15 Z305 15)⟩,⟨Z1324,(R (R Z4786 u72 72) u86 86),Z1324,Z1324⟩,⟨(R Z2371 u42 42),(R (R Z5506 u87 87) u120 120),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3189,Z6785,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z550 79),Z4118,(R (R Z7717 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u96 Z1529 96),Z4919,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2571 113),(R Z5791 u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3323,(R Z6905 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z719,(R (R Z4314 u26 26) u87 87),Z719,Z719⟩,⟨(R u108 Z1853 108),(R Z5098 u87 87),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2775,Z6140,Z2775,Z2775⟩,⟨Z3525,(R (R Z7021 u40 40) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7078,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z4361 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1929,Z5156,Z1929,Z1929⟩,⟨(R u127 Z2849 127),(R Z6304 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z167 u20 20),Z3761,Z7256,(R Z167 u20 20)⟩,⟨(R (R Z1072 u86 86) u87 87),Z4676,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2235,(R Z5408 u86 86),Z2235,Z2235⟩,⟨Z3068,Z6722,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3990 u72 72) u87 87),Z7594,(R u1 Z408 1)⟩,⟨Z1364,(R (R Z4814 u26 26) u72 72),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5574 u26 26) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3221,Z6839,Z3221,Z3221⟩⟩,⟨⟨(R u108 Z609 108),Z4174,Z7763,(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4967 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z5864,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3382,(R Z6934 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7134,(R u1 Z39 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4410 u26 26) u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1989,Z5189,Z1989,Z1989⟩,⟨(R u49 Z2929 49),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,Z7292,(R u65 Z226 65)⟩,⟨(R Z1102 u24 24),Z4730,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 Z2293 108),(R (R Z5429 u26 26) u87 87),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u108 Z3105 108),Z6742,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z459,(R (R Z4040 u72 72) u120 120),(R Z7649 u92 92),Z459⟩,⟨Z1452,(R Z4847 u72 72),Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z5670,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),Z6861,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4260 u26 26) u86 86),(R (R Z7801 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1774,(R Z5025 u102 102),Z1774,Z1774⟩,⟨(R u84 Z2683 84),(R Z5984 u92 92),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3439,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7170,(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z4480 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z2104 u42 42),(R (R Z5330 u26 26) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6576 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z263,Z3854,(R (R Z7381 u40 40) u104 104),Z263⟩,⟨Z1268,(R (R Z4754 u26 26) u72 72),Z1268,Z1268⟩,⟨Z2350,(R Z5472 u87 87),Z2350,Z2350⟩,⟨(R u127 Z3162 127),Z6763,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4072,Z7689,(R u15 Z513 15)⟩,⟨(R Z1496 u95 95),(R Z4900 u72 72),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2543 49),(R Z5759 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),Z6885,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R Z4296 u86 86),Z7851,Z694⟩,⟨Z1818,(R (R Z5079 u86 86) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2739 113),Z6088,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,Z6999,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7216,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4576,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5359 u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3024 63),(R (R Z6647 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,Z7450,(R u15 Z315 15)⟩,⟨Z1334,(R (R Z4793 u72 72) u86 86),Z1334,Z1334⟩,⟨Z2378,(R Z5517 u26 26),Z2378,Z2378⟩,⟨Z3196,Z6791,Z3196,Z3196⟩⟩,⟨⟨Z565,(R Z4127 u86 86),Z7728,Z565⟩,⟨Z1536,(R Z4939 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2575 113),(R Z5806 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,(R (R Z6910 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z723,(R Z4322 u87 87),Z723,Z723⟩,⟨(R Z1867 u104 104),(R Z5102 u26 26),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2779,Z6153,Z2779,Z2779⟩,⟨Z3534,Z7033,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,(R (R (R Z7111 u40 40) u92 92) u104 104),(R u65 Z24 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4365 u87 87),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1933,(R Z5161 u102 102),Z1933,Z1933⟩,⟨(R Z2880 u40 40),Z6320,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z189 u72 72),Z3765,Z7268,(R Z189 u72 72)⟩,⟨Z1082,Z4692,Z1082,Z1082⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5413 u86 86),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3080,Z6728,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z424 1),(R Z3998 u72 72),(R (R Z7616 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1387,(R (R (R Z4823 u26 26) u72 72) u120 120),Z1387,Z1387⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5582 u26 26),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3225,Z6845,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z621 15),Z4181,Z7768,(R u15 Z621 15)⟩,⟨Z1712,Z4987,Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z5869 u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R (R Z6939 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7143,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4424,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R (R (R Z5313 u26 26) u86 86) u87 87),Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,Z7297,(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),(R (R Z4736 u72 72) u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2313,(R (R Z5440 u87 87) u120 120),Z2313,Z2313⟩,⟨(R u108 Z3114 108),Z6748,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4047 u72 72),(R (R (R Z7660 u40 40) u92 92) u104 104),(R (R Z482 u26 26) u42 42)⟩,⟨Z1468,(R (R Z4865 u72 72) u120 120),Z1468,Z1468⟩,⟨(R u113 Z2530 113),(R (R Z5677 u102 102) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3251 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,(R Z4268 u86 86),(R (R Z7820 u40 40) u104 104),Z669⟩,⟨Z1787,(R Z5048 u120 120),Z1787,Z1787⟩,⟨(R Z2694 u120 120),(R (R Z6004 u40 40) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3455,(R Z6980 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,Z7184,(R u1 Z90 1)⟩,⟨(R Z938 u20 20),Z4498,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z2110 106),(R (R Z5335 u26 26) u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,(R (R Z6603 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3862,Z7413,(R (R Z294 u72 72) u86 86)⟩,⟨Z1285,(R (R Z4759 u72 72) u102 102),Z1285,Z1285⟩,⟨Z2357,(R (R Z5479 u87 87) u102 102),Z2357,Z2357⟩,⟨(R u127 Z3166 127),Z6773,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4088 u102 102),Z7695,(R u15 Z524 15)⟩,⟨Z1508,(R Z4905 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z5781,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6893,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z705,(R Z4300 u86 86),Z705,Z705⟩,⟨Z1834,(R (R Z5085 u86 86) u120 120),Z1834,Z1834⟩,⟨Z2753,Z6107,Z2753,Z2753⟩,⟨Z3501,Z7007,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3724,(R (R (R Z7231 u40 40) u92 92) u104 104),Z139⟩,⟨Z1023,(R Z4600 u102 102),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5378 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3035 63),Z6660,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z323,Z3884,Z7458,Z323⟩,⟨(R Z1338 u92 92),(R (R Z4797 u72 72) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u106 Z2386 106),(R (R Z5529 u26 26) u120 120),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3200,Z6815,Z3200,Z3200⟩⟩,⟨⟨Z576,(R Z4134 u26 26),Z7733,Z576⟩,⟨(R Z1551 u86 86),(R Z4947 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2594,(R Z5810 u102 102),Z2594,Z2594⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4336 u87 87) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1879,(R (R Z5112 u26 26) u120 120),Z1879,Z1879⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6204,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3540,Z7038,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,Z7051,(R u1 Z5 1)⟩,⟨(R u15 Z739 15),(R Z4352 u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1897,(R Z5129 u102 102),Z1897,Z1897⟩,⟨(R u63 Z2811 63),Z6256,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z152,Z3745,Z7244,Z152⟩,⟨Z1044,(R Z4616 u102 102),Z1044,Z1044⟩,⟨Z2203,(R (R Z5385 u86 86) u102 102),Z2203,Z2203⟩,⟨(R u127 Z3050 127),Z6713,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3922,(R (R Z7472 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1344,(R (R (R Z4804 u72 72) u87 87) u102 102),Z1344,Z1344⟩,⟨Z2401,(R Z5547 u26 26),Z2401,Z2401⟩,⟨Z3211,Z6830,Z3211,Z3211⟩⟩,⟨⟨(R Z590 u44 44),Z4142,Z7744,(R Z590 u44 44)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z4952 u26 26) u87 87),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2607 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R (R Z7121 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R Z4374 u26 26),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1944,Z5179,Z1944,Z1944⟩,⟨(R (R Z2885 u24 24) u40 40),Z6344,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R (R Z7277 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1093,Z4708,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5418 u26 26) u87 87),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3093,Z6733,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4014 u72 72) u102 102),(R Z7639 u92 92),(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),(R Z4834 u72 72),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2510 49),Z5613,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3233 63),Z6850,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4253 u86 86) u87 87),Z7784,(R u15 Z633 15)⟩,⟨(R Z1737 u42 42),Z5000,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2658,Z5957,Z2658,Z2658⟩,⟨Z3417,Z6960,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R (R Z7155 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z864,Z4452,Z864,Z864⟩,⟨(R Z2027 u104 104),(R (R Z5321 u86 86) u87 87),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,Z3832,Z7351,Z249⟩,⟨Z1254,(R Z4746 u72 72),Z1254,Z1254⟩,⟨Z2326,(R (R Z5451 u87 87) u120 120),Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6755,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z497,(R Z4059 u86 86),(R (R (R Z7672 u40 40) u92 92) u104 104),Z497⟩,⟨Z1480,(R (R Z4874 u72 72) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2535 113),(R Z5705 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),Z6873,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z683,(R (R Z4277 u86 86) u102 102),(R (R Z7829 u40 40) u104 104),Z683⟩,⟨Z1808,(R Z5054 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2713 49),Z6043,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3464,Z6990,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7193,(R u1 Z104 1)⟩,⟨(R u84 Z952 84),Z4508,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5342 u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z3007 106),(R (R Z6631 u40 40) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3873,Z7434,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1321,(R Z4767 u72 72),Z1321,Z1321⟩,⟨Z2368,(R (R Z5503 u87 87) u120 120),Z2368,Z2368⟩,⟨Z3185,Z6782,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z543 79),Z4108,(R (R Z7714 u40 40) u104 104),(R u79 Z543 79)⟩,⟨(R (R Z1522 u26 26) u32 32),Z4916,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u113 Z2568 113),(R Z5786 u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,Z6899,Z3319,Z3319⟩⟩,⟨⟨Z715,(R Z4306 u86 86),Z715,Z715⟩,⟨Z1847,(R Z5090 u87 87),Z1847,Z1847⟩,⟨Z2768,Z6125,Z2768,Z2768⟩,⟨Z3519,(R (R Z7018 u40 40) u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7071,(R u1 Z12 1)⟩,⟨(R u79 Z744 79),(R (R Z4358 u87 87) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1920 u102 102),Z5153,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2824 63),Z6280,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z162 u20 20),Z3758,Z7253,(R Z162 u20 20)⟩,⟨Z1049,(R Z4640 u120 120),Z1049,Z1049⟩,⟨(R u108 Z2217 108),(R (R Z5389 u86 86) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),Z6718,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3980 u72 72),(R Z7567 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨Z1351,(R (R Z4811 u72 72) u87 87),Z1351,Z1351⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5555 u26 26) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,Z6835,Z3217,Z3217⟩⟩,⟨⟨Z602,Z4160,(R (R Z7751 u40 40) u104 104),Z602⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4963 u87 87) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R Z5857 u120 120),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,Z6930,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7130 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4404 u26 26),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1948 u40 40),Z5186,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2921 49),Z6436,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,Z7289,(R u1 Z213 1)⟩,⟨(R Z1098 u24 24),(R Z4724 u120 120),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 Z2286 108),(R (R Z5426 u26 26) u87 87),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3097 u44 44),Z6739,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4032 u72 72),(R Z7643 u92 92),(R u65 Z450 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4840 u72 72) u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),Z5652,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R (R Z6856 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4257 u26 26) u86 86),(R (R Z7797 u40 40) u104 104),(R u79 Z647 79)⟩,⟨Z1765,Z5020,Z1765,Z1765⟩,⟨(R Z2670 u20 20),Z5963,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3434,Z6969,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3660,Z7161,(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4466,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2095,(R (R Z5326 u86 86) u87 87),Z2095,Z2095⟩,⟨Z2976,Z6568,Z2976,Z2976⟩⟩,⟨⟨Z259,Z3847,(R (R Z7370 u40 40) u104 104),Z259⟩,⟨Z1264,(R Z4750 u72 72),Z1264,Z1264⟩,⟨Z2345,(R Z5469 u87 87),Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6760,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4063 u87 87),(R Z7685 u92 92),(R u106 Z505 106)⟩,⟨Z1491,(R Z4897 u72 72),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z5756 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),Z6882,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,(R Z4284 u86 86),Z7840,Z691⟩,⟨Z1814,(R (R Z5074 u26 26) u86 86),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3489,(R (R Z6994 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,Z7199,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4560,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2171 106),(R Z5350 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3018,(R (R Z6640 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z3877,Z7442,(R u15 Z308 15)⟩,⟨Z1331,(R (R Z4787 u72 72) u86 86),Z1331,Z1331⟩,⟨(R Z2374 u42 42),(R (R Z5507 u87 87) u120 120),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3191,(R (R Z6786 u40 40) u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z555 79),Z4120,Z7719,(R u79 Z555 79)⟩,⟨(R u96 Z1530 96),Z4920,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2572 113),(R Z5792 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,Z6906,Z3324,Z3324⟩⟩,⟨⟨Z720,(R (R Z4316 u26 26) u87 87),Z720,Z720⟩,⟨(R u108 Z1858 108),(R (R Z5099 u87 87) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2776,(R (R Z6143 u40 40) u104 104),Z2776,Z2776⟩,⟨Z3527,Z7023,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,Z7080,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z4362 u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1930,(R Z5157 u102 102),Z1930,Z1930⟩,⟨(R (R Z2855 u87 87) u120 120),Z6308,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u84 Z175 84),Z3762,(R (R Z7258 u40 40) u104 104),(R u84 Z175 84)⟩,⟨(R Z1074 u86 86),Z4680,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2241,(R (R Z5409 u86 86) u120 120),Z2241,Z2241⟩,⟨Z3071,(R (R Z6724 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3992 u72 72) u87 87),(R (R Z7598 u40 40) u104 104),(R u1 Z411 1)⟩,⟨Z1366,(R (R Z4816 u26 26) u72 72),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5577 u26 26),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3222,Z6840,Z3222,Z3222⟩⟩,⟨⟨(R Z612 u92 92),Z4176,Z7764,(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4970 u26 26) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z5865,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z6935,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R (R Z7138 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4412 u26 26) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1990,(R Z5190 u120 120),Z1990,Z1990⟩,⟨(R u49 Z2930 49),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,Z7294,(R u65 Z227 65)⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨Z2295,(R (R Z5430 u26 26) u87 87),Z2295,Z2295⟩,⟨Z3108,Z6744,Z3108,Z3108⟩⟩,⟨⟨Z460,(R Z4044 u72 72),(R Z7650 u92 92),Z460⟩,⟨Z1456,(R Z4848 u72 72),Z1456,Z1456⟩,⟨(R u113 Z2527 113),Z5671,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4262 u86 86),(R (R Z7802 u40 40) u104 104),(R u79 Z658 79)⟩,⟨Z1782,(R (R Z5026 u102 102) u120 120),Z1782,Z1782⟩,⟨(R u84 Z2688 84),Z5992,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3451,(R Z6976 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3666,Z7173,Z87⟩,⟨(R Z915 u86 86),Z4484,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2105 u42 42),(R (R (R Z5331 u26 26) u86 86) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6588,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z267,Z3859,Z7395,Z267⟩,⟨Z1277,(R Z4755 u72 72),Z1277,Z1277⟩,⟨Z2351,(R (R Z5476 u87 87) u102 102),Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6764,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4076,(R (R Z7690 u40 40) u104 104),(R u15 Z517 15)⟩,⟨(R Z1497 u95 95),(R (R Z4901 u72 72) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2544 49),(R Z5760 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),Z6886,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,(R Z4297 u86 86),Z7852,Z695⟩,⟨Z1821,(R Z5082 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6096,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3496,Z7000,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7220 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u84 Z1012 84),(R Z4580 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5360 u86 86) u120 120),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3025 63),(R (R Z6648 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,Z7451,(R u15 Z317 15)⟩,⟨(R Z1335 u92 92),(R (R Z4794 u72 72) u86 86),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u106 Z2380 106),(R (R Z5518 u26 26) u120 120),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3197,Z6810,Z3197,Z3197⟩⟩,⟨⟨Z567,(R Z4128 u86 86),Z7729,Z567⟩,⟨(R u96 Z1538 96),(R Z4940 u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2576 113),(R Z5807 u102 102),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3328,Z6911,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),(R Z4324 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R (R Z5106 u26 26) u102 102),Z1871,Z1871⟩,⟨(R (R Z2800 u102 102) u120 120),Z6156,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3536,Z7034,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7114 u92 92),(R u65 Z25 65)⟩,⟨Z758,(R Z4366 u87 87),Z758,Z758⟩,⟨Z1934,(R (R Z5162 u102 102) u120 120),Z1934,Z1934⟩,⟨(R Z2881 u24 24),(R (R Z6323 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z194,Z3767,(R (R Z7272 u40 40) u104 104),Z194⟩,⟨Z1083,Z4696,Z1083,Z1083⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5414 u86 86),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3082,Z6729,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),(R Z4000 u72 72),Z7630,(R u1 Z426 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z4824 u26 26) u72 72),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2477 u44 44),(R Z5583 u26 26),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3226,Z6846,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z622 15),Z4183,Z7773,(R u15 Z622 15)⟩,⟨Z1725,(R Z4993 u102 102),Z1725,Z1725⟩,⟨(R u113 Z2636 113),(R Z5870 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3410,Z6942,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R (R Z7145 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4432,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,(R (R Z5314 u86 86) u87 87),Z2016,Z2016⟩,⟨(R u113 Z2943 113),Z6512,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3828,Z7298,(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R (R Z4737 u26 26) u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2315,(R Z5442 u87 87),Z2315,Z2315⟩,⟨(R Z3119 u92 92),Z6749,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4048 u72 72),(R (R (R Z7667 u40 40) u92 92) u104 104),(R (R Z483 u26 26) u42 42)⟩,⟨Z1470,(R Z4866 u72 72),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R Z5678 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4273 u86 86),(R (R Z7821 u40 40) u104 104),Z671⟩,⟨Z1788,Z5050,Z1788,Z1788⟩,⟨Z2700,Z6013,Z2700,Z2700⟩,⟨Z3456,(R Z6981 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,Z7186,(R u1 Z91 1)⟩,⟨(R Z939 u20 20),Z4500,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u106 Z2115 106),(R (R Z5336 u26 26) u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R (R Z6604 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3863,Z7414,(R (R Z295 u72 72) u102 102)⟩,⟨Z1286,(R Z4763 u72 72),Z1286,Z1286⟩,⟨Z2358,(R (R Z5480 u87 87) u102 102),Z2358,Z2358⟩,⟨Z3175,Z6776,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z525 15),Z4092,Z7696,(R u15 Z525 15)⟩,⟨Z1509,(R Z4906 u87 87),Z1509,Z1509⟩,⟨(R u49 Z2548 49),Z5782,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z6894 u40 40) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z708,(R (R Z4301 u86 86) u120 120),Z708,Z708⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5086 u86 86),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2755,Z6108,Z2755,Z2755⟩,⟨Z3503,(R (R Z7009 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7235 u92 92),Z141⟩,⟨Z1025,(R Z4604 u102 102),Z1025,Z1025⟩,⟨(R u106 Z2180 106),(R (R Z5379 u86 86) u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3036 63),Z6668,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,Z7459,(R u79 Z341 79)⟩,⟨Z1339,(R (R Z4798 u72 72) u86 86),Z1339,Z1339⟩,⟨(R u106 Z2387 106),(R Z5530 u26 26),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3201,Z6816,Z3201,Z3201⟩⟩,⟨⟨Z579,(R Z4136 u26 26),(R (R Z7734 u40 40) u104 104),Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4948 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R (R Z5811 u102 102) u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3342,Z6916,Z3342,Z3342⟩⟩,⟨⟨(R u15 Z732 15),(R Z4338 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1881,(R Z5113 u26 26),Z1881,Z1881⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6207 u40 40) u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3542,Z7043,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,(R (R Z7061 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R Z4354 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,Z5134,Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z6264,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z154,Z3746,Z7245,Z154⟩,⟨Z1045,(R Z4617 u102 102),Z1045,Z1045⟩,⟨Z2204,(R (R Z5386 u86 86) u102 102),Z2204,Z2204⟩,⟨(R u127 Z3051 127),Z6714,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3970,(R (R Z7473 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1345,(R (R Z4807 u72 72) u87 87),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5548 u26 26) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,Z6831,Z3212,Z3212⟩⟩,⟨⟨Z593,Z4144,Z7746,Z593⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R (R Z4957 u87 87) u102 102),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u49 Z2608 49),(R Z5816 u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3357,Z6922,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,Z7122,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4376 u26 26),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1945 u40 40),Z5183,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2912,Z6348,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z206 1),Z3793,Z7281,(R u1 Z206 1)⟩,⟨Z1094,(R Z4712 u120 120),Z1094,Z1094⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R (R Z5422 u26 26) u87 87) u102 102),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R Z3094 u44 44),Z6735,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4016 u72 72) u102 102),(R Z7640 u92 92),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z4835 u72 72) u120 120),Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R (R Z5622 u102 102) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),Z6852,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4254 u86 86) u87 87),Z7785,(R u15 Z634 15)⟩,⟨(R u106 Z1753 106),Z5001,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2661,Z5959,Z2661,Z2661⟩,⟨Z3418,Z6961,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R (R Z7156 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4456,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2028 u104 104),(R (R Z5323 u86 86) u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z6548,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z250,Z3837,(R (R Z7355 u40 40) u104 104),Z250⟩,⟨(R Z1259 u26 26),(R Z4747 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,(R Z5452 u87 87),Z2342,Z2342⟩,⟨(R u63 Z3137 63),Z6756,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4060 u86 86),(R Z7676 u92 92),(R u106 Z498 106)⟩,⟨Z1481,(R (R Z4875 u72 72) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2536 113),(R Z5706 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6878,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z688,(R (R Z4278 u86 86) u102 102),(R (R Z7830 u40 40) u104 104),Z688⟩,⟨Z1810,(R Z5055 u120 120),Z1810,Z1810⟩,⟨(R u49 Z2718 49),(R Z6056 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3465,Z6991,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z113,Z3699,(R (R Z7195 u40 40) u104 104),Z113⟩,⟨(R Z969 u87 87),Z4510,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5346 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3008 106),(R (R Z6632 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z300,Z3874,Z7435,Z300⟩,⟨Z1322,(R (R (R Z4784 u72 72) u86 86) u87 87),Z1322,Z1322⟩,⟨(R Z2369 u42 42),(R Z5504 u87 87),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3186,Z6783,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z544 79),(R Z4112 u120 120),(R (R Z7715 u40 40) u104 104),(R u79 Z544 79)⟩,⟨(R Z1525 u26 26),Z4917,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2569 113),(R Z5787 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,Z6901,Z3320,Z3320⟩⟩,⟨⟨Z717,(R Z4308 u86 86),Z717,Z717⟩,⟨Z1848,(R Z5092 u87 87),Z1848,Z1848⟩,⟨Z2769,Z6128,Z2769,Z2769⟩,⟨Z3521,(R (R Z7019 u40 40) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7073,(R u1 Z18 1)⟩,⟨(R u79 Z746 79),(R (R Z4359 u87 87) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R Z5154 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6288,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z164 u20 20),Z3759,Z7254,(R Z164 u20 20)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4644,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u108 Z2223 108),(R (R Z5394 u86 86) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),Z6720,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z3986 u72 72) u86 86),(R Z7575 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z1355,(R (R Z4812 u72 72) u87 87),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5556 u26 26) u102 102) u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3218,Z6836,Z3218,Z3218⟩⟩,⟨⟨(R u108 Z604 108),Z4168,(R (R Z7752 u40 40) u104 104),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4964 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z5859,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,Z6931,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7131,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z4406 u26 26),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1950 u40 40),(R Z5187 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2926 49),Z6444,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,Z7290,(R u65 Z221 65)⟩,⟨(R Z1099 u24 24),(R Z4726 u120 120),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u108 Z2287 108),(R (R Z5427 u26 26) u87 87),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3099,Z6740,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),(R Z4036 u72 72),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z452 65)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),(R Z4845 u72 72),(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,⟨(R u49 Z2524 49),(R Z5663 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3243 63),Z6857,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4258 u26 26) u86 86),(R (R Z7799 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1770,(R Z5021 u102 102),Z1770,Z1770⟩,⟨(R Z2671 u20 20),Z5967,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3436,(R Z6971 u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7167,(R u65 Z69 65)⟩,⟨(R Z889 u26 26),Z4468,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2096,(R (R Z5327 u26 26) u86 86),Z2096,Z2096⟩,⟨(R Z2986 u42 42),Z6572,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z261,Z3848,(R (R Z7379 u40 40) u104 104),Z261⟩,⟨Z1265,(R (R Z4752 u72 72) u86 86),Z1265,Z1265⟩,⟨Z2347,(R (R Z5470 u87 87) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6761,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z506,(R Z4064 u87 87),(R Z7687 u92 92),Z506⟩,⟨(R Z1494 u95 95),(R (R Z4898 u72 72) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2541,(R Z5757 u102 102),Z2541,Z2541⟩,⟨(R u63 Z3267 63),Z6883,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z692,(R Z4292 u86 86),Z7849,Z692⟩,⟨Z1815,(R Z5075 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3491,Z6997,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,Z7200,(R u65 Z118 65)⟩,⟨(R u84 Z1006 84),Z4568,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 Z2172 106),(R Z5351 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3019 63),(R (R Z6643 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,Z7444,(R u15 Z309 15)⟩,⟨Z1332,(R (R Z4789 u72 72) u86 86),Z1332,Z1332⟩,⟨(R u106 Z2375 106),(R Z5508 u87 87),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3194,Z6789,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),(R Z4125 u86 86),Z7721,(R u79 Z557 79)⟩,⟨Z1532,(R (R Z4937 u86 86) u87 87),Z1532,Z1532⟩,⟨(R u113 Z2573 113),(R Z5795 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,Z6907,Z3325,Z3325⟩⟩,⟨⟨Z721,(R Z4318 u87 87),Z721,Z721⟩,⟨(R u108 Z1859 108),(R Z5100 u87 87),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2777,(R (R Z6144 u40 40) u104 104),Z2777,Z2777⟩,⟨Z3528,Z7031,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,Z7103,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R Z4363 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1931,(R Z5159 u102 102),Z1931,Z1931⟩,⟨Z2860,Z6312,Z2860,Z2860⟩⟩,⟨⟨(R u84 Z181 84),Z3763,Z7263,(R u84 Z181 84)⟩,⟨(R Z1075 u87 87),(R Z4684 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5411 u86 86),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3073,Z6725,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3994 u26 26) u72 72),(R (R Z7614 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1381,(R (R (R Z4817 u26 26) u72 72) u102 102),Z1381,Z1381⟩,⟨Z2454,(R Z5580 u26 26),Z2454,Z2454⟩,⟨Z3223,(R (R Z6841 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨Z618,(R Z4178 u120 120),Z7766,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4975 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z5867 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,Z6936,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7139,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4418 u26 26),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5191 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6480 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7295 u92 92),(R u65 Z232 65)⟩,⟨Z1142,(R Z4733 u72 72),Z1142,Z1142⟩,⟨Z2300,(R Z5433 u87 87),Z2300,Z2300⟩,⟨(R u108 Z3109 108),Z6745,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z470,(R Z4045 u72 72),(R (R (R Z7653 u40 40) u92 92) u104 104),Z470⟩,⟨Z1464,(R (R Z4859 u72 72) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z5675 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4264 u86 86),Z7813,(R u79 Z659 79)⟩,⟨Z1785,(R Z5028 u102 102),Z1785,Z1785⟩,⟨(R u84 Z2689 84),Z5996,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3452,(R Z6978 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7177,Z88⟩,⟨Z917,Z4492,Z917,Z917⟩,⟨(R Z2107 u42 42),(R (R Z5332 u26 26) u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6596,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z270,Z3860,(R Z7411 u92 92),Z270⟩,⟨Z1282,(R Z4756 u72 72),Z1282,Z1282⟩,⟨Z2352,(R (R Z5477 u87 87) u102 102),Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6768,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4084,Z7693,(R u15 Z518 15)⟩,⟨(R Z1499 u95 95),(R (R Z4902 u72 72) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2545 49),Z5779,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),(R Z6889 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z702,(R Z4298 u86 86),Z702,Z702⟩,⟨Z1822,(R Z5083 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6100,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3498,(R (R Z7002 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,Z7226,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4584,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5373 u86 86) u102 102),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3030 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,(R (R Z7454 u40 40) u104 104),(R u15 Z318 15)⟩,⟨(R Z1336 u92 92),(R (R Z4795 u72 72) u86 86),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u106 Z2381 106),(R (R Z5523 u26 26) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3198,(R (R Z6811 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z568,(R Z4130 u87 87),Z7731,Z568⟩,⟨(R u96 Z1539 96),(R Z4942 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2577 113),(R (R Z5808 u102 102) u120 120),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3331,Z6913,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z728 15),(R Z4332 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R Z5110 u26 26),Z1873,Z1873⟩,⟨(R (R Z2801 u86 86) u120 120),Z6161,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3538,Z7035,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z7118,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z4367 u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1941,(R Z5163 u102 102),Z1941,Z1941⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6324 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,(R (R Z7274 u40 40) u104 104),(R u1 Z195 1)⟩,⟨Z1084,(R Z4700 u120 120),Z1084,Z1084⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5415 u86 86) u120 120),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3084,Z6730,Z3084,Z3084⟩⟩,⟨⟨Z429,(R Z4002 u72 72),(R Z7633 u92 92),Z429⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z4825 u26 26) u72 72),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2478 u40 40),(R (R Z5584 u26 26) u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3227,Z6847,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z630 15),Z4184,(R (R Z7779 u40 40) u104 104),(R u15 Z630 15)⟩,⟨(R Z1733 u42 42),Z4997,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2647,Z5871,Z2647,Z2647⟩,⟨Z3412,Z6943,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7148,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4436 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,(R (R Z5315 u86 86) u87 87),Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z6536,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,Z7305,(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z4738 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z5444 u87 87),Z2318,Z2318⟩,⟨Z3124,Z6751,Z3124,Z3124⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4052,(R (R (R Z7669 u40 40) u92 92) u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨Z1471,(R Z4867 u72 72),Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R Z5679 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z6870,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R Z4274 u86 86),(R (R Z7822 u40 40) u104 104),Z676⟩,⟨Z1789,(R Z5051 u120 120),Z1789,Z1789⟩,⟨(R u49 Z2705 49),Z6016,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3458,(R (R Z6985 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,(R Z7190 u92 92),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R Z4502 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2135,(R (R (R Z5337 u26 26) u86 86) u120 120),Z2135,Z2135⟩,⟨Z3002,Z6608,Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3864,(R Z7423 u92 92),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1287,(R Z4764 u72 72),Z1287,Z1287⟩,⟨Z2362,(R Z5495 u87 87),Z2362,Z2362⟩,⟨Z3177,Z6777,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z530 15),Z4098,Z7702,(R u15 Z530 15)⟩,⟨Z1510,(R Z4907 u26 26),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z5783 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6895,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z709,(R (R Z4302 u86 86) u120 120),Z709,Z709⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5087 u86 86),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2761,Z6112,Z2761,Z2761⟩,⟨Z3505,Z7012,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z146,Z3735,(R Z7236 u92 92),Z146⟩,⟨Z1027,(R Z4608 u102 102),Z1027,Z1027⟩,⟨(R u106 Z2182 106),(R Z5380 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3037 63),Z6672,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7460,(R u79 Z344 79)⟩,⟨(R Z1340 u92 92),(R (R (R Z4799 u26 26) u72 72) u87 87),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2390,(R (R Z5542 u26 26) u102 102),Z2390,Z2390⟩,⟨Z3203,(R Z6818 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z582,Z4137,Z7735,Z582⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4949 u86 86) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z5812 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3345,Z6917,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z735 15),(R Z4340 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1893,(R Z5114 u26 26),Z1893,Z1893⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z6208 u40 40) u104 104),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3543,(R (R Z7046 u40 40) u104 104),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31842 ok31842)

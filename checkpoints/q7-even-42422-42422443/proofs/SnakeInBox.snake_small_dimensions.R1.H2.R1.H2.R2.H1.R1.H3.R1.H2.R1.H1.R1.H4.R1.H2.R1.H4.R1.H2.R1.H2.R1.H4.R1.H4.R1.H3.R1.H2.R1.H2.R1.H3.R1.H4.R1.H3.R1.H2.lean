import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s35970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 945837292588253204) (lf 57349)) (node (lf 2214830097) (lf 107215269527616) (lf 6980042820) (lf 2214830097)) (node (lf 9224227823600260169882) (lf 1135002771930906670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584161895) (lf 129755190755396) (lf 7584161895) (lf 7584161895))) (node (node (lf 10268778629) (lf 3490139) (lf 1062939679261229092) (lf 10268778629)) (node (lf 32438747504683) (lf 963864884028997648) (lf 32438747504683) (lf 32438747504683)) (node (lf 1459221259480481796) (lf 1135012667536048192) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577896691) (lf 738665111585325064) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 107213926793232) (lf 1062940778773020710) (lf 1220629)) (node (lf 855780147877691534) (lf 9297861658262689251352) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134155184259220) (lf 1004423672578670604) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905708437688) (lf 8707529812508821061644) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6107389979) (lf 963877534184423468) (lf 846777889579302968) (lf 6107389979)) (node (lf 93694038668630720082395158) (lf 963856087936040988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 1004413778718703654) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 6936714443421567451156) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 3473719) (lf 7453232293481722200100) (lf 1335431)) (node (lf 417827) (lf 119859854442586) (lf 115455700959314) (lf 417827)) (node (lf 68723570810925) (lf 102262098051124) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943819) (lf 1099000918181838922) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3342691) (lf 1062939679261392932) (lf 13624500363)) (node (lf 8633913991695816810658) (lf 102258474123280) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 58829979639883) (lf 119854284406874) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724936103172250681396) (lf 6789167505832317108232) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312389) (lf 10939662352) (lf 846770195413827626) (lf 10537312389)) (node (lf 368657) (lf 83568118628376) (lf 368657) (lf 368657)) (node (lf 66526963769431) (lf 122605479329812) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 747674508521160716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 963877534318641198) (lf 909828286778523704) (lf 33537050976269)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 1004413778987139114) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 747678908983590932) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 6936777502612443775012) (lf 4630683653)) (node (lf 6912663591) (lf 702645106632753168) (lf 6912663591) (lf 6912663591)) (node (lf 9298023808194401632412) (lf 9298023804341949300790) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104127639725) (lf 134155384815720) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 3277173) (lf 6789203551122010554406) (lf 774704907278172292)) (node (lf 3020201997) (lf 102262098051088) (lf 3020201997) (lf 3020201997)) (node (lf 1941645) (lf 1004379691844468744) (lf 1941645) (lf 1941645)) (node (lf 7986667575) (lf 7453313342881852227592) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 963859940656201752) (lf 828760193877082162) (lf 14429905047)) (node (lf 133603213631667) (lf 864774697781821464) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 1004406082002976804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 801717706465624076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386137229) (lf 7516618787) (lf 103361072889916) (lf 103914386137229)) (node (lf 66524279119897) (lf 864785690750517292) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 122607492726834) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 7748434233061047418900) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 8117396144929766834212) (lf 4765048839)) (node (lf 319497) (lf 819740897712504848) (lf 319497) (lf 319497)) (node (lf 141300197728441) (lf 1135009369001033786) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856946281) (lf 6567707497755597504520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3506557) (lf 8707691956389057855526) (lf 3422724115)) (node (lf 130304812884133) (lf 119854284357648) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 1099000913752653832) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077785) (lf 990866690986934280) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88520954912905) (lf 878304192388087836) (lf 891810589734125618) (lf 88520954912905)) (node (lf 64324987412501) (lf 9150566928849641881624) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567305453124927516) (lf 1062972118612672548) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513899808129212) (lf 891789699013197836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 990895279094595644) (lf 86441664369572614215221262)) (node (lf 32439015923739) (lf 963864885774172204) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676901) (lf 1004411581171810364) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 846758099712180244) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548869) (lf 3162411) (lf 1098959680724205588) (lf 548869)) (node (lf 4362346521) (lf 117660831105102) (lf 1098999263142838340) (lf 4362346521)) (node (lf 68723839311931) (lf 864786793483468846) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3318163) (lf 891802893152731172) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 1116987273641295888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834057990151) (lf 136347495694414) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 4496719888) (lf 1098969576328986662) (lf 29139004465157)) (node (lf 8781505959233624260750) (lf 774702705234247704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254355) (lf 1099000914021089292) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615707) (lf 6567779557548658819084) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 107213927219244) (lf 8707709980683172020280) (lf 14698127515)) (node (lf 101717107957927) (lf 1134992876326256668) (lf 101717107957927) (lf 101717107957927)) (node (lf 70925010313305) (lf 1004423674323501094) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023663) (lf 7748371182666264117268) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3391803) (lf 8707610890496253411364) (lf 1335443)) (node (lf 1466531) (lf 10939662432) (lf 1098999263142936668) (lf 1466531)) (node (lf 106115557187741) (lf 6443089972) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772246187) (lf 1062972121699680338) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 9003001990056021557284) (lf 9887580933094851559428)) (node (lf 1417261) (lf 6442876944) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 9298276025712291807322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104933028083) (lf 9002776794681489833992) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910023) (lf 138549404860432) (lf 8117477213021594533930) (lf 1677910023)) (node (lf 532497) (lf 83570400329752) (lf 532497) (lf 532497)) (node (lf 1549304248956297302) (lf 1099000914557960212) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 70926889558125) (lf 8707610877302113878028) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 95668451278894) (lf 990893079266000952) (lf 85835946946058649289785356)) (node (lf 66524279136309) (lf 981870487116922908) (lf 66524279136309) (lf 66524279136309)) (node (lf 942115) (lf 122606955855914) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 6789167512429386874900) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 7748434241857140441124) (lf 11074084997)) (node (lf 127005875364007) (lf 819738698689216528) (lf 127005875364007) (lf 127005875364007)) (node (lf 532543) (lf 100063075106870) (lf 532543) (lf 532543)) (node (lf 16980484269) (lf 6051162634893771505672) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301723147) (lf 3375481) (lf 7748434242956652068902) (lf 5301723147)) (node (lf 7315234829) (lf 105559559241744) (lf 7315234829) (lf 7315234829)) (node (lf 43435743043599) (lf 1004393985495842824) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130775) (lf 8707691939896383438856) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233365) (lf 107212585173016) (lf 9002839868166017318962) (lf 48930482233365)) (node (lf 1089971177395601554) (lf 963853888912998424) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855771) (lf 909832139095752740) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719085) (lf 828739303156154380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6936696433977169445004) (lf 138551552344116) (lf 9002902924058358759484) (lf 6936696433977169445004)) (node (lf 8120639513) (lf 1135001672419278892) (lf 8120639513) (lf 8120639513)) (node (lf 1876069) (lf 1004406083345154104) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 6936804515414115024916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 846766894463025188) (lf 11208302727)) (node (lf 7046750217) (lf 963856087935844368) (lf 7046750217) (lf 7046750217)) (node (lf 1153027620231151776) (lf 105559559356480) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584194665) (lf 7453151213295266594824) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 3408255) (lf 846767995316830246) (lf 5570453523)) (node (lf 1062952877763674276) (lf 138546787385360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14698569875) (lf 860278797688422412) (lf 14698569875) (lf 14698569875)) (node (lf 66527500640313) (lf 9003001974662858768392) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6789122479188201341064) (lf 85768349966364) (lf 945853784188928050) (lf 6789122479188201341064)) (node (lf 31339638464533) (lf 1134990677303361560) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353243) (lf 1004396186532397094) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 76972793987084) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 981891933633462330) (lf 909835981346619460) (lf 1564833)) (node (lf 94905178124557991190806554) (lf 981879284283686956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7449944167) (lf 1004423675799896124) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 891794094777991188) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 1062930883168501780) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 136352529055822) (lf 909835983359918150) (lf 6510092321)) (node (lf 68723570860061) (lf 95665028595758) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 122608834904134) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3473761) (lf 909817290588504100) (lf 9597722763)) (node (lf 96218878664843) (lf 837765192095219728) (lf 96218878664843) (lf 96218878664843)) (node (lf 12027736546106338197510) (lf 981902374027870294) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16309182643) (lf 6936723444023752441864) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931262867980292) (lf 107214866432016) (lf 6936804527508742930474) (lf 10182836931262867980292)) (node (lf 7583686701) (lf 7084333434206809341976) (lf 7583686701) (lf 7583686701)) (node (lf 47834326425623) (lf 1004393986301149204) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 7748371178268217606156) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 107213927350316) (lf 101160975892536) (lf 14698111115)) (node (lf 135802102669479) (lf 837755300114546716) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095537184) (lf 1062972118746890278) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 9002749779680795328532) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3350935) (lf 6936741473815424745508) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 136347495825443) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100906021021) (lf 117655261069364) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727060930605) (lf 6980042815) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605188) (lf 3309933) (lf 6789167522324991524902) (lf 9887652997286160605188)) (node (lf 7315234859) (lf 963870381587218448) (lf 7315234859) (lf 7315234859)) (node (lf 1810635) (lf 1135043453861691504) (lf 1810635) (lf 1810635)) (node (lf 16980582645) (lf 7748434226463977652232) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 878296495538143256) (lf 990885382684606506) (lf 10268893331)) (node (lf 1466419) (lf 819738702581776408) (lf 1466419) (lf 1466419)) (node (lf 1549304248956297240) (lf 1004393987374891044) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 68726792364093) (lf 7305676342096147333132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86322065875085) (lf 1135002774548742190) (lf 8707854095871248138296) (lf 86322065875085)) (node (lf 3825655833) (lf 85769423945756) (lf 3825655833) (lf 3825655833)) (node (lf 1990885) (lf 1004406082942500914) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 765693306419363860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 738671712145571973) (lf 3293511) (lf 8707664933691781955620) (lf 738671712145571973)) (node (lf 1035923583015338118) (lf 981868287690473488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581247) (lf 9298023806540972556346) (lf 1581247) (lf 1581247)) (node (lf 7584210991) (lf 6936606350433440595976) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3506553) (lf 6936804525309719674918) (lf 11745222795)) (node (lf 59927477723149) (lf 117653516173328) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339913230) (lf 122604673859592) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781975) (lf 846751502642413576) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 1135014318682636312) (lf 9002857882564526833714) (lf 84626873552489231146975240)) (node (lf 31339638579237) (lf 1134990677303214104) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675162) (lf 122606553071652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 7305757406889440149516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414155484147122316) (lf 107214598160438) (lf 945859281747066940) (lf 8117414155484147122316)) (node (lf 136902151184537) (lf 7084387488397454164012) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258149) (lf 1004418177973239864) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 7748461254658811691028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 846766896878944292) (lf 11208417415)) (node (lf 3825508361) (lf 1116978477548142608) (lf 3825508361) (lf 3825508361)) (node (lf 581699) (lf 9150548936441364922432) (lf 581699) (lf 581699)) (node (lf 7852679251) (lf 8707529810309797806088) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3539327) (lf 891803990382641190) (lf 12013707411)) (node (lf 1062952877763625100) (lf 6346382606463792283672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929206034056095482002) (lf 1004403881369075724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643491687329514818043960) (lf 6051198665889813790732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 828750302635278472) (lf 1116999920441557020) (lf 97863514914866) (lf 828750302635278472)) (node (lf 64325524299813) (lf 774704901304713244) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103053766813) (lf 1004403883113906214) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007679) (lf 9003001976861882023948) (lf 1007679) (lf 1007679))) (node (node (lf 1564827) (lf 1116999922454822970) (lf 1098987168514752580) (lf 1564827)) (node (lf 103916399583387) (lf 1135001672419639340) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986798663) (lf 1099000917242314812) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 1062930883168206868) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 6789149506826970382372) (lf 1335429)) (node (lf 105563922071704) (lf 117660831318102) (lf 9002956974950468698186) (lf 105563922071704)) (node (lf 35738221912093) (lf 864791188308672564) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040960235) (lf 122609103208522) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3162467) (lf 8707809048879858073636) (lf 11476787339)) (node (lf 129204227498123) (lf 95665028186128) (lf 129204227498123) (lf 129204227498123)) (node (lf 1035945575395639430) (lf 1117010363385905238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727597867061) (lf 8117315064743311228936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312403) (lf 117660831105040) (lf 828755795830571050) (lf 10537312403)) (node (lf 4362461201) (lf 9297942723055982067736) (lf 4362461201) (lf 4362461201)) (node (lf 999917328870719638) (lf 122605479165972) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 8707601870102859120652) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 819750800632234030) (lf 891813887195267128) (lf 15944730714125)) (node (lf 9076653869361651925158) (lf 864776896805077020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 1004403883382341674) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 6936723450620822208532) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 765702103586127908) (lf 1409392645)) (node (lf 1026915284114751620) (lf 138551552344176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139100905906333) (lf 136347495825460) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314407980) (lf 122610311299164) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293049477) (lf 3457393) (lf 765703202024013862) (lf 95118293049477)) (node (lf 33538124898317) (lf 1135007169977434128) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832722061) (lf 122607492390962) (lf 14832722061) (lf 14832722061)) (node (lf 2023543) (lf 8707664918298619166728) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 6936804531906789441586) (lf 12282159251)) (node (lf 63225878470707) (lf 837753101091291160) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278171) (lf 1004400584444756004) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852565098911132447113276) (lf 6789203536828359393292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521223348365) (lf 13086867508) (lf 9003074058645175894072) (lf 88521223348365)) (node (lf 35737953542169) (lf 9298275991627431346204) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 1004413779524010034) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 6789203541226405904404) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 7305739405685070168100) (lf 4764803079)) (node (lf 3825524773) (lf 1134990677302771728) (lf 3825524773) (lf 3825524773)) (node (lf 1581121) (lf 9298122885732774887482) (lf 1581121) (lf 1581121)) (node (lf 110620845065368920025317422) (lf 8707493781512778776584) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140973577) (lf 3375485) (lf 7748461264554416341030) (lf 1140973577)) (node (lf 103915460059277) (lf 117655261069328) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470512453668972421186) (lf 122604674023432) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 9002857859474782650376) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107194376) (lf 89620667072540) (lf 990889780730953778) (lf 84628054252200188107194376)) (node (lf 33538661834773) (lf 9150548914451132366872) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057755) (lf 122606553202724) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 891789696731480076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 100066497790006) (lf 990895278289256508) (lf 221207)) (node (lf 136351858475160) (lf 9298023798844391161900) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852564549) (lf 1062972119954849848) (lf 7852564549) (lf 7852564549)) (node (lf 3227925) (lf 8707691946493453205524) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13745036271623) (lf 3277145) (lf 945846087204765732) (lf 13745036271623)) (node (lf 860217) (lf 819749693805658128) (lf 860217) (lf 860217)) (node (lf 1663171) (lf 9298140903429819285568) (lf 1663171) (lf 1663171)) (node (lf 8255332435) (lf 6567779555349635563528) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 107212584452112) (lf 1062940778772856870) (lf 12013756563)) (node (lf 96218744414351) (lf 8043483061248158040088) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482261) (lf 1004411577950584844) (lf 16443482261) (lf 16443482261)) (node (lf 141303956283577) (lf 666609715228344332) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107144219) (lf 107213926858796) (lf 8707854092572713254962) (lf 6107144219)) (node (lf 93091568025198314593337380) (lf 783712100559470620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980353181) (lf 1004406082137194534) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 6125057704176870785044) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 105559559266368) (lf 115454627168324) (lf 1826967)) (node (lf 7010609527555859234970) (lf 819750793317351470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781959) (lf 122609640030276) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 7748542319452104507412) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 990873288056700948) (lf 90117)) (node (lf 4362346525) (lf 1116998271643877440) (lf 129749620555844) (lf 4362346525)) (node (lf 1548349) (lf 819750797209681966) (lf 1548349) (lf 1548349)) (node (lf 8121032807) (lf 129757338239044) (lf 8121032807) (lf 8121032807))) (node (node (lf 83572078723204) (lf 3539291) (lf 1098968476817063972) (lf 83572078723204)) (node (lf 32438613270539) (lf 981879282806915088) (lf 32438613270539) (lf 32438613270539)) (node (lf 1459221259480481796) (lf 117654187327566) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846332147) (lf 8117306057544056471560) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004465171) (lf 95668450738192) (lf 1098969576328855590) (lf 29139004465171)) (node (lf 1071961176664260774) (lf 774702702281457688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16376365204) (lf 122604942589964) (lf 16376365204) (lf 16376365204)) (node (lf 140754200477880) (lf 9002677717688710758412) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537361555) (lf 981891932693938220) (lf 846777890921480248) (lf 10537361555)) (node (lf 93696104730989123407855654) (lf 981870486713958428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 945860936248999974) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 738671707312914452) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3506487) (lf 747687704002871332) (lf 1597575)) (node (lf 1351843) (lf 119859854573658) (lf 120953259130968) (lf 1351843)) (node (lf 68723570810909) (lf 105560632983604) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943787) (lf 122609640079442) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 1098968476817227812) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 105557411659792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033081278475) (lf 1117012562409160794) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724918087124272316468) (lf 6936741458422261956616) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 702645114753925252) (lf 13087146000) (lf 891806189405896746) (lf 702645114753925252)) (node (lf 925741) (lf 963853888912785432) (lf 925741) (lf 925741)) (node (lf 53332287348761) (lf 1004423673115541524) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072701) (lf 7305658327697637818380) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 981880387217866798) (lf 8707773031077955321912) (lf 51129237020685)) (node (lf 35737953558581) (lf 963856089681149980) (lf 35737953558581) (lf 35737953558581)) (node (lf 876611) (lf 1004418177033715754) (lf 876611) (lf 876611)) (node (lf 8658034753) (lf 8707610881700160389140) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 801730898189238308) (lf 4630814725)) (node (lf 56628540137479) (lf 774702701744422928) (lf 56628540137479) (lf 56628540137479)) (node (lf 1135011022429847708) (lf 100062001217590) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15906726061) (lf 1099008064269221996) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973575) (lf 3309941) (lf 6936777503711955402790) (lf 1140973575)) (node (lf 7315234853) (lf 1116994970222805008) (lf 7315234853) (lf 7315234853)) (node (lf 15906611341) (lf 860277697908342792) (lf 15906611341) (lf 15906611341)) (node (lf 113038991888536552793096246) (lf 828737104132898824) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7896026202252887867526) (lf 963877532842246168) (lf 8117396152626348228658) (lf 7896026202252887867526)) (node (lf 133602945163411) (lf 864774698855563288) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 105014366863396) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 6936804511016068513804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572181645) (lf 10939662388) (lf 7453376421863937851452) (lf 121506572181645)) (node (lf 4362543129) (lf 981879282806980652) (lf 4362543129) (lf 4362543129)) (node (lf 1990851) (lf 1062972119552196658) (lf 1990851) (lf 1990851)) (node (lf 3457287) (lf 801722103438393364) (lf 3457287) (lf 3457287)))) (node (node (node (lf 79187223900077411688054791) (lf 3490127) (lf 828752498369429540) (lf 79187223900077411688054791)) (node (lf 860199) (lf 837755296490422288) (lf 860199) (lf 860199)) (node (lf 869299194305118368) (lf 1116994970223247418) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584211053) (lf 6789068426640514777096) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570207763) (lf 3539325) (lf 9002839861568947552294) (lf 5570207763)) (node (lf 130303739076749) (lf 1117012562409111568) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1004384090159480844) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077753) (lf 74773770731528) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715631349909) (lf 864780749122306076) (lf 9002902918560800620594) (lf 101715631349909)) (node (lf 33538930286629) (lf 9298140881439586730008) (lf 33538930286629) (lf 33538930286629)) (node (lf 1567320846287716380) (lf 1098983323445657636) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9335178535360133824700) (lf 9002902897670079692812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319067) (lf 864793393975787578) (lf 8707854098070271393852) (lf 1319067)) (node (lf 94905178124558541550665770) (lf 9150548925446248644652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443547813) (lf 1004413780195098684) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 846758100785922068) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 990873288862040084) (lf 90119)) (node (lf 6509830169) (lf 10939531342) (lf 129749620686916) (lf 6509830169)) (node (lf 33539064504349) (lf 9150449847353957941294) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 1004418178912763974) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3375457) (lf 8707755005684329529380) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 1135001672419213328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 56630687883271) (lf 138546787385422) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577880243) (lf 6272640657369000624136) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182728842672787832836) (lf 13086654480) (lf 9003074048749571244070) (lf 10182728842672787832836)) (node (lf 385069) (lf 774702706307989528) (lf 385069) (lf 385069)) (node (lf 48934106587159) (lf 860277698713649172) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 6789140486433576091660) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 94565516541987) (lf 9002857885863061717048) (lf 12550627475)) (node (lf 101717107957911) (lf 819740901605031964) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555800609) (lf 105014501376038) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023647) (lf 738671708655091732) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3440955) (lf 9002758795676143108132) (lf 1597587)) (node (lf 1351717) (lf 13087146080) (lf 1099008059235991656) (lf 1351717)) (node (lf 139101174472891) (lf 136347495546932) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224444023324234301610) (lf 1098993765584617535) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652990688889487364) (lf 3178861) (lf 1062939679261524004) (lf 9887652990688889487364)) (node (lf 3020251173) (lf 7516618768) (lf 3020251173) (lf 3020251173)) (node (lf 15772377291) (lf 136347495825504) (lf 15772377291) (lf 15772377291)) (node (lf 16712114419) (lf 6789203534629336137736) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691192343) (lf 138551552344080) (lf 909820590197129258) (lf 3691192343)) (node (lf 925761) (lf 1116976278525083672) (lf 925761) (lf 925761)) (node (lf 1549291054346977304) (lf 747687702325149732) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727329366109) (lf 9002758782482003574796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 107214061568046) (lf 101162049798200) (lf 85837127663781805736280084)) (node (lf 4362543159) (lf 981870488190664732) (lf 4362543159) (lf 4362543159)) (node (lf 106994141370981130044981282) (lf 1062972119015325738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 6936741465019331723284) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 801730899531415588) (lf 10000375941)) (node (lf 127005338427527) (lf 837753097467133968) (lf 127005338427527) (lf 127005338427527)) (node (lf 516155) (lf 1116992771199991862) (lf 516155) (lf 516155)) (node (lf 1135037413930598572) (lf 6124949611188743929864) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3154239495) (lf 3408249) (lf 801731999043043366) (lf 3154239495)) (node (lf 33538124849165) (lf 105560632983568) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197556239) (lf 1004400582565707784) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712130743) (lf 9002839845076273135624) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 1116999920173121560) (lf 846774591044419634) (lf 31337759285257)) (node (lf 1089973376418857106) (lf 83569326800920) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407790235) (lf 1004413778584485924) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719069) (lf 828739304229896204) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 878304194132918326) (lf 7748542341442337062972) (lf 8117288054694580748428)) (node (lf 106115288719513) (lf 7896026213243641315372) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315726437) (lf 122607895085112) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 828743699860488212) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 7305757420083579682852) (lf 13355786375)) (node (lf 466981) (lf 981870486713761808) (lf 466981) (lf 466981)) (node (lf 1153027620231119008) (lf 105560633098304) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8657969257) (lf 666607517547266056) (lf 8657969257) (lf 8657969257))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 846767996390572070) (lf 82814444134824463330082835)) (node (lf 1062944631225090188) (lf 136347495825424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1004393985764278284) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445950943320) (lf 1062924286098735112) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 720660063086346376) (lf 107212853477404) (lf 945853785262669874) (lf 720660063086346376)) (node (lf 64325255864357) (lf 1116976278525575192) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832853149) (lf 860285396503117862) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 1062926485121859596) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 107214866743354) (lf 945864778902454340) (lf 1826977)) (node (lf 103916399648939) (lf 9150566939844758159404) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 103361072848956) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 945837291111743508) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1098959680724336660) (lf 1106053)) (node (lf 10805813401) (lf 138551552344142) (lf 9002920943954426413126) (lf 10805813401)) (node (lf 35738221977645) (lf 1116988373153480750) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449960523) (lf 1062972120894373958) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403029131) (lf 3490145) (lf 909817291662245924) (lf 10403029131)) (node (lf 129204361732267) (lf 864786790262095888) (lf 129204361732267) (lf 129204361732267)) (node (lf 12027736550504384708614) (lf 9150566962934502342742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224480056519836713138) (lf 747672309497905160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931263069331460) (lf 105564055535632) (lf 7305739408983605051434) (lf 10182836931263069331460)) (node (lf 532527) (lf 8043564126041450856472) (lf 532527) (lf 532527)) (node (lf 103367511432038939215151126) (lf 1004396185324437524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 738667310608580620) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 1135014320024813612) (lf 101162049634360) (lf 14698373275)) (node (lf 100617327796375) (lf 9150422815860589019164) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 1098983323579875366) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 6272640663966070390804) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 7305676355290286866468) (lf 1409359877)) (node (lf 94569074278532) (lf 136350381572208) (lf 94569074278532) (lf 94569074278532)) (node (lf 106115557073053) (lf 119853210615860) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429788193594314408036) (lf 14966128728) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95118293049483) (lf 3342701) (lf 765703200681836582) (lf 95118293049483)) (node (lf 33538124898341) (lf 100062001020944) (lf 33538124898341) (lf 33538124898341)) (node (lf 1941707) (lf 122606552866852) (lf 1941707) (lf 1941707)) (node (lf 16712114405) (lf 801715506368626696) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 783715955561054232) (lf 1062942977796276266) (lf 10268893319)) (node (lf 32439284441139) (lf 9150404799263056248856) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 860280998322323492) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 7748398199865981878284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 107214597963828) (lf 9003002001051137835064) (lf 103914386186389)) (node (lf 8120639543) (lf 1116978477548699676) (lf 8120639543) (lf 8120639543)) (node (lf 1876163) (lf 105015306387506) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 765693307493105684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3342663) (lf 9002812838871671652388) (lf 1105927)) (node (lf 1035927981061849222) (lf 83569326358544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1564859) (lf 102261024473146) (lf 1564859) (lf 1564859)) (node (lf 7449927759) (lf 630578719186059272) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222791) (lf 3539321) (lf 828753595465138214) (lf 11745222791)) (node (lf 103915460059301) (lf 6443089936) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 1004411577682149384) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8117414143935113560072) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054252200188107210772) (lf 878296495806578716) (lf 891810587452407858) (lf 84628054252200188107210772)) (node (lf 31339638579221) (lf 8043744270026546003992) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 990896932388569124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 7748479264659274694668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615890572) (lf 963877534855512118) (lf 945859282820808764) (lf 8117414157133615890572)) (node (lf 105565532897432) (lf 837764096207568940) (lf 105565532897432) (lf 105565532897432)) (node (lf 7852630117) (lf 122607895248952) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 828743701202665492) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 8707709969688055742500) (lf 13355901063)) (node (lf 7046897701) (lf 1134992876326060048) (lf 7046897701) (lf 7046897701)) (node (lf 614467) (lf 981890278326222912) (lf 614467) (lf 614467)) (node (lf 7852679219) (lf 9002677715489687502856) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 95668450910254) (lf 945847186716393510) (lf 14161191059)) (node (lf 1433647) (lf 702645108243398680) (lf 1433647) (lf 1433647)) (node (lf 16443482323) (lf 1004406080392364044) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445145505848) (lf 6124985642184786214924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 828750302635262088) (lf 1134996726765027356) (lf 1062947375842787378) (lf 828750302635262088)) (node (lf 64325524299797) (lf 7084324429206577840156) (lf 64325524299797) (lf 64325524299797)) (node (lf 2072797) (lf 846767993639108646) (lf 2072797) (lf 2072797)) (node (lf 974959) (lf 1062926485121990668) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 1135009371618508858) (lf 945866977925742660) (lf 1826971)) (node (lf 138001394393259) (lf 1116987273641852972) (lf 138001394393259) (lf 138001394393259)) (node (lf 6912794663) (lf 122608834625604) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 1098959680724041748) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 6936723459416915230756) (lf 1597573)) (node (lf 303139) (lf 1117010363385823267) (lf 990902974870650954) (lf 303139)) (node (lf 68723839311917) (lf 100063074762804) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846266603) (lf 1004423676739420234) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3195235) (lf 9002956954059747770404) (lf 13624270987)) (node (lf 102816082649227) (lf 1116988373152940048) (lf 102816082649227) (lf 102816082649227)) (node (lf 1630345) (lf 1135024762163822678) (lf 1630345) (lf 1630345)) (node (lf 66528306044981) (lf 747672311913824264) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 86321931657349) (lf 119859854393360) (lf 828755796904312874) (lf 86321931657349)) (node (lf 7583834159) (lf 819738698689445912) (lf 7583834159) (lf 7583834159)) (node (lf 1108007568553951382) (lf 1004411578487455764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 9002749775282748817420) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025421) (lf 837765199141748782) (lf 9002902921859335503928) (lf 33537051025421)) (node (lf 9076653869361651925142) (lf 864776897878818844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 1004406082405629994) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 747678906567671828) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 8707628904894762926116) (lf 2483134469)) (node (lf 1368103) (lf 1135043456478969976) (lf 1368103) (lf 1368103)) (node (lf 864795044787617948) (lf 138546787516468) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13429788191944845590572) (lf 1062972122370768988) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246853) (lf 3482023) (lf 765703203097755686) (lf 10537246853)) (node (lf 59927477723179) (lf 864793387331960848) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906463885) (lf 122608163479612) (lf 15906463885) (lf 15906463885)) (node (lf 8121147479) (lf 9002812823478508863496) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 878304192119652376) (lf 828760192534904882) (lf 14429642899)) (node (lf 92487031301390908245950482) (lf 9297996766251510611992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626072694859) (lf 860288694903832612) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 7305712370893166362636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914654638229) (lf 117660831105076) (lf 891816085010546748) (lf 103914654638229)) (node (lf 66524816023605) (lf 7084333445201925619756) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 1004418177570586674) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 6936777493816350752788) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 7453313358275015016484) (lf 2617368583)) (node (lf 2617548809) (lf 774704900767711248) (lf 2617548809) (lf 2617548809)) (node (lf 4362575929) (lf 9150566947541339553850) (lf 4362575929) (lf 4362575929)) (node (lf 16040943791) (lf 9002641686692668473352) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957193) (lf 3391869) (lf 828753596807315494) (lf 1140957193)) (node (lf 130304812884139) (lf 1117010363385823248) (lf 130304812884139) (lf 130304812884139)) (node (lf 12470404365078690807826) (lf 1004423672310235144) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393785) (lf 74773770567688) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84122774184073) (lf 107212853116956) (lf 97863514751026) (lf 84122774184073)) (node (lf 64325524299827) (lf 9298122867041077215256) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555816989) (lf 1062939679261188132) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 945832893065232396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 107214598438966) (lf 103361073053756) (lf 221199)) (node (lf 136352328261784) (lf 94565516820524) (lf 136352328261784) (lf 136352328261784)) (node (lf 7852564517) (lf 1099000916973879352) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 9002839851673342902292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677860873) (lf 3359067) (lf 90165859614756) (lf 1677860873)) (node (lf 860169) (lf 837764092583575568) (lf 860169) (lf 860169)) (node (lf 1728707) (lf 105560633245760) (lf 1728707) (lf 1728707)) (node (lf 8255332403) (lf 6789140484234552836104) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 89620666875920) (lf 1098969576328691750) (lf 14161240211)) (node (lf 131403384971431) (lf 702645111196188696) (lf 131403384971431) (lf 131403384971431)) (node (lf 16376365266) (lf 1004413776973873164) (lf 16376365266) (lf 16376365266)) (node (lf 140754200477940) (lf 7305577262904345001996) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3959644179) (lf 878301994438541356) (lf 1062947375842918450) (lf 3959644179)) (node (lf 93091568025198314593337364) (lf 783712104586002460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826911) (lf 105014501081126) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 6272631656766815633428) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 105560632983587) (lf 115455700910148) (lf 1826959)) (node (lf 9224227824150620029098) (lf 837765192095268910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 14965997636) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 909808494495481876) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 81370840498196) (lf 155653)) (node (lf 6509830173) (lf 1116999922857476160) (lf 134148203937860) (lf 6509830173)) (node (lf 35738222026805) (lf 837765195719196718) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121098345) (lf 134153237332036) (lf 8121098345) (lf 8121098345))) (node (node (lf 1138699) (lf 3244381) (lf 7453376408669798318116) (lf 1138699)) (node (lf 58827831877675) (lf 94564442800144) (lf 58827831877675) (lf 58827831877675)) (node (lf 1459221259480481796) (lf 1117010363385823310) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662547) (lf 738665112659066888) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 3489947664) (lf 990883184466690086) (lf 29139004497941)) (node (lf 1071961176664260750) (lf 7895981166252251250712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1062972117002059788) (lf 1761367) (lf 1761367)) (node (lf 140754200461496) (lf 6125057699778824273932) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10537361547) (lf 94568939520044) (lf 8117414170323392626744) (lf 10537361547)) (node (lf 93696104730989123407855638) (lf 85768349843484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1004418176765280294) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 7305649324896429572116) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3522871) (lf 8117315080136474017828) (lf 1204363)) (node (lf 1368227) (lf 1117012567442522202) (lf 129749620686936) (lf 1368227)) (node (lf 68723570745373) (lf 1116998268757737524) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 1004423677276291154) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3211625) (lf 990882084955062308) (lf 1155085)) (node (lf 8633913990596238000266) (lf 117653515960336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175256455500754599946) (lf 1117012562409291866) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724936101522781798452) (lf 7453250292487068925960) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 136350381572112) (lf 93465468239914) (lf 1237015)) (node (lf 4362444817) (lf 981868287690702872) (lf 4362444817) (lf 4362444817)) (node (lf 66526426882073) (lf 122605479460884) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727732084845) (lf 747674509863337996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 95668451147822) (lf 945857082723811384) (lf 51131384569877)) (node (lf 3825655861) (lf 9150548916650155622428) (lf 3825655861) (lf 3825655861)) (node (lf 876579) (lf 122606955724842) (lf 876579) (lf 876579)) (node (lf 8657969249) (lf 9002758786880050085908) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 7305712384087305895972) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 783709901133381648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1135012671898615964) (lf 963870382258569270) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16980484325) (lf 1099008066416705644) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154255887) (lf 3252619) (lf 801731997700866086) (lf 3154255887)) (node (lf 4094009357) (lf 963875879145439248) (lf 4094009357) (lf 4094009357)) (node (lf 129757137682572) (lf 1004392885984198664) (lf 129757137682572) (lf 129757137682572)) (node (lf 16712130803) (lf 8117396129536604045320) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 981891931351760920) (lf 828760194950823986) (lf 1253401)) (node (lf 837769598262853778) (lf 9150449835259330035736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139035) (lf 122606552907812) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067180221) (lf 7305739392490930634764) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730837) (lf 7516741684) (lf 7748524327043827548220) (lf 121508719730837)) (node (lf 8120705081) (lf 94564442865708) (lf 8120705081) (lf 8120705081)) (node (lf 1990819) (lf 1098983324385181746) (lf 1990819) (lf 1990819)) (node (lf 3490055) (lf 801722104512135188) (lf 3490055) (lf 3490055)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 8707691955289546227748) (lf 9597689991)) (node (lf 3825524745) (lf 864776894657298448) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231151800) (lf 1135009369001164858) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584211049) (lf 6936642379230459625480) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570224147) (lf 3359103) (lf 846767993974652966) (lf 5570224147)) (node (lf 130304812884109) (lf 7516979216) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 860277698176778252) (lf 14430134419) (lf 14430134419)) (node (lf 66528305946681) (lf 1098953083654438920) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101715094446217) (lf 963877533110681628) (lf 909824987169898546) (lf 101715094446217)) (node (lf 33538930286613) (lf 83570400690200) (lf 33538930286613) (lf 33538930286613)) (node (lf 1567320846489067548) (lf 1099000915631702052) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445872510601273245884) (lf 8707809035685718540300) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319063) (lf 107214866595898) (lf 1062952873401057340) (lf 1319063)) (node (lf 94905178124558541550665754) (lf 9298122878036193493036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134156258156708) (lf 1004418178241675324) (lf 134156258156708) (lf 134156258156708)) (node (lf 3424537) (lf 8707709960891962720276) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 8707854076080038838292) (lf 155655)) (node (lf 4362346513) (lf 13087014990) (lf 134148204068932) (lf 4362346513)) (node (lf 68723570860085) (lf 963865985285799982) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255283307) (lf 122608834773062) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885804043) (lf 3408225) (lf 9002902910864219226148) (lf 2885804043)) (node (lf 90068884532267569981440010) (lf 95661001654288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12027736550504854511682) (lf 136347495825486) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846315731) (lf 6567788562548890320904) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836931263069331474) (lf 107214597963792) (lf 6789203553321033809962) (lf 10182836931263069331474)) (node (lf 4362461229) (lf 9150359763266782461976) (lf 4362461229) (lf 4362461229)) (node (lf 65426915254343) (lf 1004392886789505044) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255332443) (lf 6936714439023520940044) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 94568939651116) (lf 891813885987291192) (lf 14698111123)) (node (lf 135802102669491) (lf 7084387479601361141788) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695256) (lf 122606687420454) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023615) (lf 738671709728833556) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 6567806592340562624548) (lf 7158066364012550996100)) (node (lf 3557138469) (lf 136352529055840) (lf 3557138469) (lf 3557138469)) (node (lf 103916399599773) (lf 981902372551442484) (lf 103916399599773) (lf 103916399599773)) (node (lf 1941613) (lf 1099000918718709842) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997286160605194) (lf 3195245) (lf 1098968476817358884) (lf 9887652997286160605194)) (node (lf 4094009387) (lf 136347495333904) (lf 4094009387) (lf 4094009387)) (node (lf 14698504331) (lf 138546787516512) (lf 14698504331) (lf 14698504331)) (node (lf 16980549875) (lf 6936777487219280986120) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 8707809052178392956970) (lf 5838675991)) (node (lf 925713) (lf 1134990677303001112) (lf 925713) (lf 925713)) (node (lf 12691900407449987498008) (lf 860278799299035172) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 68727329366077) (lf 6789167508031340363788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 1116988376039227438) (lf 1062950674377670712) (lf 85837127663781805736280076)) (node (lf 35737953558553) (lf 9150566931048665137180) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 1099000916034355242) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 7305676346494193844244) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 8117369123332002562084) (lf 11074117765)) (node (lf 819750800901554310) (lf 864774695634010128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 516151) (lf 8043645209526441345082) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 6567671468958578475016) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3424633) (lf 801732000116785190) (lf 5301723143)) (node (lf 59927477723173) (lf 1116998268757737488) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322848423038629232654) (lf 1004403881100640264) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880279) (lf 846751501300236296) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 1134990677302861848) (lf 846774592386596914) (lf 48929945329673)) (node (lf 8929061901273685835922) (lf 83570400542744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 945860936114782244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 8707691942095406694412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939732) (lf 864791194952532022) (lf 909830484728037436) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 819749697698054188) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 1004411580903374904) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 7305739396888977145876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 846766895805202468) (lf 11208351879)) (node (lf 303113) (lf 85768349646864) (lf 303113) (lf 303113)) (node (lf 1597507) (lf 963875879816708160) (lf 1597507) (lf 1597507)) (node (lf 13577380161132323242088) (lf 8117233999950018412552) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 3473791) (lf 8707709970787567370278) (lf 10134659219)) (node (lf 1062952877763674252) (lf 138546787516432) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361377491) (lf 1004396184787566604) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943288) (lf 1098953083654569992) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302635278484) (lf 89620667564060) (lf 9002956961756329164850) (lf 828750302635278484)) (node (lf 64325255864341) (lf 1134990677303492632) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353243) (lf 1004400584578973734) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 1098955282677694476) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 102265521045562) (lf 108857557303364) (lf 1269911)) (node (lf 103916399648923) (lf 94565516967980) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 122608163815484) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 81369766592532) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 9003074038853966594068) (lf 1138821)) (node (lf 12953329821) (lf 981902379597906006) (lf 9002956972751445442630) (lf 12953329821)) (node (lf 35738221977629) (lf 1135002771931398190) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255266891) (lf 1099000917913403462) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3514795) (lf 9002920925262728740900) (lf 11476770955)) (node (lf 102815948431499) (lf 963865983540641808) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503909063) (lf 9298140915524447191126) (lf 15503909063) (lf 15503909063)) (node (lf 2007157) (lf 7453232278088559411208) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 107215269134352) (lf 7453313361573549899818) (lf 86321931657363)) (node (lf 385041) (lf 783709904489005080) (lf 385041) (lf 385041)) (node (lf 118211661586583) (lf 1004400583371014164) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 8117306059743079727116) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 95668450787374) (lf 1098979471933341752) (lf 8043618171440365453450)) (node (lf 135801968418983) (lf 9297996768450533867548) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450662432) (lf 1099000915765919782) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105473) (lf 6567788569145960087572) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 7748398213060121411620) (lf 2483101701)) (node (lf 125355869642914) (lf 136352529055856) (lf 125355869642914) (lf 125355869642914)) (node (lf 139101174472877) (lf 119854284357684) (lf 139101174472877) (lf 139101174472877)) (node (lf 110016824881924623630630956) (lf 129757338239064) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537246859) (lf 3211631) (lf 7305676356389798494246) (lf 10537246859)) (node (lf 24741897609229) (lf 100063074762768) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663117) (lf 105014367084580) (lf 1663117) (lf 1663117)) (node (lf 16980549861) (lf 8117369107938839773192) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282175639) (lf 878297595049787416) (lf 1098971775352111146) (lf 12282175639)) (node (lf 63225610018867) (lf 7084387477402337886232) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133398278219) (lf 1004396186398179364) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8707628891700623392780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 107214866432052) (lf 1062950674377801784) (lf 103914386186381)) (node (lf 66524279136281) (lf 1116978477548830748) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 122607492431922) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 8707628896098669903892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 6936804524210208047140) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 83570400100368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564855) (lf 963872581281824826) (lf 1564855) (lf 1564855)) (node (lf 7449927727) (lf 8117197971152999383048) (lf 7449927727) (lf 7449927727))) (node (node (lf 95667109314694) (lf 3187075) (lf 7305739406784581795878) (lf 95667109314694)) (node (lf 95119232770189) (lf 981902372551442448) (lf 95119232770189) (lf 95119232770189)) (node (lf 63228026216531) (lf 1004413776705437704) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 846751503716155400) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252196339615170568) (lf 783715955829489692) (lf 945853783786160178) (lf 84628054252196339615170568)) (node (lf 64325255864371) (lf 963853889584152600) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 1004423674189283364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 846753702739410956) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 981891933365026870) (lf 8707809062073997606972) (lf 270363)) (node (lf 136352328261814) (lf 864785693971841068) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315693637) (lf 1004423675531460664) (lf 7315693637) (lf 7315693637)) (node (lf 3391763) (lf 8117396136133673811988) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 9002857874867945439268) (lf 13356032135)) (node (lf 7046733833) (lf 783720896249823248) (lf 7046733833) (lf 7046733833)) (node (lf 680003) (lf 981890279399964736) (lf 680003) (lf 680003)) (node (lf 7986896979) (lf 6125057697579801018376) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 13086654499) (lf 91265371242534) (lf 12013723795)) (node (lf 3154468903) (lf 7084252369413516525592) (lf 3154468903) (lf 3154468903)) (node (lf 14832787605) (lf 105012756250636) (lf 14832787605) (lf 14832787605)) (node (lf 113643749955257345633878072) (lf 6789068428839538032652) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1098976173398622258) (lf 1269787)) (node (lf 64324987297813) (lf 774704905331245084) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810589) (lf 860290894061338662) (lf 1810589) (lf 1810589)) (node (lf 115457138689183988937637950) (lf 1098955282677825548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 1135014320964337722) (lf 111056580591684) (lf 1237135)) (node (lf 138001394393243) (lf 1135001672419770412) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911047) (lf 122609103093828) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 7453376399873705295892) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 747687702660694052) (lf 1138823)) (node (lf 319523) (lf 1117010368419266646) (lf 111057654448202) (lf 319523)) (node (lf 68723839311901) (lf 1116992771199516724) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726091) (lf 122609103339594) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3260771) (lf 990882084149723172) (lf 11476885643)) (node (lf 129205167055019) (lf 1135002771930857488) (lf 129205167055019) (lf 129205167055019)) (node (lf 1622152) (lf 1117010363386036310) (lf 1622152) (lf 1622152)) (node (lf 68727329300533) (lf 8707610875103090622472) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537345173) (lf 10939531280) (lf 8707691958588081111082) (lf 10537345173)) (node (lf 7583686673) (lf 837753097467363352) (lf 7583686673) (lf 7583686673)) (node (lf 1108007568553853078) (lf 1004413777510744084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 6789149493632830849036) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069837) (lf 864786796906020910) (lf 7748542339243313807416) (lf 51129237069837)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 122606955561002) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 7305658332095684329492) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 9002776810074652622884) (lf 4630618117)) (node (lf 3691372583) (lf 1135043453861691459) (lf 3691372583) (lf 3691372583)) (node (lf 1135012671898730668) (lf 864791190456238134) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13429788193594314358828) (lf 1099000919389798492) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11610988677) (lf 3539315) (lf 8707628905994274553894) (lf 11610988677)) (node (lf 59926403964941) (lf 963872580610506768) (lf 59926403964941) (lf 59926403964941)) (node (lf 1941725) (lf 14965997631) (lf 1941725) (lf 1941725)) (node (lf 8121147447) (lf 6936804508817045258248) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 878307490654584856) (lf 7305739413381651562546) (lf 12282159239)) (node (lf 92487031319405306755432466) (lf 7896071238244798824472) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033349713947) (lf 1004403882979688484) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 7748434228663000907788) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914654638221) (lf 119859854393396) (lf 945859281344299068) (lf 103914654638221)) (node (lf 3825639449) (lf 783720900679024684) (lf 3825639449) (lf 3825639449)) (node (lf 1990891) (lf 122607492595762) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 801722102096216084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 7748461263454904713252) (lf 4764852231)) (node (lf 7046750245) (lf 783712100156669968) (lf 7046750245) (lf 7046750245)) (node (lf 96718788228421268288241696) (lf 9298140900131284402234) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911023) (lf 6051198663690790535176) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 8117396146029278461990) (lf 10035172900632860393480)) (node (lf 130303739125901) (lf 1135024762163740688) (lf 130303739125901) (lf 130303739125901)) (node (lf 12470512451469747699730) (lf 105012488110088) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440295513) (lf 1062924286098440200) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 101715094462613) (lf 878301993364799516) (lf 1062947375842623538) (lf 101715094462613)) (node (lf 29140480991253) (lf 981868288093667352) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605853) (lf 1062954526426628132) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 1062926485121695756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 1116992774085738550) (lf 1062952873400926268) (lf 778267)) (node (lf 1531963) (lf 1116987273641574444) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 122608163520572) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 846758098370002964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 990882084149559332) (lf 9739988966106397196292)) (node (lf 7046897673) (lf 864785690750451728) (lf 7046897673) (lf 7046897673)) (node (lf 178127595151426) (lf 1135012667535917120) (lf 178127595151426) (lf 178127595151426)) (node (lf 7718199347) (lf 6936714436824497684488) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 107212852920336) (lf 909818391173873702) (lf 14161436819)) (node (lf 131403384971407) (lf 702645112269930520) (lf 131403384971407) (lf 131403384971407)) (node (lf 14765670548) (lf 1004418175020449804) (lf 14765670548) (lf 14765670548)) (node (lf 1153058410315284664) (lf 7748299120674179547148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107127827) (lf 878304193461829676) (lf 1098976173398753330) (lf 6107127827)) (node (lf 1499191) (lf 837755296490618908) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 122606687125542) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 6567779561946705330196) (lf 2105567) (lf 2105567))) (node (node (lf 8191210140627507527822) (lf 105564055928896) (lf 1098993765584617540) (lf 8191210140627507527822)) (node (lf 9224227824150620029082) (lf 864786790262145070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 122610311200836) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 9002920916466635718676) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 1062930883168370708) (lf 286725)) (node (lf 2214797329) (lf 1135012670153392192) (lf 120953259130948) (lf 2214797329)) (node (lf 35738222026781) (lf 864786792409727022) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860044900) (lf 134155384815684) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1006739467) (lf 3277149) (lf 7748524313849688014884) (lf 1006739467)) (node (lf 90068884532267570048622626) (lf 94565516541968) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1630279) (lf 119853210615886) (lf 1630279) (lf 1630279)) (node (lf 16443662515) (lf 8707601867903835865096) (lf 16443662515) (lf 16443662515))) (node (node (lf 29138736029701) (lf 10939170832) (lf 1062940778773151782) (lf 29138736029701)) (node (lf 1071961176664227982) (lf 8043555118842196099096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 1098983321835044876) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 6272631652368769122316) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 94564442988588) (lf 846777891995222072) (lf 12550643867)) (node (lf 93696104730989123407757334) (lf 85769423585308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 122606687289382) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 7453223277486374420500) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3359035) (lf 747687705076613156) (lf 1597579)) (node (lf 1400995) (lf 1135026965952036954) (lf 134148204068952) (lf 1400995)) (node (lf 106115557187757) (lf 1135012667535654964) (lf 106115557187757) (lf 106115557187757)) (node (lf 16846250155) (lf 122609640210514) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 3260777) (lf 8707854084876131860516) (lf 24740957921293)) (node (lf 8633913991695749628042) (lf 119852807651344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175328519691862294538) (lf 1135026961187209306) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250566708) (lf 765686710423339016) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1677910035) (lf 136352529055760) (lf 9002902914162754109482) (lf 1677910035)) (node (lf 7583670289) (lf 83569326587928) (lf 7583670289) (lf 7583670289)) (node (lf 66526963769369) (lf 1062972117538930708) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727732084797) (lf 747674510937079820) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569869) (lf 107214061436974) (lf 8707809059874974351416) (lf 51131384569869)) (node (lf 31339772813337) (lf 9298122869240100470812) (lf 31339772813337) (lf 31339772813337)) (node (lf 942147) (lf 1004423674591936554) (lf 942147) (lf 942147)) (node (lf 8657838145) (lf 6567806583544469602324) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 7453286336677250744356) (lf 10000343173)) (node (lf 100617059360903) (lf 83566373568528) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 9150566945342316298294) (lf 1564735) (lf 1564735)) (node (lf 15906676909) (lf 5460866824533992112136) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301739535) (lf 3277175) (lf 7305712385186817523750) (lf 5301739535)) (node (lf 7315365933) (lf 981890277923356688) (lf 7315365933) (lf 7315365933)) (node (lf 61028197556295) (lf 860278797419986952) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 828737105206640648) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346069) (lf 107212585041944) (lf 8707691962986127622194) (lf 48929945346069)) (node (lf 1089973376620322978) (lf 9298023787849274884120) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855819) (lf 1004411579561197604) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 7748461250260765179916) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730829) (lf 13087146036) (lf 891816087292264508) (lf 121508719730829)) (node (lf 66524816023577) (lf 94565516607532) (lf 66524816023577) (lf 66524816023577)) (node (lf 8929278100447367282850) (lf 1099000916571226162) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 9002812830075578630164) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 9002839860469435924516) (lf 10134560903)) (node (lf 7046897703) (lf 85767141687312) (lf 7046897703) (lf 7046897703)) (node (lf 9445602264933595545760) (lf 9298276008120105762874) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084186217) (lf 666607516205088776) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570256915) (lf 3383707) (lf 7305757421183091310630) (lf 5570256915)) (node (lf 846771849111306380) (lf 136347495694352) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309248211) (lf 1004392886252634124) (lf 16309248211) (lf 16309248211)) (node (lf 70926621024345) (lf 990866691792273416) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 101715631349897) (lf 981891931620196380) (lf 9002920932959310135346) (lf 101715631349897)) (node (lf 64325524332597) (lf 1116976278525444120) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810651) (lf 860280998456541222) (lf 1810651) (lf 1810651)) (node (lf 1056891) (lf 9002956940865608237068) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 963877535123947578) (lf 1098981670956892220) (lf 1319055)) (node (lf 94905178124558541550600218) (lf 981879283209945132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 122608163684412) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 9002857866071852417044) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 9003001981259928535060) (lf 155659)) (node (lf 6509830161) (lf 13087146062) (lf 1099008059235991620) (lf 6509830161)) (node (lf 33539064438813) (lf 9298140893534214635566) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742795) (lf 1004423676470984774) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3440993) (lf 7748542328248197529636) (lf 5033517067)) (node (lf 102816082665643) (lf 819750793317302288) (lf 102816082665643) (lf 102816082665643)) (node (lf 12027664488512300269574) (lf 981902372954128470) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846315699) (lf 6789149491433807593480) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836929063844724740) (lf 102265520603152) (lf 9002812842170206535722) (lf 10182836929063844724740)) (node (lf 3154485265) (lf 9297933715856727310360) (lf 3154485265) (lf 3154485265)) (node (lf 48934106488855) (lf 860278798225293332) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 7305649320498383061004) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 94565516730412) (lf 945857082321043512) (lf 12550627467)) (node (lf 101717107859607) (lf 8043618171436002656284) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517664) (lf 1062954526560845862) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958111) (lf 8707601874500905631764) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3522875) (lf 6789167521225479897124) (lf 1089541)) (node (lf 6778429477) (lf 138551552344160) (lf 6778429477) (lf 6778429477)) (node (lf 139100906021037) (lf 117654187327540) (lf 139100906021037) (lf 139100906021037)) (node (lf 68727060930661) (lf 122610311200856) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997285959254020) (lf 3244397) (lf 9003074047650059616292) (lf 9887652997285959254020)) (node (lf 3020251149) (lf 138546787024912) (lf 3020251149) (lf 3020251149)) (node (lf 1053962173196812426) (lf 1135043453861691488) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028069) (lf 7305712368694143107080) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 774708756306296856) (lf 9002956957358282653738) (lf 5838921751)) (node (lf 7583834129) (lf 7084369463003828371480) (lf 7583834129) (lf 7583834129)) (node (lf 1549304248486510616) (lf 747687704472633380) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68727329235005) (lf 6936741460621285212172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 1116999921649516590) (lf 1098979471933505592) (lf 85837127663781805736230924)) (node (lf 66524816023607) (lf 9298140883638609985564) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1004403883919212594) (lf 1925349) (lf 1925349)) (node (lf 141304157634752) (lf 7748398204264028389396) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 801730900605157412) (lf 11074183301)) (node (lf 1035927981531652258) (lf 963853888912556048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 516143) (lf 864793390553235514) (lf 516143) (lf 516143)) (node (lf 7584211023) (lf 6789032397843495747592) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3449251) (lf 9002812839971183280166) (lf 5301985295)) (node (lf 59926403915789) (lf 1135012667535654928) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339945998) (lf 1004406080123928584) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880247) (lf 7453331357280361742344) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 1134990677303123992) (lf 846774593460338738) (lf 48932092846101)) (node (lf 33538930286643) (lf 1116976278525296664) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191345281055680184474) (lf 1004418176631062564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 9002839847275296391180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939724) (lf 878307492667850806) (lf 909830485801779260) (lf 8117414157133615939724)) (node (lf 136901614297241) (lf 9150404810258172526636) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258181) (lf 1004413779926663224) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 7453313349478921994260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 8117414159328276348964) (lf 13355835527)) (node (lf 860197) (lf 85769423388688) (lf 860197) (lf 860197)) (node (lf 565315) (lf 963875880890449984) (lf 565315) (lf 565315)) (node (lf 1990771) (lf 666607518621007880) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 3506559) (lf 9002857875967457067046) (lf 10403094675)) (node (lf 8707709974640019669132) (lf 1135043453861691408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 133605092909203) (lf 1004400582834143244) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950812216) (lf 9003074032256896827400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 828746454143238280) (lf 107212853608476) (lf 990889780731117618) (lf 828746454143238280)) (node (lf 33538661720085) (lf 9298275989428408090648) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853149) (lf 860288695038050342) (lf 14832853149) (lf 14832853149)) (node (lf 1007727) (lf 990868890815528972) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 107214866874426) (lf 108858631045188) (lf 1269903)) (node (lf 138001394393267) (lf 1116987273641721900) (lf 138001394393267) (lf 138001394393267)) (node (lf 7449927751) (lf 1062972120223285308) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 81370840334356) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 6567788577942053109796) (lf 1204357)) (node (lf 12953329817) (lf 117660831187030) (lf 1098987168515031110) (lf 12953329817)) (node (lf 68723839311925) (lf 837769590141796404) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181262891) (lf 1004418179181199434) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3539297) (lf 945846087607533604) (lf 13624254603)) (node (lf 129205167038635) (lf 95663954444304) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430036103) (lf 117655261151318) (lf 14430036103) (lf 14430036103)) (node (lf 66528306159669) (lf 747672310840082440) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10268876947) (lf 13086867472) (lf 7748461266753439596586) (lf 10268876947)) (node (lf 925743) (lf 783709905562746904) (lf 925743) (lf 925743)) (node (lf 1108007568553951430) (lf 1004406080929234964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 738667311682322444) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 107214061076526) (lf 7453376419664914595896) (lf 1286173)) (node (lf 7010591510958326464662) (lf 8043645193033766928412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 1004400584847409194) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 6789149498030877360148) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 765702102512386084) (lf 4630585349)) (node (lf 125355399856260) (lf 138549404860528) (lf 125355399856260) (lf 125355399856260)) (node (lf 139101174472861) (lf 7516979252) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429734148749317144620) (lf 134155384815704) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11610988683) (lf 3285391) (lf 7453250308979743342630) (lf 11610988683)) (node (lf 59926403964965) (lf 1116992771199516688) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906611403) (lf 122606687084582) (lf 15906611403) (lf 15906611403)) (node (lf 1135043461982863588) (lf 801715507442368520) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429659287) (lf 107212584681496) (lf 1062942977796407338) (lf 14429659287)) (node (lf 63225878454323) (lf 8043618169236979400728) (lf 63225878454323) (lf 63225878454323)) (node (lf 67626206978131) (lf 860285396368900132) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672121417788) (lf 9002776796880513089548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 105564055535668) (lf 1098979471933636664) (lf 121508719730843)) (node (lf 4362543157) (lf 1134992876326748188) (lf 4362543157) (lf 4362543157)) (node (lf 1925351) (lf 1004411580500721714) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 9002776801278559600660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 828752495953510436) (lf 2617319431)) (node (lf 319525) (lf 1116976278524854288) (lf 319525) (lf 319525)) (node (lf 1564847) (lf 963872582355566650) (lf 1564847) (lf 1564847)) (node (lf 7449731119) (lf 630578721601978376) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 3219847) (lf 7453313359374526644262) (lf 1140973581)) (node (lf 130303739125925) (lf 117654187327504) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033618214931) (lf 1004418174752014344) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 8707709954294892953608) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210760) (lf 878297595318222876) (lf 97862441009202) (lf 84628054252200188107210760)) (node (lf 33538661834789) (lf 963853890657894424) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810525) (lf 105014367158308) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 8707709956493916209164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270359) (lf 107214598307894) (lf 9002956967253887303740) (lf 270359)) (node (lf 1116998273120780440) (lf 9150449846254446313516) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315693605) (lf 122607895380024) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 828743702276407316) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3211609) (lf 891802890871013412) (lf 1122313)) (node (lf 466953) (lf 94561490010128) (lf 466953) (lf 466953)) (node (lf 1630403) (lf 9150566950839874437184) (lf 1630403) (lf 1630403)) (node (lf 7986896947) (lf 6272631650169745866760) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 13087014947) (lf 91266444984358) (lf 14161207443)) (node (lf 61026049777679) (lf 7895909108658213191704) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443400341) (lf 122604942295052) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554745) (lf 6936642381429482881036) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 783720904101576748) (lf 990889781536456754) (lf 3959660571)) (node (lf 93089501971846011145191444) (lf 9297933718055750565916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16980353181) (lf 846767995786592294) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 9003074034455920082956) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 105564055797824) (lf 111057654333508) (lf 1564823)) (node (lf 102816351084699) (lf 9298276000423524368428) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 115454224400447) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 891794097059708948) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 7305658340891777351716) (lf 1204359)) (node (lf 352291) (lf 1135024766928781398) (lf 1098989367538155594) (lf 352291)) (node (lf 33538661785629) (lf 864793387331960884) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726059) (lf 1062972121162809418) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3309923) (lf 90166933520420) (lf 13624369291)) (node (lf 6862972516324592599178) (lf 100059182432272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1135024762163953750) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681444) (lf 9002758780282980319240) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876933) (lf 13087014928) (lf 9002839863767970807850) (lf 10268876933)) (node (lf 532525) (lf 864774695634239512) (lf 532525) (lf 532525)) (node (lf 9076798001593970114710) (lf 1004418175557320724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 6936723446222775697420) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888187405) (lf 963865988708352046) (lf 909828285704781880) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 1116978477548552220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 1004411579963850794) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 747678907909849108) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 6789203550022498926628) (lf 2483200005)) (node (lf 3691307015) (lf 1135043458626453624) (lf 3691307015) (lf 3691307015)) (node (lf 1135012671898730652) (lf 9150449851752004452406) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16980484331) (lf 129757338239080) (lf 16980484331) (lf 16980484331))) (node (node (lf 11611119757) (lf 3178869) (lf 9002776811174164250662) (lf 11611119757)) (node (lf 4094009381) (lf 102261024309264) (lf 4094009381) (lf 4094009381)) (node (lf 1810573) (lf 14966128703) (lf 1810573) (lf 1810573)) (node (lf 7986798647) (lf 828737102790721544) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 107212584894488) (lf 7748461271151486107698) (lf 14429642887)) (node (lf 102816619585683) (lf 8043645190834743672856) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 860290893927120932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 8117369110137863028748) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719763613) (lf 13087014964) (lf 103359999148092) (lf 121508719763613)) (node (lf 8120639541) (lf 819749693805723692) (lf 8120639541) (lf 8120639541)) (node (lf 1925315) (lf 1004423675128807474) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 7305712375291212873748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 828752497295687716) (lf 4764917767)) (node (lf 466983) (lf 85765396856848) (lf 466983) (lf 466983)) (node (lf 106115557171361) (lf 102262098362426) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407344877742) (lf 6124985639985762959368) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 3441021) (lf 828753597881057318) (lf 1204243)) (node (lf 103915460010125) (lf 119853210615824) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470512453668770955282) (lf 122604674154504) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621122649) (lf 1098953083654275080) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 101715094462601) (lf 837759151358033948) (lf 1098976173398458418) (lf 101715094462601)) (node (lf 64324987412517) (lf 981868289167409176) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057693) (lf 1062939679261450276) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 7748524300655548481548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188431) (lf 1116999922186387510) (lf 1098981670956761148) (lf 188431)) (node (lf 33539064487979) (lf 963864884700430380) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443613413) (lf 891816085010505788) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 7305757411287486660628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10268778631) (lf 3440987) (lf 90166933356580) (lf 10268778631)) (node (lf 1400875) (lf 94563234840592) (lf 1400875) (lf 1400875)) (node (lf 178125514752004) (lf 1116998268758130752) (lf 178125514752004) (lf 178125514752004)) (node (lf 111830139851395719213236274) (lf 738665110243147784) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7748434236364146507923) (lf 94568939094032) (lf 91266445148198) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 9150287705672744402968) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376283284) (lf 122604942458892) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410315284664) (lf 666609717644263436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959644171) (lf 864785697394393132) (lf 9003074055346641010738) (lf 3959644171)) (node (lf 31339772796967) (lf 864776894657495068) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 1004411579695415334) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 6789140490831622602772) (lf 2105535) (lf 2105535))) (node (node (lf 2214830105) (lf 105560633008192) (lf 120952453791812) (lf 2214830105)) (node (lf 9224227824150619963546) (lf 95665028235310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108016365720617126) (lf 14966128708) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522847) (lf 945837291514511380) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p35970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c0118082a6734ccc99a5337803e020a99ac06904a54cce2fd85f70f254cc614783fa8677088419d532f842605a2605c31d18154cb638a83fca6571eac23347c991121f221ffc45307fd4ca6229871507fd4c9e0c381cea64b18a405082a4a6471e5c34c8734860f115c1834f5788a2085423142398446178c11c4f2f9e6a3cbc1588f569e6b0b1c1568f34a6430c0c98fc65d0cb6171a98ec5070a5d4c6e10f808905154a4e15e9292a633126424e4c25a4be1f3260ecb332632309460c83c7183930961d683b518494c665998b2b16360ebc58f5317809e048a98ac7810eee1c0a989c27b04c23c9a988ce9d04c63baa987c7990e694c3613d826121ed4c2e09b851aa613114c34186870801120601e8480a60f078c0f6816aa60b114c341868707f54c0e10f808f05154bde11182df25ed4c0634284fca5271754308846f043e022401e9292908f222442352ff83c607b40b852fd8bc61ada93ec0e3007e0dd4942927d021d4bee44487dc8467013411952f987921a8a97bc04d04714bd62ef87550d6d4bce23781a3251222bc978c8490fbf20c43ef52ef8b5e16c439052498bfa4922976c7ab0ec14bae21b92e98f5611a2973c79d08b94b962be87a50b254b8e23784818baa120292dc5d324b54b8633980e1021e0cec40787d6a5bf11dc2c38498a5bb053408752db811e0a22407c8d5101d2a4e111804f046d05ce18b832b152505be0b781e502e54b6607e84f0870b11341c247c7806e120403e87c710814b5e01b8480a5ab11dc0378498a5a700b4926834307354b460269250a59f00b40c181fca59b2234965c8dd0fd94b261128250a4930894924446b88a21eb41e6846aa58f114423552c582f21502961c71709ce1542960c8391127225444952bd826a085c1e58170a56f1c3c0c083e4a54f1614229871f0f254a5e11b9259809e140a0e9c69101fa0d220e8c1d103c6074a8ccc5ab256e18ea457c36101c20442404c5f300c2124a3e3c8d70f8d11f623e91aa8f670c5c31b470580ea1272380c7050ef21c0223ec47d04f63b0a2d4c87311ce1f822d3c72b0c7511f68c891990b4e49642e4847d107e1ecc40492a71e92025488c92bd0b511ee63dc88af0c6d16a694b91af233219cc8a085a90b4249640428025235a0ac42da85b125814a9e94b91af233219cc8a085a90b4e16842cf9259010a00942e485b50b624af495f91ad0bca20fc3d98809254e446415e92c185160f741a552a7807a4a9c94782d1230546668cc91ad257b178494a5199a4b217248c8846f257e20fc3d98899257a467c0509119043e18442d585eb0936466295fc46f08f94af63079259232211bc0129297235e172444c849b233217ac2d592bd043e4afc88c91830e5a025431d82d11e914afe10f822122324a3c8a052bd88de172445787b9108611f295dc22b0bc94ae62d592b79156235444c52b58cd218da956c72b0d494a963078636a4b34a549529297235e16d42d985e1009246b401692ad0cd20aa48c885e1235a172495a8f4905be0b548c191190e5a184431a88ab115e1ecc3dc880f108611bc94484851fa649640789140a56b0aa401e848510861ee445786390c6e1cb4308918305a64462242c46f09094ace30882bd0c6d4ac63968638a55f084c0b652ad809216d411952ab80ce0194009929b25530fc40fe52a78b92120441f87b3113217848d685ab254219cc3969141251e460a952c0692547098c86d52a1890218ec94fc843253b2314457529b837a030294cc1b503f94a5e2f1929584de417a946d28d10111eee3dd88c10d494a4e14588090f6620fc24252918daa05041cd528f8b6a16c41f5834a90ab2154946c8d5107d4a2e0b0815b03f94a262ec804109094a1e347871f06954a162ed837504614a0e36a81410a354a0610281e10b221fd4473888aa4ff044493ec8030fb722dc3ed527b83c221f446e87f6a4f3068c05852778fd22254468527583ce07941838789073949ce40d88e7119149c63898550a4df49bc16182c11cb149be72482c91d0d18f604a80c08c7318f42cc8638a4db183c31d526b81de03b40fe5269844608ca933c80f11aa22fa932c45706091d960d881b9016a49923b1c7630eee1d9291bc229246d499609f81fca4bb0aec92e52638bc64832428c88910a1494e9298808a4c3235442a484b8f66212a92cc007000a0d6c92c525f91aa202292ec00700061844144525b8e5a18ea452c13703f921b63dd886c8f6b1ed4452525987be19cc19e484d8f6a213292bc857118a21aa92ac85524a72354455485b8bc2482a180c45706011efe3df885a900f23544035251844608e2927c8910fa722ec3e9413f827604fc016524d827a04e4016524b826604c4016446988a211a2924c07504a5491e214821508d1491641388e711b1490e0788348987f0edc1df83a5187d2cce599924307820ea45975243966630fc1d38b4496670eec1d183b91665490616182c105563cd291fd0a105923c4a91ed0af05923c6a91bc0f10d0e0d2291ac1e703de073a919d235246648dc83a835122a148ee3bf8777052a0ffa91ad23506ce0d3c1b19052a4731dfc3bb818707f948de1aa836b208148ce9199235a46a0d6c1b8903ea46b419c1ab9148a467415489c835f231548c63bf877d00da01c40fe522f86360cbc54d447f88de11fa916c21108b9) (ReplayFast.packedGroup 6 0x4ede31684c4a76b012411b53b38c8a1ad43ad53b1a59a06b29d7c16f026a0f52960d2c10b254eb63d8883e8fc74b2c3f153ab8fd220e29d4c2df04654e9e4368844a74b109c1a553a38e1214fa9d0c0c70f854e7e0fa8170a7331cdc9c5c8b711194e0e242936f908e1fe29b6c80d0ff54d8e032806703f94d1e3de87f8a67b085c963533983c22272998c01d01054c862ec937ca5e7084c9c752e7816a00b2970c6950a054b760249268a5b71e6c2af8590a5af20bc44b52d381fa1a441a552c58e6a174c39b52ad88ae4e2a3b2c5870ec94aae22a9398a543115c9b6529b843e4cf294bc45525a54a062be9280a50b0074955527d88de4a82182c225060909461128250a4f308949c1527588ae4c82916c22526713cd611092e08f8f11bc3e348f184464a5a477c22526dd23b6112934691d70b1479a48e980664b72473c03924f123962e992ac8b4f174c2d348dd863e4d8a46dc457266105ce196817291af112497348d5843649f2467c46f25ad231e02092f2918b185c96d48c18afe4b1245ec1e924e922ee01f9284915f011494d4895808222ba444c6c70df50a1e10f82868517087c145428d843e0a32144c21f051112a623984a88b2715f42c9448d88e21232249c47109250e1e2268386848b08741224383889a0e0a1c0c44d07010f8e22583e28463086c118433d84420cf2440c44924591176224845c907b010423f44dd88ea1372247c471091d1246238849089b311d426c44db88ea136a2a0c57f0a81133e2c184ce8fab20f43ea483b907a20ea417c83d105d209641e882483c322540f04063912a018a3f8c8950fe1218e44a88629063225444047e9912a1fa2008c8310021201641888048fa320c43e847cb90621f2a409c83110251ef644487bc90df222443747c191761f0245cc8bb1171218645d88609033233c40c4875919e21d2075c8dd01d522de46e88da90fb237443e482991ba20a240bc8dd102d226647388988f87239c3e1487b91ce21ea439c8e710e5217e473885e904f239c413481b91ce206a361c8b70d8522d645b88c0910f22dc4434879916e21e2442c8c51109215e46288568f9f23143e7465991ae196243bc8d710ed1ff646a87fc8f6323543d8486791aa219a3bac8ed0ee922864788774913f23a43ba489d91de1dd244dc8eb0ee9226647287748d87231c361467f917a19fa32cc8b50cb116ae44e85aa8fff226c2d547fd913216aa3fdc8a10b551fe644f85aa83c31ff40f047f58ff607823eac7ff03c11f163fc81e08f871fd40f040eb8faa03aa031c7c500c51f063e1806280231f0400847bd8f7a00423dbc7b700211ec63d880108fdb08142be8593111a23743f681770356236c38587351116239c413836107c90fa622583e887cb112c1f243e788960f9a29fc57f0a7d144e2c08512899b160c26644d18b061342252c4730949129e23984a689bf11d426f45918afa16422c6c57d0b19163e2be858ea6b3114c9ac52718b0a49c2995c45126554cd61129334a617161c985532d88a64cb2119c22304654c0e30b9302a5b31a4496c528988de4a22943c229250d4ade22592b6901311c440452c38b0a4b0a9cec04f24d10c0e22b83028613115c1844237844608da11ac22304690a7e113829e8547089c15142a1844e0a822a6c5850a9912be23c84aea48708a4921439988aa0e621cec45507390e7e22a839e8803114c20043fb88a60fea1fcc45307f1094e1128252849f08941274255844a0952152c22705490d161148344869308a41a444f188f613c2126c2250499147e2c3851e8a3b161c28e451b8b0e146a1cbc455072d0e6e22a839aa48f114c923434d84520d321a3c229068d0d2e114834a854f089c153449988ee126228bc5870a2d14662c3851888cb1144232446788a2119a231c45108c515562c285548aa316142a8454f8b0a153a2a9c5850aa54dae23b936aa6cb0f3c9b253458bc24d12992c22726494e6e2f18a92a5d7085497552838b0e4a0a0e9c22903a54a4622a9290a727011c9c95399a5064a4427284e306954e5e0a99395911e1f9646787e4a7274cdc0914305849a094c2fb8304a723492424e538f823a05aa9c6c30101a6020a3fbc7f703c109462d6870504a14e2e079926b26164b529c4c04109094e1e08892f109091f7644487dd021d4e162dc86b6a70704dc9a3816a903f233c40f538180da07f2933d26706754dfe126824f002616b411b537d8d464dee2429379908e230a61cc0e109052ab6556832d18714dde10a8468a6eb0f549b9c21708d14dc697d88c2a6df01b49b492c88e0b01a4382536d8f260bfc0fe536b80ea17f424c536981a6034401653678b76008c964536588aa1b2c09a839aa477063c91d536386420c8c5655361826e4d229afc203080e4d760bb81aaa6b7081444b81ab0fe720f43f953598e2a0fea2cac57d0b294d5e7cf90e903423c929aac455026a0e5a9a9c88f119b233c4664e6d9daa395c0d08e6e9cab4d4c72a81a5034e391a72ace6d034239529a9ce651ca2068c769535180d2011c041534f8ef21e043ad448388de010408792f109054d3623d84fea697061405981c8a693161c36884950a394d1e2c39249266a1b4428e5345809a0b8c92843fd88a60ff29a1c1e303da05a29a0c049267f01a4041533d8c2202242d5828911422036418880ca677)) (q (ReplayFast.packedGroup 6 0x224c418859303aa1502973c5590e121e6c10293f508464b9aa31c20f018e518c2ca54d3842e118aa68c1930e3e1542a67c7a90d621bfa9b1c79b26c553360bb870b07c94ca62179328a9971b4c1cf54c98f3615642c954c7886611a2918c77b24620c1aa62c6c1025e0e1aa61c42508222f4aa60c55f035952fe09686bb0a2552f640f882aa97720a444f54b9879252c23bac66d11721dd2a5bc5dd090952d69c5873aa9671eb496354b1a96209ec1369062a9633b1c1378e7a8ee7223c44888cd11721bcc3b9866ca76308140bc855b27621642a4bc3b5292d52be1da812b0d7a0e1aa56c2c905863c5aa55c2c905863c2aa54cf4d05824192a53d0ab05823dcaa52d4a5236a1b9491554a58dc21ba48dc523f8c6232927b5d23f05860b047b554a38c9e2262a50c1410a3d4f8e10593e2a93f1564580549d8e123292a4dc20b02ad526635d86ee979704ac0968bcaa92f04aca4754958306072207bc0fb01ee07f25b7cb6f0a422d6aa49c12d291d52462708516a91f1e84105852727c5523610484170f3a0ee422e548b88a6061c0fe548996de15645b0538f842632349c754878aea4f84a2b802ca90b1e9431887090ab21cda8a1c12f2285520e1f388291069520604a861f054551fe0c0882707cd4f2638793c8a8fb061c996547b825e1b040f08823070951e60698247060d51de08b811f00591f1602280c081b3138428d40d782ee112c10080d90352035c06d87c50fca054206cc7ef0fd61f943e180d902a151d616e83fea8e7177c35b547189d213f2a37c30128db07d41cf546b8c4e0a92a34c1ab03b20542a33c10503fe06aaa2ec7090e6d514e1b6836107092b0ea2981aa8ecb2b0c3b2945d18fd51961a592870d221542a31c4cf28c32184448545f817e10b4993545d865a2b32a2bc1830232072aa28c333256d512619983e4a88f03c41a25445828214729ccc1370a394d8e2c892e7a7161cd2492c82511411d963b28aeb124a5122652c79b273124966528927124a15d421980bf08d248d40e781d10ef6060c0c2811d024200b4a2392c3860e091c1ec4ca588c610cca244765865a1d92631d369060d12b625684e10f021542519c47b08f2153a3b2ccab0eca2dac5198a35191a04742ba845102da05ac1e58c630ab232942c2818927764f840e69363016a10a401692c309d203fa631c57525ce10cc2148c62a5cf074419080bf17e532362ba81ed026604c49dd93e125cd1d96655820f0f3628d451985750eca1564652818927c232343c08777258e0e842568c9d025a148c2ca888f0fca01ec0ab51438d820e12256c4e10a9e146c256813e991b062410785750aa61544646849f09a613840638c9d025a148c2ca888f111621d442f85130ee6133a3b2c76508d210cca224c63955a318c62583330e162fcc107879b0b26222c4468827116e0f8c15887368ecb32ac3be8779041e1e6c51a8a330aea11448a1846123b2148c64e876502ea07b40c481870a363294a2b84d30a7e21ec955c88b0b251d962ba81cf27c2073405a813f02321d9428e806f0059450e5198aad08c610a48a192ab193a148c1de91a8a287318c5568c4b074e0ccc8a181d3068e1a1c27d4ac395862b9c1969450a8b712b40c88552a8b3007c091544fa89e055a3f1c7e3035121963ea8864a8af1c2c3848c5aa8ab4f3c0d654538fe220b2a28cac31955513e3f287c4a89b4f440d5544b8b9e1212a21c04b01811fb62af87eca7db0a449324ac3958629c41968bb495871e6c556855f0fda510c5758acd15864fb4a24c32315114fb621393ed288f0c5c54d54438f362ab42af87ed065a31fc6319443288b0c845f95443884e4fb418a8c12a5870d1c1a280f92585510697d880aa87f1384941543d884e4fb2a1dc0ab28731f44424543790921212a1ac7bd10150a5e38e829707fd50ce9b1802ca8634d8c041542f89a613f2a16c4d309fd50ae41881790e120784285853ea85304d40b654278bc608d2a12c04928471784928542190fa2232a0fc7f110714f769ee8484a7db4fbc147846903c6079c9f6541d8f064f4aa0dc1e708d121ce439888b0b295066034802ca7d305dc9f45417830606140165415831607f29f4c41127d1504e0c481cea82316549ca8158a81f1de43c08760a81b1f44459540b8d9a1e4a345c68b0f25502610a9326a80702fca015407809e08e29dbc0a5276d50160279250a80715e432481d105e24e6c3b15401895e13129ffc77b060d4ff641c93fb912616529fcc4e10aa21e0428d53f784024fd432ac4110ca94fd62af93f38f36164a9f8c7ab26e54fbe14787770ef60ffc0f793d2a7db4f4c3c183fea7d705dc9f4c70b07cd22962c388a4a7cf22dc41a53e58236045401653e38b2a4e540ab53e1817604840e548ad8f6a22b29efc301060e196c15253dd900a21229edc45d2756055a9ecc0cf09a11afe38f85548cab1c2c0bb844b0abe1e6c102857d1116223441392cb116e0f9c1f281ab035a1cdc39a92c50112184433980e10c6e22ac92f880f0ffa0a2419d86bf0caa22629ebc13507354f5635f833aa7a70a3c93253d1a5961fda9e7c7f311c54f360c0870f07cd4f2e2ba84faa79306042a053c783ce07d40b553c5826a0e729e1c06925914e669cc8592a783178411a53bf8312154a9dec7550a054eee109811d03954ee60c9871f0aa5) (q (ReplayFast.packedGroup 6 0x34fc2bb8d371a8633944098d3307be235422b88e585ea2fea409cd0f2a7254ec1548609102619cc33e95151ac5204e6ae85d508de235410e8d570bda4ae495a44479a1e0aa4a9c953b1aba18242ea8c0088831d4c25d8d530a6a3522143c5771a6e350c1438d4d01d219f4672845308a21104687843d087634cc0e081c71a16111c5fe8d5c888f01043c3877f0c5a17543ad8485108e307a220cd3719ea34ec1438d4d0cfa339422984510882342c22380bf087d111e0208ce505ca35742ea8723088e358c1b08d930d49111e409884711c9110622a845107a623540b2826119850a1e672878708a61dfc22882871a16070421d843f05ca13dc27a875a850f339407084471186307c6b1867306c20a1c2204c1f9162114c22888131a1e10f469987230eaa35742ea8611056218ea409c8b108a6114415482e505b2357469985d50c2202fc21f87230c75111e0208ce508a6114497d8847088e358c472843d05ca204a472c75510274b8c6ae444788a611441b08895050e065c21d44418bb2010422984510d4a1c8c60f8440850f19cc2ec8041080611bc6728cb511aa0aa417282d91aba34cc30882f51b262394a1b80e111aa111c3ef880d1026016c088810f050e0cec0bb81ff0256341a6c9c04126f5341e3e187eb0359016e10e808d00b6004267ac25f11a915dea9e8cf52a0615dc6724c1f832e4e1a600c04108a61144242884910861f7c94e81110c76069420e8411183e354a5fec4c30976354c6a4808f0c2e14d426f9257094d15de6c98d4308a6115422b8451068a511c1a380251a1616f434382a71ac634cc2bb8c01087e10f40e382e517fa354c3958d5c9803358c6a18d0b08a611443918bfd0876071c2804bfd85520b946ae861116f3550c458863a8aef114c2de8457054e34cc6b18d0b11aa34fc1b982f508a6115c2288bfb17fa14042048407180215dc5bc4cf5aa7a341c2ec85d31a8633d49a28e009a0f54f422984551b6617546ba8d631a0e4d14721554b8c2218daaa4c4852a8f4a7c31b5545890a4e9c26e5543908e4a22aa0c025068954fe06f8482aa7b095c46a4db3866236caa9dc45308ae544aa9cc45308ae187ca8955378c22169aa9ac08b0a6a129aa90c0af0aba49b246ad52104de235266ec14f021d235646a94eb2a4209b466e55338bc22a4aa98c669059218da9bfc22526fd548646a94eb2a62548446a4b11863a0cbc58855319aae09ec661552f8e5649b2a96c6850b8d54ae17882e70c3e0a9a428c8510ff154a630b936d2605549e9468484aa4b497c14555239ace22a2a90c22508aa115c9bf551f825a5264a8ed27702a5546e3718aacaa331c0c35b55178b7a1adaa8ac4f71a993816a1c8d6a9b67114c22a8e051aea36caa89c095054d54460e382e8aa1f0224055550d8c221ff29fdd3fb1045542e2938c8ea6e317341b09370aa1321b442755078a46328aa82c5250a4e2b5aa7fcadb14ae148c57354fb88aa11441e954f98b06033c0f053718ce64dc2a7bc67d0ff953d62ee94f380864be2a76c08f0c2e129a9eec08b015d4dc637086a2a5f34f7411847e990461fa40a94d9388a611546c7c0fd0d220d32687c45308ae343a6c1c67301c2360c19d8811101e4bec45f8d8ba5f2043a6c1c3b10766043c9b886a29af7172c95a4d758d0e0d1a6b7d40d015d35ae04480ae9acf211c2424b7d96fe2df42048b889a5b1b845564d0f812a0a7a674c5eb00b2124a60bc67d01d213725fccb27164a156459648d588a611542288d751af634b460b8d6b068e074ca2394ed0d0e360c6878c1917f2364c15488d5028a0f0ca824cc7a9e608c2401c8b51005305e6bd8d2d08aa11446c5835d06a2343c6b783d302ca331a5fcc45508ae35d45fc8453182e35ec6968bbf0502359c150829f0c3e02546c782cf19d1362e22a8d7508a2306422b94fe9af735d422a845708a253d4a818d6b1af6362c6ba845508a2364ca7b8d0f29f60104a7c8c190ce60cec408880f25f622fc08786a3028a0f1ca82c3d31add540e2298455068e0d142d89501802e08daa7cd4ed06c235aaa7bcd9308a61154228944729f235ac1aa8d6f29ee0f526c5cd8b1b2617646bd4d8baa02362c69655019aea115422b845129eb53d460c94ff86262fe26c5c5d11b1553f633986a29aeb35d4696826f1b1553ee229845501be03841a28d6a998f09b466354f3900622d43514d759aea07dc0f4845129f64e6c2f18d0f046e012466394f329fa35baa79c1f703d2115422894f2a9f753dca7d54fd82d2052c1d58b1ea9f735d422a8451155a0f541d98d6ea9f3364c22a84511b1653dc55683d50dc635baa7bc77f0f1a1bea6bad4ed1ad6114c22a845129ee34b41a8835d06be0d5c6b78d0f1b2635d41e983d5023a1ac421f54f7a9da35ac3bf84550f1a1144a7a8d9306aa35bc37d83d4a9eb53b46b581f703d21154228939b0bc6343c11b8353009235bca79c16b07a553c602494ef8bc608daa76c45308aa0d1c1a294470b621a1c00b8d0f046e364c1ba8d2ca9d7115422b94e980d20932a5fc525297d539e20b88d6a9cb112c3858898a9c7089c1128302a9c313bc28f468b8d1e1a2aa6fc6bd06660ea41c154dd8e161cda9f6c02d26d24fb2a6dc6ad0d6a4c7a60fc575171a15cc60f54d9a6a61bd2a6bc86d0b55314609b816a983f31442118c1ea9ab) (ReplayFast.packedGroup 6 0x1ac457a8b0c95b70f5c0e08d03087210dc218872301e20d2c33785b10d0e50147208d590bb600ec56d86d90d3e230c4238b2b890a37fa56dc3db0db50f5e71c87cf0f0a1df40f581f30b0a1d7c3b08adb07ae073c25d8e1d09ee389c35885351c662d74590c52116c10f5e56d87850efa1d7c36d87cf03f2161c0f5878b1c661ac427b8e270a0e38449b58af901e20e7c23483d695f3161c9b58d8d02464c5c0238d5904b6337a56dc7850efa1d7c59987611bda38e42c381eb03e6161469281cd034a0dbc1ac8af9125a35646e092d91c4e192431f85350472387400a84ae8db72b6c3c2877d165a1d7c3ad878b0dfa39046eb8e39197e2c8459586db164e1e843ba4b2186da2e0469247758c5a15ec2c28b251642156c5798431163a2ca4387864f0ee92cb63be878b15b61bf47208e390b0a2e94a448b2d0ab21a645924b2d9bae1df40f58b2d07764b1c5a34ba596d22d9e593869916cd2b6e56d8b3296b7350c5ad8b5d0abe2d8a5adc55b0aba2da2599ce390f9e16145938b250ab22cb43588b2b15eb14847194adb9bae38e42c28adb15ea2ccc6ac836306d20d446f68d251b82070434380f11a060d2c21683eb1b520ad45848b070ab22c3a599ce3915b62bd46eb81f90efa1e2c2f18ba516660e6c34395189667178ca028af51bae1df43c592371b820d3c6f684330e06307257acdd70f9e1df40f5878b0b0a2d6c6a18ded15ea356411185e325ee340c0d18d25262e013c38180250056007c97e929715ef4b1c5994af59bae07e42c3878b15ed2b6e6eb8e390f9e07e42c3878b15b62bd46ac8af786d20d446928dc1246e38cc27b8af707392bd66eb8b5b1bda1df40f585e325ee340c62b8d2503461ac457f83bb258e2bd262bc5e303f21df43c59317280a1c0c0788435073630725adc365069e0d8c6928b599b82495c6ac4adb9bae1e143be81eb03e62b6c6f681cf0ec20d8c5a9d3451ab12bde9b58e270a0e384256dc4370862375c0fc878b0d621ad43568c1d174a0e6c08c834a8f9f1df42c381eb0b0a1f3c6eb8adb16a62d5462b8e390ab6156457b8b5b1ace1ac45ac8b2307762cf421b8466974b07ac0f98d250396073497b8ba49acf1e143be85870f161bf43af8b59086e2c8c1dd8b3c993317641b6848298af37fc2b9858715b61f3c6eb877d0f1638cc3818b590dca390427c84f31a4a389c02080e3107a20fc42488670fbe1374087866f06d24bf46ac4c45823a05b256dcadb097a2b6c6ff8c571a0638fc2588e1d08de120442487d1007a311464ac2c91aad31161968c44974f2e9c05786311745315e25f8ada974b0da46ac4adb8f9e2b6c0fc81eb02d92b6e71c8dd70b0e161408e8c5715aa2b6c5c08e410d622e942ad83bf19252e961df8ba497031e143be869519292b6e2c38585185a156c5c04ad595aa161c2c28ada98af375c2c38c57185d32563ad875f06d632466c98d5898af1df42c381eb0f161c0c64c83bb258e31b262ac03d1acd31161648cb495b732542ad8ba695ab161c2c285590abe2e82558d2f1021521de43b88408f9f54142c38c910f9e2ac4637832915b12ac62c38c970efa07ac1e88469084e531c6188c9d080610d462b8ba30f421fb464f47cf865a32fc62287cf062e0f441e587a515612b46971943919691f3e1958ad08f6f1f3c3db4ad18b0e0cb45624ab18f1e07ec2c3857b0b0a2b445528ad5152a2ac456d864f060e4f4c35e823b157a537c3878924988b161c622832b18d931162c38c830c9e1614647877d03d615ec1e583d108d2109c6178c451932100c62a86bd0f3e1c3ca5d94509923161c6488bdf0646325a648c7850efa161c2c2953917c23244a9d84c1097e38fc71c82c30ab2356464f93b325a154ee2c38585192207ac0f98d0305820b141648d591bda38fc6c984bd039638e42ad8ba2aa730c8c2c39515865a2a02a82c58716ae161c1968a4eaa0708443d387090ab2105ca7393e7a7ce1cd2a7fc5870b0a19bc3388cfd294303cc27848a7916a229aa4fc38907a54d1e2c3810f2573149c93fc525185d33066608d02a4af03c498b4cc184de09ec6738e431981398623d92d89c8717849da4e0186fa0cea6d9c2e12781364e1708d638bc250126aec71f03260ffa6abc60f1aa71754aa4467b8cf61c2c19e4d4d842e0f449634d498aae15642a88b969a872be4a4f8afa9a7f5414a7f4d3787ba0a92699c82907c9343e687835f06c23972687ce6106ea39e2661c2cb198521be43788109a171374006849284630dc416582309a0f1c4c2a64ce58b72094a661c36f034249fc1184cb5811602aa62ec1890aa931361f5834a9883184415e931a983f0e241294c018e2a1d725fec38906912fee3ef810e850f1b54a504285808608c2141d3a709090906a9e8286847f0a14141821d047e09049a34b8f81d219f426f48e5801e0cf2409c5dd0aef010c24244478c2218ea220c83b11a50a1e2bb8d3719ca0a1c2208d0b1a7e0d646a188d508a6115c2238d3307be2392223cd3f06b2038422344418aee339467a82871a7e34ec69b87870efe1154228881306b6358c220840d07be0ccc2028d33188254e427c8760888334fc1ad8d630f0e114c3bf81f108a213dc27c8d4d0aa2354ca7d811d17fa2fec3b08441189a10545c74bfd88a6114420b842317192fee62e8c610ab62e52409c453050e)))) (q (q (ReplayFast.packedGroup 6 0x11d4314876b1a4a12cc71f87b309622bd471c4aff8636303a57acda9057a18449cd8e4115ea169a57dc5d524f92bd66ff88b39162211c24047b39ab212cc71f82cf0bae18a46d480890c222bd43e687d124be22cc3d982888c531614050c0a10c5212ba57ac03b096638fc167950f1bfe11d40448611059e120441f925f062a0a224a7c0f1129b1a1c1a542b985720ad46488dec8ed7038c01c876b1c7e12dc6ff8e390b17068c2c547758fb6211423f476b8ed600e4071847502161f6c42284811bfd1dae0d184b11c7114e608084fe819b033471944cb8992131c99c4309803a0302066c3090aea03342ab87cf197e1df42bd878b1bfe1dac72085390df6176438485890eea1e6c2908aff12964afc0bc8205108a22d44a686a30846253c71384ff0a16142408081ab0fd621ec3e18899099615024a7c5870b0a4b6427a8dc106c234924a6c5870b0a13543398e2725b237023bac76b1c821e2c3be86fb16ce03323b5cdff06121f3c27c84f31a4a389c2838e11107a20fc184876b096238723b5c58726d6363410e80e31bfe0104237876b1a06022c3d880570936337a3b5c4bf0611162e08583d78fb6211441e40cd8b1634941eb8e3f0612155c3e78cbf0af616142b9857516c625344a78b5116d22c040bc82050eea13cc6ff8e271c66010497180e30a0e142c41f80c90f861fd4445886109a21dac2c940c9819203343d84775861215cc3be878b0df61dd256dc8b50d3d1dd65b4858716de38ca36dc8cd0de5162e184877d0b0e1e2c2b984f916d238cc37d8b6e8b132d2c2908b4e8a7316145ae87cf0efa1e2c71986fb16410f5e25e830983d607cc2c28e3907ae2d6c18481cb0eea14de2608e3e86131b6c1eb8e3916d216145b18b5106121f3c65f857b09ee38cc713850b0a12162c2c485390a6e2db452c864f018e4ce23bac3d70db638e42c2830916b607ac0f98d25039a072c05f877515e62c3c6ac8b1915b51b6e71c858507ae2d6c0f581f315f62bd436d80bf03951b6e58a8e390b0a0f5c5ad8afb15ea2c4c2198b250f3a1b6c184877508061a541d081010382340c5958559110220dc27b88191c4e37fc1bd8b8f0baa00f41414b2b9c722c4c2c283d716b607046818b1515f62bd42198b25032e37fc2ea803d090a21243e880b1065e2d9258ace390b0a0f5c5ad8afb15ea2c4c2198b25085a100c18486950db60e843c781fb1c7e0b6c9328b2b06262c52595c79d0ab2220459b88350e1622dc3994b258b0a2d042ac8b3e962738e457d8af50b0a0f5c5ad87850efa07ac0f98ded039e1cc471f877505ba103420b846907fe2cd257dc30915f637b42108b3295f70aa41848e390b0a0f5c5ad877515b62bec71f8b13038234945798d5916330adc1ae8da907d63702589c2a903d607cc68181cb059e501c6ac4afb9c7216141eb8b5b06122b6c3ba8af91ab20b041558d031b5207041f58d2506ba370257cc1eb03e6364c9a281ca95b72be471f8adb1b520abc1558b531a052be615482c3059235646818af38bc64b4256dc2a90bbe187c1528015012a494468188c385823562184ce390b0a0f5c5ad8e411186349456d81c11a062bcc3958e3f1b2635641608e3907ae1dd47208adb11863494579872b1c7e364c6ac835f1b8216145ad86db15ea10b416d944707120c2257ac585160e156458443099b521e3c0fd8d8d06122bd42ac82f516292bd62c282f516252bce4618d251c7216141eb8b5b15b6070468187751c82065c3e78b63129a253c5a8811915e635641af803b1b822cb471384d70a6a387457a834b0b7216f42578085003a028496f8da91c220ad46b584890f6d2bd671c83d70eea39045798d5906be37044618d250b0a2d6c56d81c11a0610b41f58b0f056a36a2579cadb118634946c98e3f1c7216141eb8b5b0382340c3c781fb05922db458782d3086649945a3831b16312b6e71c83d70eea39042c28b5b03d607cc6f681cf0e5e0dc46ac93451c7e02fc1638b0e918738e41eb81011c821dd41b08dc1165a14023bac58517f10f5e3c2877d07ae1dd46ac88c31b661d6a461c7751ab22b6c69283d71c721f3c0f581f30bc64bdc68181cb03462bec3588af515fd1dd656d8d2507ae00fc579819708621dd43aa8b331c7e0d742eb8dc10d0e0d2c06f810b0fb62114595477587ae2bcc21b819715b6349401f87231c721f3c65f87850efa39043ad85db06ea2c9c0898b1f25f61e9c46187750d761a9a579cadb1a4a38e42c28af91c820dd45938b250ab62bca57ccadb1a4a2ccc1ae8dc115f22cb62c385851cc12be627e8adb87ae38e43e7858515b62cb46ac8b810eaa13dc71f8e331c4e37fc2eb850700861214708883f15f2219c62bc025003e03c496f8dc10b6e2e3c25785351c392e061eb8adb165a356471c87850efa1614720875b1702340c02584bb0246387407980f11c4e370429a835f16492e065c083d715b62cb46ac8e3918ae350c2ad82c11611350e2c282c1160d315e1608af097031b6c1eb87850efa2e045d2c6490eb52e0621a86b107b52cb63c2877d1b262c769cd875a95b70f5c3c2877d08722b6c6ac8d93280e1d6a56dcadb1b820f5c0e08d03087210dc21884030db60e8458e835f165a390258ec585164e2c9458e8b1f1606060438787a704220ad4a41845c965b070468184390f9e1d5471f82cf1612) (ReplayFast.packedGroup 6 0x37b429a87311c3a12ec71f453990aa210c94e883f10ce498426a80cd028a1eec27b804b1c4e21fc6ac85390246070444184bb1c3a14d426d84d9001e231e2d084a68a73135427b8e2701be03c429c48839c7e155c3c2877d0b0e37b43b08731059a326c5f280bf15a921fe6ff84d5280e0aa416f82d505c637b46d48e3f0e6218442ea863a90ab37fc23f92bf008617546ac93451c7d1eee2c2855709fa161c26a868509e2007c0668d25029a337c02287b3828a020a248c0610be6124229ccdc10cfa137229bcd8d008e1eec66f44d59bfe38cc26a80411a4a00f46818e410efa1e2c37d85371bae1b945568367162a1eca29bc0431ab200f468180cd028a1df40f593a908d20f6a26ac53709a614e426a467ba6a61bca26ac0cd0b0e135433d92b91c6519ee26a853709a613ec7208699019a161c71985250a4e15cc64d44d59a4a390429b867109aa17642428845116a21243e8883f10ce11bc0668cbf0efa15ec3c5869f0d4619ec71c88c71c7e1cb46f681c51c661bec42a80df01e213746e0812d0a4608846448bb3019207fc0bc944c90ab1ecc6eb80cd028a048c98b80471ab2337c1af8dc104b60f641c48d8c8f6703340a2835506d62d6233dc5850a6a15743958e1d1c7e18a425d861d095e36a46818085057202ba29bc4d51c8217642428845116a20fc4078849019a32fc3be85870af61e2c2c28e2708f64b646e0867300b6349407984f509e238cc37d8e390b6214dc34f86a30aba1564395872f06be2ecc71f8ded15f2356229bce41019a1e143be85870a4a149c29b835f0d32356464d8ba5280914de2c38c2e80b719cc3ef85d908de0d8444a80e10d4a1a8c0ff81790cf60cf419d855d0a7e1044095887f1106207c41787d5295e016c9f544d5819a1df42c3878b0b0a38cc37d84d52a0e324a26ac5870b0a1494a85443b8a4638ca19bc12d0416148c3cd93970b21033619b8e1d0a6e183c6ff84d51c721ecc713853516420334720867109be003c00284a710aa4b8a066c0cd08763562590c60f10d621b442b8845094e000c97140cd819a4e6c692443b819a34946ff84d51c721ecc71383371c3a14d429b85d50c1e010c971883f10864984433929d094e2e3c0478dc11b521a1c078834b07d637b439882cd0c7503366ff84d51c721ecc71383371c3a14d429b860f019a010407192e3107e212493088670fbe54d42538b8f09be042c0878d03011e37043378671032e06946d48e411bda0b641f58af308760d1c6ac83cb06d2375a3d9c4d51c7214dc6ff85870b0a11ec96c8dc10f66349402080e125c621243ef810b021e068c0d2836106ba340c6f68e411ab21f3e16f8af28f67161c2c2847b25b2370426a8e390a6e37fc2ea83371c3a183c066811709ee13c4720866f0b621cac95f8845108622d494e86a50c760d7c15494051ab1135619b8e1d09aa022c25f8d028ed716bc15244d5819a07e40f584d51a4a1dac7138e330f6605aa3b5cdff00822c8442487df0b0e161423d92d909e637043b58e408f671f3c283849b1c21135619b8e1d0a6e183c6ff8b21107e498425385d508e603343e7877d0f16047c27a84f91c4e38cc37d8e4109ae135428387b31c22001c01b87fd19be179c592c06b25bd2c8629b8dff0baa4afa58cc83f257d2c560e08dec8f77096c9cd8d588b171eec42245378b1614dc681476b81c20d8408747538bb2120a2c5ce3f0ed637fc01e87531c72161c2c28b151c4e11ec96c84f71b823494070858a962b03343a980a503e64eec6ff803d066e387471c87cf03f2161c3c58535285e38cc2838e1126d611fc41f8867171e370491b8687073a0f3c97a8b01034e37b23a9cdff09f2349401c87530bbe0cdc70e80cd0f9e07e40f584f31c4e38cc0b6816b01c6141c708806b08fe4b7c41f88490b72497c3ef86b702160f440cb81a11bda111421f82a905b60f749818da88ed738fc3b588c7897a38e23d9c5870f9e141c708936b1b1a08744338671066e387423980cd09be1ec4029805725be337c2d685e702ca1ff411b8dd709423564372836b18551dae72083371c3a022c71f8b15118e1dac69281a3015e1f4442487b28ed72c5446383371c3a155c720808b1bfe176424288490fa202bc0d38ded0ed613ea58ac03d1bfd231e1548e410b0e16144638b151c4e03cc27885b1280a230a58ac5571627134c27d4b018b0a2ea42908bac918f34946ff81a3118e4a246e08849165a1f7c71380e302151ece9448dfe8ed7161c2c2847b25b237046c98dff1ab200f42ec835f25f10cde2c385850c5236a43b58e27066e349407984f509ee37fc2788e391c8216f42ec84af012e340c01e848510864a7424584b31c7d122e15e9536866f1ecc68185870b0a11e43b58e2725b2370419b8e3f0c3a12dc2578dff1c72009446384f10d0a390219bcdff0f66340c01c85870b0a11e43b58e2725b23704070846f066e12bc01284f10d0a3904240836117f6212219bc5d508de18a46d486110f66340c01c80890b0e161423c876b1c4e4b646e080e1043e1f3c2db85bd09e2007c240929325be20fc4248e110f621f7c245810f066e1ff23d9c5870b0a11e43b58e2725b2370407084bb012e38fc25c84af1c7237fc2d785d50082121442487df0216043c0d2835d0f6637b257ac7230d6d1dae3b584b51a051ece97b8d588ed7)) (q (ReplayFast.packedGroup 6 0x14de3aa85df0f0a161c0f9858508f64b6420084d58c3e192a21dc7b50c0d0ae604580790b0e16142e5860f0572347c3428d1909e200f42428017107e212442192610fa24a7425384d505520b3c11c8d0c8573183c239953524c220fc2408d1881870ae403c84f7018614dc044821f087638bc7128e1b1bfa11d430b85cf007a121441f884924be219c29c894f1b7e03a433e84dd00221ff428380530bce4b7c70745398f0a07cc1ee83ff2636364c15a8d54887701e427b80c30a6e022410f81f30f0a1df43c585391c2e38646fa85cf007a121441f884910ce21642d0885d1b721a1c4a783ff1b264bd46a587030742097421d485d89ee385c23a8e190b0e03a426e80110a0e38249b58d8100ae126c66a485990ce497c23a8089043e21644a78db901d219f426e80110ffa141c02985e725be382242cc78503e60f741ff931b1b260ad46a545398f0a07cc30b85391bf214d4a9a885d10b220344368b8f1b6a253c1ee83ff2636364c15a8d448a73185c2e7803d090a20fc92f92612a6a14e44a78dbb1106221e1378d4e9107501c6c982a91bca0f7c981456181e20d2a29cc78503e60f741ff931b1b260ad46a745378f0a161c0f98d9d1b42368c6d28da70b9e00f429a8485107e2124421926110ce1f4494e9535171e14dc2d08d971b56136434380f10696141c1ff8d9f1b264dac69a825d1ad1030e05280c3098914de045860f2a6a129c26a82a9059e501c6a744d58116548215cc0a50989030e27b80a500f207ac0f9858501860ae46a28d551a9e352c2e7803d090a14d4045883f1092211443387d1110e2e3c69c868701e20d2c1f581cf1a82069c057856308422e0a15cc2d7280d030e30f85df00f2030c142c755019b0b6c32540c389ee030c05287850efa161c0f581f30b0a073c0668dfb1bf237d46fe8ddd0a6a069c5d08ba916021ac45c18baf08d2105c6a440cd80761744242803b0ba220fc424926110ce1f44402828504e6097413a84d5011602bc15c8de91bca14d406644d59bc60d5c21d40cd8d2a2e3c066843b9b02373c6dc8389246d03365c7808b094a02bc25380ab0b42080406384df01ca039c06682b9834e336c6ea8d89028f05949a840cd8af632ec1bd88170fed030e01d85d10b0e0b2c0618ddd1bd2379c6f28de30a6a121441f926110ce54d42d084d90a0e37849b5825d1af1030e154861f0bbe1d54325407989aa14e46818147055201e46929407118501e606180790a7203342c381eb03e61614080843b03960ae45d0443b818637fc06688c11c6617242ee814d0ac23562061c1470a72340c06188c2828f01e46ff85391a0600f426a80cd028a220c6ac85dd028e065c21d8d2509ee389c242883f1092219c4028b8f050a37041de923701e2375c1c48537024510ee0a38dff110635642ee85391a0600f4066810525f1051e6ff88831ab217740a38d250876230603c8dff0a72340c01e84d5019a16142798e271c66038c242883f10ce136c29185751751220e26a80cd0bc6030c0a38d251c6605342b0d3b519bd10ee03c85870b0a14e40f5814703e6072c5d080cd057310ec5d4414780f237fc29c8d03007a135406684f709f2389c71c8e3308fe20fc424884510ce1f4444380af0ac2003c29184da818701e46ff85391a0600f426a80cd028a065c0618d2509ee4c5c71380f11b8211fc9d38b8e818701e406685870b0a04147198c2d0a4630ca03ccdff0a72340c01e84d5019a11fc42487df100a030c71c84f909e634947138e33029a038c66f8079020a4d1c55686b3028e05249da8d5882931774142414789aa030c71c8e33019a13e469285391a0601e40828dff007a13cc71380e308fe21243ef9347155a1acc0a68cdf276a230a03cc4d5018638e471980cd09f234940a68cdf09e6389c0718dff0a72340c01e807908fe21243e887df0116044405782a9028e05246ac85e310fd052626a84f31c4e13e469280e31bfe14e4681803d0bba330c1ae82b51bda37046d486871899051e15484d50a72340c00b82391185030e6ff85391a0600f403c847f10921f443ef808b09aa161c2c285351c4e11ec96c84f70d0a370469284f101c2068c00b8111015e0d7415482391ab101e66ff85391a0600f426a85870b0a38743148da9011201e471384f70d0a13cc69284f11c72068c012847f095e212430e87d11c7e0af405740798a72340c70e86291b52022410f8dff007a11bc26a80cd197e15ec03c8e3909f234947198149028e038c25b8e3f25c620fc42487b10fa2022401e82bd252602bc05581810e1e2304061927a80f314e468186291b5202246ff803d08fe20fc42487d100f2349415c8e3f0baa0af430880af0aba49f215cc5391a0618a46d480891bfe00f406681450b0a187415c84af015e00540128197024501e629c8d030112087c6ff803d08de135406681a301c635ac05487b105520af415a80791c7e356466f85df10ff01249284855857a1eee6b5943925c514e629c8e328dd71bac2b2c8cd113514e629c84bf1c7114e626a80cd028a161442a883f10ce14e42b287bb09ee012c71385071c22315c0914565819a14e42918855108a221c42487df0aae37fc26a858703d607cc2c281970ac2159443f8d2509fa0734020814d08f64b6466f8dc1008a0384088835d1ab2178c16f925090ff135427b81c11c4e) (q (ReplayFast.packedGroup 6 0x1c259848b0b46001c03c85390a0618a4689861115f2172c23c85870b0a346427f846f09024b6441f837f1a2914e600384b10186122c68685e30b0e161429c8d1f0d0a54042784539a85e122e2d180c3000e18a403c85391a6a12c46aa8d450916359401e8611057a02242e5927d090a4a4c41f884907ba219c3e8894f015e34e42ae8b8f09ee353a29cc5a3000e12c403c8629116614e46ce803d1b4e172c2428845116a230c51e939b1b5928f6395869e918719bc4418da3273619c45a3453980f218a429c866f11062d3c5a54539916601e42e587850efa1e2c9cd875b0df628f45a888c30a7128f630882bd043e172c2c48dfd1c0e1cac51e919896a311bc308821f16a12d3e308821f0b962d3c237848b0a7238943388b51a6de12025a7c611057a087c2e58df90b1237f423a872b0ce24662459c62900f22d3c3708da51bf638bc245c46f1166122a5a7c0790c522d2e9cd8b478b96381c6d6803d090a0af43088843253a4ad22d1c0790b46173c70145a38b4600f470145a380f2001c06185a31a4e35845a3939b1c892d1e41f8b471c5211d43148dab043e2cac2c286710ffa1824257801d107e219c425804f046e16b496f8e1315aa141c71a4b47809e220c5a0c5b1046d2cae2c385ed0bd62caa59fc8490fa2543a580cca71463156c65646a382ca048a2d5c6112569168e2428e02800f001c061c26f00f100260788122800f030c58084f500f2168c0038009007a28c45a38df51bf235142c48d931bba13e47038dfb0b9a19c43708d6305ae367430b95290b5622d434f840d0d4528c603c803d09ea380c6fc85cb007a00240038df50b12183c16492b511561ff43388b3e8b47030c58084f500f21df43c585a314621a545a08e1f1c5235843388b4b1c6a1bec70186e1011617340f5848526fa212442287d1116a02ac057869f08460ca43b24b4b809e0aa49344b479a8a364c1628ddc968312f40614a3181862c042d184bd14612cfe27c8e06946313e472245a39602030c03c85a309f2388470386691929168e03c85a3059228c22d1c5cb0b3a168c3078df51c3219a424086e1087710ec4204a3181862c0403c85cb09ea28c470b8df508ea19a4aa3848094631e2c34a877d01862c0437d807909ea11cc59a85cb1bf216246fd86710dc24ad433488ab14621ff259bcd45166b19a46ab4b33908a21e498e4b2b9c264dac6c84b218c3e0a9258ac5ed0bd62c4e698936b1a8d2c060618d1d1a3200f403c85cf090a210c94e84bd1a4e183ca98437f84421ff433e86731a3e13cc69440c381860dfc2814af98b0e17b42f58d1126d6346a432c8650dc61b846e948659c6e1ba46ed44cf90ca133a56ac5a10b3a342a42bc07b015116262c385ed0bd635f49b58df2892309bc6a2437f90ae030c03c877d0f161bec2488df51c0e37ec3708ad50b1235f457c8d7d1bf607e42c3878b0b0a324c6518a2509f6148c96c8b611b6a0e7c0b28c4706fe372a57cc5351bf2220c2d8825d160116267038dfb0dc2173423985870b0a4dac6f985eb15f214d46fc847b25b2220c6da85890cde16c411087fd117e1a8c1af8b01a76a351257cc1f90b0e1e2c2c28c931946289427d852325b2220c5b085b902ca0e6c99a4ad580f2161c66882691afa21769b5849c89231e2c061877d0df6215c03c85cf007a1214421929d0922217437186e11c32374c56a8af904d2336257ccaf904ba354257cc04724d2390c154952f1c692b562c38d8726d6128242ec03d0b9e121442087b511862172435c5871b0e4dac706449180f212442f685eb1181124603c8e37007a173c242883f24c2388443588410f6a212c237878b0efa1bec2c3858510ba1ba46ed84fb15aa11ec96c84871b8e08843fe84911b2a12860a3849c8923121c2c288090922148429284a116ba059424e4ad580f2230470a849b04d23382461c5cf0b3e17b42f588c109f600f42c3858508f64b642428845116a1a7c351872b0e5e230c9b58de11c2636dc6c9835f1a8d230e6c88d791ada364c1af8d309183161c6ca936b1c29217601e85cf08de161c2c2885d1c4238dc2428607107e498443584fb08f64b646e382210ffa16241968ae28b13161c2508c89190a156c2918b9f023a1622441c5870b0a5282435c5870b0a16843379535294238b242ec03d0b9e121441f8845116a13ec066c5cf08de161c2c2847b25b203cc278866f0b7a16c434f86a30e461cac3978a9310ba086c1af87fd1b8636e46d88617019a365a42ec5cf08de352c6b08d391a8208843fe86170c960b6c69a4857818601e42c385851c7a173442b8dfd10ba389423d92d901e636fc71784f10ce61b842d8937d06be23c46aa485d81862c4a42bc03d1bf914e62c385ed0bd636249b58e0e8a6f161c9b58d890936015c66d42b9807a02bc3e894368187029403c81eb03e6030c6918d1d0396022c15c8d270a6e34642e7803d090a20fc42487d1015e069c68b853905c209bc68645378186348c68e82b91a4e220c41f8d23014a07ac0f981cb0572349c46087550552177c22185371a3e215c68a83eb055e344a42bc53505522e3c43588572a6a166442e9251005e121468c4883910623061628d1691070aa405281eb03e6072c68e85391a4521761608d0c90b314d45c745398eaa219c93084430a6e347c29a9535171e185c68a83eb1a25) (ReplayFast.packedGroup 6 0x2c546dd4633820218cc27e8b538b0e16145a5c68509e118ce5a38b2b0922173c020848510864a7442487df0202037c241810b29e218cc59684fc8c6718cc6df835d1aa918ce26381970b9e16145ad87230eaa09bc4348d61096a19a46a5860f0c652d1e0008b2b0b0e16145a3868509e2005c0a2933e968f2d1c595814500024d041378d50968f2cac2cb8b470f67141c3d94b478922173c0208485108a21e42c38b470a52181464b4b478b9e010424288410f6a16242938607065a040427e85750b0e29a40828aa49657165c243849c962b1a1c5fe44918b2e121c248849c95ab53c46a24491a9e21242460c6870d6d21a667381a31aa91ecea7888868e1b178c333c04d046d14f63d093b0898f131c69c836f1b61131e1ae83591a8100060008d86819b0fac16984428003165c24385870b0a2c546be849d0b9e000423d92d91ada131c242883f109221143ef88b5019a14e49b88d9509e61a146c484f1002e038400f853d19d6068c3d9810a8a7b1614000858708f64b646b685971afa173c2638485108a22d458a883f019a14e49b88d950d0a13c400f80e1090e12742798025002e362442487df0f66042c2418197034a0d740608d7905be34c2066c58909ea13dc6c48d9511820332263c04100860dfc69840019afa173c2cb85891b0a141c263886910da2134422849300021212263c5971b0a141c6be85cf162a360465b85890b0e15ec56a8ceb000e00e404584850202038c41f8849108213f426e84db10961f443da86750e1a14f4249848d00be017426385730aea12f46c88ba7033e078444e86e70cce181a56ac5970a0e35f42e78b151b02162495f883f109649842498ad50016129c29a84bf1b112c562588b14964f535c26e4b15896a33ac0038d890c5235a46be85cf0082121425a884919d61f440d182af1ad52c4e070867324ce4dc2460cd950dc2361a2cbc59704f62d3a2cfc5871625165e2cf858726d609bc2cb8d308bdb0704a21459f968e165e2cb85ad2769165e3be878b164a17b443585971696167c6a3837f29e2230437e881186da546a2cfc5ed0b3e21aa300c0e319b917b65928d7f00d207e43c583310bda0e6c12945ed964a35fc99a85ed04de351ca7888c106c253c446085cd1afe19cc5938811108e4e246f945ed86fe2d1a2c4c5e70bda17ac13d8b4f164a35fc2c48539162a21ac300814716952c562f385ed0bd609ec5a78b250b120dfc58a859f96a6165e592859e8b1317b42f5827b169e16242f38d7f0b2e2c549da94f10b6223041b6837306c22d2c595886a8b2f0d741b4886b0b2e2d2a5aec4f109fd18062c4835106a618025acc01f06912cae3c781fb1afe37841c48349068e007c1f5926504a921ae2c38b5c8b1317ac2f6858910d52c9e1be83891b6e038419d4af98082121441f880f01c20ceca5784828c030dfc58a45898bd617b42c48b2b1181167e6bf859780d2307a2c4c5eb0bda165c2cf85e70b0e16143008b5908f64b6427b868515f21624278804101be007c242848325be20fc0a68d7f19a636dc4078e01266918062cb859f0b122c9c27c8af901c601042418485107e219c26e85230c0230da593c4d309fa04045934b6190864a743194b5d9b6e4dac6b64b598b0e36149b58e0a96a709cc5a54b4f8b0e334c9b58cc896571a542f585ed0efa1e2c5954b4b8b0e37349b58d70968f09bc6a34b2b8df634b44354b2786fe01e40618b14964709d46704b0189762cb458084c309f52c7612e827519912c562c38b14897714e41bf800700f21e140f984f70186353c67384bb0986352c6a28d550b9e4afc41f886710b234e44a78687246e2c745918b2705ca51d2593c78503d607cca4083ff0eaa070497a846b08892c8e91b83890f1e07ec1834b1d86fe2c6603c82791a792c060038cc095ff2bfc93f8b2695ff14842938b22947b161c2c286e90a0e324a50dc389068d230e2c28097095d14e61bf80c31a190dfe1bf84bf06fe001c03c877d0f16338c6608d050b96230c67c84f91a1253fc37d8cff0dc219a429c48c39982341403c858726d633ac2e584f519fa11d427c8cf71a1253fc58c85ed043a172c3fe848b0c1e33b43148cfa9107183c3fe45398bd613d467e84750b0e33fc28386071436228c425886715aa1ff2245c21f0b9654321bfc7850efa0dfc2458b1d09160dfc003877d03d614e451e93a908d2220c9cd88c2947b3404682872b27363422461ce451c7a1cc46f8488391861cac3978d05110637ba461cd011c761cb46f4888385be0704222466f8692100229cc48b06fe001c03c87850efa07ac0f9939d0cde14e46808e3b05be0b5433484691bd20ffc6408c65080a30ea337c78f03f61df40f58585194e19a468282df05aa11a49328aff18f114e615485870b0a230c3348d0516560b7c16a84b51bde36ac70f8539043e11cc23d92d91106370c701866f07be173ca9448c38efa161c0f581f3195a327c46194c7190202fc08e82110f4e073c5b68c3b080604b42918a318772054c9d5845c918728c45db45399c3e14d4714448b9a460dfc69385391a521cac3c2877d0eb6122c69380790cd22fd4459c32115d9168e5808bb68a73001c6718af30917348c1bf8d27000e338c03c878f0f0a07ec3be81eb05be0b5468b876124ca11a439886691902305418c8aec86ff001c9a28cc0800f))))) (q (q (q (ReplayFast.packedGroup 6 0x356415682791ad2347488e4d039162340c13c90649acf0bec32f4d038f121dec2f186fd0f061d742328d591a06359c6b4c26304f243826b3c7830b6634741ff818f031609e413d8ec900925062681cd030c0a0cac5eb4d5984f246226a4c67301c20cf268cc5b10b5e1e0c68e8d1907fe0e2407c83489a4b3494210841b084a2e1c9bb8c229a4b30ec20f8413176e4ddc64048eb8f061dec2f1875d1a4522c64588d2511d6349e69382c7058a3c62693cf0d059241ca475cd27058e0b144758d1d04c63ca2693c26304f635641648f2f1e3e34762d785ad1a3934962d782331a4a0b1c156903b012a0a8c17d8d4c9a4b41cc1589031012a0a8c17d8d4291631e0c3bd8d251a4e35246b382631e0a40a445887230ec212c480e9021007a31563078afa916319a42e48bf50e624094258901d2042183c6bd8c551161359e3c1877b0bc61d74131827b1ace19a45fa872d25ba3a7a6b3d2dd1d3935266938d4304c609ec96e8e909a4f1e0c3bd8d27192234946b385b10b5e16b43bd827b1ad219a46a48d029ad316bc2d6877b1d0e01a49e18c1f05f63464828903b1a06344c1ef832b17a1359e2d785ad0f061dec2f1939d25ba1d7413d8d670cd2340c68c8c1f002649a26b3ce591dde3b74738803d251206841b988490fbe1f44088800f015d349e69285ad0f061dec6b385e30eba349a6b3d0731e1a09ec73e93c305e60bec8188611185a494c6bd4d278bc6359c3348bf504f64b747668e511a4e00f42588d571d9d359e13d8d59a5ba3b5a6a5c0e10c6534963c1877b097e1d846928d4b046635343348bf504c61cc48124d4d84c640a26a5c2331a87098c80d4d258f061dec25f87610b6216bc2d68d251a86352668c8b5987122d6460f4d439a06344c69ac32d065629f2692c7830ef61e3c692866904f608cc73e804500d233040418a8707960ca45ea4d279db21cac7694d25846641ca691cbf51a062f1c20b842317aa491c5ba4d0397ea2f4c681840926ee2f5268ec2fb259200741514d198f060fec1fe82fb013a0a8a689d3771a060cb4685ca5b14f610445454d058f061dec6484d0396ea530c5fa434d8b6216b41c48c1f003e0d3267dc36d1b0533e6292951e99db538c9f64ceb8b0251ea671c20b2821337e06992c299bb0af494d4c0f8d9a303a5a8c5d516a133562ac949c99a752b4a534cc3840a5302646c1e519191fb620687ec998353ac9164cbf86c23cd2626c3151899250e10289428977148425d4cbb8b9e4e22589c361162532de01e8484994f17549364c9b889e53e264ac0d32461324e2ba93e0992315cc9d94c2d857a30b2642c6cd29c1315e20894cc93e708149fa448188de1202462c21f118922ee10d88ba91031e9c440497382020dfa000c0011b19257e62b895f13e6101c4b9495f881210744af4c5793c6281c208896292ff0c4c185897e989b0c2c47f4c478b9e233a617d4b104d609e47424c2d811218441444c2b8bb2121214fc09505b20194034928527be0a7a607c5c50b8604fc01684970a392fe636a944497cb0854a634baf8d7a0e125d4c095012249925d3c59328c213425d2d21d244614d49104551831215425d0c1ed03ca072a037c06f03f92e7e13b94b0899b031c2664b8f971e3f0c1ab8f8a971f0dbc1ac904a97032e048be83751f892e061af835d20252dbe999825302664e025b4c68b0695250e2ad8590928325044a185c690e714844394b6786660dea5b1c09505492d4e3bd87830eb52d1e3d486fa966f05dc20587a1040a156c2c8888f11162234466882725961bd495b836103552cae3d68d4c964f08140d548c3841e5322439c7a1293121a671086291b5918ce339833a89771e841058873297d12461ba83611a71051e2cb84710b1212442e78633000e0dfc29c84bb09ee21a40a38cff1aa238d47118dbd0436010c33e93830c12183c4618e18828f21a4319853909ee0dfc00384910b9e165c0a38cef19fa339c33e80e90a0e28f60219544828f21a4319853909ee165c25d837f0922173c0008471090e162424e84b5147a086c0218485107e051c1398dd11b9e36bc6ec860f29ed28f62388d391a9e35846a582210a0e19f4074860f164d21a6319853906fe001c0009237071221a451e4b158b661ada51ecce704e633c2434c597092218cc1bf84bb0a72000491b838909ee21a42e78589096a28f469e8dd11bb2373c02185070c1e121441f884b24c2124c00584a70a6a13e46ea4a3d8b2e18cc1bf853909ee000491b8389096a21a43c5877d0e0609cc6a78d4b147a14d427c8d5490d335441398dd28c6718cc5a38b2b0922173c4348dbd01c2120c1ae8887a9e23542434cb4700022cac03484910b9e0104242883f24be1614596868729e2388c6a880e30436120c1b4836f1ba6379c1c48c1f049a0d241a385b705e600941f584af045a36944628e188ee314fc3b887c28f670f2c0b64633968e2cac24885970b9e0104242884510f221243ef883f10ce212c2c4857b0c66155c27987b3092614bc295800d00be0174373810b040a53c42c9888b110e136c0bc87c304de32ca3d9c63309e62cac3d985968c672d1c59584910b9e010424288490fbe040400081f903d618cc0b694f1162a2d8c5a980df004a042c1378869096a1f146a584c105522cdc6b04b63820213f258ac1970216037c07180e116a6) (ReplayFast.packedGroup 6 0x14945ef47c9961a2fbc2918be280a7014c2f2849b0b921e0c3c7877b0f9219a483f909f2112309459583cb02ca365c6608f8d204e010403085f3090a20fc42584930a4235361968a84984b427c6e186b307b2365c5fc85252a291f2685587830f1e1dec3e48cc11a991f261e68bd680a7117c6f682f3184a2cac1e58de9028a16b43c887830f1e1dec68e8b6f04a6004c029801d1be637d43348e8520723c5c06d8031185a01f43e4880a9beb2f5c8554df3836a03026f6c5af0b5a197a53ac317065a29d2612cc251bd337a43348e8504c2409a6f4c8b9215530961798d1d1bce19a474290390cd2370c84f814d1f1a342c78b80db006230926f3ce8704f642aa685c04b1a15375e94f92e29bab01cc9ef92a90601374e1c782529a33084468c4dcd903e53126cfd0650cd2418a617c277185d30966168c252a1d367641f884b0925364e1f8809d27bd22c63bd87890bc622c46cf8dd3178e364c37e92c717e62fb410b8b0b0782149c8d54d938bc62f1c6ce8bf3273a49a4009801700922a1c6e68d9300f60f2c5854d9d8bc616c41e6939d24d2004c00b80491b39374e6cf8d889b9b36147764d9f9162178c3bd87891b3e1bf469a92c7042e08549348d97009e2b441968a4314b60efc0828fd69b870cb45214dc18f221e3c1a4834707da03d40fe4db9a44e40141b091709b3f02c44588d9e9b5702541804da98aea140a6d0d3970b29367e2f185b1273a49a4009801700922b4469a8d9f1b52364c1e58da09b533bb4737869906c2341475b8da588560d2a6d0c32d148608cc568832d0f061dec6d08da38d3232446824da18bc617249318f75202604140019439257d367e56885b11b2e0f346cec3491b263adc77683611cdd365e1968a889b2716c42d68253069209846bc8fa106c243326c6cf751dfe0d847a04ad1865a29da458c8b10cd22b446c64d9183b206a26c6c5e30f121dec37e8bf304f22a1c6c1c77b06522f549638bed042e2c2c293847c95a32b444584d598f422fb2568c669178e178c3c1877b273a49a4119826304f6004c00b802f009235645688bf31b120f2c5858d830b92396c74f8edf1ce6347408284851c0a3aa26c4cbd506522a1a6acc5b10b5a094c1a48e5f1d3e0d8474648b1916235626c3c3c507922f5499e8b0a9ab335648da9269009209dc7754d858f061dec6c1c69919222fd26c0d26b024535662f1922b0b5a4e7493482332022004c0248f731dd6036c6ac4d7f84c2441a6acca7704c20d848838c1f22f522c645892dd04f2315613d8ec8916331542f185ad116134663d393fd110122c65e3939d24d2098c13d801300923bbc74e88b11ce11d963b28bf69a170704091802501812eee5dd831d063629f25ddcbbb065e29d2681c0f709e131565688bd7865a18145444ad18bc623ae3bd87890df522e613d931091630d8460f8eb8816316bc45888eb016222e416382b11a32349c82a9031012a0a8c17d825f203522e63bd88b111d602c423288b915a22f545eb845b20c52f5e82a877b08ca2f541db8bc697a319ec2ca4ad181621dec2328d3491731dec23287830f12178c3ae86fd11722f545fa8bf315a2116c39691b695a3178c6ac48b99a0a1dec2f187890dfa22e4232872d236e116c2f1939d1a0522e6232918711722f645fb83bb179122e62f191e711720cbc5eb8699178122e68f3872b23c212fc7aa84b1239e2b448e040b18ef602c42f19071058e31545e88bd526ee2dd445c86b517e92f462f190710f061dec5e88bf50ec22f1c20a857916e931560588d0b0bc641c4163907f0f061dec6828c550ec1348e1968a5a98ab12fc78b803d096231548494d0b8bc641c439890a50e460b1c3bd87891a6a11a49bb821703c6079425f8f171a163a1424d909f0a3a344e1968a43150a148c5404d0ba0e21e0c06d8d0b04c20ffc68e902681631e0c3bd875d1a26348c6bf40ad8d7a1bca001c0b1000602b2691c2c70ef6348c1638d050e5a42b26bfcd1320e12b4601e8ad09a271e0c3bd875d1a2535f69a985949adb2f1c34c8bf29a27344c68cc2c9058e08cc7aa4d13a73a16bc6898d031a320cac5e88bf49a33479c8e08fe300820cac5fa8d570e560ca48e791e109723d5424088490ace1f4425780850155344e3bd8d6d1a26346493480491af21cb46828bf49af344241308eec9adb35b48f34d71820a2f1a6b6d1c11ada448468e90eb24d201241308ed49adb4e747f1928910921f440209269046601247aa8ed501b6543a682c32d1515340e5ea8bd9065a340c398872d2452404c25f8f75034215d45b94d03a3ce47047f1872b00824a248f08849097e12c43e88f55196a473a475c8b123ca340c4758d049ad3097c8144d05a36a1dec2328d05055a44dc68e8d2584be441a682d1b508b61e243bd86fd17ae52949124d038bc642aa475c7830ef61d7445891e511d60c8c69248eb9162479447590aa97a3105c5e348b988462f1a336c891117219b2475c7830ef61d749ce922b20220dcc5e3832b11d6441c13092dd1dd523ae3bd8d1d1a3244dc1a68d1317a20f7c8bd48b19a0622c4475827905620b1c8888d1d04c64342475c6690ef611945ea88eb0bc609e482a8bc7082e34145fa48eb8cd21dec2328bd50f061e243ae86fd17ea2fcc6b4845b0e5a23ac8334d698cd235665e386990776462a681cd031162)) (q (ReplayFast.packedGroup 6 0x52c21c0c37529e90a7e02980a514ea34d41d08d890806117c79a826f04ae09b41c086951b0a3754116876516ea0a7c59583cb17e62f3435e8d911ab21bb214fc29f20722c2a3b2c45f0b6216b421481b50eca3e8474d835d053e43341e583469b0b1a54136825704de117c79a840307420294191832d14ee3614691908916560f2c6cb8a790f3e3d026c2ca7708be3cd42d985af0b5a10a40da81c716c61d941808fa11d36034c068835d008a00b486680fd09f91d963c1878f0ef61e246e992a0870309b412b826f14ea362469a845f1e6a100c1d080a50456368c6ea822d0eca2dd41c08bf31ab2361471983cb179a3d0635e8d910dd938ce14f8b0b020a39ca1c0ca8704020e841e683d1179a0a7c585812b020a054473987e106be206c1c0476588be3cd420184590b6210dc7a087651b0a38ca7a0c429079a0f441a3829f1a1e3bb26d1c26d04ae09bc6c484030742029453a8d350b621e0c3bd8323065a29dc7a08d23226e365c3cf917b079629e435e8d911b461bb26c8c8d111921fc440d8383070e0d740eb8d90a2f70e84708513794ee117c79a83d121130a7c6e19039820a39ba7a0ca7714ea34d41158437085234147a08d970d3238ce77680451c6644227a0ca7b14ee117c79a83cd07a229e41a3829f0666343c75d4f358f221e3c68581c128860574068809303f906be2af89f3259a06ba797c6690dd936261d08a751a6a1dec2349377042e36241e6826d1c2237541168b0b17e62fb45ba81051e3f149c3d08ce29c23348c191832d1b86365c53b8a85020a1e7c2938ce29bab2f1c1908aaa9b131dec23481e703c616c42d687831b12004c00a801704a60d241fe93de9a470c8c6914a75861629d45438315177936263c8877b08d24ddc0f3863d01820c0400e83049a6b237469a8d888fdb1e6c3f64c9da6d64b541804b6b99562dac2918c9c956f2a7c1938c1a816315d42624053956e375402980b125ba334c13c8f349c1b01149638217266222ba058c0b100a637549d48e111c1a39fe13c825f204d383668e82791c1938468329063056240bc68e82632031312e40d94c4956f37540298c4b1c212a7e55b8a9f148e0ea45244a9f876a0f0454f4ab7956e2ab41d38a569c232374708926f04ee3cd2708c77b06164b1c10b87890bc61bf47978f1f1a3a22f4708832115ca2bac52a8ab51cfe525a708ce11059219a47a54f2f86460c847978aea9e3f3c7c7a682af22393cd6a5590649e3f0b241588f2c9897375478f80b09837312c5568c1b076a2ca2625cc4b07820ea45984c4b98960e9c5b54f2f94aa0f045554f1fa75230be61794b09dbf098480c4ea987922d0a74ec07104a53a1e73f8ec704c63a3a73fc27b04c2437a708c8b9236938267048e109cef08249ed4e4186c23dea6f9c0931be538fe5b184290c7938e6969839e9c6b082c66a4dd59baa126c05892dd00a61e443c1878f0ef61e2446e845f061617943598e350796057c660851d1b2607f417e8e1906460c8456c8aeb0a422b9271ac30b11ba4b741ec8bf9053e3dac191832115b229542928aea853f0114719829e86170c8c1854e338f061e3c3bd8cc100d20f2c041475b8ada1d6a18fc323063d38be0c984009c1b38348554e2980ea4b22713ce7504c63a126e9c0711ba5361e6c985b30b5a1e446c38497114a314406894769c3b3a0413090229c2f148456c4dd58162014c6ea8e1d0646237422f830b0b5a1e2457285e5093a1acc5758e2717c6361c2938e1714a9389e46e8d1d249238641e58e1f8a4e295270ec32100a5386685082b1206d385e98584f718a1384e84f86692141384681d82af1e31383615890389c170ac481e4dab81a236aa704c2c905623c1a702cd0f1d11380e22e84410de537566ea80530bc61e0c3bd8789273a1bec1908aab15ca2bac2818c910ace15d45768ae114de1a649734e01a02a0b247814d9383de364c1804dff83260624221430b86420c2c54c4df987da0d2a6fac8190fdd0c7e18f830b1811375619180529b3f159c27084fa9b071f9440f88cd1b05361e3c8878f09324b5400e8dd49b072ebc0a983610ddd2d46293853c85ff0ccc5d7405380a60bfc3bd8a8716a22fcc6c38d8296a31dec3c486b30df922c63cb86990ddd0bfe02988b105fe2d445f98d890f061e3c3bd87891b3e0f2c0af8cc117c62fb42908be11bdb126c28e4d9f950e0c545a88bf31616367c5f18de98a4e2fb26e0c49b17f10a7e3c8878f008a020c14f938c9b3f19345f98bdb150e2c2c03b83a11316263c68e8bed0a4e41ec6cf9036984b1af4095933897c7427c131902296a31dec3c486b30df5180e0348067073d0bfe02988b101620bfc61243358f42082c293859486130ccc82942ff88be0e845f18de916160f2c5e68bc717e616b43c887830f1e1dec5438315177a0bfc742826101b6409c78b825316de06d4009830885ff16c42d687910f061e3c3bd860304c609ec7438e7f1cea347412982ff16de39dc009801d1b8237cc73c8e49066a2d426f4c5af0b5a197c5ed82f317e6262c4c7864d150e01ec74282631cea347473b8e7f17da367e3d08527291e518c6718127025223140478041286930960298d8897c71acc2f240539162014c3bd87891b3e34d496382170e062f8a582cb090a422c125f1cdc30792365a029c8b10162014c69a4bdf8a4e) (q (ReplayFast.packedGroup 6 0x2334a62826301591a4e3d083a1065a2f5ca8a8a790a424d1c84f88c904ae312a336c4e32615163e37a87690de106766e1935b0ef61e246a6857d041619b435586ff07420f343498dcd17c22f2c5438bdb179a148c03d80c7089a055c94b87e10fce1f945fa87c30fa6223c97580dd0b1e06745ba4dcd84161e941968a7902562a042918f2f27c6223c1308dcc8d271e0c3bd878909c64cf428d8693249207940fa813b060211a41f583448cdb19b46a6535b8cb61974029935b065a26344c8931ea6b7240447f85c68cdb370c32d865d00a619b298dc57316a519b61058d9715a2223c46685270f420f24336931b268f0cb45eb8a810d761bca336cd970a4e082c568888f0f420f249129347065a19b29a3c90111fe4bec53c533d89c6145a98dca8717c201eca49466d931a264433692fb8b8e4be627192829b87370c5854d4d9a9a2fb26cbcd9717e54b7e080942ca5b30edca7352bb8d321e8495d52c3840a2992960c3330d7a0de4961881503b24b02961c379102a205c41388cb07ca1d9c37652c190362eba95dc58d0ddf223c44688cd116e1bbc3b69322a26708f47ca4e19a266386295cc70902f21cd49e781aa9cef04b473b52b5903e0e12899c2ab058644ca954ce8104de3b8a94dc26f04ae3a6a94cc12d252f1e6c9f152859d0609bc773524184f6098413690269c13490470445718ae24efa3dbc7b7015d361ea8e86ee95a3149c2a8c7a10b290c260a0839e82b309b47c6405395a234d40ac922100a6375453a85510bc2177c31685b10612191445943098ef6085c9638dd5165648b434c83cb19aa498c9238347064208b456083091569335634c879724f915465958bf30ef6085c96383cb150e11a45f6820f0c8a1e84201862d0b6a16cc3c887830f1e2fd434c8cd524fa2fa45ba856f0aa20624a2d8d8709d2324ca19415982b22b44585927f864229526e1c3231b85144e0978512a4fb157c4f98423296949b63028b8095a30c8c02985df15a21914936810124f712f4281526d9a6a05646e18b2b1c0a341434c80530ef6085c96383cb08d229d42ef8d8702ca49b26c3c5b5093a49246c3526d8c0a404a912c12b0fca23340ab827b015919b65438bcd17e601eca4b41598cda375402985df0ef61e2437d8d3502b219b40a2877b07b24894963524fa6b6164a336c0530bbe1dec3c486fb0cd9056602985df1a6a49b40ac866d1baa489669a821503c6014c3c1862d096612f43228553244a0c84537841f249d48965fa8b7508464892336c66d00a549b63bd878924cf0f3437e503da07a0abc78d526396ea0c84537522195ca0c845f641598ef634d4234840300a618b43c184b3097a19140ac9221244a0c84927cae515da38d4570522180a634d4235866d8c5a19347028323065a181454285270cd938161918d96977b09ec1368bbc8fc705dc3f14b8197022ef65de922121591cee39d8e04a4632ad4560812b05fd48b61908aeaa45348a478582ab1e5948a616082af205d3d060bb8f40a44b2fb45f48e3517e948861b08375209d249622686c1124a531290ece8506be3ada336c20b0cd945ee09593e2a26f07b41cf508982562eba81cc7a7258222025ddc7a117753d0608287e29777082c5dd4f2f8f4a16525eac12b02a52ef65c08f8c8fc707fc3f18152977752bc29393fa863f0c7c5dd8bd506262ef2029c5b500a53c7e6c981fc9c671af41da86f28cdb1e9433685949c2349dc0ab4df98e621cb48d94dd382820e726d1c7910f1e1dec009801d00da01c40609377042a4a626c8c33314f5362692780dc97bf2f7c3e44d85a00a0d748b84d1d81f237e2687c203083a235a675c87d106929fe2ba93ba8e7708ac6878e7306ba3aea14fce331cdd05666ff855282a31a643cc87ef0fe2233447093230e761db4797405380a60a7c12b8151058649041608d1d1e51054653f826d04ae09bc1358d350b621dec3c48a8717b6160c063815908ca4b1c2018bed03ca085c10a8b0b16ea37540828d8502a22fd45e6842b073615847eb415994fe2a1c5ed826d04ae09bc1358d3502b22dd46ea8bed0ef6368c10080c70b0619343c48d8916162cac1e58bf3179a1e8422686bd1b222fd42158bd302ee0ccca6f8ceb10462f84431813709a2121c28e4da3818e160c2348bed042e2c2c6c4c10502a22f341e68f1f17e50546100844d025605443f087e70fca206c3e187d3111e0e1c06e8769033a164a0accbdb0b06095c137826b1a6a1dec326924725d62f4c5fa8dd508961c2c6c48b0b16560f2c5f98bcd0f2e05626c4ca87040e2fb495d879b0d2a1acc6c48bf294ff09b41358d350ef61e2453f8dd3258e085c7088da30dfd374e6918323065a09b412b826f04d616c43bd92bb0d2a3d0459583cb042e365c53c8dd308d21e7c35e842b0dda3414468889313e62a127a0c26d04d6368e3598e109b231a644f993530dd929fe191832d14fe160c12b826f04d634d43bd864d248e4bac10a8a7b1a0a4b1c53b870b0f3236446e192bb1b462a12719c35d1d6d374e53b8a7b0f061e3c3bd8a79068e0ccc8668cc11d6d368e34a879904161acc6c48d969b23112c59583cb1b2e29e40acc6bd124a537a0aac15903ae05526c4c52729b216526c2c2010abe27cc0d7888f111a036c3f292cb28d11d960ec81aa853f34d4029822b0ef60a7c2328e0d04d6) (ReplayFast.packedGroup 6 0x41c4134901aa8c7096c13a90ea927b010499043af9eaa0b3c83843ad875e0eb21e3c1790ab62c9a1d7c3af078e24f2a2dc7f10351513623b849ca88b03f427f5443851e061c21683fea86f029417354358e1205e42ae853ea5af27cc96b93e8875b0eb44a554338bbe2302a17cecb01b63d3a6bec7a10a4235f4439542d83da07d4051924a9a6734cc5d75419823a4cbaa08c44b0d7a0ea419988a1104a20bca03cbaf280b07641f2538ba7164c8a220c44111614ff6113822305cd4fee199889f1052315a9fad2d3050d38460968e1129314eae20b93aa8ecb0f0429387649a6734cc40e4b3196624fa29f6c40b081a2e729f5c42313b14f860828a04972f15645cb53bd9f9244e41ae9054a76308442ca52fd886a4bf29d5c40d189d4bf632492ec915b22b431a522f886a19242b992ec9b1336242c94bd18f421aec2908bd0877348bc1dc8acd078229321dcc3b90776295a917caad15460f1c5234c078f362e9a18cd22f06320cbc603522fa7562b9218ccc7b06323042605d2fd181631fc18c8c12981748bc60552fda5fa2baa588d3b11622293418d8a44980f0c7460353b19686295418c8b1696bb159c5ae53ab952e0c6c56452fda45e2b3269fc1451a7d4be607984faa5534b4c4a784fca2ef4b1c0f2839c875f24f41d78938940b0ccc56143ad940a0eb44ef500ba01642941ae9176a5030a540514b6b8f4611725abcb6b24fe2d5c5b2527f8a4e149464b4b578a422d5a937c6870691385e70b8c23189e102c5cd52458f421e8c63d4e038f46380a8b9d257085a1582797ce131e5e0d748b94d859b0a427a8b9d1710cd245ca918c025069548b61ac91489f6b32045cd8411189d3cd68c58fc906c244e263ccb9d0ab631e2349cd4d0d252e562028415082e2e526c1c6871b053c7e113822305d5386698c85f50939385e70b8b87080e308270bc415080a2e426d1c401087d1bc634392fc864f1dec3c48053033a0c9c3788fb50cba237410b8469258e0f2c96e815f02ca4cd478f830101a2368c3e292eb26e23864702849b27320c8c1908e172441368e3bd819d11ba11a496e80531c124dc43ac93bc8123024c04881fc8de30c9c0ce877b1f6a197432d88dd042e11a496383cb0de23cd46d1816b18a207d409983011c7e006c98c4da39b46094a378c77b064e067446e821708d23814029922d26e21d5424e819d0ef6237410b92c71baa014c11a83cb249208b492086f11d121b84742522d833a014c11a9229a4de09ec6694f1f8f221e3c17d82fd1e3d3ed6185819c9e030ccc8a1468589fa140c34286b69c1b11ec27d4dc381e6048a6c1c93109fd2d7e0f78400969b159c2a64b31a48a53724ecc7090aba05e49d848bd8ab605e494048758ace53423f4cf7b05623e3a193c32714e91bce35d812d2a3a1bca0a1c06702851b6e16182c11e010c9e4ec832724411936026863c8a7b0bec45e4513a95652a2276c2c305563ed2193c19d13b248b44ec86db064e06743c1877b0c9a1e243d08d830fd229545988b4d064a1af45a192c708ca078c0f2821508062bf40538dc3279e518c29e888f093e2d7c43a855509a613b42898b569b8714846e18b568fd3067446e85270416360c3d089d90db606743bd92c7042a0c845378aab156a0ed408287e92755360e4ec86db033a49fc0ce88dd033a014c3bd92c708ca22f417d82351baa0f049148e0d29711fa655a812b0d2a1a6457692eb255210ac5379231020a1fa24e7c12b0d7a360a36dc3d9033a276493f819d07422764702832725f21e8419086db15b124f649e83b5139d498e2ab850093b30c8c0ce432780a6067470287a1064e27649f0931f24c62b461da8ad0a7c334d43bd8227044a0c040f393df87b24b1a193c7a10f124f7c9f0931f24c60c9c1e486da864f24641938a18a7c3089c112822928dd498e19189489bab0c8c6ea4d239a46498a702ce05245927664ec931f0646276a4ecc32313b14f7e3c4814127be0a1c23b931f044a08a41cf53df8cb619743c4847b12624c7c112839e91670c8c45947e7847a5312378c7e704f61bc29edc203082a11729e7c20f0b293a5e1368e96a76716e42de865ea76306ac9e79322a75704ac35e8d868b5316a4a5f53a788f611dc1438980827b0e6c1cc813d25911d963cd81050abe1d921a0c7830f120d049c0d381073d4e5e20580d6a72b078c23446ef8f2e1bba938c1ed24e11bbe10286eea7074e542c8538183da10029bec04b02454dc630c864aa6b715d40e85347844a08a41cc52cfa6a6163a954c7830ef615cc3af46ef88461bba3b2c1ff0b22223c44687e525961d940a946ef8abe1a643778590a52b236439a4ac398ae10440bb8ac2833b067453a5007906e20641bd4b7388462dca797d0070cd240126e6d24b259d370e271851a9a9b11ec23b851693131aac2e34931845211ec34885c6925f24bc49885c6930b26144c485c6977b2ef439d419d833a34d236dc6bb025a148c105859527c6223c13d86da95a3082c2938ad1244a223a625c36120952f8e94a91aa97af1c3c0c0853e97973e8412b8f8c8fcf1bc43b4c26d213d1bd634884fe8de31e0c3c7877b25523304336c66d17c51a4e09f851c8cdb09bc12b90fe833b06746a680530ef6085c963823507960e845958d9726b61e243d0866d0d262a1c5e68be1041e14842ca888f103e)))) (q (q (ReplayFast.packedGroup 6 0x244aa8fc31506262b2a604ca990652302270fce1f15c913be23b84950276146c27785c6aa3b52bc80c826320c52d765ae8502a95f09bca57551ba0c61b84833551985e2025417448e587be239414542a196420a8404c8306aa2b3c5c0d18f8c87af0f5c300550d909220f2a7cd24925224daa9c3c041270d52f613c826b213d52ee2928aaca8731b2428d542182f2383aa08c2050ab6164aa05c3b3183115461078550a80f04d474e43098daa0c22438c8712105501610b8168a7eb10341999451297a450a3ffc7ff26d503ae07587f6a7db19c466352ed86be0dc41ba8fbaa56f4adc1ae836f22a14ade7f383571f8d3aa608f816a9ceb1b2ca5d4e3d857618ec92993029c7705dc20881ac9c4b1eb4a7c4e1ba7ea4a42707c2050ab64b94a10853e972b0cac1968ace971b4c0435b4b7d96fa2e549f68b8c9bfb0b2ca7a463385ea30b2121c80f043a19cc07087fd0f62090c3194dbf82261a026d3c587281521d62708874831b0634274854e8463176c1184d6b8bba32da6aac44d02561f520f4c1e903ee05aa2a0c59328421502680c76d07c933a638a92ec99b710d4a7049f980d20c124c3c40d02f50cee1e686cb0e0503a6074833a92d31e24920839c91af50e4054487184563e0c8af835d1fe52136a1c8002904317542e785d9245520562e78e74901b0f1475447ffa50649223fdc3bb082e1a641bd47d9a82e07223e0c0db015514de01c81a1015d123601280150245076ea068d6a83b300f423f40c39bfa01e42e780c31aaa0dfc020848510864a7442487d1107e152466d848d1c36076c68085371b4e023c0ec45378186355416a92dc83b737f403c85cf018635541bf8041090a20fc42487d110864a742468e1b0092029404581d91b4e131416b942283b337f40618d5506fe01040ec80790b12173c237821f0c2e1ec43fe853703b6383c71e80610225123692f8dfd018635541bf804100f2173c31484b5096612346d38d011c7630b4a87831d2a951ee610f80890f6119fe13481128a9309ec03c448d8c5212d42598da71a020af471d43e3814e1f1a1c1d43b119d0de62838ce883bb097403c41d981c603840ec41db8ce619c40eccdbf165a38920eac04300823df20bfc5490a8a13f20bdc3a906661af438587970d325014a0381d5102a232446c88d716ce0de445886ed0e6a1ccc080803f0436172c2ab83831056315c95b83e507c6076c0ec81dd02ea05ec0bf8611056e2ebca088821104a19842f4827504ba123408587b90fb1123629385250f821234427884d10da19fc3ff47c192d227e44c3821508660732246c48d10e21fec33fc4db0cfd1236406801105121f0432b848c87071a64385879706660ea4a0386bd11921bb440a8379103e09741c141d587520ccc0ea54079036209ca0353638abe08149b1550b83ca4b1aa83c6c90a2d26263598988a9ef115c32e879283230644a7b4097808a025aa82c1370e2f084c0b5461d8e2e18742a95455a8aa1cd2a7fc1930e3e0ff2a7cc3d1042e119a9f3d3e708b9187623c85df0c3953de0c6802c969b15f42c185811b3e320a255c4ab16991afe0c986bea9d715a468347178e2e1c6c2e34e03834a380a30ec61d0b8d19f62c1857f0afa321a04bc09700590cee33e833aa9c31eac23254d98c1e129a31ac72d0ba618d2a6bd3b5207b16b49e14d67843e359a81cc21120713ef622a86cb0f253cde81e82c105563cda7c1cf8306ea0d7c7de4f3f9e2a0d7c79f54cd8da21472a35c3f328d53e0e7c183612085531e3458346998f176c66354c5860649940698252a98701ec39d46898d1a1a243c946818d061a043c954c1823204849b454bf8d8e1b142e354bb879e4f12816c6c90df53c2677883611e113906720902ca9731aa45a348858d9214722b1d289110a158a2fcc5f90f2552d698381ca822b046c08a845726d207f40c293e4a963538c016936900d20c1aa57c25704d6437aa56c47909892d2e2818b4b09f905a609a8168a95716b42db864aa95329dc1968bc69a67105c3ce93e7291907560eb81d51a65501641b8833103e209ca028384a94f15cc3b14e3982822fe49418e291c71529605f81d0a9431ac45a34147826a0f6a089c14700f1043608980050219520e23b9482a93b10245db549385f64902a47cb9918fa15746394ca1994232b42ae8bb0a913097c13c90ea8bef188c2fb54758bba51d2922c79f248942261da9088a67b1b3499e53d98cae4f62a3ec037185515c638985709ba71b546e94e298bfa38a2642c13b190950ae218947ca63315fca1544cf8b06133a256ca3309593866a26931897bf513470c4b058082355a3e4c7c917be2c12a41c5f50b8d5206167902ea8f71e842c8546fa53e4afa87fc25f04f243fa9b6d1db04c643a2951c15f03f94a6e8ed90e904ba41b2401c8030d4d4906034946e910b22144215115a3ce43bc12e9074a04f4a8c8d54d678c2e4db446245f78bee359a76fc60f0c224452747d0651e9a0ad488e4e858bea197a73dc22704460ba2713d2412536389a73ac5d92159267618b832b133909c61388e8f1d0a39d41338e7a9d1f3a3c13982591d353a3e7478ec684e33b7c13e826504e2409a76fcedf04ea096c86f54758baa173c85545d78ba2175c2ee920aa8df17dc9644e8f84ba3a3aa34c6712641518ea318ed51cfa09747485463a8c6) (q (ReplayFast.packedGroup 6 0x1c2c10081970b8600ac2d9801b0696048c49b82372ae6252c35b87970d321cec06d94548ca7155c2e1802b16560d2c19c89df13c226cc4e587970d321c2c208873511c2224c2b389d51186275a19cc217079604d4ab3839a82f70bfca1e847908f611340bd817502f205dc4f489f513ca24ec2aa8b2b0e0e26d44f884230f2e1af499188d91132193c4f742ff88ee11ec2c08583127e2804504417ba87a08043ea8897105e2cac17f8125025e0ce45d28b2b0822194c0bd89f3137d194e4f98a2c867311dc23d851913cd0bfe2e185b30d6e11343e181e10fd6208c41682ff13ea26d421181ab02024d3217fc339139228fc1d482fe8673238c22682f308da1c2c2088e3b27d2315c199833913722ab43cb86bd2b024b14450865319b920be226820112a224ec208882f03c220b462b8333126d20be2e185b30b7e16ec23b847b024a04bc4a0851f0d92252c0bd89368fab11341be943d0402170c01185b30b7e16ec23b847b105e1f54092812f04a62e9462e893b12824fa428f827f1c631e241814c5d9656560c4dd89e7130e28725d2c9512b06287a488c40f13220c84207467b8ae61baa207c91f124619ec47e8205122e155c32787a50b26223444992cb116e31744938e311202103c4888ba5083e242a5d2c47b08f21afc48d94851749103e3d28557081e2e9431894dc9c631eb448b858308ee11eca1e8b2b122223e422581771c62227435c923f2aea11a448681e50d82147c48c523f8806519c4854c5d8f4a155c33d88fd040a245c2c988930c9e160c23b847b18ba24442258323120238c444e86bd0d76243414389189c6311e423d87070e161c3c495891b0f5610d49ca855498bb50f41918900974b15cc495467b922e160c2ab847908f619ec486844d174a249c3d086bd1246193c718888b11321c1c62e891b0e1215e44954e318f420cd42c688f90a42560c48c4ba58b66006c11b87ad0af216cc01385bf17ca491c9bb89010c960a940e38e088cf7085433d846b124d19ee485847708f60a1c48c86bb0a421e841df89230c0a19ec2c646eb922a52b449186eb123e2cac47c87ad04165614abd92eb17ca491c9bb891b1256240448884030e1e156491f46eb924e248c302892712461e7c48b864f0b0611dc23d891f09f6513434a80770dd624641439583121a525c47c46eb88f211ec29086bb174a38c4375958f123552b648a94ad25d656324bec97d145a1e9451a497d8f3e1e84515497b930625e44be897b27ea2602ac6d58d17ca1eb4accc5c30b6611ec35b84faab2f085421b932aa15342a451755939456156c51154ad922a52b4052802700360304aca95932b2e080423b847b2b321304acd87ab25fa336c21a876308d21e041d0869503ca147c1968a2b146a35f450c559b865a28e2acccb2b2b0b00ac00d847b2b09565ea1e95892b31564eac982d92b2d566610095991c760cb44f75599a59622344f9832d145552b6a569595865a25baac7c7070a9952b6ac794ad0b6616fc325943d2b29565e23c847b146615340f7878324c956561968a39138e27bc3f68a2aab2711e423d8a330a9a078cac8c77708d142a62ad8a26a09b148c4964f71a15241341aa90609e7f3cfc7b8558fa95a1924ac6c32113230cb44c84d0788f211ec683558b93e61fb432a5397939225d44a8812b020a0e9c9cb532d8f5610ac9ca932cab1356242ae855f144156264b5855912cd561e3648d4cab0b048c27e558388ee11ec500c1370a312456500832d1229560620894dcaaff1ac470654eb88f211eca75557d817e1312abdc189146555e691c9376aaef0dc48255575879a1192ab9c3cd0d960e6c0f2846aa8530f3ca14552d8a8e1312a8ec017002a06dc0ca54afa95e0dc495b54afa95e3e441ad8f7ca95f0d641b990529a87350c838535587964d52940c18f250150e6102855b249d32962af820519494bee31383f3054d39fea578e7f2a393e0e7c1825725f53e0e793826f1e0921c67c18870895b159c256461b88ee1254a9694388c33186430d8792a937149c09583b529351d962118764aae31dec1815561aada5582ab7c32d06562932ab0d561184540268048f8b06be3f0aab6c32b065a2a8aab5c36b06c6477a702c6470c86171a6cbce051b2d55a657683291901559e3bc92c6aacb0ca463d47438e7a1d0c281474f8e921d3c281549d8d96533a7dad1db04de41b2632cfb5293a2e4420e8c64a93b101ca4e55178b5e545aab1d46b08c21e4aab0c3291555557e07e9282aabb079c3bd9264aab7552c92988c4aab30b0c693555794aa0ca45a15555827650e2a3ac7890ef61c0a2ebc5d728ea42042e5907eaaa71aa435785c6aaa310cc7ab554f97521f12aa6c7ad067552f6a5e8be29bd337a4585554789ca50e2aa2c213022a05b2566d545065a0cac566554595d60ca463f5543a4920c1aa9ec45701a2027c0fe553b8d921b541ec4c018f56300211cc2d3047154e616992dcaa6f173c95f553183824df2a94c43527e150ee240803d28755486a90826304de40a2a90d0ab04ae441a958c2c7256142fe85f86e12171547e2b98502a6e31b8487d509380a64dc2150c61f05413e367c68359209d4076849901d04c641fa849c26f04ae43da810d02104de095c87e5021a126098c81052fb84c63c5a604c477092a4bea0b9c1732a3e30224fec9fd065a) (ReplayFast.packedGroup 6 0x10a41e6897a8dd71e7468c8a171cee251a351c47b27951446117808f13a201dc2e1802b004e006c23c847b0a221c8c2b984fd09f60404091874d0eaa05940b084c5258e1f1448a842f06961a8c375895a8d471a8c8c8835122ad1a8e40983b7108626448d6929d194d14462e1802b0b66006c23d851109fa13ec08081230d6e11e423d88bd0e761a8a45ec6bf165610fa351c9d104d62402288c40313a2170c01585b3003611ec2b386a30d6e13fc080812302ca14444ad89c9137a26fc3cd83c7259a250a288c5c3005611e4288836b06a245d490f92050696204c1ee83eb107e280489a45118b8600ac23c88bd23220d2c40983dd07d620fc92f85108d47159c20189d10b8600ac23c847b0d4647d48fc89530d2a13e47f689b506ba0da48ab919108b60d224dac95b139226f44df853b26c5254e23d89d10056006c27f812302ca1c02351c9d10b8600ac00d847908f6204ca7a883f24be1a8c27f812302ca254c1a5834907ba0fac73a851126ce0edc0bd4953804616ec9b28253117a09641b59102917b45041af91ae8d4727442dd84f90d4622f41a8835d1fa6116c802933504ba3e7a45ec9d10b763f0c1b4914108b645c499a825d21951a8e4e885c3005611e41a5834907ba0fac22d851106d23fec9818fb08a23467c981911888b70f3c99d422f811e008c2dd822f237e204c41f88491086219c402929d0292116c28886a3117a13e47f0835d06d245348c18c1f253522f623d91d108f2473401591d910b21cec8a692870a991a8e23d91d108f247348df872329d615cc65391d923ba14d432489828a2311ec4e8857509fa047499d445b88f6477c9e591bf02922744015801b06d622ec8c186a31fc108be047845b045e14441b8836313a200ac00d88bd024613e40b291ae917b0dbc1b180230b762e3c7e98c1f1f3e097480245118ae6256c23b847908f62724208841d136a05ec35f8997137a113c4a989bf117a53d48f6851123f122f63cd88bc92a70314485451188ee11ec09285110a3226ea117c45b011e274403b847908f608bc4bc895b0dd6272420889b50d7e1ceca7a91fe8dd711e4a758649137a1314052890b137e26e44e382010ab6031c3d28d88845f116c04785c30b66009c2df85bb08f20d8c1ab836f1426204c41f925f045e254c375840b082a53ac0bd8983054626142ad921b260644c2509c9d1003646448ab8fed02ca0022117c08f06de0d5c1b189d108f608bc99d8901132213f44e885c3005611e423d81652322450495f834b10861afc94e873b2b12329c32491ac9323274423c919f02ca3fea480d1a902ca400a3dfc47908f645bc8b4853522c9116e04789d108f224043df91f510262124402814906c60dbc8cf845b1ff524064e8847b23f2204c424880502920d8c1b791a508b63ffa3dfc08f0aea274403b957b0f7e14d44c189bd06c60dbc05f81d1144628843d2811d19c625123dfc9d123fe204c424880502920d8c1b791a92006116e0b2933a811f009c2df847908f6424484b808f206e2404836845b12f20a8c152817b0d7e105c20a89831326254c29a85792139116e04790371202284c836847b212e11e4848907b0056006c3df8f130116264429b80af19ba3e2c0cb905f0246116ca69891493231f343e89261109212142cc95351322427266ec4792122022c4e8802b003614dc0578f8b032e1a8a3dfc08f206e24045098479212241ec16e87be942741b483d89d10056006c01e80411e263e2c66e80bf024605940b0905f08c6284a66ed07b00823e2c01e8f1308f6425c23c9091004e16fc4bc82a3054a05ec35f84151306254c29a81c321392406047903720f6009c480803d00823c4c7c582d90bd92406047903708f2424483d87bf05b624023dfd0a11c26355a047c4792122023c30b87bf10160a2417982f526ce408a3dfc4792122185c047847b212e41ec42387bf094e14d484e92bf1323175425e90a0920326444804c5d82f60a8a5d2c7ad08c9284e22d89149403497c98149ef89fe1d5c27e49e989f213124e8c5b3003627440bd9367046e279670e82571d2d27464d5832b124526ae194832d062a05ec4d549cb8c9e28424d9c7810eee1bfa488c53529d9230e3c0875c9143142429f482f87960ce41f584628e77562485489748dd7108c20f8992881f16cc2e186b7269905ee48a86eb02f615d4207467b885255e2329d2ed256d103eaca840e8a3f0e44129444b8a4e4aea0bdc9150dd6103c2ab85c30056006c23b847b032e080433d8911287a05ec0a286530696048c417873b13a226cc4e58583018e1034082844b02ee1c2c0d587eb0fe21f0c4708125025a4c8c4e989df0d92147a39dc5c300560d2c0a285b308ee11ec143957326761adc03d85b3003608dc0cb81450056048c2e1834b04021cec4dc89b513762ab42c180c7089605dc09683c90a4a513a417c1450b8616cc00d89c913c255cc99d82370d6e530a329c17b122250f4329840e8fab149c2918a112b0e2822329c145032e194c50989f50b064e5a329c2010aae194c4f289b50b06031c21187d502f2159c4f447d5825611349e894668ca708042ab817727c226e42c180c71aaa225c2b389bf118626f20bdc911287a103c0bd80c71426279449f8b2b0ca626e44c38a1082f72444a1e840f0aae05ec3298939267624ec0bb89510822))) (q (ReplayFast.packedGroup 6 0xf440bd82532486277c50e89af07ae08f41368e8c87c7032c1d080630b8616cc9a686950eae1adc34e87bf0d461f5c1e8857510b20f8c2b38a1490b3159c4a247d78806245439c8a1513aa450c40d883311022882351c06301964d3434a87570b8616cc35b869d0f7e0e8420186a307a2245442c88bd143e1f5c8a148bd8aae540c3ca88df103e450c50b485993c2540c4eb47d78aae207440d88b71066220451787958e121e7439a46a380c6032c9a686950eae170c2d986b70d3a1efc1d085bf0b761e544a0895112720f5c35193f5122a24ec213822d125d1e5603180cb269a1a543ab85c30b661adc34e87bf0742008c2dd879502f609542ba83e312ca274c4d0810522650f8e218852307c51e5629985570d461e5426b47bf8742155c9b283cd122a1ce426b87710d4625443cac523145d1dc64a2852314411ce623c847b0d7e15ac21f46a38aae540c3848d33128d1a769a685c30b661d5c35b86950742100c2ab802b08f211ec1a4834b079e0f3435f89150aea1a744ba8951144e04140bc837b1bea519a34ec69d0e12259c4a28105200e343a34ec79d1a661cd449688e31076343a26bc5c30b6616fc2dd8941142a287c3848d328197018c20185c3005611e423d857501960d241a586bf051628744b28a15293a1b2c50f84d7269a1a549738a1689af28544b28179020213e437f87952872285a145c5c300560d2c1f583dd08ee1a8c27c84d705161a7439c877108b63d141b48efa8ee311dc23c8ff506d2465a39cd11306d23eb234ec477231a0da47f4428b88ee11e47c29077210a40cc78780410116185c157828b1016211c23f44d788f6141c26b869d08f211ec1b48efd1fd63fe422d8fae8d47170c015834b07d60f7423c847b0d461ce428392191ece426c897845b23f91ce623b847924263d8c8f8908d08b6449a351c47708f21a8c39c85db06d6465c7a29113231a022c65b82b50c2e549441f473988ee11e483b908520663c3c2ec8cb7107e497c15793028d4711ec28384d706d61a7683c8f11206a4a4c25e909889af11e423d919d20ba3d1c88b918f08b7022c15a861705164a3440940cb80c611dc23d80cb09ae0f5c27c817d06d6116a0bec47708f645b42839162819715cc0318a1d0b7e16ec0be85b30b86250406584f926ca274c23b847b143e2cac48a83a3229244ec79c913d227e1a745998cb681974d343ab8a1f0d2a032a26bc47708f610c41eb836908b744f4283913e87af11dc23d90490a0e41120bec0630b8616cc0a282cf269a1a543ab86b702fa15d42918145059e0f5c1f1843188ee11ec7e085071f7d0f5e1eb83e3820a25aa1ebc47b08f2170c015834b0d7e0514167934d0eae1a54201855712d6288451781ff25721e6451542cf8056006c351417d80c6100c2ab85c3005611e423d817d06920d2ca4e86bf143e28543848d33122a10a44b2810503fe4ae43cd8a1682fb018c0be828d8aea25920bec1450056006c0cb810502460ef47dc40cb8aea159c4b28a1725ce2852031c55700c6032c0e2817d041300ac00d81232b0626ea0bec4030b8600ac23c847b02fa256c1a586bf137a0a340bc8581020211dc23d890b040210c40d587eb03aa1f0c285820923d50a36224844f02f6265a104c47708f63d7c1eb908683ab21ec2c085070a1e1dc20bec02b003611ec0be82090246256c0a2816503aa141c8248f3d1d621774a7a805907c5075623b81d5121508260be84770f7e141c822913d22c6010c372946883ab41141eb8f3a82fb11dc23d91550a0e454a065d34d00c7100c2ab85c3005616cc23c847b0d2a1d5c27c86b7139207541a4834b0d7e0fac4de870900c60e841e783cd126e24543ce820927cd018e4e4847b08f21afc4de870907ba561c4dd88f50806155c236847702fa141c28584d7059e116c82c8f0f1f0a4214819803d029e022c94986170c0224dc39c87d702de39d4470925f0f6201dc11d806301960a3222dd5871376141c23b85dd08b63d1477d814f0905116eac389bb08b624dc29189be88b750a4109890b12b60f5e05394f4859f11dc23c918d1eb241dc89191e91fd2053c01d82b5021e5104981417d88f611e435f89bd080605f48c7826b20f105f64e487090aae11ec4e3930f059e238482e8f111f1220c40a7803d08fe14fc424817d17f50b3e2d985bf08f653d416782a91e66192c15b8f64859f16cc2df847b29ea0aa415a82cf0c9644b20eac1d50b86008c2d985bb08f61adcac389bb08b6141c824916b04ea097475883d72191116e01185bb08ee41148b0827504ba3abc86383d788b6094a0eac1d5208609ac89d41d58f7e07541eb8fb904d63df21ebc0e310b20f5c81f48598bba53d4241814f05823ce23dfc47b209209ac89f46eb83e61e4a141c0430bba0a0c42c46a3838a048a2bcc6cb073115c60c383f8811f023c288c5b3003608da21bc36302910eb623383ac8863031c4dc422f96562452047c22f0806023c2e1802b0b6616fc2dd84790a221a8c2188439086e15c42bc834b12f226144c189150f7e0d4468c46a38806170c2d9847908f61a8c35b85752af613f408081c1023a06ec262862d0dd627244df89371c6a26f2375d58708061bac4c98a1f145e2544219812d041624543d38a308dd755ecac3840313a201dc45e94b3122a0edc37548bd88060e8437589150866) (q (ReplayFast.packedGroup 6 0x5ec4d0831d1431017e3d684688047018c02f828d00be008c2ba857312e9008e02f8023033602a42ba896b02fa14844b8419b8aea41344b540a9835a075401e828b011615d44b5852112e211fc7128849122a1f440578325015105f67128915082e256a02fc05f02fa008c0cd4209882a4fc448a419b8a421b6423b847b0ae628bc0cd840f09f226fc34c91d70a0e47220cdc521084626fa0bec05f00c6285c2b98567143e03ae50a80eb084626ea075ca1f040a1b640cb847b01d613fc08089d9041103ae2e18b1480bf018c2ab847908f6017c0758a17142a081435f856913ce287c3858c570f3610445618827020223649a686950e6903ae02f802308ee11ec16780eb03aa05f40cd85071e1e0dc41b78f6309f23bea0cdcf1106e20dbc7b384f91df905f601385bf08f605f42838f111eb653d41548419056605ec1518f3282fb009c2df84771eb23c3ca7a82b30552106462e8f3081d711dc23c847b07ae0684075817d033637f48f9850723d1066e23b847908f64214283908e82fb11e423d817d0a0e423c7fc837109f248620bec47708f242147fa837109f2484a075c1a10b8600ac23b847908f603ac283817d09f210c47c28fe905961774a79841506c60d241a5891507c63f320bec50708ee11ec27f817d20ee47c41b882cb00764fb20bec08b032e170c015801b08ee00f423f883f109221149308805116a129c2cc85a1033605f484682cb29e610dc20a919b02460d241e5891483374c84211869e81d711dc23d845d09f203ac90a908723d60dc46fe40eb811606840cd82050b0211ec286850f01d61e6c2118425046200f4a7a847f213620fc9909261118d08c6045847b20f237dc8fe803b0e4e08c466388010b42498426584a881d711ec075907923fa0dc401d85db100608c2075c08b0b0211b423d803d08fe20fc4229261116a129c25285990b42169424484c90d3e1ec471580ea88bb06842e1802b08f211ec2188feb1f120b2ca7a841506c60d241a589151fa20f8e35f83cd14490f5e23b847b0516022c0d6803d08fe20fc422926110ce22d425394d90b321684309861507ae12f48ea43d7840a16042ab85070a12137c6ef80e301ce06ac7ef87eb09f222648e4879b0d3d06b623b847b03590b3e2b38a20835b46f428391ba80bf017c506802300c6017c0d68917065e283a0eac47708f63d442838f52835b245450485231422389449f405f82f215fc03180230aae170c2d985bf0b7615cc0d68205059e05ec48a81d5143a287c4d08e250e121e6ca64844f0cae033c4a0888b112e2e9c43d87c31132355429f805f0be219d4361884f09250756291820502f20f8c06383d71c4a254449a879b0cae07545d343d7840a05e44d78a3512fa28fc22786570e120f5c2858e0e87c7249c71288f8859f0b3c50f841d0f4e08140bc924f0b260404446934d116e1a543ca42cf8f4e112410281790afe11dc23d83e3059e07548e2850b080f1f0c95541d583aa4aaa1f1c41d082a2722167c4770516132481c826b20d506b60bc846d08ee28b450b88f7145e1c2416784490406107414583e30fe220c498c81ab035a14fc264803901c641ac8dd80c9107e35aa1f1c41d0f3a170c2d985bf0b76238439b862d05e255644c243d78afe07843fb889d10fa2282167c70902f215fc0bd8915134e389422780cf128e04b40ff87f70fea21f4430853f0a0e4f62145c47708f211ec8e185072395018e011847708f211ec1438d4d0a32561cac186b90ef21e0409281ed03ca155403180cb070a208c40d88330516252c5128a110aea25c40ff8179193626bc0bd8d0f0ae628fa145c02308ee11ec14395872b0635343bc851903ca018c1458527059e0eb62ba892c859f560c293847708f614640fa84791a9a1e2449f81ed0f0215544a286b9024a032c1c2881b1066208c1028179193615cc12a89348517008c6a686b908ee11ec14395872b061de428c81e500c604940658385103620cc41181f508f21e240f687810aaa251c5108a0d0aea25ac2b981ff02f2095464d89a684ab05ec6878b6b0832101c4c993d313e9032e23b847b2b06561c143893913be149c4eb406387420eb2011c47b0046561cac182cf081e1d5c27f40238b8616cc06586d900464d343ab86b68047032c0e2802312ca14844b5402380c6006c0e2802b024613e406585c3004616ec1f1845902f60a2c12a834908ba05941eb905304ae433a1ebc5c300c600ac1a480230b7611640bd825501961a641eb869d8ae6287a22ec5c300560d2423b847b08ba1b94860913b1e7244f489f903f00c217cc6b585071b3911762e1802b069245240be83a913a50a2e00d81c50056048c27c85c307960ce41a58da505160fac21393a7143e1a641df9067223e0ad47a743e3838a04042018557122a0eec3d1820308ba20dc41c88190fe21fec35188bd0a421efc39c8a268197018c20185570056006c23c847b01960e841f18101038a048c34e89150fae0f3c4b8885910721fc49af86a313e21afc5124859910228b23ebc01b038a00ac091869d122a059408083a10806155c2e180230b76490c129885912ca22f43f788190fae0dda45ec47908f64d7c35189e70d7e285242cc0230b76094c1ebc3d70faf09b412b8e8c8f7f100c2ab856912d62884351c20302f206aa34ec1650b86008c2dd84590796) (ReplayFast.packedGroup 6 0x29c34a8699135a0f4414381ae814f10ac4d8879b0452089c02f8955040a064c4d187090aba109c4bb840302f251540538902850f20943f98229044a089c3d689b30af21bfc1fd89990d721b24201899f132a0f1c0979452835f064c4d1879b0ab6081444b85928327064c0d74283840a157ca3d4281867e1002056c7a10159095602085d919f5080e020820284631b1c2ff42098082038c101cab109090756102820304022b220d7c229044e1c7c200408faade555a00dc01b011e0c8c4d58922835b0b64a35419b8f061d7a0c0c79b0b2105ee3c0875e824b082c6d040cf8b9e32ec2f5936e819708441dd8d7c80c73dec7d3835f1f6d017e214857080570ef41e48aac804f10449ae40238116004200dc02b003611ec01180272b0613f408081230046009cac39599004e560cac3847708f60a1c01185c300560d2427d942b0d2a017c1d095971839017e02f847708f6009c28c80231a9a560c23c80cf0f02153409286b92b0e0a1c031894b13be289455689f10416060419983851046207464d8817135e2d9c202817a80c7017c23b847b004e14640118d4d2b0611e406785830f02153409286b9050e149c3d08939128a24dc49d844d0e1e0ccc5d7881d103e205c44d8b670cae10140bd893480bf11dc23d80270a32008c09295832b0e0a1c015801b128e28b44eb83b509f613f434a8101246e017c5178123137e50ac4f58333175e207440b8b67080a4bac48a405f804611ec013958709f6170c2d98af4804f009c51580270046017c0d781d5145e26fc031819b12d606b42c085c3005611e423d80cb0f32082435f854d13d60d2c383936513ae1b049fd4209804e008c0d781d5145e1e64065819b12d626fc211847b09f61a5403181ad0b021cec51081790e124c3c47088d91062228444c41af804e26fc0d681af0d76009c0cd80230b8616cc23d84fb09fa1a5435b810112d6341c104817b134e0c5c515420994420efc3d18203082a2dac41b8839119a1fc437686a30c0a564a0d7ca2d004f06b40cd805f0046170c2d9847b0a42009c4b884fb09fa040455686b71a0e28940d78403041106be1e392cb106a06bc1db8858835f1fbc40f8915042e05ec4d785c300564d9c0be89df026a0f2c1cb8da5265505f61d287e6804f066c02f80230b8600ac2d9801b08f211ec01384fb09fa075411b86950202256c4ba817d035e05ec48a895726ce0f4473a895d06920e9411e90dd2182435c86c90d3050640620d7c47908f6084496c83b7106e540c40c896706f61afc198896126ca0ccc4ae417d880605f2013c05f035e100c0138e25122a10540ea89c8835f06bc011847b09f61a5427e8101045e156c0bc8b27259622340ea820525ca28e2117c55b040a1e6c95c41d5804655fa0d7c05f03aa06bc3d3822e83ab008c70641af8d621a540d6805f004611e423d84fd020206bc35f8a330a9a07544a781750e0e157c9b289c913ea2784199812f0d820f941d292b5105506be102802308f2289c4de81af276e49f20eac1010d2a11e423d86bf146615344a781750e0e4d9459387eb0fe2209c4708735139227d4a2489e0835b066c02f802308f211ec4b284fb09fa1a5408089bb142e08140d686b1143e157c3cd84232572285435f89e7129e2b0c9b2833313a506b60cd896500be285c102847b004613f44dd810109f6170c2d98a1d0d6e1e846838a1502f2156c9278415083e2454a9489808337017c011847b023a13f202fc19b142e008cac281ad004655ec23d8947144213ec0ea86b1137e245451787ad042a017c21489eb0676275c1d393f483ab247c1978a2a8337008c23d84fb0d2a08c4291819b2b0a1ac4abd8951126e1dc42ac879b03aa24541db950283ab1c2434a85c30b6616fc2dd8459042a05ec02f8935080610cc2148735125e075449d4231804611ec27d86950b8616cc2df85bb1282149c50e95850d6255ec50f89bb142a15643cd870909ae05ec48a89a1042a017c201843308521cd44c089e703ab2364140947e835b251c2928a2c83371484291894a819f28343ea893e804712fc2888022815321dc23f40278806107471289148047066c01184bd123e033c01340638892113c0bd89a68047018c01183310a42148c054419b80c616040118331145614842918a35129215cc2ba856726ca28e44b78a2313b605e4226812f040a27cc4918a0f2742222a013c9a70b8616cc01385bf0b760c4418d8985122a03ae17882eb084e0a9a067c32f02f5032e3278a0c815302a4197831d02f6245449a8b2b135d02a629185210b0223e449393650ae615d42b3890d125623f448d844d0d821c2448b87a50c9e03aa031c0632b0e560c05480cb075a149c2ba896a819715d44b840a988ee35343c4847908f614640fa81ed0f021554065844d0d72560cac38573015225f40678a2d144a28fc51a89cb0afa1c24075c89d11265042067c1ff089a149c1da8a21141a28ac517857f02f2193c3848c251132033c4198255134d02a64a3894b128a24fc17f89510f421c24a0889492946222a031c69d0e46018c50e857512ca159c0758a1680c715d44b280230aae018c48a869d0662170c2d985bf0b7610744dd80a913a64d944a08105291a507c45e40a98f3a107423c847b06660e8c4f38d0f0d7e20e441a8a150fe222dc38486a306c21cd2031c91908b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c39a82af136e281434c835f139a0a8c50142af86c226da145c7f1004206a40cb895f035e0a2c1118227045e27dca1b8cc285473e0473a8122851725fc02f423d845e27f20d4c1a9035f017c0108313140d06a6114822707f2061c01081a9035e258c20b8958835f00840d4841d13f906a6010805f035e08f40d441af835e017c18989cc83530894111901b0452430c0d7802105160e941ae90d11f3206a41e9428b844a088c80d94f521c906be1148225044e0fec1fc8781226d008601081ae850f0854a094021804200640418e25051616d42e286b70452088c1519233050e059451d926d146d0a1e02f8229044608949198165295e445434c92ed050e2772151c05f062e270a146cc4d00bd0a2e114822526a90a1e11e901a80bf017c48e832d1451096e3bd941a80bf08bc02f89fc847f04dc44241af84460894713405f80be0a1c11f825b035e0c844c641af80be08941138301035e2f940f3896d08d210d451b87ed13850a1e196823e84b708941139570847f08bc489823f11fe0c8c490423f80be0894113943d29c60c04487877b03ce11a45f2843511f624a43f68906845f0ca41958920835f08a4112822729c60c043c18b5f13d9064e87091b504ba4192097cf0d055e40c2084c0bf27f9017e02f899d1351017e0c9897700be26c421a80638446089c32482e880bf04bc0c98977045e2664084806300be266c38581af12aa085421989a90f3208fc39988df11b22064413899506662d9ca2883e50202268c0ba856b039908fe11182270c5a02fc17741af847e2652097c22f133204bc0d78932847f04bc49981ff045e266402f899b050e4f820d7c3a71329064e117899900be266c0c981af1329064e11f8193132908fe1178999025e017c4cd899507b206ba117c12f12660424031805f1336171411482230b6a08941138309133e08bc1d083cd135a265435d8525047e26c435b870b0f2e22c446588b70e66096c4bb822d1c15096e084822f079a26b411f89b10f2e018c02f899b0e1626541d08229044a0c244cf86bb025e24cc29288b1119622dc399862d025a39ec2198f1f12aa02947a0423f825e24cc11482250612267c11783cd135a14940848021003208fc4bb84351206020c03d8ed0847f04bc4998229044a0c244cf822f079a26b42928995074204b4084805f133600a41118227003208b49758955024604147bd82af0fc508be114822507320e5c3bc950a825f08a4112812f26aa2662097cb2b0212018c02f899b0b8a08a41118227135a04bc4ca8333130e0ea48a49139221a40fc4d892f5086a451c15b8976835f0ccc0d7412f874226544d4805f133626b44c389b10666042403182290c0a4b048a7822d086a25da031c0630213017c4cd89950816103408489b080c7017c4cd8229004200640318955132a04bc4d88699135a240c11783cd07a2064c4cc8933010625dc199807b08663ab2117c995025e26c434c89ad00c6255434a805f133608a411185b50b8208942bc9233133210cc19989771352192c318914706d641420d7c22904460e94116903e832708b402f899b0452088c11283cd13320ccc80b8263209d04be0318109a5d62552031c995021224cc0c989b1032e00a41118019020a048c0318f81086a25dc19189a880c7089c11486950446018c9768435055625da084c19313621eac10b92c70212064c4d8899500be266c1148223044a0f2c4cc8333025e08b44bb843525da06a60b29462825f08a411182251efa405c0b282611cf1042609789ad032626c44ca869b0d2e017c4cd88f30452088c11282270202040c1ba810906c20db48208e41202e40fc21a83cb12ee08fc4cc412f8452088c4ca812f06ea0d84082836d207e0f44499412f8d2a064c4d8899500be266c0bb8197045200a4111822700322694102822f0aae156c4d1871325fa25dc09781af024606a41578062825f064c4d889a5045e155c2ad89a30e264bf44bb8205132a017c4cd81770452088c112822707a239d4a6789990d721b24199899f025e0e948868385207e208c15a945a845f064c4d889a5040a1a544ca805f133605dc1148223044a06ac3f787eb103e209c0d783d11cea533c4cc86c928a2267c4d18f010ad20dac7b841af8fd6209c3f7881f132a017c4cd8177032e00a400c8933024608bc1d083cd133204ac1998d010709064e0cb80290032064c0d789330246096a143c55f1349096e02f899b0452088c112822f079a26644ca8333020a3df412b8f94845f08a41128579133226541d38333020a3ee20d7cb2b032726b434c8994814f0fe40f1959107f5017e114822700be25542e285b5132a029c9ac83f907f626c40f181ef03e61ddc2118467045e096c0d786b703260f440828932835f08a411192b720e9064e114822700be029c9ac83f903c60fec3bb8467136208bc4aa89950846064c0d789a284b726c41178955132a108c22885c5044616d411280191b02059471286b721de41d412d8ed8845f25544ca8423045200a411180190d3226b41e88933024604149768f80814f2654114822700be25540c989a302f200a41118019080610ac21389b112ee157405389330246519c08287f111c208bc34a8063134a1e6c158945c845f064c4d18229044e017c4aa81af845e2692053c995134a10ac4d88229044e017c4aa81931346) (ReplayFast.packedGroup 6 0x13e429c412d866204b41b08491098e19fe6f894f1199e140633f80788987311c6ee4491825a0d7408083310406030c03c84c3092213cc08986a31a9e1fac361849b1a8d130e096807906c21e3c0fd84c329e254e493294d704c63652261c12d00f21fc41b0854919c10dae5298a4f0a42295a096c12d0a7109f6009945884cf1e542cf412d8406030c27c826512e6099c0968dda84cf001c10180c309f20cc4133835f0d7238dc10180c306a213e413e43518406130c061427d8efa1e2c37d80790b0e39143348b5702ca09d43ec426792e6001c6738203097e030a132c2650f1e07ec03c837f06da0d941338113000237c413e82d324ca09eca6b8ce084fb4b7413e8ce084cf0e843c581f904760e7413289730efa07ac0b6870315ed09961b587db04ca0d4410180c304ca13cc39c82670c260da42c3850126d6347c2838d1a84cf099c03c4739876e0ef41d081f90efa161c0f5836b02da4b1c59e436b86a209961d0877d03d64b1c1b583a1076e0efc3c5877d0406030c37f826509ea07e42c38c3f18e20e7411d826b0c27353c283859e8a0334441b48d3086d70dac6b2836d1a190dae1b4836b1a510d4610184f90185080e3098203022625cc03c87390fde1fca101c557040613ea132ce3706d63542101c61312e6099428083510202001c10181450e722cb407992332a6233ba280c2650c2625cc39c85571a7a376c27d835f0a010996132873900f2219455646fd8e0a094a309c2030ff61e2c39c877d0dfa00ac30947fb8c2601e413381128fe7097469e461380f2184c3f8c2630225184e29c80790e72372c65d8845116a21243ef85cf0b0a498c6ed8b2d1b5e22541b08673032e184c352420380f209bc1014501965a36ba101c7390a02044c101807904ce372a280c50106fe080c03c87390efa1e2c37e8dcb1022381a280cd45040701e43f8897306fe1fcc28082670bc6080c39c93b51999140603c85cf0e72155c2808b2d04ce376c6d787f586c230e23f9c9730aae044c28147f18e722c623f7c27900f1080e03c827d04060dfc03c873904ea34f2132c7390efa1e2c381420382021fbc1328b2d00f21ce43f88dcb1b5e173c07082030906068c0d2836106ba33c46e48ddb0f9e34f23f8c27d00f1099639c926304ca37423f7c0790202134c33f92628c27184c2af855917050d461aa83511ac91fae28387c32a12305a3edcd5106d2348239cc7390476044c3ed47e7808e048a3f1c01304a51f6e2ab87390b0e4dac25085028fb333841af8cca8faf1ce411d81128eeb01043ba81108fab33646648cd70f87141c40442858c3e0a123dfcbc3178a15645e4479d8b0a161c2488e610d3e347a3cac26119891cee33886730e76353a3b8c6a50b42496a39dcb2d1a711ce6000873384c601e2393ce211b5a19a415882f52ab51bae7038e45160a3882362c5e32a011b0e11d8b1d04d23312132c26502251b0603f802c8777084429086bb07751afe6dd85071b6d1ae6684835f19dd04b61af8d3c824b04b409246a39b7a0d746a8469f9c5a0dd46a74491892234a4686835f1a2912462488dc706ba359202bc05700b2165a0bec17d27b2218c411469d8ae61ac49a7469b88ba143a2c6c79b261e2384449858c8d2f18fc32284a88ceb01fc040816702be50540164657802a007404e808302ce4a8a318c045286106f616c81bd0c79187633985d30e5a184435288bf24be203c472461581e254c22ccc59902761462309cb850aba30ca0a3c147073d17fe1ba8fb88b8f171c02f8317124117e605f8a7e8b4b15742d24447888e4954a7645c7862a017a2e1c3fb02d501ce274811909f901be039806e89cf1c4c35887a9065e222427d8c910c7e139c1f245c18aea16fe26481ca8b77084c9a181c88b6b41d41b090408b67138406c856924e116960bc93a319d6343a2a0c179040a15022ccc51717f21b341a445918f121dec37e434d869a08da2bcc5e32a0225322b8c5f50bf11106210932287770eec22094e68037006caa245558036554a288c01b1c09143e00d8c628a1b006c4c4450b8036187204bc01b012d064600d81908a13006c3ec44d7803652c2265c01b2981132600d94168953006ca5f411580360452252c01b2859122600d94da88f7006c676447980364e3a23bc01b27c911b600d947688cf006ca43445d80364c7a224c01b191910de00d88ee8863006c93a440f803649321fdc01b249504fe00d813e805b006c01643e58036171a1d3c3a724790f8e00d8457175237343e243d795fe2ab21e3cf091e350eb6395863887530db445a87db1b150e9e16082c31eed0e8e0f886ea855f16c415743998f422b421bdc403295d0cfe10b882e867723546df432f8e261d6a192c077173d0a060c5828086371e9c9d843138f5a55d2188c5d9196d0c3e2ee8814861b0f2ca0242ff8d8a52e20d6c09503590b3e00d82f300be4da202dc57f00b50b2e2268c24856b0ec491242b3840a493a157c5b91b050a8e1d489ce85170aa46ea422f8f3649f20d7c581124906a616c8e3e80c71ff441f8cb680530474a52402180be313403180290042017c186830f122504260c4856b277500a6010805f12fe00a4010822f0212258a014c1a9004200a40bb822f13c500a601081a9032e257c0d780290446089400c828b105a238411789e313ee1c2c62b879b040a)) (q (ReplayFast.packedGroup 6 0x2254a4b812b03fe323c2d48156819b039410180c309e62cb471b80351b79018e10180c3097e077407385070406030c0318539000e13d467e406381ca0774073850700c607ac03c800d04de359437080cc83d701e410180c309e6044c12e8d4e80c701e40ee80e70a0e0394000837f197621243ef94f101ca0dfc0208079001a1df43c586fb00c638b45968dc701c252ec08741dd8002126c03c859704ba351c03c8001001a1df43c594f10df634b470a412d883a40e2073c00d0b0e2a941968c3081cb37ec072877d0f161bec0728e07001a34b403c40638dc2018a072c0790226000412e8ad4819b1cec49e407d82f250e2031c00d15590166338848a8003161c399885d0001015e0708774806b17643fa400d806a1ccc00680570f1e07eca9c93b50002499481e403583f207ac031800d12e605ac39987d70efa1e2c03c86fb00020f641c4812d04f6332a006c269006a015c0968101001a34e430a8274801b07741428035019a1f5c02b812d001a36ec3ce869f0c2a001c67e400d83ba09940728059001a01e41bc8cd0801b010ca5b883f10ce141c03e867109ba0034249858900f101f63eb807d19c101660728035109620fc02c881301cd0166427887910da214c3ef82650a0e039410d8471006a07743eb82030b0e08246948ce101c60534019810b00b2004426e84db16aa2d2498e84a30cf21e842a0420986ea14e2073c057025a04046da8615000e33da072cd4504ca077466280cd1a9e1f5c6b2947d107e212c03ec37900f100d613281dd019a1f5c0a28267006a01f46b28d4f1a8a33142ec8037090a20fc42488451096219c3e588790f86082203ec07d04da334203ec5dd008607e40f5816b090a20fc425805700c61e3c0fd826d0faa0e24a23924307d616e4932824e806b07741338487028a099406687d7025a15ec6e38d39197236ec3ec8db50d7e19c401a805928fa20fc42488451096219c3e588790926123c26e84d900fa4c7429585ef0be2031c07280e7041e1b7c267853b2671099e0ee8267050b09b412b8b4e84cf07741334275800e339a132c1dd1aa2336413a807883bb07741328539019a1f5c02b8063025a080c06181c5008e0594091800901be371c69c8dbb1b6a19c42ed8a3c83bb033402b8063025a080c0618269038a011c0b280091a7236ec6de850703ba21aa134c53904cb1f5c08080cd09fd07ce2ef828480af1f5c0f980571aca37c41b7812d1b8e34a40318203018601e40038d090096070c0048165164507ce0f9812d1b62015c6a083751a2e03c40318203018601e40038cf303864df40b28275199d07ce0f9867100ae018c096820301860dc41b98d391a1a03c46a285d900f2001c67381c326fa35440b286e1198a2c04a3e8d61108a1cb456d4209996619c4101857b0b3e184c02c931d09ba123c295807d0dbe039407380c7041e101a0f9c057019a353c71683711bc9033610180c309a613cc27a879c80af04b410180c3019a015c2798b2d1b8d015e066812d00ae371ca7885011995015e3c281f304120ffc13280cd04d20dfc01c81a1069a01e42bc8e2d1b5a3384703847501c6087c0448057275a311a1a6d4f125ba390c6d68e0705521eec722426980f21e140f9820907fe03340318203018609a4a788049276a390c684834d0b92391400084b90e4d09a63c281f304120ffc066826886a319a45ab426980f2018c2bc8d0919c201341a682691b29082613280cd00f20dfc104811304761e3c0fd877d03d611a418381728413033c314827f10d234241048ce125ba390c1548e450cd21baa104c1a10072022c7168e070b9e311c42482090fa2215a132c67f019b0dfc1b9826519e6033c6cd821f0199033e16a8232819b16142c38973019a39841bf837304ca33cc9a28def1bca19c423a80790b120d44245883f019e130c66740cf8b0a161c4b980cd1cc20dfc1b98de50ce211d403c93b51bba16b40678b251bc109962c2858712e60334730837f06e63794071867108ea01e42e68589007209946cd821f01120d443fe87f9107e1ef402b8ccf1c8637742408dee86a3080c06186110c2e37bc25b8de284cb0dfc1b98ddd06fe0dcc3148de300f217349c48843253a152466792dd1c860aa46f78669254903360968db106e63452031c2650922376c0318dc906e20dcc1bf8d3c80c709942c28587025a36bc7308dd10922376c33884750406030c03c85890b9a033435183511a7a4bdc67884c71b32087c2bb8dd9096e373c30b80631b9515de13284911bb616242c28587025a36bc7308dd10ce211d4245883f0902372a263c77d03d60b4c1f592c708790d4613284911bb601e42e685890b0a161c0968daf1cc2374433884750406030c10d8375000e33c46e58351097237642bb84c71b9d1a8e10185730185033624882651bb604b46d78203018603343ac85e50406030c3ac8dd90b5e01e42c485850b0e39846e8867108ea0dfc6e59289107e122c6cc82d307d64a3c01282a4898f220c41f40cd80f2099410180c3098e0dfc2f08dd91b9615d42c482650b0a161c0968daf1cc237442488ddb0ce211d4944883f091603346cc44c784ca12446ed8d3d06ea001c67883510bc91246132807902261fcc132812d1b5e1a1c3c581f9022608ec1ce86c5069104b6096835b06b20d5c2488d2912e63592248c2030186) (q (ReplayFast.packedGroup 6 0xb2645982a91a460c841918a55273a0a2c11a8699020a178c70041ad91ba06b40ee812f0552144c16484290c791a26215863da4d208d400a876a85930aa4691832106462954154828b24d2041402782c88a2707740d6922889172adc1ec8512835b237409781ad037a122c29ec7ad08d60f3429e81f8891704bc9d4848b05f2389a245c2a9064e04bc9d481bd11ba0c1c617845f091506f609781bd2752389a2c8c7ab27bd06f609781ad11ba115c15482f9275206f400982b508c230ba26dc105051506f631e81bd085206d45b1805b0b6e3a7226ad0650d123f6219bc7a903f10b0e32e859083bb04bc0ee87550e8a1d44154861f0c8a23742158b21003a034416188eb064d0b0e179805f08ae018c18386c30bf6094a150d3351cfd077646e82a9025e136c22b94ab09aa014c19b821703ba10a459082a101a2501c02d41dd91660a2c15488dd066e2cac6cb8699042e13542ef82c3025e136c22b844307e60cfc11683bf215a419c131846103ba40aa19bc2a909aa014ca5582c311ba115c0978337042a10a459082a1002a0074068808304a6122c617433785160c841918a55077a0aa426a8053116604bc2218d2307e6041436b8d970f5a018c3648ad92442157c19b46d794aa1d94910447785f20e7a060c477042629fc64980c0856b0334129428385060ad4447459983a61662133c01304cd1b466d386d107c915ee804857b1896428a275c2f300be115c14d83f3005a018c07f84e509d61b5a158d11f056246e2393c2f300be132a164c72705921cda3bad30908851646179805f064e196c2aa85908ebf1c741f247398ebe0b2439c922a8ebf3dd413d8e5a8eb31eac221473b88ae0a1496a47378e6e09ec738473984f63bba39bceff05924042399c46d02d51c9e723827b1dfd1bae96a849c8dbf3d243708f4a8db7071caa746c5804a04c4a3580ff00c607f436b46c38da61b3c1f246bf8a1a179235cc2f300be115c14d83f107f6016a1b5cd3f06d51a8ea8b850289db13b43f4469f85e6017c32e865b0a1a23aa312c62500c51a2e35a83e48d130d748a34681897e140a33fc6db1de20b247c746538dee1be403146139d1209ec856451f8c3e0f92155d0670556447a19dc33b25e912ee5948c31097630da26dc3f1013a2c8206ac09901a9128625084db23ce1b948ed44db8dc61ba48ef42c584260722097c12f055208cc11a92dd0bc20b12267c46308ca079c9ff44a1a316461c3709182858f15d40e642c5858a128416382c904f64792250ced7059239421a6c56701410b1e13d8f54858b0b1c1628e5904f63dca17dcdab0f890b0e2f084d4858317ec28f42bf8f521d72156c2530992103c02d4267803e135a097c267025e0afc260865304ce0afc2f7426785820b1c156812f057e0c2c01082a90936130485585d7210240ec84592bf10821ed426d86d9064e548404a804509ae007c154863d05f2099a160c2bf025e130483982b12062350c154812f008a18f4185802100d20be417d8267808a0aa446e8083042a099a097c2bf025e0b1478b8613025e0b147c1849b057e04bc1628f171a4e0aa413c8f0b097a128477881d11e2a0694691412f857e350c15f85ef057e41a415f907105520afc0978d2706160be422b827920aa09d4590849b20d60c8c1908f0d007a173c010834d20da121442087b51c3e136a15fc2c3057e133c26082c08cf309bc33ac26d1da9195e6088527162d194e1638de68bdf17bc838463198124daa314c505101104be09782ad058a3c1a30cc16702be024230ac16702be016a309c27b1c9117c604c82748bdf09ec73e42c185820afc1378f548bbb132402d45b581e200b2060c5c7018216a61fd92ae8b3f16f41a344df832a016a04fc5a10c12137c29984ae8137027c04d81ea82af055c1a445978c4a12ba2c4c7310c71161e3088e3c8b0b4b4c9dc8e608af740241ba835d22e915de07b802c8ae3063c0c5802c806300c43e04139827203fa2a4c455026a016a29dc6530b6a3e02255c4e1095514e617c805a8a5709b41378eec8a030fac969407180e201b402d433d81fa1a445fe405d8bb200f4339847101c24a2401a8361094620fc42281ff2642066440788b51a960cf4352812b0e161e5c39b8b31116e1ee402e87f689b7173c2f583230c0d1366a65813909e1133e8f284c784de41ca261c3611a95128e44a92f11855124e38a842b0ebd124609f81211741123e29387a11c6649dca4d448b88a20e441c7821b080f027402d43e38d96499a1bfc70b08224d8a037c6c90e050006000806e86f30004318434d800219d2142c0010ae109d6000865684d30004a63426780020f8a132c0012a790976000861884370004ab1401b8002006a104c00129ed080e0008b68822b000408a4091800202420fec0010d1107ee000868083f300047de41eb80024a2a0eec00116dd055e000868a82270004a4540f7800203da073c0012559039600092a0819b000499940c38002330203cc00124d5018e000879280b700040fe400d84262e840b6400780021a246814005801e0014055400180c6000403c800d1c46001c96f811304ba221a003c2030186001c25f8cfe801b00040318079197a039403b800d0406030c2c3858509a613cc27a8b2d1c6e34846de804119760334339883f1092211449e880f0fbe22d4371805b1a96) (ReplayFast.packedGroup 6 0x1a268c3827b1d7919fe8688263230d146e5c78fe120da0d748a6413f827e146a32ec09d054d03de27e80f7169518f63688062883b2f2420e8bc08a8b15145b98bd88c6f08943c086c3018518ae12b8d3a87df0fbc1a3419d80a606722f6c20b1af9165e13d826f1d01080e1f782028b231f2433641f1831207c220ec41d16e10e8e3898062845b1e0c3b041f183e20e8c0c3822c8a8b105c20a8b768a3b1754a378636819b235406644ef811213ba289c1ed0146103a277c03d11ae076220dc41316fe106c5c444ed8dc210ea275c455081e00b402d80f9073d136e2e795230c0d13263cd917a8877173c21d92be8977010477843c580560f141db83bf16890f8e09d83e2878b2ab41e483c5163d107e61f841e80f301e407b84fe892f3e3c8578b1320a1122e24b802c88d70fec016807902d9107e55683c528150ade74782b7057a520215bcf0b056e3cb2209c413083e10845ce43f5840e29b21f9c6c327ad0fc60fa81e702d907760229331115e07721f1c4e50a310e9e60784ef19090cee3d0879719590c9e20087190ebd0c8e0fd81fd09fd0c862d1855f0ab22eaa186d55f252107de3c681f70a390c2e4378c1685571e0415542fb89521bea164c3f50a8a5472161c55f172d0ac612e864a855718ac361429b96ca04145d8428b8e3e38ba116c25d0e4107760228df306f1071e2ef95170c9506d6322863f0d85063608293ea82733da43718f6c825f1eb41f1405380a60c2a072c4bb155903063c083ef073d02560a68ec880a7039415488dd01824bac04a83270cba0b0c1e6933505f6014a04ac0e505524b7497580952a9e38240c6829a81830aa404a80e511ba0304193909316564b747048045010601a49c640c18552025407288dd02724b7493280d103ce07bc181826705520bcc02f8457025e3824aa786db06f217b4595816b01824cd20b5c5ad0b721adc2814139812a499406881e703de039413382a911ba22cc179805f025e0774a12846b1b2e0a2c34c81391e6e119c3ba947282730aa493281e703ba03440f7826705e6017c22b954f06f203061e580c081cb23740b582a90272039419383cd058503960b588dd02720634975812f0f560254154830324ca0a2c69181ef03ce07d406892c707960e440da80e5020a1d1c3898597038e4ea426241c7825e0aa470485ed09d906363d5809508ae04bc15487450eaa0f8c193830324ca018c0f38391258d04e646e816b012a0aa4155813906722cac186832701e24994167804f0096382209cc8dd02d6553415588dd02d6025409782a9064e499445981b51b2e07d414583c10d3204e43bc846107360ac43788c2e827302541548327055649940f381ef02d60c0c6cb81b511ba115c09792c70722018c09c93a9046a49a402782c90852072c2b792ee82730aa41938457012a0c0c0b588dd24ca079c963839100c60e244598d9705161a6406881ef28f20aac179805f025e38242f684ed020a348c21481c7096a02ec0168139031a1a3497786b7045a184a155c8dd02d64af4154812f11ba424c0b5809524ca079c2358d9703ea22cc0da828b07821a64190877908c20e6ca1993c105550c86154812f11ba424c459816b012a49940f3846b1b2e0a2c34c830304760cec6d984c11e6d0a763618062835b1e041f7839a82d70aa409781ad012a2374595832724ca0c0c03682530b5a08d406881f5042e0a6c70485ed02d50a6e09782a903ba1eac3a2827480a7025415480531c121eb409781dd0e8a1d54475827588ae0c0c932806d0569014e11a92690b5a014c009825306050776a559093298906b604a81ad0d3e4e4418141ad8552025446e8327060649940f3806d0b22094c2d694ab035a08d470441ad85520254193830324ca01b412985ad25a20f646174095855223740d680951656085c19381dd07960ce49638779278a0be42a4809d01f2020426b41dd835a0aa446e809516560c9c13382f300be04bc04092dd03ba10a497584c914fe0aa409781c1038e1a8c5b141dd855206b404a88dd16560c9caa781dd1b2e020410b82f300be115c0978cd304ea110c3d592c704d23dac0af81650dc20e9c3a080c31b260c1c28780d101fe0a9427285b70d8909d61458b2b0552365c040832704ce085c179805f025e10ac1f5829b07e222cc26b83fb0d3211b407f83a702da13cc2308b8d0b5a13aa04ac1ad11ba077409782a9012a144c1938267055204bc6cb8083002a011402380490cfe09d421492eb05160a9445995170d320e9a13ac1b50552136c69141b586420c8c52a4095855204bc0d6809511ba085421481b525ba077424587ad258e0a7422b865b05fa09d4152429d855204bc46e81ad25ba025410a8429036a077424587ad258e115c1338083002a005c023946b054a086c32985bd0d922d72133c01d04cd06d622b81b506f1025615481ad25ba06b424d88dd03ba04bc15480950f5a1a7c14e8443067f1a74a50429d85e6017c22b829d07e6030c03182310d7e12a204ac09503ba122a04ac1ad055202543e241bda0ce40fc1b08f7e835b2374179805f025e0aa40d68b2b042e0c9c0de833f07960c3409a9479258e04543ac41bd91ba06b459581dd055206f46cb812f0c7a1a24459828b046a1a642f187388c7b07740de92288a7b034c39945138f5a55cc1f1846b0a7a0fac10a87410885)))) (q (q (ReplayFast.packedGroup 6 0x55343d680c300de4b1c25e823103c6142c5a541f382fe02bc38086ab28ea390c3c287190b8e126c0478d3503e61444ab081730e021ac43559475262a076425984bd06922d2c9dc93bf087e10920f9cd352ac205cc35886ab0b8e2fe4a838885069213cc0fa849124ca4f4c0f98425836a0ef49de41b5aac231945be8423172905fe72180af093649ec2ef817f0c4a06be25e868482ff171c0b98d35078a05fc24b8be282ff177c99e86b708ba1d0c3a7864103ed050e02994a8815f1e1421281b5093653c426f954d24de1ac4a7d83a10e32171c0298077015e050c0d7817f0b2213247098f2f04de1da2264c053179a488458584c917e905fe35886ab0df21bdc17582f11006117c213850d01d6082434f8721046205fc29c459180a6344c02992211616148c5f041af89361e140da842529e202bc26f954d0d621acc37c86f70d2a53ec1d0862d096612f412e864b16962f949dc81af102253a433680d781ae14a63fa832d062e164454b41af89361c643c281b5084a53c405784bd09662d2c9dc84df0df21ac4a7d86f704ba1acc3258be50b8e1d842f3862d2a9a49bc34a86d9074201dc34f84d7041208c40178707047614a43a48d850f7619ac33287f5035e0cb45248ab925322aca3fac32d05351eee13784db20f51d2602987690fae09bc7c58f1320f6412c02bc1a300ad14a629480d7065a0a6c2c88ad315d2215455945918a46290452587ed14b10a6e55e8a6915ba1fb456b40d78b2216043a48cad18920a6c5728bb118be2d94095842301ad1d262918b6d045e2bf22c8cc9f174608bc64b45298a520cb45548a470a462a92294cc371652148c61844dfa9f6171c0b98d3507a61a7c3fd81d90a1a1d8431382ea83b3092411840af8d621aac35986f90dee53c434a94fb0db21c642e3849b0a0a2fe4349888507a600bc0f281f508d2214c31684b303e627e421888110cda014c810901d0f963e0c0ec808b109221143e88879015e08bc2944425836a23aca7d8785084a1eb4816832316b910960da85030fe223ac0b98d350fd20f4c024833724f615d41a8c2eb084a0bc20dac35129e2126c1ec8bf907b611443c285c7036a137c1c488010b2117b621a82f089bf171c1ec83db08a20d440da849b17f2125ca78869507421e1438c80530cda01a41c78749171e3cbc7da845f08c21eec2f682eb0fea137c27e952d1695137e17585670ae6545c07582f909bd17b602992211b2e2c2c2f68be08f77171c2ba92eb0866119c6ff8b4a8e932ab43b48605186e2ca42f68c30836b177c25e8b8d0e8619240da8749033a018a24bc7bb06d50f5e7c3909506c2411a1a8c49b07b22fe41be878509fe134c93d8b5d0dea16c49da80e510e22e042bd861d06a2125a072c05301ca0f5c709876929ea19a490148598cae1f0242bcd1d06960fdc17647398c0a1ce419a48558f32193c0d74853aa0e524427984c5096e12ba26fc45108be109c26f484f8c4239fa41cc3bd076e0e94597483580924e3416984ce90670efc40846258eaa5382310d3b50bc61c021d1c7ab074512de3108624869b12dc1a6482f88660a1a412c56728e10d0e1a1839e904705541059382903b11744b441f983f20ad2212c28f087d10662128419184d205e0789444902b1eb45f2481190220c541968bfe90232aac404c31715191d463d686cb0ea1200e31386230ca52006368894c8ff753ec32947618df21d8201dc04300751fbe3f794bc83ef07dc31e429d88aa0a723fcd51b29ea464c37091948fef1e243f4465786d60cb432b47f58582524c031478f85261e3a3f9c6d327851f6e0ce84d714e91e2e24d8719011e2b34349878a8deb1bd45ae44bb865a1f6a01fc03d097500ee01d803f1df101768408d5b211641446af90af1e3201747c747f18f021ddc37d47ef8eea0cb43028a43150a123c53c47e98e321e1426b81728fb70cac56447d98b62192a3ebd1ff29ea42723e5c7cb062e0cb454e47d5a44e098c88147cb95da0c5460a47c18f820c5c1968a9a8f83304c18a8aea8f7b195c18b832d152e2a3ca4b8a448caf387c18a86568f770cb45ab479d88ba0c1a3cad47908f51e4e5ca8c808f1f09241f2478ba4fe0cb469f4785802e4cda3bece290bfa32723bacde917e51dce307851c8ed71dac1b783571f891dae8a7835d1fc51da684f94f524011d8637b825d0a191d7e2f5843a8eb343d413192008b23014c2c84751879a45da30ec05329ea09bc5c041258a4604922a0c55b0a8115161ad861c8a130084284411584260452209c4130a8918de3bc86368947010425140738ad601ca287d4e30a1d1d1e01e8854855f16f415746d780a635ea218c5c708611a3e02786d68c5733d431543ef8d1e0fba326c2d50c990cee3cf833a8e37081496d44ab8e3612aa249c7ab092504ee09d9546854b0fac2d882d30b5e48c415240cd8476033230dc61b11090e0e01b83828e731e7c3b9421b88a2086a239c4731acd1cde36a8e388e67084ca5a4719802a4cc237fcd5d1cc107ae04c809d03d506360ff818c89d7180c27545ef8cf217ba371c52b2145103e1cd9347081d0a2e145843e8db71da477142a785d61b4415346d796821582368c2eb07d60bc2362cee104f6488a35fc42f25a627ba351c2d31b451a762aa86fe8d1b03e402d462b8c5623521a6c34d05d519be012818f0cdd) (ReplayFast.packedGroup 6 0x12723ecce290939063e08b811f0a7a0b3c1238549031e11b229ec30103ce07d4068853c868710c418081f506860b3a12ec25d09391f2698294728f7b41c4a7a91c08f77022c1c141d98ec20f4c2fe81d88f4f48dc0e984fc8c6318c492440298aea00a23cdc69109f51e362ac8a6a8f170cec3cd87a51961197e32f806284bb0974742806283371dec0cd46ff8dfe4b4a0bdc77902f5051e0a383d48cbf033432f4769a6e243da2edc1a11edd174618785db0ba2483231ec7790c791d4663e8c69187a31ec42a8c6c8c7b1e043c4863c8e9f1c1412647498bbe192425e8b8c873b108c205839c86af1d241ab835b2aed0d5e8ba835721451d268ef914d06be41b23a1c7810f121e3431e468d970e30ec2088c208ac316b42db85b90ac20fca2ddc68d0b751cbe2288457063d1c8637286e91ee91bd6567855f14c91b7e3d3807c8d6f3af406d8f428d4f1a9c1b683551f751a9e7f3835322a100de02080371cc91a866eb86388d1b02e405983fb265d101e04c8406874b0e9455683b3177d1a2e05d80b507f5189639586248cd7494c95946659bf246e439791b08caf00f46a946558c22354a327c35b06e63ee2325c1190362000401646418402294a313c20f040a29022aec55d194518962ea8b6125c51876356868a8c07046423d45fb8c4e1c82280c6c304924f12275c50109d5166e09b8bf9299a094a2c8c1e7273d0f0e1e1816f273a30ba1d2c3bf074a2f3a2bdc6550e35154e82f94f5232114be27f85030ace3982054c0a90a5d150e2e785d5236914ee01b80411cc50fde1fb81948a731a9c2cd86a08a3b1b7c7a743c38a72014c2858c2f0456509c9ce83c3093a1f243ba848709fe147427085570ae6150c5818b070a762c3a2a1c5430a4e1814542807b1d8d150e5f78bdd15122fdc105864f018e301a29dcb0d16121a642ac92e7236615d457843c388fa08d482f43b183ca4d221d5c83907622c7c1d58b1a87630f0c1d88c188a73148c38045298aba2b7a28cd2832492145c28c85fb1d39148ea138c2e8a3b4964934450b80562c341df8b028a0355ac8368367214513ae82f918306e246ba26fc34903a6555226ad4d103a653fa267c78928d91096205842318cd0f5e78281a11ef10f1e27f85430a050e7659d8c610a4631621bdc35d229507ce37c81fb03e50aae2de87d88483481ca7a90a480df4b4c03741f783ee41f211ec5ad266907de904835f22b107ce390865282274e0406bc38b07da016a037c37b0a7501ae3b5907080af3c348208f8120d2015c8374067837e06dc02d40658e2648ba017c113005e0114041806f03ee1eb45f2827d005e011404181f700de1eb40358067110a1e140329315258e078c25f84b50aa62d2a032c02f097e08f40178045010607dc089806f0f5a2f9403584b5097e07cc3a88067110a0aa4032878504821a541d085c716961ac435986ab27721e74336881101ae4074810860f0a521472120c681005d07de03781f703e6213a0fbc113005e011404180bf04fa00bc25a84c1097e044c05f806f03e607dc11ed4f10a0507de10c802f008a020c0358067110a01943c28719014a090402d83d30d960e7c2c281f682930dbc0a441f783ee0ba41fb894d032a1fc42a641f787da347417f843e83e700bc022933e83bb1e2415540c38b5a4e12037c0c307b200bc022808300ce01a403781dd03e6119426787790f8237b44198657204d07762288719005e07747ab87c480df00bc02285c701860f641e287e90f121e2c03740c38936044c01780450106030c11e80bf04fa12fc25a8bf903ee0a862c284fc83ef00bc022808304fa1e14301877908d2078c0fb423d805e0114041806500d2126c08982d905be0c045fc88590cd9030e1ed80c283ef01ac5fc8b4b09fa154c2c287810c0507ce16f8e7e822700bc02287190f0a1f6a07ac0f50d19030e0178045010601a403387f7073900be06181f30f5a07cc01780470e321e143ed8be50fcd030e0f98451005e011c2e387190f0a1f6c9a880830fce019c03282152aa22f94219811300b60f643bc877b09d6099c34780c283e708f4017804702e61fa43c4869f0f160f6c1e2806e81cb095c7d040c3aa560fdc17340af90061432037c47d276a2f8a02ec43303a100be057805d0c424c54017954d0f5a030c73f402f80ba02bc38094750c421b6403787850b8e05cc04795611a6a1fa41758801005e0a4c28685e7077a1354072817f9fae418c1ae914481cb19a413784db20ad0176057805d29e205fc072849729790396a78849b00ee2fe499e81f319b603920f9c0530fde365a0bfc05d29e201bc05785c702e634d41e282f105d62f8c149849709362fe499e80e50d6a1d04244874d03ed0396a7886b70b5a0a8202ec06f015e1e1424d807703e6017496e93b5268220d43e0883308fa21645fc87bc80bb017424b80e50dea15ea072c4ff09a6039202ec5030aae014c99e8bf9069205fc1788403096210944388b810c3a0f1c02e83d7099300f459a4425955a1094248ca9f065a306a212c0530ff22f8a0bfcd9702860efc0bf41f389fe01bc05795611a6a0f1456681f3084a4ed424b847c884b0bc4175850102fd07ceab080af0f0a1c642e3849b267a2fe41a4817f00921fa43c4869282ff2f8c5c0826f2a3501be05787850b8e126c0bf8701262a51d435986ab03e6)) (q (ReplayFast.packedGroup 6 0x130408980a70922030409e86ab0bbe171c173861f055a112c9b0877f185e01fc0f58e7f29d24d9425984bd054104f62ef94730186230409e824f1cfd030606084918226029c16b94f105c6177c549816f092219bc277850b0b8e190c28644ef878a1f249ad81b523023f247a186b722225584047810509dd142e2dc843104924e42248c1130bbe08dc00994f1014e171c28592c90a221a1c09e8173174a1244743450b81862e940b940dd840e0372280d05504de461a278ced509d7098487544e7a50a09b413d80db1e2d0fa60bb83e887832aa42908aa48227191c08984bd11e1044e2738113014e534c32386430552171c1e0817283d707ac23644e7814e1c02234c26f04f63972225c4a90e050f0625e84fb078224c428081d2878348cc1f98aad083e1fe4275405780ae1ef4a7a827323010ec6044808b22510e9e1e0844a80bb02fc02e430f8b8e1e720c2c77703090aee15d854480db01b418743a388a20e8a1abc42b180108a611485b4855b089c28f4243844a0ab2101c361048507f62d883a683f715b427341cf8a4a38420cdd4890cfd06163c1820282f713040e78451097a171c27d818f030a18fc32287ab02f6066c1d1846903fa0ec42784185805e044c25e85032a66063c0c2862d03f6014c0a18d231b2e1dd41968a8519aa2a2a0fdc3c300a6142c13e89e503f60d5a0e7c02f0226154a0c2c113005e073c367821526ee1dec24e84bd246a061493287da8d9f00bc2a9c3db0785073e6b184bd03a1044e260811305ae030601780c08227044c1734185a812073c0c28b2089d713ac2a946a78a262ecc5dc855917590ec61d883e48cdf1194aae84628997296c1968b748243132c02d41198242046401645138a26157c2ad8ca88a73229c29c450b955a142c5818bc50e722f1a313c20b0c4d04f62dc86cf0279197622e92648b5301fc28440b9842619749a580b90b51197610985bb26965254325c0810d81184e3bc87428ba300bc61745b782460094207420f841e4b0a2d2c6a71e6915de07a834487db2e54ab4424b849611ea187c2f904990a1e1f6843e847f005c0fdcbfd0b72307a06ac5d1061e420c2e6907e814f029c06a864b005e05941e8874881ab07ec3c887830f12029c2e385b70c9208fc920864b29e200bc0b2816700fe02049cc84bd098212cc2df93b309fa0354173843f0b0a4e04337840101f600b206ac5c70be203542bb423f8c8e07ec05385c708ba16940b284bd2602192a11dc4bd02ca140a117c5c7005a17c40f841fb814e171c2db86490c5a0e8425e84c10c26192c34a87490df200bc0b3807f010208fc1e883cf0b7e19740fd86530a221c1c11884fd04760934269847b104a55841438751053608bc3c9465d88ae05ca325d27b0c27029c301c165005d17d622983448b6f126c05345a5805e029a2aec0ef036914ae34c87ca8a2b13ec0c784f089b31034211834314c50e76773826122090c660dc864a84b70c0412d830280bb15d402e429b94ca0cb45cd428786520cac1438ae10b4a2bb2143c329065629ba0d7c3191816149c588418fa5f2140a0bec52b0c25029e05382e10183389c2e386470c8618c424e40a78982030405383cb1c4a127492484bd0c8e192471395330d09029e0c786430c8e192401080c1035e0c4c3d68be508d207940f384bd093a0bec3d384870c621aac30d879d1022389c16b80a7050e05f472a839d04c209ec875417d8686297414d8a6102fa299a143d36d0f96108c1a181f394ba0c5c53741af831e191c32481ae83e30b3c180418faa6603040c783130fe9063e1ec802103e205040c7928283e30f64a9982e7097a190c32480c1050e07c45f282150ef607cca3c81e883e30f6413e8515093a386427d85fd03e10a1e324828709b2145613e80c31c31136601084d91c4d10962128bb9081a2e4a289c55d195d136624e84fb09b24daa1a1c32d0685138e131827b1d3d136628a818e869b2ba45598987157d0d0e18a8b7a84bb0cb418a8c1084334b5418341f3839e4c9c32e41f18b72398426c40c181820b5c713849d0182187c11386470c6107a609086028183130406040ef80964df400480ef07f107663be84310b723272076d257262e03b41cf418fa692138c28840c182e6063c2e380c108ae0f6c29e869f03b103060608113aa6649ea07bce31068503063758649031e0b9c0f483db0b8e030421683d30d9653ec24e8da90ec21aac37c85b70bea07c42ba81f3174201cca32839e818319240c782e707a610fc0c781e90dd60f6ca7d85c704321b2c29e805105ce03dc0fa80c104ba12f437c850281ef0b9c36587e90226016c38f81410a260d3407b46eb83d201440c783d307b61f6434f82490682499409d86ea83d3063c17386490b8e0f6c0f48e268fd307b41f6839e8a7b1a7c18141e983d2046409083410fb107a6a4f843f0fb253ec34f926503b207bc3f4418f831e1fbc32485c70bc24f1c0f4823700261fdc182853d02e51fde1e781ae8fdf0b9c0c786490b8e1fbc1e787f5a722389a3f7d3c7260e07a43d783d5026a4bcc21f87ef0a7a0304200838d04b91fbe1ea838908021e0c93287d88fd31fc4200418f8b8e045c08f818f068254cc24e87db9c52389a1a0c69f053b0b3c932418f8c921ebc08e815d02c60f54a9982e7087e063c3ec80c10c8e190c14e83412906) (q (ReplayFast.packedGroup 6 0x16da162c02f09ce02fc2ae8688827703b49cd870081db09441ed813b04a20f6c36580bf01d904ee128802f05aa02fc98b813b0efa1272128c25105aa0b7c0258117058a0d249bf834107820a721a4c25105c60b7c9cd804b294e045c30182d503e205cc40887cb1c4a1f04163c69909c50b16128804b022e0b541e582c503e205ca162c2510532058c0ae80910b8e1c14236425185aa0b7c02582c701e21a3c33385b106920fec16283ff0f061e5412842c5858a4bfa1fdc2c701e20b7c16a868f0cce16c41a482c5278a1e0497f83fe858f4e6c38082c505be534c9cd82d505c64bfc2c883f902e62b3493284a1017e106c0da42c5816e171c03f846c8533115c2288172846319948c591850e564622049c231260e17e404942318b8e020403f823104261702033c2130b8e020403f815f00ce16fa118c0bf0125060e10985c7058a525432593068127167c05940458426171c0e681d1260e024c0c180450d8102ce0b7849b042605b409985c701020fec098870128ea50a4163801b016611eca78874f05d608c414c850c858f1c04224821302da0b1c595859708790b1e109816d03da0b1a21ecba10eae10f2224c213023a16640b685c70891167e1e88d348b330f442cc842d1a691666109811d030e0b1a23cc5c708f1165e2e3868a8b174a940458d6e87af1764352438d87ae406a0fdc1fb291d055e3bc838d02ad160625d8ae48ac3507446d45558d12154e13c82771da907e698a947503f1145e31e85168a9307d40b642238446414c137917c8a8b05949eb4223a2fa088c13c91488447088c292c0a72781088e8be822304f63aea28fc6190e31088e8be802f00fe180c7e3816702be014c024917f044637142e5866904c6433ca6b915f008232ec6ab884322ce4a74132802d00f2014c17c954b221d138e2718d788a2b1eac69a45138e1610446524511808200f4781450b81421312278c64f245a3f6a277cdd31c52386a245c3350a4e4b3a09fc693027e122a273c7791185139600d82f0887310e4a0144d58076121223ad51b0dd21b948564083808e11d404144a59c3e2baa23ac15b022901662d885ad16b100fe23a8058807700ec01f44918f521a5c31f869c845b1dec116445588521352229c3611a910fce1c883f2873b22e41ce444b89e209ec1318e90888b10cc17844438a6a111a20fc08b22551076351844488371dec3c1875c88331db43764397872e1fcc9eb42fb8bca0bea209c611070508ee11d866920151006112807500590fde1b091e687e717dc03143b190420ec490685d324150ec62e583b087831dec9ba43b18b9a483a1cecd7f1dd50e0e2e98b78831f104c0c7437b8d62529a187c37b20d1063e0c7841c860b0b84a11406b8ed63e3403542e7814e0baa16ec5d90b150b6e8f2901106e648aa07ac3fb08da05b204ec4550a9203d404e42c3970209e413781bc8563165c36d409d813a0fda156d21d1dd90a9e368859f054d0aae1688f16850b0a14852825722090a16137826320490a0621593f08477429c806835d22f1086e0ff864084132b1c5648559159d07ee1618c7883ef0e7413d82631d3104fe01284e5027d071e5fc8598831f106420d41578bea055a0bdc02f02ca547a000c00102f61ac4000817b00361cbc37b86f90bbe0ac20bdc17b0476006c000817b079e127492481f682f700040bd8b470d920bfc2e384bd03f614520bdc01b097a12cca5582ab00021fc40bd902d0f5a34d20bdc18f0a0614549df87e704fa3862090c73b060d0006000801b1a69044e36982088003006c0bd80010eaa071a000c17b00020f2c6d9927b02ca1fd2000c17b08c211442e3802f07b249ec00092eb0e8a09f424e82850c7e19146048e188003006c0bd927b097a0f64017846108be36cc22885c7295612742598113248e06cc00084990282048439b41139a1604041ec827d091a12640c786d5033a110c9dc846108a2018c10d8185005e0a040a180530996044c2898b5b0a4e07fc5f893eb17cd0a0636280530f7e1a9c37186991a0a168a0bdc01b02f60a049f881c68503006c0bd84510b8e00bc24e81c70e7a18fc3d582850c3905ee25e801b02f60f2c9f894ab0dfa140c0b281f7a782389a089c0d509ce07dc0898f3f07620e0a0d6c6b9053904f61e08aac82273a0c774835f1d69015e2be85810b06320a00dc649035a015c09e802f00fe029c98a947505c239fc595808105ca0b6c2e384b3094a05cc00d829d087e0a0408942a184de46da0d6c057027a00bc03f80a705c239fc31582a101020b9416d85c70c86191c25984bd094a06b4216801b049600320d6c02f05b60b942e384a50c6e1ebc21f81ad0d0a045c23682cf250106b632f81ad29d10a8609e8057005e020403f80a705ca0b6c1708427005e085c963877b0b8e39fc25984a502da092c08b847a84974f0c2b094e8827b029c02b82e1185d044e229830504a607bc0f381f50b721004921816c818301fc2e140578c92015a05cc5550952082202bc0c1027a1244053811300ae177c2e3811d022e047c32180b90d56143422e824b0d3502e6a6985df28e6230434183f311b6107c0da850080af030408980a702de020403f94d3027a12442ef82a90b8e02e432187490d561434225845d27de11ec0da81310a0205b40f3830f24ca092416e8347097a015c13c806a827b) (ReplayFast.packedGroup 6 0xfc80c95210cda34ac80f8d2f0c0619a47bc901d022300e42f585cb0902354c21d884309ce182c30686e70dc21b7494e8899252a18e201fc26304f202ac029803f21c219a4088953921610446308865721a500fe05594f104c6126ca9c93b50b92044410f81a7033243ec87a90f10cd218443b484710bd6181c451925f0ffa00fc620867321e60f7496990c4834f4ed42e4803d0112098c0298485107e212492f87d12a1e0c541968c2d0512442c880859d09d9044685990bd216a42fc076c6690ebd02ae7138053070603b401e81a70156098c0888db3073a19a42408d57107e195474a880f1d160b4c9ce9427046a4c9472f84e3054a0f742298e8c822302ac1318383034e03b401e8053089604441ce86690902355c4218e95253a18e439881f68223389c0558279094502ae0d380ed0706389c74d825f1d0e09dc0558525262102ae2258e9b007a02940298481107e212440387df0fa202ac271939b29de39bc73680170a6e000c005800f062a0cb4088865706b2167475b824506fa49ba055c48110864a7442288b510921f4441f8807007a014c224843d2562496c1ad8e6f065a0c5c2ce8eb7152602ac2d8800b24860df412242779c4e069c74d80ed070636cc1ce8481107e497c40786331d4e0b4c9ce9427046a49a42d782a5002a34dc1ff41a7870603b401e80531c4e09dc13d80db04c23a1c20984e3284e069c6d982d3220e42ec59f8480834f09ec13080db034e3e84029844b03421444883884d090114460539426882709ec1308e27070603b406d82771d0e069c7d080530826112c21e8525220d10f61b9872d0879104e01e8db3220e120441f8849101e1f44a878cb5217643f4169932507ba0fac22990cc834f00f40299533273a441c24088490fa2543c0018cb5217643f4169844b034e07de25881f681db03b41c1d30d1db6098c74940ed9c4e03b4209844b0706144472b81c31cdd144671382631c96070c72f44139c4e104c13193a91c95104e71393a91cad0e0e07680531c4e0e0c72b9345009a0e74a7784e3019e1cb42098ea6870703b40298e270b9e098c65d8e4b10864d1494e80cf073a16ac74540ed80a6389c989827b04c24d1402693a921d6441c93494ef019e138c85d872d0c2203b41c18fa089cf068c08544d985a2496a251c5251d0d106e02c823687f33f741f3cfe32a6e0fe477b8fe307ce3f94334805308361754421929d2a96033c7d543f99fc60f9c7f2866907f2399420d804909363f7c2f58fe10baa120442087b50c0e53bc37082d68837106c7c044518baa549c462441b84de3f8a1fcc27b1fc50f9e0008fc904d63e042f0801b07ce21fc73243e7800209dc7e4434f86c60d3c1b28f7c870f0a3c1fc81ef0ac10c3618684008703022c3db435588162aea17bc05307010b865cd832914dd0b761aa94fc8297052c64c4221838e1bfa101c66705d907860e3852e83334ea47ae920b03c23b74301802f1fe2051401c8199276a16b4a78920f05c24cd48ae837d197d078613d920a8333098c87c40558a321df2019c5d30ce600cc16e9289127a1ca4392883f109221043ef805481931484a3d4087808211bc33980e1083612043a993870e521c9441f884503fe066440788b50986114ca7e812b27d21af4415882d1052207c0f0889f070e021c3058202811b184494e863480ab128c01a81ff101e114c0bb84c30ce60384110804108de23a406483e70c221ff402a84510bd20b2a02ac055011a1ec2064c6bd089a04ac0708221008211bc415882d1052207c46681e1113e2be471980c90bd2198430582f70cb11236168860f0116496ca06853688af0b4422441a588ae06940d18f5488af176c8f043c5807200cc0208e5287330f1422b8317152e0e645474457956a0e6457243c584ba0c5419683c488a335544698e3288931cb42e98770887b106c2d0838285bb0b74615441b8ba61a949bc848087bf0f7c2c344199ce23ae477784a31db90ffe7378eb708a63bb21fdc49509390f161cc8c02849b1d9c20c41fd8b7a07f20abc78902ad08962158ce88437081410d41858f0e0612108c2530b7208942d6865d0499083e108820e8783089431840f981f2215a0fec5c503f90eae113878e869315bc05f882e8643159437643199c8e39341b08e5a86271234114410b8072121442487df02160ae2171c0390a6e0684085c00f02150b8602c93b485af404c1708e7305ae09bc7c842e184f6404a16bd2dd1fe6014c80985cf05ae405433482e10a220b7c16a8fe71f6e0c64aa542e1a0260b5c80a86690b9e014c242954910861844307929d1f6e3ff431c82d31fce1cc4258900e85af404c2e7805305ae0b841718fb71fce3c0c04482b9034e0c4a18cc8ab24be497413182f329ae3e92189c4bd201d0b1ea8a90a4858b07442654241a016090212dc78d14e509461908ca08467157c2944231816a00b20e1c0ed046503be14c804b06321272076c25127360b8c16f80ed01de070c3b1825b07a60eac11883ec84b73d5c40a83d881df199c07685ad04a200bc9cd82d505c60b7c13e82530896529c077855d04b61f2c26c881081db0944017939b05aa0b8c16f80ed06260b1412d94a710221f0416387ca858b02fc12886670b5a09f498b80f3005e04ee28c8e1881db09449cd82d505c60b7c02580ed02760f1416280bf24ae))))) (q (q (q (ReplayFast.packedGroup 6 0x183c2399199224a1cb4a9c91c080c30a64117404585324834ab0817306c20dcc27f915b23824b4c0e980fd059e035a008c03b01560234301803f093600447d082d71fee40145e585f300c2390c80880451dfe120441f88451086497c4258807116a4a7431987c31f664004a9c8fe308ae4ac41ad83171f8a09141be81d2808b0a6401f80ab011a180c0088bcb005e401424d8ff71c8640440248fa10be6087401d82d7004611bc2e3851f2752033c7f18fb300fe184415d802d1f8a03f4800867110a21f0a008c0110156023401d86030d010046055803b0022008e2e493b501a9004601d80ab011a180c28180ab011a0114020847f08de00ec0178603007e126c02981450962025cab081e11b1a02640858103002245841b092168023212401195390021025e055808d008a12c496e8e43008211fc41f884b109211bc01d8603007e126c029802f028a0f2c04b80df0906028416d80e500463dd41b98f5480471f443ef82e321d6473c10e80610045039690b8f61242212348e340a1a76a16c4020846f2a72109c1a38d8d0132004490b803522c10266866836122110046424883f043a018400887b9083d025e14c80ab005e023496e9529165601fc9da85b1009200ec301803f0936171c01685f103e220443e087cb0d322d748848629242d0116020847f10921f44055802f00a605147c184e7050a014c25884bd204254846ab832d196900ee055802f011a180c01f8053028a53c480e80010bae2f2c020803b090a0cb442487d1008a3e0c2738cb501d9011614c808d015653c480e802f007e180c5e580010bae01042428843253a011401d832b065a5484040807f00a6171c28f84b5005a40846538723097e2094104828480770284022808d015653c401780012a42020403f901d02be059c30180530b8e00ec6a981730c12183c8108265005a20942574045811a02aca78802f0002548480e8603007e014c022809901ca3e0c222803b05e2025c6ab8427022208d2072c0990143023405594f10002548480e8053096a1dcc810409985320234055802f008a54a459583cb29e200042eb95210936020403f803f0cda407430180530b8e0cb404b851f005a0f8c04c82e9084e10cc25f8285096a209409e92bf20421a9c1a688430c1e096c94e82330c75026619682d9027a01ac25f87a6812f0234055804529e200042eb901d0c0600fc0298f8300760b9c26a88490fa232d40019021012e02842b38284808b02ac0178b2b011a0f2ca7880012a4200fc80e86950c060e84029819d14ea365c1838303013201147c1803b090221243e880e5065a000c65a8111812e03b681084b1050903960298bcd17b6113435e858301c9011659580810f8a12fc02292eb2a2e06a2072d52100a600ec6a9860b0c1a356419040978aae0b1c0d180e4811b02ac73f803f1c86023469291b4811b39fc0558e4329e20ec496e808d007e014c017809704be43dc7939109007a121441f88491086497c3e8929d01da0b4c85d8c2d062a543a076d0eb29a60d9cab692b0812f39fc0558e4329e20ec496e808d007e014c017919321be3d2c8db803d090a20fc421925f253a18cc88d82d30336534c39692b1172a329c3b184b1234102360558e7f007e014c01785c7028a4d140e1808d04be464c7eb91b50a86010406792dd22360b7c17a819b00fe1144a7891a1236e025c1b9953e811b00fc05590df21fe39fc0e18fa121ee01049a2910721be014c25a90fd1aae0cb418b94f108a2442438090bb0dca0b54544403f80a609e4131803f011a39fc78e81a701d902360888263007e09bc0468f050cd2130481441118156098c01f826f011a3c143018f7900a6407402084b52042355c0009028811b02ac301849b04c6023401f81a729e204447958f291e463bcc79086e10cd217ac02084da82230a640d380ab29e20ec4301849b04c60234017851f2752033c0c1811121f243c43b48f9b21f643942f5872d06e614e4303418384c619a4302910b21da3e8c1b9956116562ab2088c3b10092126c01781450222037c0c1910b21da3e8c1b984828307014c0c183f905ae3e747c986e10e5a17ac30888ad0c0d060e0208d57096a195485b4111805e171c360408d807e098c02980ab0cda069c088860329e24b743ea8f2522023e7c3ac82d505be4a2433490b921d2023442141118cda069c01f826304f2014c78e80eda1c2070c3348f9721a601046a98611019e42c201fc199007e0294131826f0156126c0178145043e060c1c694f126ae04440d08f9b05ae3e8c7ce86e101d9044602990e521da35cc8738d7707f219a4088421f8332098c13c80ab093600bc0b28e7f21c2435486d939b0cd2172c2f590e30dc2181c45488470902434a0c1c21f033200fc052826304f202ac017818329a64384334807f05c207de109850883070a64055827904de098c052803f0332087c0fb802f25ba0bb42f8818304ee0d0c147823484ef29bc195860505362cac538423586520cb45cd8b87172254a41e58b2b176e2e2c4c38bb483ef014c017901905e2059c0fb421f833200fc052826304de02ac029802f028a011c0248f79071a175c085901c8333069c0cc41f78b52132a0d3ce43015500fe055803f034e012418241a7807e0666137826304f2000480c403f8806098c13782790156126c029802f028a) (ReplayFast.packedGroup 6 0x45c206cc0ad1b2e0efc029832d150a18143cf8d35033a0514105852701b229e40d68a8b031e1eac26581050de62a0436a806307461c545418b3714f506b602980ad065a2a146cb83bf0c0a063634c848a815b014c69a819d025e02b45f981cf085610a45e38bf509960efc34c879703a611840d683cb1616063408281ff17d233e4953953b17c106b69108053015a074c69a812f039e0f6453a845f17e62f1c1df8429099610ac5fa819d0dde14845f082e318a2047c08b82cf0359074e69a812f00a602b45f981cf178e0efc21484cb08562fd40ce8bed0dde1dd429083c317c229d413182e2839f34d4097805317e6073c5e681d329a653847ab8bf50506132a0e9cd35025e014c0568bf3039e2f341d9819d040e2fd40e9867b09960a0c9b982bb14ea1ddc92483fd03de0c1a141c05317da08143d08b0b1bd20a0a15dc05317da4dcc5e387790dde4e642908be083a70cc4029820717ea34d40978bf3039e2f341d98bed05764dcc5e381d30ef21a649858be1228649cc43942bb9a6a04bc0e783d8840f02b40e78d35025e0a041ec41cf9a6a04bc02980ad17e62f1c1df8023039e534ca708f57005e2fd426584230d11073e0298bc717da0f2c1c48de9265a19ec5fa86ef099502b669a8053015a132c0c7812f17e62f4c5fa879705760e8454382ef178e10344c38bcd07962c2c03d8207039e2f840a08bed074e155c2ac8be903124fe2177c18f00a62fd40978d6c8577014c5e980ad0996063c5fa8d35025e2fcc5e38987179a1a641df85c7033a29d4543947905de020c291942e8107020c15d42ef9a6a085423181c102620f0a056cd35025e014c53a8d9717a60bbc585821717da0c6c18280ac8637014c543898f131634d40978d9707420efc96393f70a2a2fd2182cd35042e0674029852117c2098c17ac2e318a2047c08b93910a1d0b8e09b849b11da02041f1850e84c74af424d82e2815b34d410b8053150e08044c7898b025e365c5f687a10b2a223c40f88cd015a4b1c28a8bf50dde15ea056cd35025e365c02983cb02862f34056826329bd0bbe0298a871a6a04bc6cb83c900f605146cb805317da1dd43d08d7119c50b8e36a939885b71bdc11a86a90d5e1172127c24f004504be09783cd165600bc165d391004504be0978b2b0ba10b1e3398361127904be595802f00460b1c165812f27210b2e595802f284e50f42bc957327210b1e595802f0fb109de13b8e5d04ae397a01fc469007d0a8e39f874b00c50a1600d82ee83d7085c09a87b2837b014c0f54131805e085c96387ab16560aec09880c3266a008a098c2bb005e085c963877b1656534c1428131084e06f41f5854924c904c601782bb165604c415181bda5ba06f2098c02f042e0aec0984285805e0a1401794d314ea109c10b82a302630d14098816c85770a14017425384a6008a151d4d307e20a8a15ad3b5047a008a151c2c3053601a4011429b85a60a661088022837b06f402983a4850b04d410b816c812b053c04a427784da09847bc422f880609cc70b832d065608ba139cd3502e60a3c17442698c46018a12fc75704be4aa4215831f0eae4aa41f587a70d6a1a1c12d8431072a08d212fc42f129e1afa12dc2f300be11720aec68b02d9015e0ae81148067015c019408780ae021a12cc0570595091602b94e48487015c44c42358e9a1d0403142318452103a090d36b0241039617c80e480e301c4129418f88724bac69a41538b8e08c2095c4ab0c2503663d08a430a4e082c09583b50d7a063c06c888f28f6155c11a8a8b25d6132c53b810502a6361c3f086951036124c6c89088846b51ec2ab837d0e3615642658a8314ee11544c38a7a81b31e84293820b01b1063e53e87a10a4e082c06c888f063503661518a768063014c01840578afe15f42c18c870ace015c12184fc80af19f40c7823509f213dc2a6854f0f0207b406c8056831f12c411a84f700ae4a0c2c1857f0afa310c6438a0b29a212ac6298259031e15f42c184b1046a13dc02b857f190e534462984ab14164a0c62184950a1a18741224259846a160c2be86b30d6a09166148c89130e322a121c4e100ad08d62c1857f0afa2d34643423390be21ec268876f0a7d03069d78716803b004c00e80c08237544417540618b8e046c0ad8060845f29941aa8aa2843f029c178421d8d3246da104c249299507e682d905d0a6a41820dec1bd03f20b5c1ae822283f30d7c2ff41eb81b6239a0f0c38907dd06a638a922e834f35a412c8273220d066e14c861480cf0a64033409b8532026a0ccc299080d063e14c851683070a640fc415f85320fca057c299015d056614c8576827b0a640f54079853201e2096c299096d044614c846a82170a64191410385320ad2076c2990ca501c614c807081cb0a6412140078532001a06bc29906f1035614c85f0819f0a64134409185320242055c2991149018e14c806280b70a6402d40a18abe08144f992cd1c7502661ac835b05ad025e0ff8bd4811b0474a8240618532084c2ee40458abe04b201fc1591cdd00ee0da8387031d008e00880ab005e02343ac803f0c063fbc01d920d203a4b74024802302ce0114595952900c2204429587c080c300bc03f83cb276a216c2d885af093647bc87b85f3043a11c496e804900a60bcca1e834722b619cc3f591fb00c2009427484af23ee)) (q (ReplayFast.packedGroup 6 0x1764020803325ba4ed418d91d3055216c424d92e102961ca4392808722420884a878c41185a1d1caa5914f07c203140cf8651058e130c12c8034810f0fe401991d3230e00048f291c10bb21a546f5827f010e453c07e81c716b9052e9448843253a329c053c4b1239d00ae015806b84d641c2015c3f90066474c8e083f904aa453c07e869107421a5402091db0942053c054400fa3820c6c01583f9001e029a015d1c1063600f41d0806b0d2a476c38084a1090a13d4422802b23a621e424d931d238d038e1d0869509424dec16e40a7a3ca014c8e0928910864a74422887910921f4441f926104aa453c01991d3063600f41d086950962473c307808b1aae4f7465384a70e4a14cca108e6123b61284282814f0a59003e1b6806b01c6003c02980a5014e0ae2071c0a5270e029e25e81a48067038c0198ed50296029c8c3414ba3820c6c00091e523b6126c24091c7107e219c0fb40a780d6470494488450082038c33883a880d717648e04033a382038c0a59187000247948e08033229e004c2754011898247942ea801123ce0c4c94f80a68023014c191831f20e253d400b806b002219e48c3868700ae0b241478a1a8647070c838826b0cf20c863019186863f193405f8af286373d540e183f90bb24a24421929d0627014c25f84b5098247848e7952f23c9029e4099289014e41c2186c373236d0a96152925086171cc435043058cd630b217ac05329e90bbe9e794610999075e0eb834f01560dbc1ac903e854f1a1c354841c850f0a9c17582952a81016e02d8175050e0e7a171c481119e393a166cc5523690b261c494e8810f0d8404342c598424f2461a420384060ba215dca5915d2149c57742ab8a66142a146c4352ac1051e96981468507155c112424b80a6562a11ac235087d08fe19d878b19560cb4573421b8436189c1fa406180fe0204030410d8fbe043211ed3b503b608f2059c11d0165086635887a9067e222400084908127047404941e983d253a20e5c2b525ba00bc9da821707960ce40f585b108c603c49d241c18602133c18141b98ce60d6c39683d68027106c009823e812f0ed404b41718432169202fc2f300be122411a416d82e205b403f809a836304742dd415d801a015a077c11d0426171c0ae400d817e15d400680ef042604740e581ef00ce1cca006c11d0aea0032077c11d26b5035e9d5824a816b02d40dc81b1023a035c0e0802101dd0326290949926a6032200ec5c7003900a6219802884d309a416b83f906b63f12134c269229e0dcc111426986b20fda131c2e903820baa125cc230812308205cc7a90171074e0e983ae834702940d142278d8e1c0a10cc19d09e107f636681fc840f004480e420584be23020d3c1650495064e0d3819283d304d41cb40af844e02ba09ec227027906565f2877b2aa2337c0f4805c823307d40f3811507e103ae13e80150625029e0e183f880334dac011401786d20d8c1f3401580ae08140538019002a004c08c801680970e3c17c805a802f03ac02b804b009e08141038017079a06161a8817281d70cfc00bc205002e047c1ed4017840a081c0758047002e1e241c886d50da6086424e4017840a013c025805709ca117c00d844501d60bac1478207002e00541318783030a0a0413482c9032a152c262428183ea11da134c307071e016a131c057040a006c025804f09ca081c23082eb02be008a075c20500ae013c0258015014e087c17392fb04c605cc075846104d1098e10282070722008a108c0a706a1081e0278047185e081c08f812f07b1081e102811f07a508160278047185d02e635780b883ff084418041f78ce2141c26e41b39ba60c34349403386c200ca08ac5c7023e11b408b8114834704042ab81a3058902a60d980a883b70f3c01741d787f24ef41b483532081074e16682aa839f0124027816e839b4e6ca78816e836714145ae409b813611b20d6c07f010215c20d5c20f03aa2e620cec36706ca0b5a0c3d4bd030e3b0c024847d046d061e13d91aa8303096c9324175836606ec02d416986ea3a7a0a8c2f100ad03a618580e8822b066414e406180c207da06cc1db2a9502ae7e580ab01b212f47ec40d98156036425f8ef481b33f5c0558053096213247e740ab81063f2c7ec85d501b23bd401e848510864a747ea805301563f5c13d86691cc60eb4a7882d681b33f547e580831fb2015c2ea82a9096a02fc7e7860f0156193416f8fa91f921cc42c383df088e2bec22183dd1f7214cc29d8fd11b1e370473040ad8cd21b5c2ce843a81573dfc1378fd68107006c02bcd35025e014c056832d150a365c3028a75051a34d40ce8a77077e03645218217035a2a2c34c80ab099605442c788d11192224c40d805714f20f2ca3c8135010604540b44057842e014c35e898714f6491c214867b030e118c1988c95070a015c0eb81cd0aae06020a8c0530156132c056832d14ee03645218a851b2e29d469a819d0a422a0413182e3011902ae02980ad065a06b45458d3514ee036452182171b2e0efc5428a75033a0814377855f084614840a88a8104c60b8c6288101023e045c0d582cf02ea02aa0d6cd3500a602b41968a7701b2290c10b8d97150a29d40ce87ab05024b1c1e580cf035a148417a8a80835b02b46cb860500a60cb406c8a431a6a0a0453d82170f564b1c1e58a790666) (q (ReplayFast.packedGroup 6 0x515c3ca406f80de13fa026c05704c6046c281403580ae00d416982df0076003c475926503de079c06880d3005900d6012812f001e063c1f6804d010e00d40b6404d8076003c02b87f1288500ee007812f004a000402b803b009a10b4139404d825e00ec01286f9001e000402b80bf05ce013424e809307a615d4262850b012a4dac1034095a5064b4c2a3815f061101360078093005d00ee01286f70df204bc007818f07da000402b939b0e1a53c42f1849d0076021c0b682d303b254141e98141009a04b40584087aac2035c2068417065a2aea01dc28f085a080a007c12f004a000402b800f0076025410894f10bc61274043820303b210fc1fd809f01da196c12d804d03da0a9a04fc6830e3a005a043c057051e53c404340958dee000417f80fd0d5e096c17680ed05460a441498713280100ee012800100ae00ec3f888eb012a1ea419b827505260b4c087409591d61fc401d800f025e0094000805706a210fc16993d3060607bc009841c8077015c0128001001e0bb4147821f025e1fc415f8087006b08f4011400f825e00940008057001e100c117870d05aa199c3f888eb057e0c0c02c803a801f04bcab0802500ae0254386800f01fa0b6421f80bd004a03f437b86f9006a04bc00086d900a61acc355869f0a7a0d040c080ed254e062c0fa81e1013e03fc2f384f3015e08ec120843b04de41f2057c251065607ea007c025012a1c340979561006a000436c83f9000609cc0b681db1aea0c3c41e800f10864a740564095806a1a02037d56104e601ba01ac0250c06005401a80b301e60f3c167849d0d3e550a01ac0250c06127401a80950bfa02bc02a4095825e00940008603006a4e6c11786f70d3e015c181828f046a05b201ac49d025e015c47580950ffe1ea401a8302816700546e140958df61fc447586c9024100d61478086804b4c5438080570d6600943d6954d00690096012808f2ac20ef4ab08025011e00bc36c8057030e02cc0558107029a3afc763944b10864a7400d80ad012902ce38080252736174201ad4750e0609d41498034810f06d421f816c804b51d401280d302310096059931528ea2cac3808057060e4f4c9328291052602e4012849d0102099c0438161033e558421f81cd1aea075a0cfc70104920102012c49b26d6492403a816f0d9200920acc345068e007c67240cf82b20bf4067419183222b141958ad883230ca41968c6e82db002c13d8002804b005423d8025046105461068a6c829f160425d95648297171c325413f8b8e04fa095c5c7043104462e3816c821f171c17d409b8b8e026a086c5c7035903f62e382da81eb171c40e40e38b8e06c206fc5c7025503162e380f48173171c05c40a98b8e069a053c5c70c39027e2e38326810f171c088406b8b8e1b0a026c5c70c3501062e3850c806f171c0c840358b8e12a2018c5c708d900b62e384668057171c25640218b8e00b200bc5c707c9004616982a4801f000c007801104f24152007c0030002131a005cecd001639442aa80011dae1204421929d001e02b4001400f8db2004473e80031da21b8476c85e3001639442aa80011dae12040078843253a00f400180530cd218e46ab87231d9e12c4342400f80222a4c73e400b8006003c0008ed7002e19a402b82d51d46002c7664017802239f2007c053001e39f42608ed70386000c02b82d51d4619a476680370ca900461378002801f09ac75e400b9dae09fc30882ed0406070c2f180371db2189425f8ed2800b4e2c9f94003802202940079187000205440079187000653c400240039daa003c8c3800123ca00448e0848110921f4401880110006478404580a6800b180c01591e68007003c8c3800123ca00448e085d5014a155c00b83f9004200d48f38311107e212442188670fa24a749ce860305523b542d380db006213140028003001602140cb87c7028a027c98b80f323a500d600b83f9273600868388675002e0fe40078320802f003c8c3800123ca0044052801703a60bc40d14017802e479c00791870002479400891c1090221243e894f1037a3b5200bc00f230e00048f28011238202942ab81a50e8e448439582ab0ac500467aa84b52382004400b832307f1005e890800f230e00048f2804125c620fc92f91cf00a6355c18b88c4801f003c1fc91c10042005c1b6907123ce00d43868f54806b4704035804d0c5a029404380350989021e8e0806b001e0fe402092e31092013476a87d1096206f48f0404d80424704007801720e20fe41b694f123cd00868e0804d00420bd4838404d801e0fe48ed91c1008201ac97188490fbe18048e9814f021e03848a7869101be0e8425080a88043003c1fc806b238201048ed92e310921f7c0a7810f01c2453c086819701be18048e9862d074200842f1926f010e3d5425a84bf0c9a0134579858503ba02dc0d94087801e0fe403591c10082476c97188490fbe053c30091d3021a029427981a480d7003c8f284bd09820fe40d28f5509664704a86800f07f247048e780410fa2014c9ee40359daa036c02985d509621eec8e7400f8aa600d48e083a1010647942ea806b03864e6c7aa91e7007a038c007914f23c21d8c92b872b29a60fb201ac11d005d00ce009802280570fe48e0802b05ee41c2015c02b230e00048f283f923824a24421929d10921f4441f880f24be) (ReplayFast.packedGroup 6 0x9417c80228067534c0b89560806300bc15788170012052c14a834a8013024c019809301ca020c00482af01f200bc27f881707e2052c05183c71cc2126c0e34009820e024c40b80e50092002403f80310136019c34792810b5a10dc0114009801245cc0e2879a81270434049802300924d040348119022e0b3c14e810f053104360498023268201a408c83f1021904660f49340821f1e242a2410da4ca07fc3c493d68127041c087817b0c0613fc26985030aae00bc1d084030aea072c1f6956101b2024c08687970d321c1c39a88e111c6224c418883b13e650d49ed8c72821f043c058410d887e043420e410f805e0ce415a410781ca020c17640ff986e0cb4554405980b2008a07ec213188903de3ff802280eb008c30180f70bfa01d427b813a81ef180c24e40f58106529a077c6d101dd00b600c82d905ca10d407e802d017a15cc007802507aa03d45a9829d022e140a07ac6b500be0e4407b40ef87120562016c0fd003210bc17282d9005a03bc012857316a649941818159048e0462077c02d01fa03bc00c82e505b203941618015022e009498d829c805b006416c80fd0d6a1ab43a68741005a03940119407185e01fc9e1933501ea046493240fd803210d4072802f02560f6c61740ef851a0062073c0e505d1006605e80e501ce006401780830ae6503ca8c813f0296045c41284fd1cc202c4ab0814f0322148428d40e7aa52039a00cc08301ca15cca079519027e0062073c0830ae608b4a5386ad0d6a039417480b319b64ba4917822507b2079c388951307560c1a00cc0190939039638681c30d010366170832d0656299206bc59b0045034e2fe80e7080103465578aa914be4b5c55040cf8b163a92020c0410de1024e169828a8117004401780ef096a020c008808b0f8a024c16c94d3045e1402049c09320b609bc8d040938112020c2eb92bf107e497c008808b0f8a0aa404988c505e60092049d02f04de446a045c0b700ad0226044919304de415a044c057002202240c391930092188403394ef0b5a46543708aad0046009405886fd287a04c43478338811300bc008403d85e60f7404940119d7e00440418ec88023004401e8eca8023014c008403d811630bc02780cf011208e40694011819e393c01e80111d8a4b8c421929d01a20eb2067c08b038630ba008c4bf00223b04307808b1c9e13e42408ecb10864a7426c80ce802330bc04584b90112013c06b8eab0022034a06bc08b09f23b2c727848101ae2112069c0d30015035e45a81b9019f033c00540d39c9e0b442ea82e310864a7404580d12562162476284f91d95033e044808b185e013c1699268811730bc06b80890116034c005408b81563afc2ea8e4f09020684168884305724a7404580d11d82162406740d7985e02ac75f80d71d964a244228843116a4a7406c93a9001503661b980530891035e6178ebf0a7612fc3e78ec50016014c068830a81a70b4c02b40899d423afc72780890c220af42408657287620fc92f831d185903463348ec6819f12c476240cda6c2029c6cf40c98d621ea43ad4067839e08da030c06700c10306007823e8173020c2f640b381060dea058c00f159902be0a2821a81530394964409f857a036204ac11d0181019e0b28066812702a49a8408785d6033c143407183aa083c0a881aa809b4cd497f8070807714743908138805b033401140038cd2000a012c04d001e009418b802d02e60c542528ae5005e05b401187c100760e8440883d90712021c53786ef08161f2c9968ac0810f00ec011800f009a0f641c48811005a00bc0b68025062a0c5c0b9818f0cf61f2c2068ac0809b015c0b988112a521f2c01d83cb005200940168317062a008c53794e926fe108c2f7403b804a0c5400787c1009a00940168057062e05ccaa894d315ca29bc01d8a54809b00b40b994e10f950096012825d152d009600787c1004a01341968b17073200b4012802f009a0cb458b807b0016003c3e0852707921e840b98057010e1f2c0c78cdb0686000440881050816208c1418c04810f20440168025005e01341968b1700f6002c00787c102e6015c3b2840d06863014aa88be5247201be1c48022809b009400787c11532291430283c9009a063c3e5818d1021013600787c115320094522806f151e082c29383c90c0a1e840b9802d00ae297402687cb19b64ba400081e303ca204408286f3152a1cdc9a48357052e029a037c605091e09845dd404d94ba0094522800f0f8200ee3b28810804b003c3e08173005a015c01495290f9620440128a9914ba18142118002804b05cc01693730ef2015c40895290f96534c1d082170052003c3e0832d06860094377923b0a4230349cc8137027e126c754402d805a204201ac69911a223841269322805b015c0b98433086a109c3e5802503e6003c3e0869902e600b418b8ac1130e2ad401a83cb14aa1d945724035958213bc572803515b100b634c8a91130e2a3c0168a45079613bc54b8a95006b14841bf402d8eca2a5a012c00f0f821a641df832d062a0d0c60289871806080418a832d001e1f043cb8737181a09742af80c8801f003c0978172801f04bc01d8025001e00d447580570002013414980870a06043c03781b7037e325428181bf036e015c05f8001009a0a4401640878002015c00a80b5023a0bc41e981c50376)))) (q (q (ReplayFast.packedGroup 6 0x19c0848073004d019e3028071065a1bd4562852117a20efc3eb4065865a2b2202fc14f00be11e406c405f80722e5401c86050abe27cc449803580160efc21180348073014c63d89fb13fe31fc01c805f00ee02545cd800b077e0194640958b0dde1a64627852125ce022c637406598fe002c1df80570072017c03b8095248a31ec041802d00ca061c0b792ff0a42040408f8c6f173615cc0158c750a1601f49948e1680cb015c016803900be01dc04a8b9b18fe491463d8acb01060f542b984c5093e1274635848705de1484637808d00c9017e63f8c7b1596019c63785210aa2223c46686bb0072015c041805f074221cc34a800b11623204a8f8573294e05949a784fb085e12749b5814680cf31fc033805f80be00f2033c039010a2e6c033808d82ee05e4627808b90ea31d2042c08d00fe126c06b406798d631fc9228c7b07aa019656580c7287e2fe49418c75090e134ca08855b0466222a01ccc7f1596203401c8b4280bf0efc005403980f600e2021c18304e100e61ed803c8053029ca8f40278176054a001ca5300be29040018a4d0016009c528802914b2105402292e706da1b7a014c12b00062934014805f1482002c1dc84152072294a001c0030053009c528805f1482156c529400380a6290c00181a914b2294c52a80531486000ca1e8a450ca2113c0138a510e12017c52a87a514825044a10888b09a6090c014800f14ad00a635e86bb14924a0c527400394a6292c02f8a41000600e452c400380a6290c041805f1482295421a85730016102c00191e2804f00a4013802480731fb40054027804e296452980830e26017c520856d01924bf4526800b0772105468c836b00860212013ca53004e0194526402780be29044f9888d2596222c413855f0c4e0bcca1e8a4b0142144c96b802718ae30b440587ed007203843ee406588b2023a02fc08f00522054032805f14a20d24014405f94ae017c1b5800b031e296434c8a5314aa1e9404187090ab2019c470808b148610842c6405f94a6063c52c8a550f4a020c02f8a510e12156403388e10052022e2ba957d093e5352033ca53031e29642ac87090016295c2ba8065042a1a6452a930f08821034521945f149501960058a57031e296434c8a53149a0ee41dd9503149e294402fc1890ad64fe40f28c93005500a60298a42803312ac066400baac2002c1d0814319b6019a005c01900be050c07f800b0f4a020cab0802914be019c019843500ca54a45568031154e291c13f855b2822149c447888b0fca209c43d808b15421c3c9e683e917ae068404b812501d1022e0d4814280cf00a40a1804900be2abc00580ff14be27cc44588270abe006448489050f4a014c55080d102ee10442898611056618bc33182450072315c33b950f01c21f3440793d50ff900a60a188150052019a042c569281e16ca00cc05f00162024ab0805f01162abc0078143010610d4018829325d20794a948cdb287a00641ec80b901120212045c0ff00be022c52f814300160284550943d1011022e0458143102a5582045c14300ce00a4ab04067aac2019c40840438086367a044c0a70af20822042c143086a03d2033c1950285017e196800a808f0a3c018400baac2015c07f80471876017c4e089c515560094a1e8c2104962e1c0148433165200bc03d800a80bf011cab08057001e2ab402f8b2900520124346405f955601ec07f833511221f4c445887b111e1f94293805300ae100c0238c3b2ac227044e28aab00921a340cb9551042a0e8494b815503be04a4093810101ba029401c81d10392155c0c4838105890126a1e8024808f558407f8aab00ae336c0199529031e0e845568b29170e1e842938335111e22443f287d3008e01249f1815503be068406e404980f62aaa023c18f170e015cab09529165200cc5568aab01fe011c06d8b5100ca30d2023d56100ae54a421a802f0015010e02f86b501bd00f60108010806710d4059403181ce0bb2010c07701120084055803110262124402805311760a8401880770112008402980231026212440280ab0292002428094f50106015c137817f01161b4412f8d75129a0e4c3c280fd03d610fa018c0770112020c00490650baa0084055802f028a022c8318f0b00a6139c334906109621dcc82d4021805e011c03b80890012020c03f815b02c2014c0109065102653d441f925f006646e41af91470452044401880850122468c88e8f4d0326185c22d803d051100ce03b8089010600240109065102620fc930815b02c213dc8d38111006213e48d1911d122246c2010c077011217540048021257e20fc930807f00a600cc0b0815b008e031408884f909ee021482d81f929b100ce01980770112175495f8843253a0084004807f194e026c82d4033804200240c380330e0211d4556403380120084833869900ee02242ea92bf10864a740569062804301dc044816102b6047403f8145008e061c00480830086204c4228879018a04440188091056e3b7ca7a8d5315f6008438080330a621314080804908461e640048567065601f43f68beb18ee316c213828480930cb453840338c0a0872010c16102b601fc02380c50122020c08889e8801353c496e8009004200bc018c07f0279008600482d3009200c4017807f0066019c06a802080cf00241698031005e00cc27f80fb0336) (q (ReplayFast.packedGroup 5 0x1644080800b093a02c406c87a3082a4f6c2aa883705a6206402f94f906620002009c00d00120f5409a92f3001a002c1ea80190012006c24e80d9082a05b4169801300e6017c02c93c680270b4c1ea813501ca0e4402a8013009e058c27a807700ca1312009c3d5007e002498393c700260b4c00b801f00b600a200bc2d3083a1e0c00f400d8056003400b402b864a00f200bc017003200b406c804507d9005e272801b05d60f5400b80d502ce052c01a818500561d343a08069014d00ae2f2806b102e01bc03c401780360bac00583d5026a00ac00a807502c617940cc8047006a4d840fe80168057006c17583d500a2011c01586d5027d011e00c80b1056206440a780530dc2032a022c045029d0096023802480b3016401240838112009203bc0d3004901ce0e080248097012c0124071822a0092037c281004901a6089802480cf0bcc0d7406584ca0092030c4d70049017e180802480b7196c012403f8492009201ac293004900ae1488024800300041bb401fa4ca0092008c03501550006008801f000208ac0158075001609b413782ac8057002c136826f003e000414f401f800208ac00f800b002200ac03a85ef06de00fa015c00b003e000411585ef06e205f200fc01f0056511c1f5805b248616c42de80f1000200540f883c10939016e00f802b248616e4127402b803e00441c580250056000400f8011004a015c02cc389071603c40ab807501060054075879503e20b3c0b192bd0ef60274197805a80571c9c0ba401f8056004400f80590409007e01580110d0e0004037926f07de137c00f8bdf01d900ae008800b00560cf427f402b84da0004115825702d209da008c00104da09ac00840018002017c01540018046019c01781650002017c032822b00d20b04a49805705e20094137828f05f2002c0388061046a2e02038c00101dd019e032822b05ce015a02fc26f004600bc59580770456015c012826b00be00f2032c02304d601dc01e802f00fe180c1158057001e0094137849b0b36017c0c880b10d76006402b84bf017e053c06c80710a424014701922280bf180c01783cb2a5250f40058159266a030c5c04053829e02c40388bd1032100e621384331672002c3f68afc806b061c0a6803c80570084013c019076e002a00cc00f0032023c01c80190162019429383c907b6061a00cc0b1004e00e4302800b077e053c0c7807100562f4400c8190805749140a785730072020c02b832d01b200b456384c50a16127c0188541085e1c3c55d4027829e00e45ca8039004e05740fd924500e2164c4498605006a0362013c05f00fe0204004803900a600dc2b3802b00ca) (ReplayFast.packedGroup 4 0x127401180032a2e178c1e040038002001c00480110046002c1ec83890092004c001826902da109404c86e10445000e00580070012000400d801100460f641c480130a06155c24e80e50552100c169877d287e12c406080050005004e6dc827b1dca39ac1b08eb2800b001416b8013065a0aec34c8a7115ce01f45714013894a01ec7388e670ee639a2002c0af07620f140a6810508320c64009832d0cd20aec5368a711dda1c940024013813e033a001c003065a2d9401c8b6c80230f2c16540078022008c003802f093a1c142fe82c1017a02dc09f84988023001c00083cb07a254a41658023266a12fc0b540078036001c00080b905e2117c175842708c200bc0118051093a1c1492482c1009617dc01b8063021617ea003c01b05d60004178846108be109c05c800b07960f4400e8087000e030c129400789fe2ef4011808129260354030806d24f213a4003400f81e603da006d249004500060078027000200340c3806700360034010803d0002002c0088012802f2a4c2d686fc8023006c006802b00220394010803d05a60064549939b01620cac166827b0b9200ec182911a8027009400c808f02da0cac03d84051581004600680010022023a006c3db0003003400480130002506407181f5026604d414d400180260064006800902de))) (q (ReplayFast.packedGroup 3 0x8a002c023000a000c0038c2f262e003c24e40078006000495e8017185d00160018015000a09f4091802301e614640038a93093a16b424c4007802a048c07980230a32125c1584005804600041e593908007000c002800b02620002002c0230006000466d8005000e534c5d2846308ca030ca8b81e50ef21744020839b0fc653ba003c0030002109c0b785d10af253e424e40058016000c0038555000a00f4055827b0619001e0008003084e13fc24e92d329f100160ce85528007000402e801b0002000c21a92e903ca00c40199529000e012401a83d90106529a001c0070012000424e8003079a0032001c0070012) (q (ReplayFast.packedGroup 2 0x55440008003000a085400d8815002a10cc01880b505e204741ec8a9300460e3c2d68705033202a2002c003000a4e4c00280070006000403f8217258e1dec0ad8070800f000c30180058006001400087ad000e089c380954d2736002413e80428013000410b804d0045001eaa687ad00ea0f443f8827d0206) (ReplayFast.packedGroup 0 0x2b8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35970 : (runProg 6 (evenMask 217) (s35970,get4 s35970 0) p35970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h88 h90 h100 h102 h104 h106 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R Z7160 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4544 u120 120),(R (R (R Z7760 u98 98) u108 108) u116 116),(R u15 Z760 15)⟩,⟨Z1499,(R Z5430 u90 90),Z1499,Z1499⟩,⟨(R u20 Z2654 20),(R Z6562 u98 98),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u100 Z182 100),Z3739,(R Z7255 u98 98),(R u100 Z182 100)⟩,⟨Z1025,(R Z4793 u72 72),Z1025,Z1025⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5751 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),(R Z6759 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R Z3988 u72 72),(R Z7390 u108 108),Z459⟩,⟨(R Z1176 u88 88),Z4920,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6088,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6899,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4292,(R Z7633 u98 98),(R u15 Z634 15)⟩,⟨Z1362,(R Z5109 u90 90),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6264,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z7042,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3577,Z7180,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4696 u112 112),(R (R Z7834 u108 108) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1518,(R (R Z5529 u90 90) u120 120),Z1518,Z1518⟩,⟨(R u113 Z2738 113),Z6628,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R Z7285 u108 108),(R u65 Z239 65)⟩,⟨Z1071,(R (R Z4814 u72 72) u90 90),Z1071,Z1071⟩,⟨Z1885,(R (R Z5863 u112 112) u120 120),Z1885,Z1885⟩,⟨(R Z2988 u42 42),Z6781,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4038 u72 72) u120 120),(R Z7441 u116 116),(R u106 Z503 106)⟩,⟨(R u24 (R u20 Z1194 20) 24),(R (R Z4971 u90 90) u103 103),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2248,(R Z6152 u108 108),Z2248,Z2248⟩,⟨Z3175,(R Z6922 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z688,Z4348,(R Z7664 u116 116),Z688⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨(R u49 Z2518 49),Z6320,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z7065 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7216,(R u1 Z44 1)⟩,⟨(R u20 Z926 20),(R Z4733 u72 72),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1550,Z5607,Z1550,Z1550⟩,⟨Z2788,(R Z6708 u116 116),Z2788,Z2788⟩⟩,⟨⟨(R Z294 u72 72),Z3847,Z7320,(R Z294 u72 72)⟩,⟨(R u24 Z1088 24),(R (R Z4846 u72 72) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5956,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z3037 63),Z6821,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4098,(R Z7573 u108 108),(R u79 Z557 79)⟩,⟨Z1274,(R Z5008 u112 112),Z1274,Z1274⟩,⟨Z2319,Z6192,Z2319,Z2319⟩,⟨Z3210,(R Z6968 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z714,(R (R Z4409 u90 90) u120 120),(R (R Z7694 u98 98) u116 116),Z714⟩,⟨Z1410,(R Z5329 u90 90),Z1410,Z1410⟩,⟨(R u113 Z2536 113),(R Z6440 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z7234,(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z4755 u72 72),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z1645,(R Z5704 u112 112),Z1645,Z1645⟩,⟨Z2860,Z6735,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z414 1),Z3878,Z7341,(R u1 Z414 1)⟩,⟨Z1120,(R (R Z4895 u72 72) u120 120),Z1120,Z1120⟩,⟨(R u106 Z2110 106),Z6028,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3085,(R Z6874 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z602,Z4144,(R Z7602 u116 116),Z602⟩,⟨Z1298,Z5049,Z1298,Z1298⟩,⟨(R (R Z2370 u38 38) u42 42),Z6228,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3227,(R Z7006 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),Z4468,(R Z7727 u116 116),(R u15 Z741 15)⟩,⟨Z1464,(R Z5405 u120 120),Z1464,Z1464⟩,⟨(R u113 Z2574 113),Z6500,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3432,(R Z7123 u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7166 u108 108),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),(R Z4628 u103 103),(R Z7765 u98 98),(R u15 Z764 15)⟩,⟨Z1504,(R Z5461 u120 120),Z1504,Z1504⟩,⟨Z2700,Z6572,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R Z7262 u116 116),(R u1 Z200 1)⟩,⟨Z1046,(R Z4797 u72 72),Z1046,Z1046⟩,⟨Z1783,(R (R Z5833 u103 103) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2952 113),Z6763,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z476,(R (R Z3995 u72 72) u90 90),(R Z7396 u116 116),Z476⟩,⟨Z1181,(R Z4948 u112 112),Z1181,Z1181⟩,⟨Z2192,Z6100,Z2192,Z2192⟩,⟨(R u63 Z3127 63),Z6904,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4300 u112 112),Z7641,(R u79 Z648 79)⟩,⟨Z1369,(R Z5114 u90 90),Z1369,Z1369⟩,⟨Z2466,Z6280,Z2466,Z2466⟩,⟨(R u127 Z3257 127),Z7047,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7186,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4710 u112 112) u120 120),(R Z7850 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1529,(R (R (R Z5562 u90 90) u103 103) u112 112),Z1529,Z1529⟩,⟨(R u113 Z2745 113),Z6668,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3799,Z7289,(R Z269 u38 38)⟩,⟨Z1076,(R (R (R Z4822 u72 72) u90 90) u112 112),Z1076,Z1076⟩,⟨Z1897,Z5868,Z1897,Z1897⟩,⟨Z2992,Z6792,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z517 15),(R Z4046 u72 72),Z7464,(R u15 Z517 15)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R (R Z4976 u90 90) u120 120),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6168,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3188,Z6930,Z3188,Z3188⟩⟩,⟨⟨Z692,(R Z4358 u120 120),(R Z7678 u108 108),Z692⟩,⟨Z1398,(R Z5183 u112 112),Z1398,Z1398⟩,⟨(R u49 Z2522 49),(R Z6340 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),Z7070,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7221,(R u65 Z64 65)⟩,⟨Z961,(R Z4738 u72 72),Z961,Z961⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5647 u112 112) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2799 102),Z6714,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3858,Z7326,(R u15 Z315 15)⟩,⟨(R u24 Z1092 24),(R (R Z4855 u72 72) u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z1990,Z5968,Z1990,Z1990⟩,⟨(R u127 Z3050 127),Z6827,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z578,(R Z4112 u120 120),Z7577,Z578⟩,⟨(R Z1285 u90 90),(R Z5030 u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2340,Z6202,Z2340,Z2340⟩,⟨Z3214,(R Z6977 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z718,(R Z4420 u90 90),Z7704,Z718⟩,⟨(R u20 Z1414 20),(R Z5339 u90 90),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2541,Z6452,Z2541,Z2541⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,(R Z7238 u98 98),(R u65 Z117 65)⟩,⟨(R u20 Z980 20),(R Z4762 u72 72),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1656 u88 88),(R (R Z5728 u103 103) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u24 Z2872 24),Z6740,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R Z7348 u108 108),(R u1 Z426 1)⟩,⟨(R Z1124 u88 88),(R (R Z4900 u72 72) u112 112),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u106 Z2116 106),Z6038,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3091,Z6880,Z3091,Z3091⟩⟩,⟨⟨Z612,(R Z4175 u112 112),(R Z7618 u108 108),Z612⟩,⟨Z1302,(R Z5053 u112 112),Z1302,Z1302⟩,⟨(R u106 Z2380 106),Z6236,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3233 63),(R (R Z7028 u108 108) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4496,(R Z7733 u98 98),(R u79 Z745 79)⟩,⟨Z1473,(R Z5409 u120 120),Z1473,Z1473⟩,⟨(R u49 Z2595 49),Z6520,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,(R Z7128 u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R Z7170 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z4644 u103 103),(R Z7773 u116 116),(R u15 Z768 15)⟩,⟨Z1510,(R (R Z5503 u112 112) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2707 49),(R Z6592 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R Z7267 u108 108),(R u65 Z221 65)⟩,⟨Z1052,(R Z4801 u72 72),Z1052,Z1052⟩,⟨(R Z1788 u36 36),(R Z5854 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2958 113),Z6768,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4004 u72 72),Z7423,(R Z484 u42 42)⟩,⟨(R u24 Z1186 24),Z4955,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2204,Z6108,Z2204,Z2204⟩,⟨(R u127 Z3152 127),Z6911,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4304 u120 120),(R (R Z7647 u98 98) u108 108),(R u79 Z659 79)⟩,⟨Z1376,(R Z5135 u120 120),Z1376,Z1376⟩,⟨Z2477,Z6288,Z2477,Z2477⟩,⟨(R u127 Z3261 127),Z7052,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z7191,(R u1 Z36 1)⟩,⟨Z889,(R Z4721 u120 120),Z889,Z889⟩,⟨Z1536,(R (R Z5574 u90 90) u120 120),Z1536,Z1536⟩,⟨Z2768,(R (R Z6677 u108 108) u116 116),Z2768,Z2768⟩⟩,⟨⟨(R Z273 u38 38),Z3816,Z7295,(R Z273 u38 38)⟩,⟨(R u24 Z1080 24),(R Z4832 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5872 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u106 Z3003 106),Z6812,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4060,(R Z7479 u108 108),(R u79 Z539 79)⟩,⟨Z1235,(R Z4988 u120 120),Z1235,Z1235⟩,⟨(R (R Z2268 u36 36) u42 42),Z6172,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3197,Z6937,Z3197,Z3197⟩⟩,⟨⟨Z702,Z4366,Z7683,Z702⟩,⟨(R u20 Z1402 20),(R (R Z5187 u112 112) u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2527 113),Z6408,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7077 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3649,Z7225,(R Z87 u98 98)⟩,⟨(R Z966 u84 84),(R Z4746 u72 72),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5662,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2815 63),Z6720,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,Z7332,(R u79 Z340 79)⟩,⟨Z1096,(R (R Z4877 u72 72) u103 103),Z1096,Z1096⟩,⟨(R Z2002 u40 40),(R Z5992 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3061 127),(R Z6834 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z586,Z4120,Z7587,Z586⟩,⟨Z1290,(R Z5035 u103 103),Z1290,Z1290⟩,⟨Z2344,(R Z6216 u108 108),Z2344,Z2344⟩,⟨Z3218,Z6983,Z3218,Z3218⟩⟩,⟨⟨Z722,(R Z4440 u103 103),(R Z7718 u108 108),Z722⟩,⟨Z1439,Z5352,Z1439,Z1439⟩,⟨(R u49 Z2545 49),Z6472,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R Z7245 u116 116),(R u65 Z128 65)⟩,⟨(R u20 Z984 20),(R Z4766 u72 72),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5741,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2920 49),Z6746,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R Z7353 u98 98),(R u65 Z440 65)⟩,⟨(R Z1128 u88 88),Z4905,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2135,Z6056,Z2135,Z2135⟩,⟨Z3095,Z6884,Z3095,Z3095⟩⟩,⟨⟨(R Z616 u108 108),Z4184,(R (R Z7624 u108 108) u116 116),(R Z616 u108 108)⟩,⟨Z1306,(R Z5074 u90 90),Z1306,Z1306⟩,⟨Z2384,Z6248,Z2384,Z2384⟩,⟨(R u63 Z3240 63),Z7033,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4508,(R Z7740 u98 98),(R u79 Z749 79)⟩,⟨Z1481,(R Z5414 u112 112),Z1481,Z1481⟩,⟨(R u49 Z2608 49),Z6532,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3456,(R Z7135 u98 98),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7176,(R u65 Z22 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4684 u120 120),Z7807,(R (R Z810 u72 72) u112 112)⟩,⟨Z1514,(R Z5510 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2727 113),(R Z6612 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7281,(R u65 Z232 65)⟩,⟨Z1059,(R (R Z4810 u72 72) u120 120),Z1059,Z1059⟩,⟨(R Z1817 u103 103),(R Z5858 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2978,Z6775,Z2978,Z2978⟩⟩,⟨⟨(R u106 Z492 106),(R Z4028 u72 72),(R Z7429 u108 108),(R u106 Z492 106)⟩,⟨(R u24 Z1190 24),Z4965,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2237 u108 108),(R Z6132 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),Z6915,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,Z4318,(R Z7655 u108 108),Z676⟩,⟨Z1389,(R Z5144 u112 112),Z1389,Z1389⟩,⟨(R u49 Z2510 49),Z6304,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z7057,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7199 u116 116),(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R Z4728 u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1546,(R (R Z5584 u90 90) u120 120),Z1546,Z1546⟩,⟨(R Z2777 u38 38),(R Z6692 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z290,Z3829,(R Z7302 u108 108),Z290⟩,⟨Z1084,(R Z4837 u72 72),Z1084,Z1084⟩,⟨(R u102 Z1959 102),Z5902,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3018,Z6816,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4072,Z7567,(R u79 Z550 79)⟩,⟨Z1248,(R Z4999 u120 120),Z1248,Z1248⟩,⟨Z2302,Z6184,Z2302,Z2302⟩,⟨Z3202,Z6959,Z3202,Z3202⟩⟩,⟨⟨Z708,(R (R Z4392 u90 90) u103 103),Z7687,Z708⟩,⟨Z1406,Z5192,Z1406,Z1406⟩,⟨(R u113 Z2531 113),Z6420,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,Z7095,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,Z7229,(R u1 Z92 1)⟩,⟨(R u20 Z972 20),(R Z4750 u72 72),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1606,Z5697,Z1606,Z1606⟩,⟨Z2829,Z6729,Z2829,Z2829⟩⟩,⟨⟨(R u24 Z359 24),Z3873,Z7337,(R u24 Z359 24)⟩,⟨Z1110,(R (R Z4891 u72 72) u120 120),Z1110,Z1110⟩,⟨(R Z2104 u42 42),(R Z6012 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨Z591,(R Z4134 u90 90),(R Z7593 u98 98),Z591⟩,⟨Z1294,Z5045,Z1294,Z1294⟩,⟨Z2351,(R Z6224 u116 116),Z2351,Z2351⟩,⟨Z3223,(R Z6992 u98 98),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),(R Z4458 u120 120),(R Z7723 u108 108),(R u15 Z731 15)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5372,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2549 49),Z6488,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3415,Z7116,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z146,Z3729,(R Z7251 u98 98),Z146⟩,⟨(R u24 (R u20 Z988 20) 24),(R Z4786 u72 72),(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2929 49),Z6751,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3976 u72 72),(R Z7360 u98 98),(R u65 Z449 65)⟩,⟨Z1167,Z4916,Z1167,Z1167⟩,⟨(R u106 Z2181 106),Z6068,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3110,(R Z6891 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z622 15),(R Z4260 u90 90),Z7628,(R u15 Z622 15)⟩,⟨Z1310,(R Z5088 u90 90),Z1310,Z1310⟩,⟨(R u102 Z2394 102),Z6252,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),Z7037,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4539 u112 112),(R (R Z7754 u98 98) u108 108),(R u79 Z753 79)⟩,⟨Z1494,(R Z5418 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2634 113),(R Z6548 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,Z7146,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7163 u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4546,(R (R Z7761 u98 98) u108 108),(R u15 Z761 15)⟩,⟨Z1500,(R Z5440 u120 120),Z1500,Z1500⟩,⟨(R u20 Z2656 20),(R Z6564 u98 98),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3741,(R Z7256 u98 98),(R (R Z188 u72 72) u84 84)⟩,⟨Z1031,(R Z4794 u72 72),Z1031,Z1031⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5824 u103 103) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2943 113),Z6760,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z465,(R Z3990 u72 72),(R Z7391 u108 108),Z465⟩,⟨(R Z1177 u88 88),(R Z4938 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6092 u116 116),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6900,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4296,(R Z7638 u108 108),(R u79 Z645 79)⟩,⟨Z1363,(R Z5110 u90 90),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6270,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7043 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R Z7183 u108 108),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4700 u120 120),(R (R Z7843 u108 108) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1519,(R (R Z5539 u90 90) u120 120),Z1519,Z1519⟩,⟨(R u113 Z2739 113),(R Z6656 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3793,(R Z7286 u108 108),Z244⟩,⟨Z1072,(R (R Z4815 u72 72) u90 90),Z1072,Z1072⟩,⟨Z1886,(R Z5864 u112 112),Z1886,Z1886⟩,⟨(R Z2989 u42 42),Z6782,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4040 u72 72) u120 120),(R Z7444 u98 98),(R Z506 u90 90)⟩,⟨(R u24 (R u20 Z1195 20) 24),(R Z4973 u90 90),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2249,Z6156,Z2249,Z2249⟩,⟨Z3177,Z6923,Z3177,Z3177⟩⟩,⟨⟨Z689,Z4350,Z7665,Z689⟩,⟨Z1395,(R Z5180 u120 120),Z1395,Z1395⟩,⟨(R u49 Z2519 49),Z6328,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3271 63),Z7066,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7217 u98 98),(R u1 Z45 1)⟩,⟨Z937,(R Z4735 u72 72),Z937,Z937⟩,⟨(R Z1551 u90 90),(R (R Z5628 u103 103) u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u102 Z2789 102),Z6710,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3848,Z7321,(R u15 Z305 15)⟩,⟨(R u24 Z1089 24),(R Z4847 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u102 Z1970 102),Z5962,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3042,(R Z6824 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z562,Z4100,Z7574,Z562⟩,⟨Z1277,(R Z5009 u120 120),Z1277,Z1277⟩,⟨Z2326,(R Z6194 u98 98),Z2326,Z2326⟩,⟨Z3211,Z6971,Z3211,Z3211⟩⟩,⟨⟨Z715,(R (R Z4410 u90 90) u120 120),Z7697,Z715⟩,⟨(R u20 Z1411 20),(R Z5335 u90 90),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2537 113),Z6444,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3345,(R Z7102 u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z113,Z3686,(R Z7235 u116 116),Z113⟩,⟨(R u24 (R u20 Z977 20) 24),(R Z4756 u72 72),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R Z1653 u88 88),(R Z5705 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u24 Z2863 24),Z6736,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,Z7342,(R u1 Z415 1)⟩,⟨Z1121,(R Z4896 u72 72),Z1121,Z1121⟩,⟨(R u106 Z2112 106),Z6032,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3086,(R (R Z6875 u108 108) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z603,Z4146,Z7604,Z603⟩,⟨Z1299,Z5050,Z1299,Z1299⟩,⟨(R (R Z2373 u38 38) u42 42),Z6230,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3228,Z7008,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z742 79),Z4470,Z7728,(R u79 Z742 79)⟩,⟨Z1469,Z5406,Z1469,Z1469⟩,⟨(R u113 Z2576 113),Z6504,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3433,(R Z7125 u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z7167 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z4634 u103 103) u112 112),(R (R Z7766 u98 98) u116 116),(R u15 Z765 15)⟩,⟨Z1506,Z5462,Z1506,Z1506⟩,⟨(R u49 Z2701 49),Z6580,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,Z7263,(R u1 Z201 1)⟩,⟨Z1048,(R Z4798 u72 72),Z1048,Z1048⟩,⟨Z1785,(R (R Z5834 u103 103) u112 112),Z1785,Z1785⟩,⟨(R u113 Z2953 113),Z6764,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z3996 u72 72) u90 90),Z7397,(R Z481 u42 42)⟩,⟨(R u24 (R u20 Z1183 20) 24),(R Z4949 u120 120),(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨Z2193,Z6102,Z2193,Z2193⟩,⟨(R u63 Z3128 63),Z6905,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4301 u120 120),Z7642,(R u79 Z656 79)⟩,⟨Z1370,(R Z5124 u120 120),Z1370,Z1370⟩,⟨Z2467,(R Z6282 u116 116),Z2467,Z2467⟩,⟨(R u127 Z3258 127),(R Z7048 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,Z7187,(R u65 Z32 65)⟩,⟨Z864,(R (R Z4712 u112 112) u120 120),(R Z7852 u116 116),Z864⟩,⟨Z1530,(R (R Z5564 u90 90) u103 103),Z1530,Z1530⟩,⟨Z2750,Z6669,Z2750,Z2750⟩⟩,⟨⟨(R Z270 u38 38),Z3810,(R Z7290 u116 116),(R Z270 u38 38)⟩,⟨(R u24 Z1077 24),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z1905 102),(R (R Z5869 u112 112) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u106 Z2994 106),Z6806,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4048 u72 72),(R Z7465 u116 116),(R u15 Z518 15)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R Z4977 u90 90),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6169,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3194,Z6931,Z3194,Z3194⟩⟩,⟨⟨Z694,(R Z4360 u120 120),(R (R Z7679 u108 108) u116 116),Z694⟩,⟨(R u20 Z1399 20),(R Z5184 u120 120),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2524 49),Z6344,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z7071,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R Z7222 u108 108),(R u65 Z66 65)⟩,⟨Z962,(R Z4739 u72 72),Z962,Z962⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5650 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2801 u120 120),Z6715,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u15 Z317 15),Z3859,(R Z7327 u108 108),(R u15 Z317 15)⟩,⟨Z1093,(R (R Z4856 u72 72) u120 120),Z1093,Z1093⟩,⟨Z1993,Z5980,Z1993,Z1993⟩,⟨(R u127 Z3051 127),Z6828,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,Z4116,(R Z7578 u98 98),Z579⟩,⟨(R Z1286 u90 90),(R (R Z5032 u103 103) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2341,Z6204,Z2341,Z2341⟩,⟨Z3215,(R Z6979 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z719,Z4424,Z7706,Z719⟩,⟨Z1426,Z5346,Z1426,Z1426⟩,⟨(R u49 Z2542 49),(R Z6456 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,(R Z7108 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,Z7239,(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z981 20) 24),(R Z4763 u72 72),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z1657 u88 88),(R (R Z5729 u103 103) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u24 Z2877 24),(R Z6743 u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z429,Z3883,(R Z7350 u116 116),Z429⟩,⟨(R Z1125 u88 88),(R (R Z4901 u72 72) u120 120),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 Z2119 106),Z6040,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3092,(R Z6881 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R Z613 u108 108),(R Z4176 u112 112),(R Z7620 u116 116),(R Z613 u108 108)⟩,⟨Z1303,(R Z5054 u120 120),Z1303,Z1303⟩,⟨(R u106 Z2381 106),Z6242,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3234 63),(R Z7029 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4500 u112 112),(R Z7735 u98 98),(R u79 Z746 79)⟩,⟨Z1478,Z5410,Z1478,Z1478⟩,⟨(R u49 Z2597 49),(R Z6521 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R Z7131 u98 98),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R Z7171 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R Z4648 u103 103),Z7775,(R u79 Z785 79)⟩,⟨Z1511,(R Z5506 u120 120),Z1511,Z1511⟩,⟨(R u49 Z2712 49),Z6596,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,(R Z7269 u116 116),(R u65 Z225 65)⟩,⟨Z1053,(R Z4802 u72 72),Z1053,Z1053⟩,⟨(R Z1789 u36 36),Z5855,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2961,(R Z6769 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R Z485 u42 42),(R Z4006 u72 72),Z7425,(R Z485 u42 42)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z4961,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2212,Z6112,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z6912 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4312,(R (R Z7649 u98 98) u116 116),(R u79 Z660 79)⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨(R Z2478 u40 40),Z6290,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3263 127),Z7053,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7193,(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4722 u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1540,(R (R Z5577 u90 90) u112 112),Z1540,Z1540⟩,⟨(R Z2774 u38 38),(R (R Z6680 u108 108) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z281,Z3817,(R Z7297 u98 98),Z281⟩,⟨Z1081,(R (R Z4834 u72 72) u112 112),Z1081,Z1081⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5886,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u106 Z3005 106),(R Z6813 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4062,(R Z7481 u108 108),(R u79 Z543 79)⟩,⟨Z1236,Z4989,Z1236,Z1236⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨Z3199,Z6940,Z3199,Z3199⟩⟩,⟨⟨Z703,(R Z4372 u90 90),Z7684,Z703⟩,⟨(R u20 Z1403 20),(R Z5188 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2528 113),(R Z6410 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z7079 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7226,Z88⟩,⟨(R Z967 u84 84),(R (R Z4747 u72 72) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5683 u103 103) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2823 63),(R Z6721 u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R Z7333 u98 98),(R u79 Z343 79)⟩,⟨Z1107,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1107,Z1107⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6835,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z588,Z4128,(R Z7588 u98 98),Z588⟩,⟨Z1291,Z5042,Z1291,Z1291⟩,⟨Z2345,Z6218,Z2345,Z2345⟩,⟨Z3220,Z6986,Z3220,Z3220⟩⟩,⟨⟨Z723,Z4448,(R Z7720 u116 116),Z723⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5360 u120 120),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2546 49),(R Z6476 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7113 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7246,(R u65 Z129 65)⟩,⟨(R u20 Z985 20),(R Z4767 u72 72),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5743 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2921 49),Z6747,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3915,(R Z7356 u98 98),(R u65 Z441 65)⟩,⟨Z1129,(R Z4907 u90 90),Z1129,Z1129⟩,⟨(R u106 Z2168 106),Z6060,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3096,Z6885,Z3096,Z3096⟩⟩,⟨⟨(R Z617 u108 108),Z4186,(R Z7625 u108 108),(R Z617 u108 108)⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6249,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3241 63),(R Z7034 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4510,(R Z7742 u98 98),(R u79 Z750 79)⟩,⟨Z1482,(R Z5415 u120 120),Z1482,Z1482⟩,⟨(R u49 Z2610 49),(R Z6536 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7136 u98 98),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7177,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4685,(R Z7808 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1515,(R (R Z5518 u90 90) u120 120),Z1515,Z1515⟩,⟨(R u113 Z2731 113),Z6616,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7282,(R u65 Z233 65)⟩,⟨Z1063,(R Z4811 u72 72),Z1063,Z1063⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5859 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2980,(R Z6776 u116 116),Z2980,Z2980⟩⟩,⟨⟨Z496,(R Z4032 u72 72),(R Z7431 u116 116),Z496⟩,⟨(R u24 Z1191 24),(R Z4966 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),Z6916,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z679,Z4322,Z7659,Z679⟩,⟨Z1390,(R Z5145 u120 120),Z1390,Z1390⟩,⟨(R u49 Z2511 49),Z6308,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z7058 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7200,(R u1 Z41 1)⟩,⟨Z917,Z4730,Z917,Z917⟩,⟨(R Z1547 u90 90),(R (R Z5585 u90 90) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2778 u38 38),Z6696,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3830,(R Z7304 u116 116),(R u102 Z291 102)⟩,⟨Z1085,(R Z4838 u72 72),Z1085,Z1085⟩,⟨(R u102 Z1960 102),Z5910,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3024 63),Z6817,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4076,(R Z7568 u98 98),(R u79 Z551 79)⟩,⟨Z1259,Z5001,Z1259,Z1259⟩,⟨Z2312,Z6186,Z2312,Z2312⟩,⟨Z3203,Z6962,Z3203,Z3203⟩⟩,⟨⟨Z709,(R Z4400 u90 90),(R Z7688 u98 98),Z709⟩,⟨Z1407,Z5316,Z1407,Z1407⟩,⟨(R u113 Z2532 113),Z6428,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7096,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,Z7230,(R u1 Z100 1)⟩,⟨(R u20 Z973 20),(R Z4752 u72 72),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u24 Z1617 24),Z5700,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 Z2847 127),Z6730,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3874,(R Z7338 u108 108),(R u24 Z365 24)⟩,⟨Z1111,(R Z4892 u72 72),Z1111,Z1111⟩,⟨(R Z2105 u42 42),Z6016,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3075,(R (R Z6845 u98 98) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z593,(R Z4136 u90 90),(R (R Z7594 u98 98) u116 116),Z593⟩,⟨Z1295,Z5046,Z1295,Z1295⟩,⟨Z2352,Z6225,Z2352,Z2352⟩,⟨Z3224,(R Z6995 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),(R Z4460 u120 120),(R (R Z7724 u108 108) u116 116),(R u15 Z732 15)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5394 u103 103) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u49 Z2550 49),Z6492,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,Z7117,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3733,(R (R Z7252 u98 98) u108 108),(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z4787 u72 72),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5747 u112 112) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2930 49),Z6752,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3978 u72 72),(R Z7361 u98 98),(R u65 Z450 65)⟩,⟨Z1168,(R Z4917 u112 112),Z1168,Z1168⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6072,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6892,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z630 15),Z4264,(R Z7630 u116 116),(R u15 Z630 15)⟩,⟨Z1311,(R Z5099 u120 120),Z1311,Z1311⟩,⟨Z2401,(R Z6254 u98 98),Z2401,Z2401⟩,⟨(R u127 Z3250 127),Z7038,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4541 u120 120),(R (R Z7756 u98 98) u116 116),(R u79 Z755 79)⟩,⟨Z1495,(R Z5419 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2635 113),(R (R Z6552 u98 98) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R Z7147 u108 108),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R (R Z7164 u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4548,(R (R Z7762 u98 98) u108 108),(R u15 Z762 15)⟩,⟨Z1501,(R Z5451 u120 120),Z1501,Z1501⟩,⟨(R u20 Z2665 20),(R Z6566 u98 98),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z194,Z3745,Z7257,Z194⟩,⟨Z1032,(R (R Z4795 u72 72) u112 112),Z1032,Z1032⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5826 u103 103),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2946 113),(R Z6761 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,(R (R Z3993 u72 72) u90 90),(R Z7392 u116 116),Z471⟩,⟨(R Z1179 u88 88),Z4946,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨(R (R Z3123 u108 108) u116 116),Z6901,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4298 u112 112),Z7639,(R u79 Z646 79)⟩,⟨Z1364,(R (R Z5111 u90 90) u112 112),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6272,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z7044,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,Z7184,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4704,(R (R Z7846 u108 108) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1520,(R Z5540 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2743 113),Z6660,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3794,(R Z7287 u116 116),Z247⟩,⟨Z1074,(R (R Z4820 u72 72) u90 90),Z1074,Z1074⟩,⟨(R Z1893 u38 38),(R Z5866 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2990 u42 42),Z6785,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z512,(R Z4042 u72 72),(R (R Z7450 u98 98) u116 116),Z512⟩,⟨(R u24 Z1196 24),(R Z4974 u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2252,(R Z6160 u116 116),Z2252,Z2252⟩,⟨Z3182,(R Z6927 u108 108),Z3182,Z3182⟩⟩,⟨⟨Z690,(R Z4354 u112 112),(R Z7673 u108 108),Z690⟩,⟨(R u20 Z1396 20),Z5181,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2520 49),(R Z6332 u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3272 63),Z7067,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7218,(R u65 Z62 65)⟩,⟨Z943,(R Z4736 u72 72),Z943,Z943⟩,⟨(R Z1552 u90 90),(R Z5639 u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u102 Z2796 102),Z6712,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R Z7322 u98 98),(R u15 Z308 15)⟩,⟨(R u24 Z1090 24),(R Z4853 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5964,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z3045 127),Z6825,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,Z4104,(R Z7575 u116 116),Z565⟩,⟨(R Z1282 u90 90),Z5010,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2331,(R Z6196 u98 98),Z2331,Z2331⟩,⟨Z3212,Z6973,Z3212,Z3212⟩⟩,⟨⟨Z716,(R (R Z4411 u90 90) u120 120),Z7699,Z716⟩,⟨(R u20 Z1412 20),(R (R Z5336 u90 90) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2538 113),Z6446,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3347,(R Z7104 u116 116),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z7236,(R u65 Z115 65)⟩,⟨(R u20 Z978 20),(R Z4757 u72 72),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1654 u88 88),(R Z5706 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u24 Z2866 24),Z6737,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z421 1),Z3880,(R Z7343 u98 98),(R u1 Z421 1)⟩,⟨Z1122,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1122,Z1122⟩,⟨(R u106 Z2113 106),Z6034,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3087,(R Z6877 u108 108),Z3087,Z3087⟩⟩,⟨⟨Z605,Z4168,(R Z7607 u108 108),Z605⟩,⟨Z1300,(R (R Z5051 u112 112) u120 120),Z1300,Z1300⟩,⟨(R (R Z2374 u38 38) u42 42),Z6232,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3229,Z7025,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z743 79),(R Z4484 u103 103),(R Z7730 u116 116),(R u79 Z743 79)⟩,⟨Z1470,Z5407,Z1470,Z1470⟩,⟨(R (R Z2593 u98 98) u116 116),Z6512,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3434,Z7126,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,Z7168,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R Z4636 u103 103) u112 112),(R (R Z7767 u98 98) u116 116),(R u15 Z766 15)⟩,⟨Z1507,(R Z5496 u120 120),Z1507,Z1507⟩,⟨(R u49 Z2705 49),(R Z6584 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,Z7264,(R u1 Z206 1)⟩,⟨Z1049,(R (R Z4799 u72 72) u90 90),Z1049,Z1049⟩,⟨(R Z1786 u36 36),(R (R Z5835 u103 103) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2955 113),Z6766,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4000 u72 72),Z7411,(R Z482 u42 42)⟩,⟨(R u24 Z1184 24),Z4950,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2197,Z6104,Z2197,Z2197⟩,⟨(R u63 Z3136 63),Z6906,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4302 u120 120),(R Z7643 u98 98),(R u79 Z657 79)⟩,⟨Z1371,Z5127,Z1371,Z1371⟩,⟨(R Z2475 u40 40),(R Z6284 u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7050 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7189,(R u65 Z34 65)⟩,⟨(R u20 Z875 20),(R Z4716 u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1534,(R Z5572 u90 90),Z1534,Z1534⟩,⟨Z2753,Z6672,Z2753,Z2753⟩⟩,⟨⟨(R Z271 u38 38),Z3811,(R Z7291 u116 116),(R Z271 u38 38)⟩,⟨(R u24 Z1078 24),(R (R Z4824 u72 72) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z1906 102),(R (R Z5870 u112 112) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u106 Z2997 106),Z6807,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4052,Z7477,(R u15 Z519 15)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R Z4978 u90 90),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R Z2265 u42 42),Z6170,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3195,Z6934,Z3195,Z3195⟩⟩,⟨⟨Z695,Z4362,(R Z7680 u108 108),Z695⟩,⟨Z1400,Z5185,Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6348,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7073,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,Z7223,(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z4740 u72 72),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5658,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,Z6718,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3860,(R Z7329 u116 116),(R u15 Z318 15)⟩,⟨Z1094,(R Z4857 u72 72),Z1094,Z1094⟩,⟨(R Z1999 u40 40),Z5984,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3056 127),(R Z6829 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z580,Z4117,(R Z7583 u108 108),Z580⟩,⟨Z1287,(R (R Z5033 u103 103) u120 120),Z1287,Z1287⟩,⟨Z2342,Z6210,Z2342,Z2342⟩,⟨Z3216,Z6980,Z3216,Z3216⟩⟩,⟨⟨Z720,Z4426,(R Z7707 u108 108),Z720⟩,⟨Z1427,(R Z5349 u120 120),Z1427,Z1427⟩,⟨(R u49 Z2543 49),Z6460,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z7109,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R Z7243 u108 108),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z4764 u72 72) u112 112),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨Z1659,(R Z5739 u112 112),Z1659,Z1659⟩,⟨(R Z2880 u40 40),Z6744,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,Z7351,(R u65 Z434 65)⟩,⟨(R Z1126 u88 88),(R (R Z4902 u72 72) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2121,Z6044,Z2121,Z2121⟩,⟨Z3093,(R Z6882 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R Z614 u108 108),(R Z4178 u120 120),Z7622,(R Z614 u108 108)⟩,⟨Z1304,(R Z5055 u120 120),Z1304,Z1304⟩,⟨(R u102 Z2382 102),Z6244,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3237 63),(R Z7030 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4502 u120 120),(R (R Z7736 u98 98) u108 108),(R u79 Z747 79)⟩,⟨Z1479,(R (R Z5412 u112 112) u120 120),Z1479,Z1479⟩,⟨(R u49 Z2598 49),(R Z6524 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R (R Z7132 u98 98) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7172,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4676,Z7786,(R u79 Z787 79)⟩,⟨Z1512,(R Z5507 u120 120),Z1512,Z1512⟩,⟨(R u49 Z2717 49),Z6600,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7271,(R u65 Z226 65)⟩,⟨Z1057,(R Z4807 u72 72),Z1057,Z1057⟩,⟨(R u100 Z1799 100),Z5856,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2965,Z6771,Z2965,Z2965⟩⟩,⟨⟨Z486,(R Z4008 u72 72),Z7426,Z486⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z4962 u112 112),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2230,Z6120,Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6913,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R Z4314 u90 90),(R Z7651 u98 98),Z669⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨(R Z2479 u40 40),Z6292,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3264,Z7055,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7196,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4724 u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1541,(R (R Z5578 u90 90) u120 120),Z1541,Z1541⟩,⟨Z2775,(R Z6684 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u102 Z282 102),Z3820,Z7298,(R u102 Z282 102)⟩,⟨Z1082,(R (R Z4835 u72 72) u120 120),Z1082,Z1082⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5887,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u106 Z3008 106),Z6814,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4064,(R Z7482 u108 108),(R u79 Z544 79)⟩,⟨Z1239,Z4991,Z1239,Z1239⟩,⟨Z2300,Z6176,Z2300,Z2300⟩,⟨Z3200,Z6944,Z3200,Z3200⟩⟩,⟨⟨Z705,(R Z4376 u90 90),(R Z7685 u116 116),Z705⟩,⟨Z1404,(R Z5190 u120 120),Z1404,Z1404⟩,⟨(R u113 Z2529 113),(R Z6412 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7080,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,Z7227,(R u1 Z89 1)⟩,⟨Z969,(R (R Z4748 u72 72) u120 120),Z969,Z969⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5694 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2824 63),Z6727,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3866,Z7334,(R (R Z349 u72 72) u103 103)⟩,⟨Z1108,(R Z4889 u72 72),Z1108,Z1108⟩,⟨Z2095,Z6000,Z2095,Z2095⟩,⟨(R u127 Z3063 127),(R Z6836 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z589,Z4130,(R Z7591 u98 98),Z589⟩,⟨Z1292,(R Z5043 u112 112),Z1292,Z1292⟩,⟨Z2347,Z6220,Z2347,Z2347⟩,⟨Z3221,(R Z6989 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),Z4452,Z7721,(R u15 Z726 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5370 u120 120),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2547 49),Z6480,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3403,Z7114,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7247,(R u65 Z130 65)⟩,⟨(R u20 Z986 20),(R Z4784 u72 72),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5744 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2926 49),Z6748,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3918 u90 90),(R (R Z7357 u98 98) u108 108),(R u65 Z446 65)⟩,⟨(R u24 Z1130 24),Z4910,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2169 106),(R Z6062 u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3097,Z6889,Z3097,Z3097⟩⟩,⟨⟨Z618,Z4188,(R Z7626 u108 108),Z618⟩,⟨Z1308,(R Z5085 u120 120),Z1308,Z1308⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6250,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3247 63),(R Z7035 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4512,(R (R Z7743 u98 98) u108 108),(R u79 Z751 79)⟩,⟨Z1483,(R Z5416 u120 120),Z1483,Z1483⟩,⟨(R u113 Z2632 113),(R Z6540 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7137,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7178 u98 98),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4688,(R (R Z7809 u108 108) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1516,(R Z5519 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2732 113),(R Z6620 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,(R Z7283 u108 108),(R u65 Z237 65)⟩,⟨Z1064,(R Z4812 u72 72),Z1064,Z1064⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R Z5860 u120 120),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨Z2983,Z6777,Z2983,Z2983⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4034 u72 72) u112 112),Z7432,(R u106 Z498 106)⟩,⟨(R u24 Z1192 24),(R Z4967 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2240 u108 108),Z6140,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),Z6920,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z680,Z4326,Z7661,Z680⟩,⟨Z1392,Z5147,Z1392,Z1392⟩,⟨(R u49 Z2514 49),(R Z6312 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z7059,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7201,(R u1 Z42 1)⟩,⟨(R u20 Z922 20),Z4731,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1548 u90 90),(R Z5604 u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2779 u38 38),Z6700,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z3841,Z7305,(R u102 Z292 102)⟩,⟨Z1086,(R Z4843 u72 72),Z1086,Z1086⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5934 u108 108),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3025 63),Z6818,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4080,Z7569,(R u79 Z555 79)⟩,⟨Z1260,Z5006,Z1260,Z1260⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨Z3208,Z6965,Z3208,Z3208⟩⟩,⟨⟨Z711,(R Z4404 u90 90),(R Z7691 u98 98),Z711⟩,⟨(R u20 Z1408 20),(R Z5324 u120 120),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2534 113),(R Z6432 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z7097 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,Z7232,(R u1 Z101 1)⟩,⟨(R u20 Z974 20),(R Z4753 u72 72),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1629,Z5701,Z1629,Z1629⟩,⟨(R u127 Z2850 127),Z6731,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3875,Z7339,(R Z375 u40 40)⟩,⟨Z1112,(R Z4893 u72 72),Z1112,Z1112⟩,⟨(R Z2107 u42 42),(R Z6018 u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3079,(R Z6846 u98 98),Z3079,Z3079⟩⟩,⟨⟨Z594,Z4140,(R Z7595 u98 98),Z594⟩,⟨Z1296,(R Z5047 u112 112),Z1296,Z1296⟩,⟨Z2358,Z6226,Z2358,Z2358⟩,⟨Z3225,(R Z6999 u98 98),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),Z4462,(R Z7725 u108 108),(R u15 Z734 15)⟩,⟨Z1447,(R Z5395 u103 103),Z1447,Z1447⟩,⟨(R u49 Z2551 49),(R Z6496 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R Z7118 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3735,(R Z7253 u98 98),(R Z163 u36 36)⟩,⟨(R u20 Z990 20),(R Z4788 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5749 u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2932 49),Z6753,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3980 u72 72),(R Z7374 u116 116),(R u65 Z452 65)⟩,⟨Z1171,(R Z4918 u120 120),Z1171,Z1171⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6080,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R Z3119 u116 116),Z6895,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z631 15),Z4268,(R Z7631 u116 116),(R u15 Z631 15)⟩,⟨Z1341,(R Z5103 u90 90),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6256 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),Z7040,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4542 u120 120),(R Z7758 u98 98),(R u79 Z757 79)⟩,⟨Z1496,(R Z5420 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2636 113),(R Z6556 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7151,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R Z7165 u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),Z4550,(R (R Z7763 u98 98) u116 116),(R u15 Z763 15)⟩,⟨Z1503,(R Z5460 u112 112),Z1503,Z1503⟩,⟨(R Z2668 u36 36),(R Z6568 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3746,Z7259,(R u1 Z195 1)⟩,⟨Z1045,(R (R Z4796 u72 72) u120 120),Z1045,Z1045⟩,⟨Z1765,(R (R Z5828 u103 103) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2947 113),Z6762,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z473,(R (R Z3994 u72 72) u90 90),(R Z7395 u116 116),Z473⟩,⟨(R Z1180 u88 88),Z4947,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2191,Z6098,Z2191,Z2191⟩,⟨Z3124,Z6902,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),(R Z4299 u112 112),(R Z7640 u116 116),(R u79 Z647 79)⟩,⟨Z1366,(R (R Z5112 u90 90) u120 120),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6276 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z7045,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7185 u116 116),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4708,(R (R Z7847 u108 108) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1528,(R Z5541 u90 90),Z1528,Z1528⟩,⟨(R u113 Z2744 113),(R Z6664 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z261,Z3797,Z7288,Z261⟩,⟨Z1075,(R (R Z4821 u72 72) u90 90),Z1075,Z1075⟩,⟨(R Z1896 u38 38),(R Z5867 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2991 u42 42),(R Z6790 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4044 u72 72),Z7460,(R u15 Z513 15)⟩,⟨(R u24 Z1198 24),(R (R Z4975 u90 90) u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2261,Z6164,Z2261,Z2261⟩,⟨Z3184,(R Z6929 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z691,(R Z4356 u112 112),Z7676,Z691⟩,⟨Z1397,Z5182,Z1397,Z1397⟩,⟨(R u49 Z2521 49),Z6336,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3274 63),Z7069,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7219,(R u65 Z63 65)⟩,⟨Z960,(R (R Z4737 u72 72) u90 90),Z960,Z960⟩,⟨Z1553,Z5645,Z1553,Z1553⟩,⟨(R u102 Z2798 102),Z6713,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3855,Z7323,(R u15 Z309 15)⟩,⟨(R u24 Z1091 24),(R Z4854 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z1989,Z5966,Z1989,Z1989⟩,⟨(R u127 Z3049 127),(R Z6826 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z569,(R Z4108 u112 112),Z7576,Z569⟩,⟨(R Z1283 u90 90),Z5011,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2338,Z6200,Z2338,Z2338⟩,⟨Z3213,Z6976,Z3213,Z3213⟩⟩,⟨⟨Z717,(R (R Z4412 u90 90) u120 120),(R Z7702 u116 116),Z717⟩,⟨Z1413,(R (R Z5337 u90 90) u120 120),Z1413,Z1413⟩,⟨(R u113 Z2540 113),Z6448,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z7106,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,Z7237,(R u65 Z116 65)⟩,⟨(R u20 Z979 20),(R (R Z4760 u72 72) u103 103),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1655,Z5707,Z1655,Z1655⟩,⟨Z2870,(R Z6738 u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z424 1),Z3881,Z7344,(R u1 Z424 1)⟩,⟨(R Z1123 u88 88),(R (R Z4899 u72 72) u112 112),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u106 Z2115 106),Z6036,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3088,(R Z6878 u116 116),Z3088,Z3088⟩⟩,⟨⟨Z608,Z4172,Z7611,Z608⟩,⟨Z1301,(R Z5052 u112 112),Z1301,Z1301⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6234,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3232 63),Z7026,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4492,(R Z7731 u116 116),(R u79 Z744 79)⟩,⟨Z1471,(R Z5408 u112 112),Z1471,Z1471⟩,⟨Z2594,(R Z6516 u108 108),Z2594,Z2594⟩,⟨Z3436,Z7127,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,Z7169,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z4640 u103 103) u120 120),(R Z7768 u98 98),(R u15 Z767 15)⟩,⟨Z1508,Z5502,Z1508,Z1508⟩,⟨(R u49 Z2706 49),Z6588,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,Z7266,(R u1 Z213 1)⟩,⟨Z1051,(R Z4800 u72 72),Z1051,Z1051⟩,⟨(R Z1787 u36 36),(R Z5853 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2956 113),Z6767,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4002 u72 72),Z7422,(R Z483 u42 42)⟩,⟨(R u24 Z1185 24),Z4951,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R u63 Z3140 63),Z6908,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4303 u120 120),(R Z7646 u98 98),(R u79 Z658 79)⟩,⟨Z1375,Z5133,Z1375,Z1375⟩,⟨(R Z2476 u40 40),Z6286,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3260 127),Z7051,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7190,Z35⟩,⟨(R u20 Z879 20),(R Z4720 u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1535,(R (R Z5573 u90 90) u112 112),Z1535,Z1535⟩,⟨Z2764,(R Z6676 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z272 u38 38),Z3813,Z7292,(R Z272 u38 38)⟩,⟨(R u24 Z1079 24),(R (R Z4825 u72 72) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z1923 u103 103),(R Z5871 u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3002,Z6809,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),Z4058,Z7478,(R u15 Z531 15)⟩,⟨(R u24 Z1202 24),Z4980,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6171,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3196,Z6935,Z3196,Z3196⟩⟩,⟨⟨Z697,Z4364,(R Z7681 u108 108),Z697⟩,⟨Z1401,Z5186,Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6404,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7076,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7224 u116 116),(R u65 Z69 65)⟩,⟨(R Z965 u84 84),(R Z4745 u72 72),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5660 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2814 63),Z6719,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,Z7331,(R u15 Z320 15)⟩,⟨Z1095,(R Z4858 u72 72),Z1095,Z1095⟩,⟨(R Z2001 u40 40),Z5988,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3057 127),Z6831,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z581,Z4119,(R Z7585 u116 116),Z581⟩,⟨Z1289,(R Z5034 u103 103),Z1289,Z1289⟩,⟨Z2343,Z6212,Z2343,Z2343⟩,⟨Z3217,Z6981,Z3217,Z3217⟩⟩,⟨⟨Z721,Z4428,(R Z7709 u116 116),Z721⟩,⟨Z1430,Z5350,Z1430,Z1430⟩,⟨(R u49 Z2544 49),Z6464,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,Z7244,(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R (R Z4765 u72 72) u120 120),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5740 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2912,(R Z6745 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3885,Z7352,(R u65 Z437 65)⟩,⟨Z1127,(R Z4903 u72 72),Z1127,Z1127⟩,⟨Z2125,Z6052,Z2125,Z2125⟩,⟨Z3094,Z6883,Z3094,Z3094⟩⟩,⟨⟨(R Z615 u108 108),(R Z4180 u120 120),(R Z7623 u108 108),(R Z615 u108 108)⟩,⟨Z1305,Z5056,Z1305,Z1305⟩,⟨(R u102 Z2383 102),Z6246,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3238 63),(R Z7031 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4504 u120 120),(R (R Z7738 u98 98) u116 116),(R u79 Z748 79)⟩,⟨Z1480,(R Z5413 u112 112),Z1480,Z1480⟩,⟨(R u49 Z2606 49),Z6528,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3454,(R (R Z7134 u98 98) u116 116),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7175,(R u65 Z21 65)⟩,⟨(R u79 Z790 79),(R Z4680 u112 112),(R Z7795 u116 116),(R u79 Z790 79)⟩,⟨Z1513,(R Z5509 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2719 49),Z6608,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R Z7278 u108 108),(R u65 Z227 65)⟩,⟨Z1058,(R (R Z4809 u72 72) u112 112),Z1058,Z1058⟩,⟨(R u100 Z1800 100),(R (R Z5857 u112 112) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2969,(R Z6774 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4020 u72 72) u103 103),Z7428,(R u106 Z489 106)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z4963 u120 120),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R Z2236 u108 108),Z6128,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6914 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4316 u90 90),Z7652,Z671⟩,⟨Z1388,Z5143,Z1388,Z1388⟩,⟨(R u49 Z2509 49),Z6300,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z7056,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7197 u108 108),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4726 u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1542,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1542,Z1542⟩,⟨(R Z2776 u38 38),(R Z6688 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3823,Z7299,(R u102 Z283 102)⟩,⟨Z1083,(R Z4836 u72 72),Z1083,Z1083⟩,⟨(R u102 Z1958 102),Z5890,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z3013 u90 90),(R Z6815 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4068 u90 90),(R Z7486 u116 116),(R u79 Z545 79)⟩,⟨Z1242,Z4997,Z1242,Z1242⟩,⟨Z2301,Z6182,Z2301,Z2301⟩,⟨Z3201,Z6945,Z3201,Z3201⟩⟩,⟨⟨Z707,(R Z4378 u90 90),(R Z7686 u116 116),Z707⟩,⟨(R u20 Z1405 20),(R Z5191 u120 120),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2530 113),Z6416,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,Z7081,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R Z7228 u98 98),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z4749 u72 72),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5695 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2826 63),(R Z6728 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z356 24),Z3868,Z7335,(R u24 Z356 24)⟩,⟨Z1109,(R (R Z4890 u72 72) u112 112),Z1109,Z1109⟩,⟨Z2096,Z6008,Z2096,Z2096⟩,⟨Z3068,Z6837,Z3068,Z3068⟩⟩,⟨⟨Z590,Z4132,(R (R Z7592 u98 98) u108 108),Z590⟩,⟨Z1293,(R Z5044 u120 120),Z1293,Z1293⟩,⟨Z2348,(R Z6222 u116 116),Z2348,Z2348⟩,⟨Z3222,Z6990,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z727 15),(R Z4456 u112 112),Z7722,(R u15 Z727 15)⟩,⟨(R Z1443 u90 90),Z5371,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2548 49),(R Z6484 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R Z7115 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3726,(R Z7248 u98 98),Z141⟩,⟨(R u24 (R u20 Z987 20) 24),(R (R Z4785 u72 72) u90 90),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5745,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2927 49),Z6749,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3958 u112 112),(R (R Z7359 u98 98) u116 116),(R u65 Z447 65)⟩,⟨Z1148,Z4915,Z1148,Z1148⟩,⟨(R u106 Z2172 106),(R Z6064 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3101,Z6890,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),Z4254,(R Z7627 u116 116),(R u15 Z621 15)⟩,⟨Z1309,Z5087,Z1309,Z1309⟩,⟨(R u106 Z2393 106),Z6251,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3248 127),Z7036,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4538 u112 112),(R (R Z7745 u98 98) u116 116),(R u79 Z752 79)⟩,⟨Z1490,Z5417,Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R Z6545 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R Z7142 u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7179,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4692,(R Z7811 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1517,(R Z5521 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2733 113),Z6624,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R (R Z7284 u108 108) u116 116),(R u65 Z238 65)⟩,⟨Z1070,(R (R Z4813 u72 72) u90 90),Z1070,Z1070⟩,⟨Z1871,(R Z5861 u120 120),Z1871,Z1871⟩,⟨(R Z2986 u42 42),Z6778,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4036 u72 72) u112 112),Z7433,(R u106 Z500 106)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R Z4968 u90 90),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2241,Z6148,Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z6921,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z682,Z4346,(R Z7662 u108 108),Z682⟩,⟨Z1393,(R Z5170 u103 103),Z1393,Z1393⟩,⟨(R u49 Z2515 49),Z6316,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z7063 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7215,(R u1 Z43 1)⟩,⟨(R u20 Z925 20),Z4732,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1549 u90 90),Z5606,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u102 Z2787 102),(R Z6704 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3842,Z7306,(R u102 Z293 102)⟩,⟨(R u24 Z1087 24),(R (R Z4845 u72 72) u112 112),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5942 u116 116),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3036 63),(R Z6819 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4092 u103 103),Z7572,(R u79 Z556 79)⟩,⟨Z1273,Z5007,Z1273,Z1273⟩,⟨Z2318,Z6190,Z2318,Z2318⟩,⟨Z3209,Z6967,Z3209,Z3209⟩⟩,⟨⟨Z713,(R (R Z4408 u90 90) u112 112),(R (R Z7692 u98 98) u108 108),Z713⟩,⟨(R u20 Z1409 20),(R Z5327 u90 90),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2535 113),Z6436,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z7098,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R Z7233 u108 108),(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z975 20) 24),(R (R Z4754 u72 72) u90 90),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z1644,(R (R Z5702 u112 112) u120 120),Z1644,Z1644⟩,⟨(R (R Z2855 u103 103) u120 120),Z6732,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z3876,(R Z7340 u116 116),Z406⟩,⟨Z1119,(R (R Z4894 u72 72) u112 112),Z1119,Z1119⟩,⟨(R Z2108 u42 42),(R Z6020 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3083,(R Z6847 u98 98),Z3083,Z3083⟩⟩,⟨⟨Z599,Z4142,(R Z7596 u98 98),Z599⟩,⟨Z1297,(R Z5048 u120 120),Z1297,Z1297⟩,⟨Z2364,Z6227,Z2364,Z2364⟩,⟨Z3226,Z7003,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z735 15),Z4464,(R Z7726 u108 108),(R u15 Z735 15)⟩,⟨Z1452,(R Z5404 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2572 113),Z6497,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,Z7119,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3737,(R (R Z7254 u98 98) u116 116),(R u100 Z176 100)⟩,⟨Z1023,(R (R Z4791 u72 72) u103 103),Z1023,Z1023⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5750 u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2935,(R Z6754 u98 98),Z2935,Z2935⟩⟩,⟨⟨Z455,(R Z3986 u72 72),(R (R Z7389 u108 108) u116 116),Z455⟩,⟨Z1174,Z4919,Z1174,Z1174⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6084 u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z3120 u108 108),(R Z6898 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z632 15),Z4270,Z7632,(R u15 Z632 15)⟩,⟨Z1343,(R Z5104 u90 90),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6260,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z7041,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4543 u120 120),(R (R Z7759 u98 98) u108 108),(R u15 Z759 15)⟩,⟨Z1497,(R (R Z5428 u90 90) u120 120),Z1497,Z1497⟩,⟨(R Z2645 u116 116),(R (R Z6560 u98 98) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3467,(R Z7158 u108 108),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35970 ok35970)

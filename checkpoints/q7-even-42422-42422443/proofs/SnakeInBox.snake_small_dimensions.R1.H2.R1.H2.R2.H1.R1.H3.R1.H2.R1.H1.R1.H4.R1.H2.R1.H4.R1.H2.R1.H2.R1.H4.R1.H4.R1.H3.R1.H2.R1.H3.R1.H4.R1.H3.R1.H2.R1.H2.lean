import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s27697 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119857706909712) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 1134992876326748188) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 66526963769417) (lf 891817740988891178) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727732019261) (lf 909830483788398628) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13624270987) (lf 117658683621440) (lf 13624270987) (lf 13624270987)) (node (lf 104465887019158) (lf 13422362688) (lf 104465887019158) (lf 104465887019158)) (node (lf 778327) (lf 1062957277017636932) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 7231970451485188653106) (lf 3195139) (lf 3195139))) (node (node (lf 10537345173) (lf 1135009369000722448) (lf 10537345173) (lf 10537345173)) (node (lf 680003) (lf 981897975981359182) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 76969572335628) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178809) (lf 8117459212916736180292) (lf 3178809) (lf 3178809))) (node (node (lf 103914386186389) (lf 10201169944) (lf 103914386186389) (lf 103914386186389)) (node (lf 1053955576127045770) (lf 105013293023252) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250681444) (lf 882786895388786708) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3440993))) (node (node (node (lf 1597575) (lf 1008895936929988632) (lf 1597575) (lf 1597575)) (node (lf 1053944578863022218) (lf 16643981358) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136903761928345) (lf 909832140035276850) (lf 136903761928345) (lf 136903761928345)) (node (lf 141304224719085) (lf 972888576092618788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537246853) (lf 113262784806990) (lf 10537246853) (lf 10537246853)) (node (lf 67624059232283) (lf 1135030259721961536) (lf 67624059232283) (lf 67624059232283)) (node (lf 9445746397716005191840) (lf 1098987173548294214) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440913) (lf 1062952873400696888) (lf 3440913) (lf 3440913))) (node (node (lf 12282159251) (lf 981897974504865808) (lf 12282159251) (lf 12282159251)) (node (lf 56630687899719) (lf 138555109113976) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250187) (lf 882782497342423052) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 9002983993249698086980) (lf 3522881) (lf 3522881))) (node (node (lf 8117414157133615939724) (lf 85767007617052) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893198023) (lf 6375653412) (lf 13893198023) (lf 13893198023)) (node (lf 16712130803) (lf 7305757411287486660628) (lf 16712130803) (lf 16712130803)) (lf 3342701))) (node (node (node (lf 10000375941) (lf 89620667564060) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 12214435894) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 122610042732600) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 107756703383590) (lf 1007727) (lf 1007727))) (node (node (lf 1224996691971784716) (lf 1135024764781297750) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723570860061) (lf 13422690376) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 115461539561554) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 1062960569982206008) (lf 3359007) (lf 3359007))) (node (node (lf 119307817394325) (lf 6862891440528599253016) (lf 119307817394325) (lf 119307817394325)) (node (lf 8486466157489772093634) (lf 105012756004876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211047) (lf 7453367388276404027404) (lf 7584211047) (lf 7584211047)) (node (lf 3195211) (lf 8707836091368343273546) (lf 3195211) (lf 3195211))) (node (node (lf 1269911) (lf 85767007764508) (lf 1269911) (lf 1269911)) (node (lf 12470512453668770955282) (lf 115455096930340) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024313) (lf 972858890352525332) (lf 70926621024313) (lf 70926621024313)) (lf 3375481))) (node (node (node (lf 1253509) (lf 1008906383028650038) (lf 1253509) (lf 1253509)) (node (lf 16443220117) (lf 1008908577555349562) (lf 16443220117) (lf 16443220117)) (node (lf 68725718491165) (lf 990896933999181884) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067577) (lf 909820588183715882) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013723795) (lf 900805692213133328) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 16912449612) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1062970465587028060) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 7453376421863937851452) (lf 3162411) (lf 3162411))) (node (node (lf 14698111115) (lf 9297978751853001097240) (lf 14698111115) (lf 14698111115)) (node (lf 1646789) (lf 909804096918732812) (lf 1646789) (lf 1646789)) (node (lf 7852679251) (lf 8117540246923703418892) (lf 7852679251) (lf 7852679251)) (lf 3211609)) (node (node (lf 4362346513) (lf 8043708243428550230044) (lf 4362346513) (lf 4362346513)) (node (lf 135804250415255) (lf 107758515421222) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 891810587452260388) (lf 2056315) (lf 2056315)) (lf 3506559)))) (node (node (node (node (lf 548871) (lf 136350381572112) (lf 548871) (lf 548871)) (node (lf 56628003266567) (lf 1116992771199516718) (lf 56628003266567) (lf 56628003266567)) (node (lf 12691900407449987498056) (lf 972882534281707562) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727329366109) (lf 103361072824356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7453250302387237781643) (lf 136350381572160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558553) (lf 136347495530560) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 909835989198389318) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 7969876243231931924530) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 123151745286160) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 909804095509135372) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 7748542345840383574084) (lf 3391803) (lf 3391803))) (node (node (lf 121508719730843) (lf 9150512885654113337368) (lf 121508719730843) (lf 121508719730843)) (node (lf 59928551710789) (lf 891794096455729172) (lf 59928551710789) (lf 59928551710789)) (node (lf 1675407239156768868) (lf 7231925398996240449556) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3539297))) (node (node (node (lf 1335443) (lf 1116999920173121560) (lf 1335443) (lf 1335443)) (node (lf 15906349227) (lf 102266795671606) (lf 15906349227) (lf 15906349227)) (node (lf 1117012018962432152) (lf 105015306682418) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104664527069) (lf 1098989367538040868) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1140973575) (lf 14631329882) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550600218) (lf 927851479636213832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 972888576562495562) (lf 876647) (lf 876647)) (node (lf 3424531) (lf 945863679390810168) (lf 3424531) (lf 3424531))) (node (node (lf 14429905047) (lf 14362001424) (lf 14429905047) (lf 14429905047)) (node (lf 98530627489893313900199942) (lf 9298167939321234718810) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 990868890009927692) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 1098986069003403332) (lf 3227973) (lf 3227973))) (node (node (lf 778273) (lf 7379517370382741323804) (lf 778273) (lf 778273)) (node (lf 13893165199) (lf 97862910623780) (lf 13893165199) (lf 13893165199)) (node (lf 16577880279) (lf 846758100785922068) (lf 16577880279) (lf 16577880279)) (lf 3441009))) (node (node (node (lf 2617368583) (lf 107214597963822) (lf 2617368583) (lf 2617368583)) (node (lf 11289920815357227327522) (lf 8265069186607118663734) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9224371956933029609626) (lf 129755190755384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 891820483057057830) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1812111379) (lf 1117015865977405536) (lf 1812111379) (lf 1812111379)) (node (lf 1423205656064114716) (lf 8265105225299742343240) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990851) (lf 1098993765584724050) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 1062968266563715128) (lf 3490079) (lf 3490079))) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 860285394758287372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 882782499758440460) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 9003074068540780544074) (lf 3342667) (lf 3342667))) (node (node (lf 1237135) (lf 1116978477548437532) (lf 1237135) (lf 1237135)) (node (lf 1089990970954113218) (lf 120952655151140) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950812216) (lf 1062930883168501780) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3539321))) (node (node (node (lf 109961364422788) (lf 102265520652346) (lf 109961364422788) (lf 109961364422788)) (node (lf 134153036513428) (lf 7896107285733515526202) (lf 134153036513428) (lf 134153036513428)) (node (lf 105181121531399715726917660) (lf 1062952873400983612) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658034801) (lf 7453331375972059414570) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 1134992876326060048) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 1008926169741606988) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 134153237332072) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 7969903270327254335548) (lf 3326251) (lf 3326251))) (node (node (lf 33537051025429) (lf 9297996766251510611992) (lf 33537051025429) (lf 33537051025429)) (node (lf 50033081294923) (lf 972854491702034444) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255332403) (lf 990868890815528972) (lf 8255332403) (lf 8255332403)) (lf 3359067)) (node (node (lf 15100813469) (lf 117658213859356) (lf 15100813469) (lf 15100813469)) (node (lf 9076798002144061571270) (lf 118760074313766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 103358120001572) (lf 16980599027) (lf 16980599027)) (lf 107212852920336)))) (node (node (node (node (lf 1106053) (lf 819744752580083736) (lf 1106053) (lf 1106053)) (node (lf 32438747488267) (lf 109956263641134) (lf 32438747488267) (lf 32438747488267)) (node (lf 136904298930391) (lf 1098983323848310826) (lf 136904298930391) (lf 136904298930391)) (node (lf 114852675792889672658419804) (lf 945863679390810148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 42332338626565) (lf 1008916278633300040) (lf 42332338626565) (lf 42332338626565)) (node (lf 1405158271937331224) (lf 14630469696) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 106390194929471084095537184) (lf 972886383981690950) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3383707) (lf 9002902918560800620594) (lf 3383707) (lf 3383707))) (node (node (lf 3691175955) (lf 109956263641104) (lf 3691175955) (lf 3691175955)) (node (lf 97926681079912863791333380) (lf 14630649946) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8255266859) (lf 1062926485121433612) (lf 8255266859) (lf 8255266859)) (node (lf 3244349) (lf 8707773037675025088580) (lf 3244349) (lf 3244349))) (node (node (lf 121506840682637) (lf 10201464856) (lf 121506840682637) (lf 121506840682637)) (node (lf 59928551710733) (lf 972882532805312532) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980582645) (lf 891794094777892884) (lf 16980582645) (lf 16980582645)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 837759151358033948) (lf 2483134469) (lf 2483134469)) (node (lf 1941645) (lf 900819985864589366) (lf 1941645) (lf 1941645)) (node (lf 104576584825608357357961242) (lf 107756703440952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 1062968266563715108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154239495) (lf 917571) (lf 3154239495) (lf 3154239495)) (node (lf 7010609527555859234970) (lf 1008916274136842312) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 111057654505546) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 1062957271447273528) (lf 3326229) (lf 3326229))) (node (node (lf 48932092846101) (lf 16912449552) (lf 48932092846101) (lf 48932092846101)) (node (lf 118211393167559) (lf 12818571300) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429734148749317144652) (lf 7231970430594467725324) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162439) (lf 7969939304621831503942) (lf 3162439) (lf 3162439))) (node (node (lf 188431) (lf 9297978754052024352796) (lf 188431) (lf 188431)) (node (lf 1687752) (lf 103360468844580) (lf 1687752) (lf 1687752)) (node (lf 16577650871) (lf 882786897804951572) (lf 16577650871) (lf 16577650871)) (lf 3539313))) (node (node (node (lf 1171591) (lf 1597486) (lf 1171591) (lf 1171591)) (node (lf 12282388627) (lf 12214730806) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057755) (lf 882808887433527356) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 990899676335603750) (lf 2105535) (lf 2105535))) (node (node (lf 3422773267) (lf 702645106632753168) (lf 3422773267) (lf 3422773267)) (node (lf 16980091067) (lf 963883575726948428) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 118754235899992) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 129749620686904) (lf 3227941) (lf 3227941))) (node (node (lf 6107389979) (lf 83567179055128) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745223) (lf 860290892316508172) (lf 57730333745223) (lf 57730333745223)) (node (lf 70926084186217) (lf 7969885229540465754124) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539279) (lf 1062968266563846232) (lf 3539279) (lf 3539279))) (node (node (lf 1318945) (lf 9150485866255372320796) (lf 1318945) (lf 1318945)) (node (lf 8929206034056095482002) (lf 129749620613156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 103358119854116) (lf 136905775554777) (lf 136905775554777)) (lf 3391869))) (node (node (node (lf 2885787659) (lf 102265521045562) (lf 2885787659) (lf 2885787659)) (node (lf 65424767508531) (lf 12483166266) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103322218653) (lf 909834883244310596) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 7969876238833885413418) (lf 8657969217) (lf 8657969217))) (node (node (lf 1243008891927830546) (lf 900819985864507408) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11806208975238779568160) (lf 1135030259721961548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 666609713080860684) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 8117540273311982485564) (lf 3162419) (lf 3162419))) (node (node (lf 51129237020685) (lf 10201071640) (lf 51129237020685) (lf 51129237020685)) (node (lf 99739700883462732043010058) (lf 76972794044428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662547) (lf 81367618846740) (lf 16443662547) (lf 16443662547)) (lf 3178845)) (node (node (lf 319523) (lf 136349911810076) (lf 319523) (lf 319523)) (node (lf 9076798001593970114710) (lf 129755190755366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 115454224302116) (lf 16846315739) (lf 16846315739)) (lf 102265520603152)))) (node (node (node (node (lf 1597573) (lf 107212584779800) (lf 1597573) (lf 1597573)) (node (lf 10994736881380117200906) (lf 14362001454) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 136903762043033) (lf 882810542271004722) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105067245805) (lf 1062957271447273508) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9887797112474236461066) (lf 10939662412) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1531963) (lf 16912449600) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 108864469794886) (lf 17248821469) (lf 17248821469)) (node (lf 3293453) (lf 909830483788398648) (lf 3293453) (lf 3293453))) (node (node (lf 10268893331) (lf 1117002666804314128) (lf 10268893331) (lf 10268893331)) (node (lf 109964384813188) (lf 136354475212896) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726091) (lf 1062926485121449996) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 8707809066472044118084) (lf 3408193) (lf 3408193))) (node (node (lf 121508719730829) (lf 1116976278525575192) (lf 121508719730829) (lf 121508719730829)) (node (lf 59929625468941) (lf 81370840555540) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023543) (lf 81370840236052) (lf 2023543) (lf 2023543)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 10940022812) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 100063074844726) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439131) (lf 108858027065400) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872510601273245884) (lf 134148204068900) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 113259295359110) (lf 16913031292) (lf 113259295359110) (lf 113259295359110)) (node (lf 9224227823600260169882) (lf 8265069196502723313736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1098989367538212938) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 108858631045176) (lf 3375389) (lf 3375389))) (node (node (lf 10268893333) (lf 1135030259721961488) (lf 10268893333) (lf 10268893333)) (node (lf 118210990497927) (lf 860268902083624972) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 7969840193544191967244) (lf 16980484331) (lf 16980484331)) (node (lf 3293511) (lf 945866979402203210) (lf 3293511) (lf 3293511))) (node (node (lf 1319067) (lf 8264979100320919928860) (lf 1319067) (lf 1319067)) (node (lf 63228026183699) (lf 108858027065380) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528440295481) (lf 7969903248337021779988) (lf 66528440295481) (lf 66528440295481)) (lf 3277173))) (node (node (node (lf 13355901063) (lf 837769597188259894) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 1116992771199991862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 909830485197799484) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 990900775847247910) (lf 2023663) (lf 2023663))) (node (node (lf 10134659219) (lf 1008889885857349648) (lf 10134659219) (lf 10134659219)) (node (lf 1548445) (lf 14630469708) (lf 1548445) (lf 1548445)) (node (lf 7852630117) (lf 1098997064119607384) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 7748515319844572790844) (lf 3162407) (lf 3162407))) (node (node (lf 14698127515) (lf 819738700165857304) (lf 14698127515) (lf 14698127515)) (node (lf 14564270279) (lf 891817738975625228) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200723052) (lf 8117477196528920117260) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277139)) (node (node (lf 6509830173) (lf 1008892084881031196) (lf 6509830173) (lf 6509830173)) (node (lf 135804250415315) (lf 105015306240038) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284696) (lf 972870983906312228) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 3359103))) (node (node (node (lf 10403029131) (lf 13086851136) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258023) (lf 9298167921729048674362) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553297944732) (lf 972885278027612228) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018081) (lf 882803388063350834) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657363) (lf 1135007169977434128) (lf 86321931657363) (lf 86321931657363)) (node (lf 1597507) (lf 13825343566) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 7453151215494289850380) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 1062952873401057340) (lf 3326259) (lf 3326259))) (node (node (lf 85837127537679366701088780) (lf 1116976278525181976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 1098955282677751820) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 972858889278357524) (lf 16846315731) (lf 16846315731)) (lf 3342685)) (node (node (lf 1466531) (lf 9150548916650155622428) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 105014769418282) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846119099) (lf 129749620293668) (lf 16846119099) (lf 16846119099)) (lf 1335312))))) (node (node (node (node (node (lf 155653) (lf 123156241842192) (lf 155653) (lf 155653)) (node (lf 1315106069256880132) (lf 9298275991627431346204) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53332287234073) (lf 891806191083634730) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926889558125) (lf 945859281344233508) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11476885643) (lf 119857706909760) (lf 11476885643) (lf 11476885643)) (node (lf 135252682399922) (lf 1117002666804314176) (lf 135252682399922) (lf 135252682399922)) (node (lf 778319) (lf 1062957271447494724) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 846774593460338738) (lf 3219847) (lf 3219847))) (node (node (lf 10268876933) (lf 109955995140112) (lf 10268876933) (lf 10268876933)) (node (lf 1614019) (lf 9298140911126400680014) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 846753699786424332) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277113) (lf 891820485338775620) (lf 3277113) (lf 3277113))) (node (node (lf 121506572230805) (lf 1008889885857775640) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173196812426) (lf 860290892853379092) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1675407239156768882) (lf 1098959680723795988) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3473761))) (node (node (node (lf 1204363) (lf 1008913529116033048) (lf 1204363) (lf 1204363)) (node (lf 1548459) (lf 16912449582) (lf 1548459) (lf 1548459)) (node (lf 1117015867454570696) (lf 909824987639660594) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141304224719069) (lf 990902974870536228) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85771370446980) (lf 1117005970372755534) (lf 85771370446980) (lf 85771370446980)) (node (lf 32439015923739) (lf 136347495825472) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 1098987168514957382) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 1098981670956531768) (lf 3457297) (lf 3457297))) (node (node (lf 14429642899) (lf 113257214492688) (lf 14429642899) (lf 14429642899)) (node (lf 47833655336967) (lf 8265123247394833252438) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846250155) (lf 891789696731381772) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 990899677141106756) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 10469359644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16040714443) (lf 105014769303588) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 7453331363877431509012) (lf 16712130791) (lf 16712130791)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 85769423708188) (lf 13221601413) (lf 13221601413)) (node (lf 32439284424723) (lf 1008906378532192310) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675210) (lf 120959097602104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 118753161838630) (lf 1007711) (lf 1007711))) (node (node (lf 149535729000462) (lf 1117012567442522202) (lf 149535729000462) (lf 149535729000462)) (node (lf 68723839311901) (lf 136352864600136) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 115455701016658) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 972892974139195448) (lf 3408159) (lf 3408159))) (node (node (lf 14563877013) (lf 702645109048705048) (lf 14563877013) (lf 14563877013)) (node (lf 7896134315035445444742) (lf 76972189597708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 7748515293456293724172) (lf 7584211023) (lf 7584211023)) (node (lf 3244363) (lf 990902975675990090) (lf 3244363) (lf 3244363))) (node (node (lf 1269903) (lf 10469507100) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222074355730) (lf 118760074313764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926620893241) (lf 8707836061681529323540) (lf 70926620893241) (lf 70926620893241)) (lf 3424633))) (node (node (node (lf 13490135173) (lf 1116992774085738550) (lf 13490135173) (lf 13490135173)) (node (lf 12617924756) (lf 102262098100282) (lf 12617924756) (lf 12617924756)) (node (lf 12839492374438441861196) (lf 105015977771068) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658067569) (lf 972870983906426922) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161207443) (lf 85767007469584) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 981902372551442508) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1098999263142862940) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 7969885255928744820796) (lf 3244331) (lf 3244331))) (node (node (lf 14698373275) (lf 837753097870065688) (lf 14698373275) (lf 14698373275)) (node (lf 14564270277) (lf 945860934504169484) (lf 14564270277) (lf 14564270277)) (node (lf 7852679219) (lf 972854492306014220) (lf 7852679219) (lf 7852679219)) (lf 3277145)) (node (node (lf 6509830161) (lf 8265069172313467502620) (lf 6509830161) (lf 6509830161)) (node (lf 135804116164807) (lf 108864469516326) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 909824986230177828) (lf 8389615707) (lf 8389615707)) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 138549404860432) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 12482723886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12691792317210438467608) (lf 972870984376451114) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727329366077) (lf 1062952873400696868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1155085) (lf 136352529055808) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 13825065024) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 909835982755938374) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 882803390479368242) (lf 3318163) (lf 3318163))) (node (node (lf 1677910023) (lf 7516717072) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 14362214486) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 945832893064970252) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 7969903274725300846660) (lf 3473723) (lf 3473723))) (node (node (lf 88521223348365) (lf 117657945423896) (lf 88521223348365) (lf 88521223348365)) (node (lf 42336231399437) (lf 909808494965243924) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028083) (lf 7305712375291212873748) (lf 139104933028083) (lf 139104933028083)) (lf 3162467))) (node (node (node (lf 1597587) (lf 1134996726496591896) (lf 1597587) (lf 1597587)) (node (lf 15906201741) (lf 837769593765707830) (lf 15906201741) (lf 15906201741)) (node (lf 1117015867454455960) (lf 1062947375842844722) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139104664527037) (lf 972892974139195428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3154255887) (lf 15033983072) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648923) (lf 13422395464) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 990902981514461258) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 972885277557686328) (lf 3178773) (lf 3178773))) (node (node (lf 7896026202252887867526) (lf 15033171984) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217785703672605851654) (lf 9298276025712291807322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722712141) (lf 76972793724940) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260741) (lf 9003074065242245660740) (lf 3260741) (lf 3260741))) (node (node (lf 221207) (lf 100066027552796) (lf 221207) (lf 221207)) (node (lf 8781650092016033906830) (lf 12818251812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 8707709960891962720276) (lf 16577880247) (lf 16577880247)) (lf 3457393))) (node (node (node (lf 2617434119) (lf 113262784528430) (lf 2617434119) (lf 2617434119)) (node (lf 11289920813158002606098) (lf 117659958689846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 129749620613176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 909834881834975270) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 136350381572208) (lf 3422724115) (lf 3422724115)) (node (lf 1423205656265465884) (lf 8265123239698251857992) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990819) (lf 990910678095855704) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 1098997064119550008) (lf 3522847) (lf 3522847))) (node (node (lf 3959660571) (lf 9150287705672744402968) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 801717705861644300) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 8707745985290935238668) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 972892975212986450) (lf 3359055) (lf 3359055))) (node (node (lf 1564823) (lf 7600959364060951412764) (lf 1564823) (lf 1564823)) (node (lf 981902380672499858) (lf 12818645028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643491687329514818043960) (lf 1098959680724336660) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 3187075))) (node (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (node (lf 16376103060) (lf 9298059835337991585850) (lf 16376103060) (lf 16376103060)) (node (lf 139103322218715) (lf 891820491177246788) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034785) (lf 846770195413827626) (lf 8658034785) (lf 8658034785))) (node (node (lf 1220629) (lf 100059182383120) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 1135026961187029068) (lf 1564859) (lf 1564859)) (node (lf 134156258156740) (lf 134148204068959) (lf 134156258156740) (lf 134156258156740)) (node (lf 3359023) (lf 909830485801779260) (lf 3359023) (lf 3359023))) (node (node (lf 18143888187405) (lf 900803493190172696) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979623499) (lf 990896930777956364) (lf 58829979623499) (lf 58829979623499)) (node (lf 7718199347) (lf 8707854071681992327180) (lf 7718199347) (lf 7718199347)) (lf 3391835)) (node (node (lf 15100813465) (lf 119857237147676) (lf 15100813465) (lf 15100813465)) (node (lf 8191327264458147414166) (lf 120959097602086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 107756703383588) (lf 16980599019) (lf 16980599019)) (lf 13086605328)))) (node (node (node (node (lf 1138821) (lf 878301993096364056) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 13422362670) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709622509721) (lf 105015306289202) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852675792889672658419772) (lf 972885277557686308) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 42333143965709) (lf 1335372) (lf 42333143965709) (lf 42333143965709)) (node (lf 1405189058732695606) (lf 15033172032) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12987084341976450695200) (lf 972886377539240006) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408135) (lf 909824988243640370) (lf 3408135) (lf 3408135))) (node (node (lf 3691175943) (lf 927851479636181008) (lf 3691175943) (lf 3691175943)) (node (lf 11953940559313576148996) (lf 136354072559706) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 1098955282677268492) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 9002920942854914785348) (lf 3277117) (lf 3277117))) (node (node (lf 103914386137229) (lf 136349643374616) (lf 103914386137229) (lf 103914386137229)) (node (lf 59929625468997) (lf 972858889748545556) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712114405) (lf 909808493555810324) (lf 16712114405) (lf 16712114405)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 89620667170844) (lf 4630618117) (lf 4630618117)) (node (lf 15906349197) (lf 100060658925622) (lf 15906349197) (lf 15906349197)) (node (lf 104576584825608357357895706) (lf 107764957872184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 1098997064119549988) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5301985295) (lf 1597552) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 109958679593032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 1062960575552520266) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 1098986069003108408) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345598996) (lf 981902372551442448) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127007486189767) (lf 12818571302) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408012) (lf 7305757406889440149516) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211591) (lf 8117540278809540624454) (lf 3211591) (lf 3211591))) (node (node (lf 778263) (lf 837755296893321244) (lf 778263) (lf 778263)) (node (lf 1835214) (lf 107764957872164) (lf 1835214) (lf 1835214)) (node (lf 9150697582724241866934) (lf 8707745989688981749780) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3178869))) (node (node (node (lf 1237127) (lf 117660831105070) (lf 1237127) (lf 1237127)) (node (lf 16308953267) (lf 136351656640566) (lf 16308953267) (lf 16308953267)) (node (lf 53332555816989) (lf 891817742196850748) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 107759119400998) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 819738698689216528) (lf 5570256915) (lf 5570256915)) (node (lf 12685107357) (lf 981897974504865868) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 1062968272133914712) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 1099008059235991608) (lf 3260709) (lf 3260709))) (node (node (lf 10537361555) (lf 10200924184) (lf 10537361555) (lf 10537361555)) (node (lf 57730333745221) (lf 846753702135431180) (lf 57730333745221) (lf 57730333745221)) (node (lf 13577380161132323242088) (lf 8707754992490189996044) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162451) (lf 9003074076237361938520) (lf 3162451) (lf 3162451))) (node (node (lf 2214830105) (lf 9298059818845317169180) (lf 2214830105) (lf 2214830105)) (node (lf 1761367) (lf 134153237332004) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 107756703236132) (lf 141303956283609) (lf 141303956283609)) (lf 3416479))) (node (node (node (lf 5033271307) (lf 1116994973108994106) (lf 5033271307) (lf 5033271307)) (node (lf 31339772698647) (lf 136351925076026) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499295962) (lf 945863686705791044) (lf 138553499295962) (lf 138553499295962)) (node (lf 8657838145) (lf 882798992432857130) (lf 8657838145) (lf 8657838145))) (node (node (lf 1243006692703223812) (lf 12214255632) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 96718788228421268288241696) (lf 117661569302606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 666609714423037964) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 972880880585080892) (lf 3227955) (lf 3227955))) (node (node (lf 51131384569877) (lf 981868287690801176) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291179273090748661770) (lf 1062954524816015372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662515) (lf 846758097832935444) (lf 16443662515) (lf 16443662515)) (lf 3244381)) (node (node (lf 352291) (lf 138548935098396) (lf 352291) (lf 352291)) (node (lf 1777753) (lf 129749620613158) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 118753161838628) (lf 16846315707) (lf 16846315707)) (lf 10939269136)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 14630469678) (lf 12550758539) (lf 12550758539)) (node (lf 136904298930377) (lf 882803389875388466) (lf 136904298930377) (lf 136904298930377)) (node (lf 139105067245789) (lf 1098986069003108388) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9887797112474035109892) (lf 136352529055820) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33539064487979) (lf 1008923970718318656) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304993) (lf 108858631249990) (lf 15101304993) (lf 15101304993)) (node (lf 3326221) (lf 972880879511109688) (lf 3326221) (lf 3326221))) (node (node (lf 10268893319) (lf 622608) (lf 10268893319) (lf 10268893319)) (node (lf 1026930679425286276) (lf 138553498501216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 7231925394598193938444) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 8117540277710028996676) (lf 3440961) (lf 3440961))) (node (node (lf 6936696433977169445004) (lf 9298275989428408090648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1695823) (lf 1062930883168428052) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1062930883168108564) (lf 8121147479) (lf 8121147479)) (lf 3178861))) (node (node (node (lf 1155205) (lf 13087506460) (lf 1155205) (lf 1155205)) (node (lf 11142328850567594852390) (lf 1135007169977516086) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 138003542139083) (lf 111057050353720) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 1099008059235991588) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971784716) (lf 981902377450422358) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1548349) (lf 117661166649416) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 972892981051457618) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 972888576092618808) (lf 3391773) (lf 3391773))) (node (node (lf 119307280507029) (lf 136347495825424) (lf 119307280507029) (lf 119307280507029)) (node (lf 127008023109831) (lf 666609717040283660) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484325) (lf 846753702739410956) (lf 16980484325) (lf 16980484325)) (node (lf 3342663) (lf 8707809069770579001418) (lf 3342663) (lf 3342663))) (node (node (lf 1319063) (lf 837755300114546716) (lf 1319063) (lf 1319063)) (node (lf 12470512453668972421186) (lf 111063492804644) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 909808495569223700) (lf 66528306077785) (lf 66528306077785)) (lf 3309941))) (node (node (node (lf 1253511) (lf 100066497396790) (lf 1253511) (lf 1253511)) (node (lf 12685041813) (lf 9298276005921082507318) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057741) (lf 945860937725395004) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023615) (lf 1062960569982205990) (lf 2023615) (lf 2023615))) (node (node (lf 10403094675) (lf 1116976278524854288) (lf 10403094675) (lf 10403094675)) (node (lf 2072765) (lf 15033172044) (lf 2072765) (lf 2072765)) (node (lf 7315693637) (lf 120959097700444) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 7969876248729490063420) (lf 3211559) (lf 3211559))) (node (node (lf 12550627475) (lf 100065759117336) (lf 12550627475) (lf 12550627475)) (node (lf 1646791) (lf 891789698409218060) (lf 1646791) (lf 1646791)) (node (lf 1657395039200723048) (lf 909804097522712588) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3293523)) (node (node (lf 2214797329) (lf 85769423781916) (lf 2214797329) (lf 2214797329)) (node (lf 119311441748119) (lf 12818251814) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708437720) (lf 97860293378084) (lf 136905708437720) (lf 136905708437720)) (lf 3383707))) (node (node (node (lf 11476770955) (lf 1335360) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 1135009369001164858) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295900) (lf 990899676537126980) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304157634784) (lf 891810587452309554) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 10268876947) (lf 102258876825616) (lf 10268876947) (lf 10268876947)) (node (lf 565315) (lf 136353267253326) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 7969660049559096819724) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 1098981670956892220) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663781805736280084) (lf 1134990677303099416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410416439435) (lf 105013292859412) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 1062930883167944724) (lf 16846315699) (lf 16846315699)) (lf 3318163)) (node (node (lf 160531180961796) (lf 8265123215508996046876) (lf 160531180961796) (lf 160531180961796)) (node (lf 66526426882121) (lf 846770194809847850) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298289549712696230074) (lf 134148203675684) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1597456))))) (node (node (node (node (node (lf 90119) (lf 10939662352) (lf 90119) (lf 90119)) (node (lf 30239724199943) (lf 100059853537326) (lf 30239724199943) (lf 30239724199943)) (node (lf 66526963769369) (lf 909820589593149482) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889558077) (lf 972880879511109668) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13624369291) (lf 123156241842240) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974220161174) (lf 1135017065582231616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843423) (lf 1098986074036666436) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 7305793456577180106802) (lf 3260675) (lf 3260675))) (node (node (lf 10537312389) (lf 524304) (lf 10537312389) (lf 10537312389)) (node (lf 1630403) (lf 9298167932724164952142) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 882782497342259212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309881) (lf 8707755023276515573828) (lf 3309881) (lf 3309881))) (node (node (lf 103914386186381) (lf 1116976278525280280) (lf 103914386186381) (lf 103914386186381)) (node (lf 8634058124478159274122) (lf 882810540257738772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675405039932162148) (lf 7231889370199221420052) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3490145))) (node (node (node (lf 1335435) (lf 89620399128600) (lf 1335435) (lf 1335435)) (node (lf 1400973) (lf 837769590544482358) (lf 1400973) (lf 1400973)) (node (lf 1008925627905540248) (lf 972882534818578482) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224719037) (lf 111057654333476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 67623924949035) (lf 138546787516480) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 945866978798223434) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 891820483057057848) (lf 3490065) (lf 3490065))) (node (node (lf 12282159239) (lf 1117005965339246608) (lf 12282159239) (lf 12282159239)) (node (lf 56630687883271) (lf 1008923971792142422) (lf 56630687883271) (lf 56630687883271)) (node (lf 15772246187) (lf 909804095509299212) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 8707854102468317904964) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615890572) (lf 6863008536317934354460) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893197967) (lf 93464864047140) (lf 13893197967) (lf 13893197967)) (node (lf 16712130775) (lf 7969840197942238478356) (lf 16712130775) (lf 16712130775)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 1134996726765027356) (lf 13221666949) (lf 13221666949)) (node (lf 63225878470707) (lf 1116992771199696950) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191345281055680184474) (lf 12818645048) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 882808885621522470) (lf 974959) (lf 974959))) (node (node (lf 149535729000460) (lf 123158389456992) (lf 149535729000460) (lf 149535729000460)) (node (lf 1423172670715281436) (lf 138551887888456) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1925315) (lf 1062964968028889170) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 990910671452045368) (lf 3440927) (lf 3440927))) (node (node (lf 14563942553) (lf 7379400274593406222360) (lf 14563942553) (lf 14563942553)) (node (lf 8486430125394151096454) (lf 860280996711710732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 7969876222341210996748) (lf 7584210991) (lf 7584210991)) (node (lf 3260747) (lf 8707854105766852788298) (lf 3260747) (lf 3260747))) (node (node (lf 1564827) (lf 1008892084880932892) (lf 1564827) (lf 1564827)) (node (lf 133605361377491) (lf 118753631862820) (lf 133605361377491) (lf 133605361377491)) (node (lf 66527500640313) (lf 9002983966861419020308) (lf 66527500640313) (lf 66527500640313)) (lf 3449251))) (node (node (node (lf 1646725) (lf 1116999922186387510) (lf 1646725) (lf 1646725)) (node (lf 16376103090) (lf 1116994970222854202) (lf 16376103090) (lf 16376103090)) (node (lf 12839366271999406604316) (lf 103361073111100) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658067553) (lf 93465468141610) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 85769423388688) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 1008923970718318668) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 129755190755432) (lf 16443613413) (lf 16443613413)) (node (lf 3260715) (lf 891816087292264508) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (node (lf 1777865) (lf 945832893937762316) (lf 1777865) (lf 1777865)) (node (lf 7986896947) (lf 8707836057283482812428) (lf 7986896947) (lf 7986896947)) (lf 3293529)) (node (node (lf 6510092321) (lf 927827292662120476) (lf 6510092321) (lf 6510092321)) (node (lf 118211661586583) (lf 111063492804646) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 945853783786012708) (lf 8389615675) (lf 8389615675)) (lf 89620398407696)))) (node (node (node (node (lf 548883) (lf 138546787147792) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 524334) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12691900407449987498008) (lf 105014769811498) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 68727329235005) (lf 891820483057057828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944059559947) (lf 138549404860480) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279136281) (lf 1008919572671742016) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 945864786217418822) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7453376416366379712562) (lf 3350935) (lf 3350935))) (node (node (lf 3691192343) (lf 136347495432208) (lf 3691192343) (lf 3691192343)) (node (lf 11953940561512800755778) (lf 136353804124246) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315742795) (lf 972854491231846412) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 8117477227315245695044) (lf 3506491) (lf 3506491))) (node (node (lf 103914654638229) (lf 119856968712216) (lf 103914654638229) (lf 103914654638229)) (node (lf 59929625469003) (lf 945860935041040404) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712114419) (lf 846758097833099284) (lf 16712114419) (lf 16712114419)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 107212853067804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1548429) (lf 9150422830154240180278) (lf 1548429) (lf 1548429)) (node (lf 1794139) (lf 105015977410616) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 990910671452045348) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5301739535) (lf 917539) (lf 5301739535) (lf 5301739535)) (node (lf 102816351084699) (lf 963880277192048712) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 990902975072010314) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 990899676335603768) (lf 3277077) (lf 3277077))) (node (node (lf 1253401) (lf 917520) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 1135043453861691504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930637) (lf 1062926485121597452) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 7969903275824812474438) (lf 3293509) (lf 3293509))) (node (node (lf 221199) (lf 819740901605031964) (lf 221199) (lf 221199)) (node (lf 15101190345) (lf 6375800868) (lf 15101190345) (lf 15101190345)) (node (lf 16577781975) (lf 7453367392674450538516) (lf 16577781975) (lf 16577781975)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 1335342) (lf 4765048839) (lf 4765048839)) (node (lf 11289920815357025861650) (lf 119858981978166) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 134153237332024) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 945863679390810150) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 136352529055856) (lf 5570207763) (lf 5570207763)) (node (lf 1548475) (lf 9298276015816687157320) (lf 1548475) (lf 1548475)) (node (lf 8929278100447367282850) (lf 990910671653404760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 120953259130936) (lf 3178789) (lf 3178789))) (node (node (lf 6107144219) (lf 9297861658262689251352) (lf 6107144219) (lf 6107144219)) (node (lf 48933166964805) (lf 105012756152332) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407344877774) (lf 9002893890470824935436) (lf 131407344877774) (lf 131407344877774)) (node (lf 3408207) (lf 990910672257384536) (lf 3408207) (lf 3408207))) (node (node (lf 1564815) (lf 109961632350236) (lf 1564815) (lf 1564815)) (node (lf 1089988771729391762) (lf 6980100132) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445145505848) (lf 9003074038853966594068) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3219847))) (node (node (node (lf 1006739467) (lf 13087752250) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 12482871354) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 891820484734795844) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034753) (lf 7305793452179133595690) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182728842672787832836) (lf 376848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564855) (lf 123152819290188) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1099008064269221996) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 8707773033276978577468) (lf 3506479) (lf 3506479))) (node (node (lf 33537319477261) (lf 83567984508952) (lf 33537319477261) (lf 33537319477261)) (node (lf 58829979607051) (lf 990868890211549196) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577896691) (lf 1062926485121990668) (lf 16577896691) (lf 16577896691)) (lf 3490139)) (node (node (lf 123156108116120) (lf 123155772080156) (lf 123156108116120) (lf 123156108116120)) (node (lf 9076798002144061571222) (lf 12818645030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 108856349229092) (lf 16980599003) (lf 16980599003)) (lf 100066497314832)))) (node (node (node (node (lf 1204357) (lf 837759151089598488) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 622638) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 136903762043081) (lf 97862910672946) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658288700) (lf 990899676335603748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9887580933094851559428) (lf 1597516) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1405189058262908952) (lf 917568) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12987084341976450662432) (lf 990900782491205702) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178765) (lf 882808885621522488) (lf 3178765) (lf 3178765))) (node (node (lf 5838659591) (lf 13422362640) (lf 5838659591) (lf 5838659591)) (node (lf 11953940561512599404548) (lf 138553095848026) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 882782497342275596) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 7969939303522319876164) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 138548666662936) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458639373) (lf 990873288258060308) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980549861) (lf 972858889278521364) (lf 16980549861) (lf 16980549861)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 85766403784732) (lf 2483200005) (lf 2483200005)) (node (lf 129754989936780) (lf 12214337590) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510733439179) (lf 107758515421240) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 1062970465587003428) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13892706443) (lf 16644595832) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 113263120072776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1062960569982378058) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 972886377069330488) (lf 3490073) (lf 3490073))) (node (node (lf 84628054252200188107210772) (lf 1008923970718318608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 113812943986823) (lf 107764958093380) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788191944845590604) (lf 7453331359479384997900) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227975) (lf 1062958370959196230) (lf 3227975) (lf 3227975))) (node (node (lf 778255) (lf 7379535384781250838556) (lf 778255) (lf 778255)) (node (lf 1835208) (lf 107758515421220) (lf 1835208) (lf 1835208)) (node (lf 2039929) (lf 9002893894868871446548) (lf 2039929) (lf 2039929)) (lf 3195253))) (node (node (node (lf 1630343) (lf 136352529055790) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 138550679928886) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605901) (lf 891816086688284732) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 1062957271447273510) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 83567178874896) (lf 5570453523) (lf 5570453523)) (node (lf 16980091067) (lf 1008919572671742028) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 1062968266563772504) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 7305793462074738245692) (lf 3309861) (lf 3309861))) (node (node (lf 10537361547) (lf 1116976278525034520) (lf 10537361547) (lf 10537361547)) (node (lf 1477237858288345156) (lf 882810539720867852) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 13577380161132323242088) (lf 7748542315054057996300) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195219) (lf 1062970465587101788) (lf 3195219) (lf 3195219))) (node (node (lf 2214830097) (lf 10469605404) (lf 2214830097) (lf 2214830097)) (node (lf 48934106587207) (lf 134148203995172) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284696) (lf 118753161691172) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 3506557))) (node (node (node (lf 5033517067) (lf 1135009371618508858) (lf 5033517067) (lf 5033517067)) (node (lf 65424767508519) (lf 138550948364346) (lf 65424767508519) (lf 65424767508519)) (node (lf 123160135155868) (lf 945863680263340100) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050873) (lf 9002893906963499352106) (lf 17249050873) (lf 17249050873))) (node (node (lf 1243008891726479364) (lf 100063074762768) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11806492703664705601568) (lf 119860592590926) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 6936642381429482881036) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 8707836083671761879100) (lf 3277107) (lf 3277107))) (node (node (lf 51131384569869) (lf 1008889885857677336) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233316286277107722) (lf 1062926485121916940) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880275) (lf 882786895388770324) (lf 16577880275) (lf 16577880275)) (lf 3277149)) (node (node (lf 417827) (lf 8043744272225569259548) (lf 417827) (lf 417827)) (node (lf 53332287348809) (lf 134153237332006) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846250203) (lf 120952453529636) (lf 16846250203) (lf 16846250203)) (lf 4496818192)))) (node (node (node (node (lf 1204359) (lf 963859940656201752) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 15033172014) (lf 15772115115) (lf 15772115115)) (node (lf 123709622395033) (lf 891817741525762098) (lf 123709622395033) (lf 123709622395033)) (node (lf 139105067245757) (lf 972886377069330468) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9887797112474236461060) (lf 138549404860492) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 67624059232307) (lf 1135026961187029056) (lf 67624059232307) (lf 67624059232307)) (node (lf 17248821465) (lf 1062958376529264710) (lf 17248821465) (lf 17248821465)) (node (lf 3375377) (lf 990895278289027128) (lf 3375377) (lf 3375377))) (node (node (lf 12282175639) (lf 123151745384464) (lf 12282175639) (lf 12282175639)) (node (lf 1026930679425286276) (lf 16643981424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 7305712370893166362636) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 972885278631592004) (lf 3473729) (lf 3473729))) (node (node (lf 8117288054694580748428) (lf 85766202310684) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12322920488879339945998) (lf 1098983322371915796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 1098959680723943444) (lf 8121147447) (lf 8121147447)) (lf 3244397))) (node (node (node (lf 1220741) (lf 963859940924637212) (lf 1220741) (lf 1220741)) (node (lf 11142328850567594852366) (lf 109963377180726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733373595) (lf 115461539381304) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 882798990016725030) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971784716) (lf 1008923975214694486) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738222026781) (lf 119860189937736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 972892974609006674) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 990902974870536248) (lf 3490077) (lf 3490077))) (node (node (lf 14563877015) (lf 1135043453861691408) (lf 14563877015) (lf 14563877015)) (node (lf 118211393151111) (lf 105012755988492) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554371817700) (lf 8707709956493916209164) (lf 138554371817700) (lf 138554371817700)) (node (lf 3424585) (lf 8117540281008563880010) (lf 3424585) (lf 3424585))) (node (node (lf 1319055) (lf 9150422815860589019164) (lf 1319055) (lf 1319055)) (node (lf 12470404365078690807826) (lf 111057050353700) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 8707773011286746021908) (lf 66528306077753) (lf 66528306077753)) (lf 3342709))) (node (node (node (lf 13490135175) (lf 107214598045750) (lf 13490135175) (lf 13490135175)) (node (lf 16443220147) (lf 900822184887844922) (lf 16443220147) (lf 16443220147)) (node (lf 53332555702301) (lf 972882535489667132) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 1098997064119549990) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 837755296490422288) (lf 12013707411) (lf 12013707411)) (node (lf 16980091037) (lf 917580) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 120953259155548) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 882808888037507132) (lf 3309863) (lf 3309863))) (node (node (lf 14698111123) (lf 8264961083723387158552) (lf 14698111123) (lf 14698111123)) (node (lf 14564270279) (lf 909804095509356556) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200706664) (lf 8707773006888699510796) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342675)) (node (node (lf 4362346521) (lf 113260167282716) (lf 4362346521) (lf 4362346521)) (node (lf 135804250415303) (lf 105015977410598) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754200477912) (lf 846774590507466788) (lf 140754200477912) (lf 140754200477912)) (lf 3408255))) (node (node (node (lf 13624254603) (lf 548928) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 9298276008120105762874) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 107764958167108) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 972875381952938034) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 102262098051088) (lf 10537312403) (lf 10537312403)) (node (lf 581699) (lf 8043744299713359953998) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 8707529812508821061644) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 7453376426261984362564) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280076) (lf 109961363914776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173398212802) (lf 81370236092436) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16309182643) (lf 1098959680723779604) (lf 16309182643) (lf 16309182643)) (lf 3375457)) (node (node (lf 160535408844834) (lf 1008892085954936860) (lf 160535408844834) (lf 160535408844834)) (node (lf 48934106505241) (lf 882810541734133802) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 882808885621522468) (lf 2072701) (lf 2072701)) (lf 117658683621392))))) (node (node (node (node (node (lf 155655) (lf 7516741648) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 12214255662) (lf 56628540203047) (lf 56628540203047)) (node (lf 66526426767385) (lf 945860936517435434) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889492541) (lf 990895278289027108) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13624500363) (lf 10939662400) (lf 13624500363) (lf 13624500363)) (node (lf 135252682399894) (lf 622656) (lf 135252682399894) (lf 135252682399894)) (node (lf 1827035) (lf 1098986069003329604) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 7748515314347014651954) (lf 3285391) (lf 3285391))) (node (node (lf 702645114753925252) (lf 117653516058640) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1663171) (lf 119861129461846) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 891789696731217932) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 9002902928456405270596) (lf 3359035) (lf 3359035))) (node (node (lf 121506572230797) (lf 113259898847256) (lf 121506572230797) (lf 121506572230797)) (node (lf 51132458688581) (lf 882786897200971796) (lf 51132458688581) (lf 51132458688581)) (node (lf 1675407238955417700) (lf 7453250299084138692628) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3514795))) (node (node (node (lf 1597579) (lf 1116982327987077144) (lf 1597579) (lf 1597579)) (node (lf 1941675) (lf 7379535399074901999670) (lf 1941675) (lf 1941675)) (node (lf 1117015867454570648) (lf 972875382422962226) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 141304224653533) (lf 1062960569982205988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1140973579) (lf 14631067738) (lf 1140973579) (lf 1140973579)) (node (lf 94905178124558541550665754) (lf 1135043453861691456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 972888583004946506) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 909834881834975288) (lf 3522833) (lf 3522833))) (node (node (lf 14429642887) (lf 1135020364117164048) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768226848834) (lf 9298167937122211463254) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224444023324234301610) (lf 972854491232010252) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 1062957271447568452) (lf 3195205) (lf 3195205))) (node (node (lf 270351) (lf 819740898383806492) (lf 270351) (lf 270351)) (node (lf 16040714439) (lf 105015306240036) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 8117414150532183326740) (lf 16712130743) (lf 16712130743)) (lf 3408241))) (node (node (node (lf 1105927) (lf 1134992876326379548) (lf 1105927) (lf 1105927)) (node (lf 11289668611578869858322) (lf 113261912113206) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675162) (lf 6980100152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 103361072824358) (lf 909407) (lf 909407))) (node (node (lf 1204243) (lf 1117015863829921888) (lf 1204243) (lf 1204243)) (node (lf 1423205656265465914) (lf 8043744296414825070664) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1925283) (lf 1098993770618060882) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 118754235842616) (lf 3473695) (lf 3473695))) (node (node (lf 972865490711134356) (lf 85772107743256) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8486466154191170060422) (lf 765688908842614796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 8117450174931155845132) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 1062960569982451786) (lf 3293515) (lf 3293515))) (node (node (lf 1826971) (lf 85769423683612) (lf 1826971) (lf 1826971)) (node (lf 120410953375891) (lf 120959097602084) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943320) (lf 9003001981259928535060) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3506553))) (node (node (node (lf 1646745) (lf 1135007172595253302) (lf 1646745) (lf 1646745)) (node (lf 16376021140) (lf 109963645616186) (lf 16376021140) (lf 16376021140)) (node (lf 12839492374438441861148) (lf 1062954528037240892) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067521) (lf 1062942977796014122) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161240211) (lf 1116978477548142608) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 117655261069388) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 129749620686943) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 7748542341442337062972) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 9150422813661565763608) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 972882532268441612) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 9002983962463372509196) (lf 8255332435) (lf 8255332435)) (lf 3342681)) (node (node (lf 10805813401) (lf 9298086840443081441308) (lf 10805813401) (lf 10805813401)) (node (lf 135804116066455) (lf 115461539381286) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 972875381952888868) (lf 8255135803) (lf 8255135803)) (lf 89620666875920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 136347495432238) (lf 1400875) (lf 1400875)) (node (lf 123709622509769) (lf 93465468461098) (lf 123709622509769) (lf 123709622509769)) (node (lf 68726792364093) (lf 909834881834975268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944059559941) (lf 13423370312) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524816023577) (lf 14362001472) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695256) (lf 945864779774967878) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3482023) (lf 7748524321546269409330) (lf 3482023) (lf 3482023))) (node (node (lf 5838675991) (lf 138546787123216) (lf 5838675991) (lf 5838675991)) (node (lf 11953832472922519257092) (lf 123159932829786) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742763) (lf 990868890009763852) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 909834883848290372) (lf 3178813) (lf 3178813))) (node (node (lf 121506840682645) (lf 123155503644696) (lf 121506840682645) (lf 121506840682645)) (node (lf 51132458688525) (lf 945837291984273428) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980549875) (lf 882786895388934164) (lf 16980549875) (lf 16980549875)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 1409392645) (lf 1409392645)) (node (lf 1941693) (lf 9297996782744185028662) (lf 1941693) (lf 1941693)) (node (lf 51133398278219) (lf 103360468844600) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104127525053) (lf 118754235842596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3154239499) (lf 1335408) (lf 3154239499) (lf 3154239499)) (node (lf 138001260109995) (lf 981894675969966152) (lf 138001260109995) (lf 138001260109995)) (node (lf 942147) (lf 111063493050442) (lf 942147) (lf 942147)) (node (lf 3293461) (lf 107759119401016) (lf 3293461) (lf 3293461))) (node (node (lf 31338296188949) (lf 16643981328) (lf 31338296188949) (lf 31338296188949)) (node (lf 98531217821735768159698950) (lf 105012756471820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 1098955282677432332) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 8707773038774536716358) (lf 3342661) (lf 3342661))) (node (node (lf 778267) (lf 9150404801462079504412) (lf 778267) (lf 778267)) (node (lf 15034073288) (lf 105015977410596) (lf 15034073288) (lf 15034073288)) (node (lf 16577781943) (lf 7969876226739257507860) (lf 16577781943) (lf 16577781943)) (lf 3506545))) (node (node (node (lf 9666409167489918418951) (lf 548910) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 53332555817037) (lf 882810542942093372) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 972885277557686310) (lf 2105583) (lf 2105583))) (node (node (lf 3422740499) (lf 138549404860528) (lf 3422740499) (lf 3422740499)) (node (lf 12685107357) (lf 13825065036) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 118760074444888) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 1062970465587003448) (lf 3195173) (lf 3195173))) (node (node (lf 3959644171) (lf 819738698689396760) (lf 3959644171) (lf 3959644171)) (node (lf 57729259987013) (lf 76972189745164) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946281) (lf 7453376395475658784780) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490127) (lf 8707854113463434182744) (lf 3490127) (lf 3490127))) (node (node (lf 8191210140627507527822) (lf 7896107269240841109532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089990970752647314) (lf 129755190755364) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955257345633878072) (lf 3758407716) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3375485))) (node (node (node (lf 1812045835) (lf 1008908582051905594) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 123157785346106) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 909834889686761540) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 7453367404769078444074) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182728842672787832836) (lf 100059853537296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 70922862567481) (lf 1117015860944044108) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449944167) (lf 1099008059235991647) (lf 7449944167) (lf 7449944167)) (node (lf 3522863) (lf 945859282820808764) (lf 3522863) (lf 3522863))) (node (node (lf 33537050976269) (lf 927825091357048856) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233317385855918146) (lf 105012756545548) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846332147) (lf 801722100888141844) (lf 16846332147) (lf 16846332147)) (lf 3539291)) (node (node (lf 303139) (lf 10469900316) (lf 303139) (lf 303139)) (node (lf 9076798002144061472918) (lf 6980100134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 111055640920100) (lf 16980598971) (lf 16980598971)) (lf 107214597963792)))) (node (node (node (node (lf 1335429) (lf 89620398735384) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 13825065006) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441666201) (lf 860290894866645042) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672121417788) (lf 107759119400996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9887797105876965343236) (lf 123156241842252) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1405189058732695576) (lf 16643981376) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 15101305049) (lf 990900776048754758) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 891816085010481208) (lf 3244301) (lf 3244301))) (node (node (lf 5838921751) (lf 963880277192015888) (lf 5838921751) (lf 5838921751)) (node (lf 125357748953282) (lf 15033303136) (lf 125357748953282) (lf 125357748953282)) (node (lf 16846266603) (lf 909804095509151756) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 945863680867319876) (lf 3375425) (lf 3375425))) (node (node (lf 121508719730837) (lf 9150593950447406153752) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928551661581) (lf 105013293416468) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135043461982863588) (lf 990873288056438804) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 89620667269148) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 1008906378532094006) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139091) (lf 108864469516344) (lf 138003542139091) (lf 138003542139091)) (node (lf 9335178535360133824700) (lf 129749620686884) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13892706439) (lf 16912769148) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 8043708267617806041160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 1098989372571549770) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 990900775847247928) (lf 3522841) (lf 3522841))) (node (node (lf 10330573028833030774806) (lf 123152819290128) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 127008023060679) (lf 118760074371160) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314358860) (lf 7748479264659274694668) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260743) (lf 7969939306820854759498) (lf 3260743) (lf 3260743))) (node (node (lf 86441664369572614215221262) (lf 102265050841116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 108864469516324) (lf 1728595) (lf 1728595)) (node (lf 66528440393817) (lf 7969885233938512265236) (lf 66528440393817) (lf 66528440393817)) (lf 3228021))) (node (node (node (lf 13355835527) (lf 138551552344110) (lf 13355835527) (lf 13355835527)) (node (lf 16308986035) (lf 9150593966940080570422) (lf 16308986035) (lf 16308986035)) (node (lf 51133398229021) (lf 909832140706365500) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 1098986069003108390) (lf 2056383) (lf 2056383))) (node (node (lf 82814444134824463330082835) (lf 10200743952) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 139100906021021) (lf 14362001484) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 1098997069152944216) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 7453367414664683094076) (lf 3326245) (lf 3326245))) (node (node (lf 12550643867) (lf 7379517368183718068248) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 882782499154460684) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792662171752) (lf 7969903243938975268876) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227987) (lf 1099008059235991656) (lf 3227987) (lf 3227987))) (node (node (lf 4362346525) (lf 963856087936237596) (lf 4362346525) (lf 4362346525)) (node (lf 119311441748167) (lf 105014769303590) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200477940) (lf 93462246801444) (lf 140754200477940) (lf 140754200477940)) (lf 3539325))) (node (node (node (lf 9597722763) (lf 10939367488) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 8265123232001670463546) (lf 30239992635415) (lf 30239992635415)) (node (lf 1135030266232520860) (lf 972885284470063172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 909820590197129258) (lf 17249050849) (lf 17249050849))) (node (node (lf 1243008891927830532) (lf 1116992771199516688) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 11806492703664705568800) (lf 123159127523406) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 7231790286609372577804) (lf 7986798631) (lf 7986798631)) (node (lf 3309875) (lf 990895279094595644) (lf 3309875) (lf 3309875))) (node (node (lf 85835946946058649289785356) (lf 83570400428056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291233317385788735498) (lf 1098983321835044876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 909808493555646484) (lf 16577880243) (lf 16577880243)) (lf 3293533)) (node (node (lf 1400995) (lf 8265105201110486532124) (lf 1400995) (lf 1400995)) (node (lf 66526963769431) (lf 134148203995174) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 6979780644) (lf 16846250171) (lf 16846250171)) (lf 10939367440)))) (node (node (node (node (lf 1335431) (lf 963877532842246168) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 917550) (lf 15771984011) (lf 15771984011)) (node (lf 136904298930329) (lf 891810589130145842) (lf 136904298930329) (lf 136904298930329)) (node (lf 139105067180253) (lf 108858631045156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537246859) (lf 13826023502) (lf 10537246859) (lf 10537246859)) (node (lf 33539064422427) (lf 1117015860944044096) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272225) (lf 1062958370959122502) (lf 15101272225) (lf 15101272225)) (node (lf 3408145) (lf 103361072824376) (lf 3408145) (lf 3408145))) (node (node (lf 14429659287) (lf 963883575726948368) (lf 14429659287) (lf 14429659287)) (node (lf 125357547602052) (lf 16912449648) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 846753699786588172) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 8707836088069808390212) (lf 3506497) (lf 3506497))) (node (node (lf 8117414157133615939732) (lf 900805692213280796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12322920488879339913230) (lf 12818104356) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 7231970434992514236436) (lf 7986667575) (lf 7986667575)) (lf 3309933))) (node (node (node (lf 1613957) (lf 1008913529384468508) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594819598) (lf 9150485880549023481910) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407855819) (lf 118760074313784) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 103358120001574) (lf 1056863) (lf 1056863))) (node (node (lf 149534722342924) (lf 1117010366271782998) (lf 149534722342924) (lf 149534722342924)) (node (lf 68723839311931) (lf 123158724870216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 990907373118521426) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 111057654333496) (lf 3522845) (lf 3522845))) (node (node (lf 10805780629) (lf 6715317487938654404632) (lf 10805780629) (lf 10805780629)) (node (lf 127007486173319) (lf 76972189581324) (lf 127007486173319) (lf 127007486173319)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 972888577166475338) (lf 3162443) (lf 3162443))) (node (node (lf 1564833) (lf 900805692213428252) (lf 1564833) (lf 1564833)) (node (lf 12470512451469747699730) (lf 115461539381284) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 8117540251321749930004) (lf 66528305946681) (lf 66528305946681)) (lf 3252619))) (node (node (node (lf 1646727) (lf 13087719478) (lf 1646727) (lf 1646727)) (node (lf 16443138197) (lf 12482773050) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057693) (lf 972880879981101116) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 882798990016839722) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 85766202163216) (lf 14161191059) (lf 14161191059)) (node (lf 16980091037) (lf 16643981388) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 1062970471157170268) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 8707746011679214305340) (lf 3326247) (lf 3326247))) (node (node (lf 12550627467) (lf 819738702581776408) (lf 12550627467) (lf 12550627467)) (node (lf 14564270277) (lf 909832137485139980) (lf 14564270277) (lf 14564270277)) (node (lf 1990771) (lf 8707809035685718540300) (lf 1990771) (lf 1990771)) (lf 3178841)) (node (node (lf 6509830169) (lf 7896134290838605381660) (lf 6509830169) (lf 6509830169)) (node (lf 119311441649815) (lf 107764957872166) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200461528) (lf 882803388063301668) (lf 140754200461528) (lf 140754200461528)) (lf 3441023))) (node (node (node (lf 11476787339) (lf 1597504) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 109956263641152) (lf 135801968418967) (lf 135801968418967)) (node (lf 778331) (lf 107759119622212) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 97863514652722) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657349) (lf 1116994970222805008) (lf 86321931657349) (lf 86321931657349)) (node (lf 614467) (lf 8265105228598277226574) (lf 614467) (lf 614467)) (node (lf 135255904018630) (lf 801717702841630732) (lf 135255904018630) (lf 135255904018630)) (node (lf 3506487) (lf 7969885260326791331908) (lf 3506487) (lf 3506487))) (node (node (lf 86322065875085) (lf 9150485864056349065240) (lf 86322065875085) (lf 86322065875085)) (node (lf 981897982089117834) (lf 105013292875796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 846758097832951828) (lf 2007157) (lf 2007157)) (lf 3408225)) (node (node (lf 1315106069256880132) (lf 9298167905236374257692) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 66526426882073) (lf 882798991828877354) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727732084845) (lf 891816085010481188) (lf 68727732084845) (lf 68727732084845)) (lf 117660831105040))))))
set_option maxRecDepth 524288 in
private def p27697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abe3bd86aea00b1cbc358c7150d61400e0f180ab0d471e0c3d686a3018540062a282e9015608f27ffc6630bc614b422a86170ab23ff63e887d30f4d3fee33382f29ff311f433784928d5b13643564ff789ba143c0f980711f82085c7facf850d993fce7f286750cbd3fc603a82168de31f2c3784f2b9fe2138426e8f2a9fe3386426c8e1a8b1713342c5853c9fdf03a41e8427b85ce09ea7f6c3f913013ece1718fb29fd701f41bf4fe982b205541bf46eb8fb61baa7f3c77f0d771f4c35d4f8f9f1e1d2a7f2c5eb0bd213327f1c07d07013f862f6846f0c693f7e0a684329fbb01f41c14fcf85be18da7e2c47d03ca3ecc2498fb98e3e1e163c387849f67079417b431b8bce054415341a5808a0c6a0d1c1a303720692100c4d70401390e27c804d06591d6601d80a283ff07fc76346e187161b822efc39b0761176e2ef864d0bb51a2e36c86d08cff18241cc853486333e2c39241ff8cfe3b246f98319099e3d7c36a868b0e5a07fc370c2311a4d07fe0ff867f1d92139c75582fb0632133c1c58ebb06260d2c1a783b107423ad20ffc67f1d92133c0ff84e71d563ee4186872d0d161b546f983191ebd1ab630585348d0f12e4259835b068919fe29481ff1f8a13ac1b08fb283ff3f1476584cf097612e425a81ff1be607bc3568eab09ce00fc764802d1f9e365401a8fdd1c8613d437086cd0da619fc343878b0eb20bfc28684b08eb31d6475d4fdd8ac2158c76180e91cf93f5e30485868eb31d641c14fcf83fe12ec25c8fc51d9637cc3568eab007e00b406381ef099e12d406e8e7d0ac607f4366867f0de2093414c8fcf0442398a7e7cdf303de3f1476581ff097612e43568eab007e00b406e8e7d0ac6133c2738ec903fa1b3433f80df1d861e2c180850f096213d472141fd83de07f27e0c1ef0062080a7d1c50d0a611ab67eb8fc51d9612e425a8fc10d9a19fc3a986ad007600f46938d9507160e5475d8ec51f460e0a356cfc10daa1a2c39686d30d0e1ab46f9803905f607fc26784bb097200b40638fcf1b2a0c4c0798fdb86963f6609680689f9f031c36a868b0e5a1b3433f875305f63f1476584cf01ba037c73e8ec30ac60efc18983d31f9d3f067e08df29faf37cc01c81ef099e3f54396868b0daa08027eac2fb06293f4e28785309f9f12e4259834b069e0d1c75a4fb583ce051a18cc4e71be600e475541ff83fe390c0f884cf1be600e475584e71d920c640fe479d862214d4398c7290db31efc3ce41ff8db237cc72181f1099e07fa370c1f11f691b6600e804700aa3ad47e78eab09ce3b24366867f0f161b8436c8e4303e213cc17e80111f8a3b2c26784bb097212dc25a8c3f041a09b43988e630a1e12c42b18e7d04b20a6410c807100ea349c75d80a307063d9416c85f9056d3f3e36a868b0e5a0bf4267834f06251cc602a8eb509e61b3433f80470daa1a2c396873105fa133c18c8ec909ce08ac7558d27069e0cac188839b071614dc75d431980223f1425c852909d63f3c1a583189fa3182c2c34fcf8d9a19fc39880551d6a13cc17e804706560e6c1b083b09f8300e47e04fc59be613a4755803903de139476484cf1f8a07fa7dcc34b1f713f36396868b1f971b547af4fc9832a3f1e02080a29f8b1b54345872d1be613a4755803905f6133c7e28ebb07120c527e2cdf309d23aac01c82fb1d8e133c25c84b306260d2c1a78eb5074201541a247598eb21ee47d185870c123b127e1c6870f72161a7e0c4cf1ebd3efe10c86e10cfe1c9418a4fb5899e3ed27dec5b102520a127dccfbd099e3ee4396868b0daa3d7c6f94fbd987e310401980371a4e36547d7c0791f5d1cfe39f867f1f771b347af4fb985f6133c18a4fb78e7e1f2c3924fb583fe37ca7d9c02700260c627d8c73f0f961b327d7c01b002601dc7d68068861b0bec1864fad827e04e40e74fab89be00dc18a4fa9819a03d27d3c4e104053e962d8812907d93e8e21684351d863e861808561019a0f027cfc6150d3f030c3e887d30d3d3e763698f9b8f461ab234ac73f0f961a527ccc04306353e5e087859b026e3e562e687c78d6a1e1c3e34f918bda111a29bc3071f2114ce29b84a50a653e4e286838d0a693e46292808707013e262fb82b281b3036c06c81ce8dbf0a2c28446399f121b6231bc6370c9618e2346c68d0dbd1ce63bd87389f030c0c7c04f8f8fb61e927c6c7cb0e7d3e2e33f87309f131f2c3c94f87846238c27c2c7cb0dc13e0e3078534863f139c18f4f8186be0c627bfc11f039d39be287850d1cdd3df634387588f2b1424341c6830f291bd634386f48e671a0c3994f7b86060c627bcc7430f7e1d5a18ec30306391d1e181831e8dcf0dcc3a386e68db71f3436d4f77860613a418f47478d161d1a7bac7cb0db11bce37986e38f7e1b8a7b9c4f50a113dc63c18f6f8f5a1a8a7b6c123024e00b27b5c125024200b208dc11b023200b23b4c5ed02b2111a348c0ab01850bd617182f48d1f1514337847f0156078c249877d0f061a4434787690d461eac21980c1072215627b4c1bb038206827b3cf671d5a0e2c75e4f67871e0e547534f6582aa05641c14f639ec63b041cb8ea69ec70e441c58eb09daf0e5c76b4f61837a070c0d04f5f83de07fa7aec6510c96086c15b4f5b80860c7a187c2fb061d3d3e7ad8d65072a3d3a7adc397072635827acc1e505e5) (q (ReplayFast.packedGroup 6 0x1e8c38c40f981fe03e4016508183ca414a81fd03f0ab141fe0218f7aa0fb1acc350507b835a1b0a83cc6d70e5d41de375869ca0eb179c1b484328d6b07ac25042f385e61ad409b50739ed60a1a838c1d708be414a837c5f9089541b608e8284a0d702ac361c2f520ae030235dc6bb0d8541a608e8286a0cf139c18b5065821e04da831c66705e941860ac8448a0bf150c1ce505d8bc610ca3b7c4dd0ecf413434585348d6f1ac43b3463d8cb20fba2aec6b70edd155e2ae863d0aad416e0eb90598ce20bd282bc6a50e3d415633982f4a0a719cc17a8fb9092541463d5855a9fcf05f47f384928f631c843d8503fa022125235ac6b50e3d404e24990118f0a1eba804c6a701851d2e3a5869c9ff7030c353855a9fe33df439544318bc610c27efc6a3209d3f5e39686c49f8b1b2c3be4fa78d121df27cbc05100a6073a7acc1b70f193c9606085590d4f1a9c3d847e389be40fa3f0c33107dd1f7e05680c28dd307cc374458b89ca162a3cec2fb0f391a3e227868e8fbb07c480847db87fe3e5a3ecc4d91fad1f4e2708fd08cff136433f47d185c63f123e6c3911e491f2e1cb90088dcf01d437347c585d2404a3dfc2e31ff50c5617d83148f73144c7f847ad88fe3f7a3c3c0351f4d1dee2708f5e840307bc100424783ea091a0fdc1ef03f50bde17182f6847b0ba411e421983e6086210bc1f3042d0dde17f83768edb0784348449388fa124a193c2fd064d0cb617e832c84fb0b9c13e420d83e20832105c1f1041508fe174823e86e70bfc1b9423b85d208ea10ac1f3042909360fa824c849307d4124472385c63d62179c2e305e50bc617182f086230bec18843bf86020efa194c2fd06510cae17e832a865f0bf419743bb86020eea1e1c30107850ef618083bc886711fc219439d89060e72354c7230d511c8639187208ddf1c8c37746b78e461ada353c7230d4d06de3c381b68d7b1e1c35e474f8f0e1d3a38ac7870ed91a963c386a48d6b1e1c35a46d78e2a1b5a34dc7150d351be638a86f8801f1dec00747778ef61dda3b2c77b0ec91a663bd86988eb71dec3ad47ab8f5a1eaa06bc7c501ad1cf63e2873c8f471f4c3e8476b8fa61daa384c7d30e111b2e3ed86ca8d131f6c344474b8fb61d2a383c7db0e0d1bee3ed86fa8f231e8c3dc47758f461dd23b1c7a30ec51c4e3d187128e071e8c38147738f7e1dca3a1c7bf0e851c463df87108d2f1efc34b47618f9a1d82364c7cb0d9119f63e5867c8ea71f2c3a946498fc619223c7c7dd0c911e363f086488f171f7c32446cb8fb21922258c78d09611b263c584b08d8f1e4425846c58f1e12c20dbc6c9036d1b0636381b68d531b2c0db46938d8a06da344c6c1036d035e35480d6809f1a4c027400f8d12003a342c685001d1a06340800e8cfb19f4007420383de13641014747808a1d1a153c2e5054d0aa617282a8886311fc218439f89060e7a1b8c2ff06e10dd617f837486df0bfc1b743c186020f02248c47d0921123e23e848e863f0c0c18f5037890e40da818c1e5206140a617590289f23121c7c84f5b86063d6a805c4892015405e1759016a03b0c2480e504f83c63fe27d9c6731f65401e28990069fd30c1c7f44feb860e3faa7f7c57d1fdd3f761838fdc9f570bec7d5504d89ba3f02343c0550d0d0c6e172831a9fc70c1c7f14e4385fa390a0d2c30303493e661818f989f130bac7c4476988de1da27c0c0451f010eae24583aa8887121c221431786060c5a1c2c30707090dfe183837e86fb0c1c1be428385da0a0a143c2ed050d0f2618483c885730bac15c42b385d60aca158c2eb05610f4618483d087970c241e54347860a0d1a1f8c48907e10fbe24483ee87db12241f6428185da0a02142c2ed050909660fc8258844307dc1104349860a0d221a2c30506890d06182834086870c141a14381860e0e021c1c30707050f3e18483ce87d312241f443eb89120faa250c4850941112e243844a888f121c2234445890e1112224c48708913d961838f649f4b12247d24fbd85da3ef2825c0451eed412609a87810d671f1435946c38d8606da823c037062541166f58df1208700dc066904181ea401418946fd8f8a1bf281dd03b0b0940fe2c2903d862640ee39687baa0731abc3dd503782c23e4281ac1f90bde17a412c431385f60c4a819c2ed0b4e0474142503188fa19cc2484f5d82be3d72817c5ed08de18ca1e6c309079940b60eb82bd2057052c0bd46bf8e461afa80fc1e5203d40a62f782b2892b11f424a502785da047414047c38f8a1f0a812c2fb006e03cc8028312879b15f41e6502382aa027c0cd5021891216b419b83ee879b03a41e6501f88fa19cc2488fb905e91076242841d03d619dc25042b585d60ad2374c50f00e212c410b87910e2a1ba280ec0df079d092e0fa824aa03727c453982bd152d406618480df0799405e2f782b4a02b0c241e65013815608fa808c4f70aca09e4258820d0d1a1e4215bc2eb056d35ae17585ef056d35760ab81a09ab311c41da4d4b89aa14226a3c1f300e208626a0cd411a96351c1c48d6a9a9735046ac83871a9535661c68d419aba35641c98d40a01f194c32585dca01b198c30a500b823e0fb2373c2ff0a261b9c8034f25871e0e2c792500980660c52803c1f300ea086218ac4db06293efe1cb84db0a1e0bec0f9807100663efa396c77b0e59) (ReplayFast.packedGroup 6 0x2be8b3887d173e00d436a86af01ea02bc15e8bdb22ce21f45cf80350daa1abc07980af05d60bb41448a28936709644cec0150046028a4a8c0af22ba16141478bda848b09145f4813117b51f6615e82c314e909168b38b9f006a181c5f5887d0daa1abc07a816504891bbe5cf84d717d9181e5cf80350dde2fd42708f5f0dde2fd48ae8b9f22ce00d436a86d30d5e1e4407a87d90c0d21f68938b9e8ddf2e7c01a829d17be138c7e58b9f09c6459c01a86af0e5a03d47ea83930c0f21f45f8429d89d209c61b08316815f09c4057916a84e32e7c5f684d704e200d47af86d50d5e459c8b480f4848b125c23d423b8b761612057c27101d60bac0df81c5057602bc5ec86ef1682066c0b789b305362f5c11380af17b209c407581bf038a0aec377819b05d62d040b789b305360a7417689a7048a2e7c5f684d7006a3d7c3698713059620d44ce86cd03de2ccc1708bf122aa181c36484ef09e208ea377c0af17b2254414d86ee92a30bac52f40af815e2542377c22517ad02be5cf8bed09ae09c401a8f5f0daa1abc8b380f50dde2fd45cf8bed09ae09c401a8f5f0daa0b040574a0589d23d6a4a8c2eb05da1bbc5fa857304b2008c00a8b9f17da135c13880351ebe1b4c38982c502ca05bc0518b408ddf0aec5cf8bed09ae09c401a8f5f0da61e4436a86af01d615fc8ae826922ca2f9c7d4816f0fa617065a0823117e109c65bf8bdb17da09c42e28be90b7217048b8825f17b209845ee8b3305d60b84176814312a228141468a25053a0a6c3778a38940b0bac1708963053a0a6c377897692a30bb4502828d12a109c655182712272283a551c2eb22722992138d17104be2f645ed8b9f17da135c0fe86d30e060a4c138826117ba0a7414d8aa32273194432d85dd17b62e7c5f684d703fa1b4c3818297025a1b3c3419145007a2f7c89c914322eb2f8c8b9c05500d12a8e5eb8bed16660b841138aa317e215443775171973e2fb426b8bdb03fa1b4c38186510cb62fd42eb85bd141e0a5c551890d0a8a02ac3e281db0dda45be35280c2a2d32d045438093120921f60b8817322d102be3579167173e00d40f78b3305d60b8417680f301ea074c54c8a5f141a28d443e85910296043454b91010dfe06dc05880af001d45b62b88596a2d708b45ee516997ba08cc5a0515d8ac645745ec5167819a032c5f38bd922cb0bac176916381d215f412c51618a3214f28afc22d04d5457617582ed0abe158412c80e917cd3f0e7e186d2a2ab143c8aa8bd6a2b71b6429746f38002000c10c86f304994566551828d14711bbe2a2823b84761bbc324515780e2026a8aac2eb0a161434110808717c9454e2878d46a2a31a5c368514f86960c4a8a6c4e9062d452e01a914981e6451e7ce8f5ea28b194432d85d7227617728a1c34f09e6352a8a0c3d72031441601c9104a27f15ac06a83bea27b04c4079513b89d20d8c18b513986960d746a584f317c544de7af85850f221b4a89ac571203944ce2a28558a2630b942f286caa25f19c4361c1e10d8544b601c912b9f9a0c3284cc57b2131185e2f28616a253125c1d75127806a07ea892c09303aa05f2891c1eb023e128432683eea243166c1fd85c6a23f146c29e509d8166427288ec3531a95446e0b185f9088d446633c85d8a22f19e48875115a0ae0bda889c14b0bca0a9a888c2d51ad5443e0f484a0a21b19cc885c1e3092909f62cf811704f9442622f817ca20f09042bf8268a20b138c18951039ed600b412882849457095415a4a27944e14045155101851a04342ce827c9da73b4c76885bf1ead3b4e2dd85c51da543fe1ff8b08a1f343e44c94cfb82e605d467d50fd82520fc27a2c59b0b913c366a087cd1e1a0e5c7a240e381ce038c0e74f419e8235941c58f1e9e9f3d3c78d50fb88062b0a87cc40112f943de1b090c2a1eb055c167819aa1e7055c15b4751822e1d42154c2a921e31c2438c50cba1960c42855c2d7215541560f29054a1df055c80b50ed88e207a46ae50eb83c2400433886eb0e2e0bda85ac1d50cc6024c85a50ad8d9642b2874cf710181439e08b859f036e1bfc13d46c18d8203027d3c47d07f2043c7d38494a1cb178c30b50e38ca616ac2d89019088d438601e8068a1bf048414050dd82520fba86dc11f07dd436618483070889435e0ab819e8ea3167c13d46a98d521d4286ac1170b3e3d62869c74b0185434617287070d120a9c08482410509433e04b90cd8d361cba865c50921931a0c393431f8cae18d2021c043063d431e2fb821d056d426e175909aa18b00f47cb802ca18700fc7bd50c18d661c6c17b50bf89fa0d1a85ec11d028d42ee0ac846d03411dfe3b5877ea1730bd40be90b78d7a1c7a83cd079062542d62969088a10b052c84250b382a60554016508585824212858c10d026d42be2b890188d833dbc360474d8ed61d32856c7a50ab141f683e80c2a157055c6b5468f82a2179c34750a98c9a194c31a50a7844208d2852c6770bde18d2851c667057e1b0a850c5a90cbd427e1b4909d8a8e0e7284dc5f3056a42662bb865ea12f151c11e50958a121a0c36750939eca0eaa848c71f0f0a1252847c0330135148e2918220a11b17dc15b508b8bda11ac31a4fbb8cfa3eea844c0ab0a8a3c92831c2c320c5421e05580c0a0e30b0c83850858bca0aa27bfc4891efd420e17a861701ff))) (q (q (ReplayFast.packedGroup 6 0x143c3ad8003230e2dec12d8baf0c16161c36287b30e5a1b247ea831309f20e241a58bb717761ede1d083b08eb7130c4d98ba30a1e45945df85611fb62dec12d8baf0c16161c36287b70eb61b641e08c110d593f6e2619165177e158464687bb1fb6161a646c56119193f6e3058f25845a2eba362c2fb015e07c436284f5179532363ad872d07823eac608c42d07123f745dd4b6384622f3a5accf7504151f6e1b58bb309aa2f2a1b5d18122ca0bac176836b16b2304401c8fdb16c62ce406687db1e4a2dda3edcc1116b20dac7ed8b3922ca2d8c06680390ac23d7c3ed86d50da61abc3c88c8c9fb745945cb8cc1019a00e47af86d51fa31abc39680f301ea0c4c096816506961cc2792c57304b2005400e8f5f0daa1abc39680f31fb60c4a676c34b00d1331e16c826a973f15fc8af473180762e7a298cfd50e6214c2650c0c723113236079858505da30de146828f146930465ac8b5518222e123edcf5f0ac2033436686d50da61d4c3578791077e3ea407985850b0e074c33087da982308c46408c11045a313a608c03522ca31cc17582ed1ebe1b5436986af0f222e046638c84973b05940514b8d8a1e14d41609006970315847e84b5986d6097c8bc855f04b62d645aa81fd0da61e446278c8504621f4c6404581857e16025acc03916b22f6c3de4b5996de096c8bc825f19d22d64631494f85160a3c4a74b598abe1f4c1188ce493670bac8a7452b8a5a3c921b5c0af03e213d48ce82fb00720dac12f91790abe080436686d50da61b3c364872d0f221a0c4d9852b062526ce5bb855d169914ae1a9834f046226cc29585bd17ca1eb461b452b815e13d429585049367328466b87ad80aa45d2295cfd50b0a14ac676455d8b7a16121b5d19d06d62ce401c82eb037e0714176803b0aba2e742b982590046097410086d50e5a0c4c1a98b910146468c0cf455da2ca2e342b0803904021b4c3c885850b7a2e021b5d19d00720bec05784f522ca07c417582ed04021b3436a86d30d5e1cb43c889b31f560c4c1a5834f06a62d641b58c8d00760154034812d01e630f406385bd04b2157c2c2436b8ea603342b08fa901e61b241df83c10b0a161c0e9810f06d6178c22b87ad0b7a157409b4b598ea602bc0f88b6316b203342b080550d920efc1e083d306d60d0c1d08b5e936700e410086d50e5a1abc8b282eb05da26cc5b18b77019a15cc18980f304b20d2c0968c07802a007403449b38072080436a86af136608948b282eb05da301c6088cc7819a15cc07a919f04b126ce01c82010daa1abc4d991a1198d468e24b83650769468606380f5233f05944ce49b38daa1abc05784f505d60bb406680f502ca26cc2af857305f602bc0f886cd0ea61b241e0850f0a2610b46768be3196d46760fe916518e60c045aa80af09ea07c417582ed0d9a1b54357803b046232041128c3317fa143c364855f22f209645c280c7003a00d4079812d026201a41b28c768a370bac28d914ea3371b5c10051998a1e19fa8cbc42f06e946562e28508a327143c2868c0d212a32ba8c8c29b0de5463e5a2909516bd141e2798506a31b15c480a518b94620a345415189819a331e17582ed22ca09642b98cc6a30f032c0668ba722ca2efa8c2c1950145460e038807317fa42546375181a302135c26a8bb2a30331f42718bca8d271bf4349517f897a14f28bec26b22f209928bdcbd70f314576272915ca2f30bac176917781ba09628bac03d028645c61b28068a2d7043c7a287c78f8e04d28b4c5191fc5459e272862922bb165c261853ca2ab13943148596a28700e47af86cf0d06450a8a7c07b044145160388096a283125c1da513997b61b1a4a8c03912a142de3968312a12b0bac7e6c525010e08827c0c50f0d913d6e2898372930b2614544ca891489313625e838095130a241468a8897eb3df439b4bf189ae42541004bed890602cc0db4beb91a60a2c46a4be987aa0c9a5f3c00f0da92f965f28be719ae16f46674be78b8a16fc6744be5987e31142dd8c4c97c714647ee4bdf89ba3d7c3458f92815f02bc87b8bde973f01a42e0c01b014502be0578beb173e0e4c1ca85c0973f2e7c5eec03909c63f347ea4bdb8dae3d7a5ecc5310f422f5e36b81fc96ff42dc0bd40af815e2fb25a0c0730ddf1b5434c809a815f02bc5bf8b9f09ae1bbc7c08bdf00723d7c36a872d173e00e426b80af16fe0c4c1a5834f007a050c8ba46ef8dde2f9c0578b7f173e072c328865b17d20fb451c8bdf008a412c7bd8bf50baa0d5c2dd8be307aa2c3251cc4d700720d4c4a8d0791ebd1bbe5cf84d7015e2dfc4a8874717be00e47af86d50e5a1bbc53a8be88ddf2e7c26b80af16fe25443a38bdf00723d7c36a872d0d9a3e2c8b280df092e1bbc1888a3917ca10d480e83cb09860f4c1eb837d17c60e6c599c4f3064d1bbe0578b7f069e2f8c8a084bf0ddd28e60578b7f07120e2c5f88b41032a11ec317862904c925460578b7f173e135c32e81cd096e406480e843512a22f7c01c8f5f0daa1cb451c8b3317d245041d5912896672e7c551c03909ae29d61a9831294732e7c01c8f5f0daa1cb48a749518396196c0228f811ef60d5c1f7487d886a3f72377c34b069e2f8c1eb860780aa0d1a122c0750a260dd2057d167173e00d43038beb10fa1b5436986af0f2203cc377895117ea02bc5ee862d0489) (ReplayFast.packedGroup 6 0x20c615f82c31061488e434888d058220ca910c071243f143c10b521d886a0e0a608c4d5182143762d890dca437167413d5219804600540c880a2a42f0e24186521582b2111a909c059068548460e081bb0339483e27d834480af015c0e74b2f815e31146068c29053609bc379481f965e2d5240ec81d103e1332468c1d703c2077446848bf917e0fe4463520d8a4a021c2378382a41702b48b7d16f0e3d48262a484cca1d302ac874904e8fa319cc3e8439f815a150c1cf52078ae6165a902c085087a0e0a2eac6750ba9480e227904e932f0a2c14489969f5300d47d452018ac6092a8ffc34f208d47f6066914a9e4b00d479251499fb245228ded1bd13d947ee80280f4a3f31ce436a51f39f3a47ca8fbc0351ebd47d601d807b014544f6066913ca3e700d407951f18b8a264a895c039071244aa7c0c1f309a23e024d9c0d50ad626ca8f7c175013543261a9911d21920c428edc2fb23b646628efd1df1fa947b6378824888ef059423b51eb87160d4c188503183ca19cc17b8fb9206147a68ef8310a3cf19f41dc86c88d531aa41ce47958f2a1ed2245c48509160eca808d0110ab1479626b8fc0a3c710bc5e350cda2ae433418a5039809a13e41954fa98ac240e47d450ff95f60ffc5795049880a43fa332c10f03be0fe43329049092147861c4850d0eae3df43a1872b06ea000418a51df8e5e1a6c04d479f8a6a1e7c396831489cf139c3a351dd87163f521e8c4c307a146768ce872ea3b71e7c39687caa3b3065c23a40ef805e033418080ef0f9511de2fe8476a3af0d5c18e51d5872a3f5281cd0390b0d474e4c78451132947460599096a39f0b7c0d040efa00a03ba8e6c40b23971d8439351c985be18d28e3d1c305ed4716808855aa387414438e40ff81fe18527f7c3091fdd470628c837ca37f01541a150b98cee11c4887507b88c2024c0ea8663058641ec85c51bd93e611444f551bb8bf2058c15b496385860b044b1519789460c4a841c6670bc6420a298c4db0a611c261689016864b0d4c26a91948477134c11d4115809a082a058c073071e465a027c6c900e207cc7c28d47042e0c043a9867d07820efc08a80b104120c9418d8709009d159e2b3856b054d3f2e34c8fcaa37305bc7d451b78bda110a8dac16f1e4946ce28c8380a36326042028adaa35f14941c151ad8e7646ae36b904ca35312b41bb40d380e60e4404b406f8602034c037867ca34f11cc0ac847aa34b056422544258856169421245df8bbe2e06039850d23491eee24b8ada8db72e040b787bb0d5e3ea2340c6db0d0146961c88372a34314b4560519f97b61d728cec6b101e546261cb8310a2bf194c32685950c6143f60428087056d43b62d890fc96a312d425983a1068a006c1c047119ebe0b2438886d0968b0b5c8764b398436057c15846f581aa093459c8f5e8de71bcc25381fd0d9a3e143788b448de7092437986f50da607ea372c0350536032c10c86e51f0a1bd4366824d094e3d7a597cb49165e09845a8514f8db61b3a8a3c57116c710d480e4b458492091c256800b04312cbe01c84e31ebe1b5439680af05d60bb4597829b145209bc5a64b2f8072138c7ea8b45231e0e241138b7284532d8c1148b2ea14713842b18f5f04962ce637886cc965f08b45aa422996c603441168b3906d62d245978b45231e138c01c8f5f0daa1cb41148fd51fbb0e245b94b2f81962cbc271803905f62d3405781f105d60b84176826f1452281c51a8f5f054608dc10882d905b61b5400789ab14aa012c0eb90630d121c5a7edc35d00d13f4636b8c8c9e4b451c07a4bc781aa2f1a646c4e3182300e47af4bc78ad60f025cec07d0eb12d8e1b582628f931c843e440d186d62ecc0688baa945f08c431a4a25807645ca4d9c24d0df21b1a3edc6f10e1d1a3633685c90f921c8417b451b8cda0bda258c4b50986165a119c2eb05da289451782c3134903465d380af04de2cf406884db179e146c5d184b1053608cc5d744b185d60bb451440d1974e02bc1378b3d05d60bb42588b7b01a204b451a8a29051e294c34682610b222ebc15f8a548d1b2e9c057826f00822f4c13285630b0a064c3d981070de2031c12540d1815e09bc598868d01a2033c17082ed140e28d447980ab03c21b02346cb7b015e09bc17582ed0d1a2f4c2b1824b0de21ecc2c38a0711e628d451486f781560784851468d85d60bb451a895b145209840808baf057a26aa258cba7015e09bc59e80eb019600dc2588bbf0d1a03cc3558f9b0de21cac1258fd50abe08c45e7839307122f1c5dd8435079e26740cc82628d1b00dc057826f167a00ec37b80af008e01545db84f917960d3c189820d0d1a1cba37bc1311fb20d945e144b1806e032c057826f0ad6092c7e886f686d70bac176836b0fb62ecc59e84b117a6097c2b9825d16f609646508015004600741188b7b175e08945d18037039606fc5e7850f13660e4c5e3875b1f361cac189834b00d2468c0a349b3806e0bac7ea872f0e521ac436c80f50a6a0b0c362c2c114bd12c61b58b3d16c60dac8b28bbf0fb62cf45d986c522f22dec17582ed04b2031c00e84b117023c923adcb9d01e912c601b856105f61ecc3dd87910ea61cb41df831307a60d2c2588c8d16c512c605781f10a1612f4258834709f22eda362cb63098626cc5d19165177e158417d80af03e2)) (q (ReplayFast.packedGroup 6 0x404c2ac52cfa59e44b2917c24f2051153627d83a70a991ec63d8922ea5a34164967c7b114053d6e03a8f5a9c0337f41c58e00a06f40dc8d95079991a138c01c9078a59b137c71c5025819a4092928c26b24a20992965c4db09aa38da964c4d709ba138c79352c78ac6161a962c04125494b0e2b085868bab16442ea52ad8afa4ab2960c4dd1ebd4afe131862d04cd4a6626d8f2aa4af1654275495da46625728e1c6712386416a91ec45315b126be14687c6927f24fc4d750fb83ba0a3c89645cb8cda172c17b493f851e24fa4cbc5010ab525764be923d158521960f281dd104120a64cb8865051e2572409c813105143e687c90fb131d44b633882f692b3138c896481985160a3c4ac481390260a3c40c5091a1223eca928c0dd020d40fe337903e90bb2a5c42e897090230a3c1458810a0ab079424ac673092a3ee482a522f8ce21552824c5910bad3f9e58683f9132529f627a8bf094f31ec482c4a57a0924a644c74a038ce215624dcca03057e0b0c4dc4a0394f20af44ff49af935e0a244a54865932e295a414c865105126f650182bf058626f2501ca03057a29f27f0d25104d5296e4cd828914b53c4632c922e9e1b13ec92b4d4185be3f82487c8dd121d23ee28e83a306f91f260f187c88f9b350478687cd07320e5478847c9812611747f345cb8f92172a46fc04d0419237646e88df058223ea30bc52d0c2d4af60dd84a09d430cc41f84e999d2a3a841c48e98a577118422b8b1491bb0afc16188dca573104c0a352b783ba074c46f52b58a2a14f2959c2cd056d4ac60f28494a55f14ec26652ad81d20f3a938c0eb04cd494616692709ccf0b64080826a9cc3398472f83891ccd2fae026925091ef00ec03448db91b62fac147828d11dd236e48688db051223da917c3a7245d43ee09690f921f6101c55f45c18022170293fc2d901fa066a93dc48324fd3ad632a865924f524fe4a1828b127d204e40c828b1025222e75a8ec7069e3aaa432c88b05122192955c8890512218a59cc2cd049e2ce2954c58f04a609928e4c6550c9e11c48e452a784360222550ced11a560e5c7574a61807200d46d749c5938a29841608aa0a54b037c08349b5857e26d2951c38b1b65456614d86e692bf257c145897694b329648ac512b9be63aec7648eab09ba44aa91ec3ff157548ce91983fd080e2c32919d23d1325147e28f8220954b12cc9514a639c6248cc71049c7954a271c1608a628c7735ec31d52a3896a1532950c46108b22ba294fc51d07014a7603c8077039d4a6e2b88442a5330fdc4c55297849e499438450fba1f62c6283ac023020d21762028a928f4b1e942a9481990320a3442e476b890641d42f3876a8f8f04342ce87c68fb71f6c16449b386b20fc20fac1f513654a560ab82cf2413093c15a47cf83f20a0a3c7d1310bca0b043e786148ed71dac3c74eed9b2a125c6cb454b8a96482276fc257056934f67768d3d1dbd4a4e2c69118a5233b2475583971a4d4a3e2bf8f44813b140404e528d8082041a945c64f0cb216342eb528987da0fa409383449af70c2418283e8813b0a2c04e4d7784a641b231dcf6d07dd173e6ba8d77071235ea2e5c5cf0c76172a943c159079d4a160ac819ca50702e40e7528183b2237a93fc3690d5149f61cc8d44a4d30fbc93483e88e9b41d43a6909ea4f7112c0e083f0a4f3043c1795277819a3c92830c46f20c11f1e3e385c8a4eb093c7de527389e61422938c25904cd49be36e811494b30a3c1448a58a4db0d9485c526b881e4372934c123079d499e1278708a4cb07041425263821a486a930c66f0929497e337848ea4bb0fe4585525b80723f5292cc0d90255495e198854ca4ab0d4478252539ec634b469083891a49494627c832ea49f0e2418a524d82c6056c1e7412982520a1a8a7d14f03f9492e20885dc96b32d64366515ba2b61b4208ac4f9022949267a38d6d07163c9a923c1d705861efa922cf511ac60e5c78e52438ed61c627e5c0311f96451204cc0311f960262920cfb106e948fe58e8a950516294291ec3fb13150bce0ee82f29c4f3864688838b1c4d48ee02983f0a46b48d458e523982c60ae291bc3931a093e562ce8f95216148d64c88405162d43e687d90f8a4670e2470947398cd6077c20284948dbb1b7439c8e42a4630e441ce5229802648a2917c41321b548b632786590b26175a7a9c5bd1ea502762ce85cc8133027400080988f531f0c3d44d359a6a0e24698522ba456383c1c88d04a4570e5c1c48d089a7b0e2c69e47c18b3a1bec3e05229803601a27f1c3a31fc5489e02a8344a44b158c065824c8f831f042e449b3860226ca864c4d521912f6626e8bd88deb15ac37a516b87fe45aa873c48121cd3e9e0ef8fa68f3b136c3ce455d89a6157240fc36b103d47be03891eea3bb00dc8ee51eb806647aa8dac03123691b6e26c86daa28713548a1510983b24422858c1db216141ae0f0906aa42f136c90b50e983c643a2911c03323b947fe26a91fe864b13d419251b9805e46e28eac03323a92fb61748beca1f7101487d509f8166427a83ac15120e9421e0f09086a0a7078c829487589c621d2891c125050d444e2099122a1770b04889506383ae418a3e5c1e921751ee617d87ca8f0f07cc3dc476983de1e1a391c6730e45121e243876890eb00e41884831a44620c443a82bd1089) (ReplayFast.packedGroup 6 0x5b4619421387420d64894416d8a1e41343668f8504321b4436c86d30e061b5434c86f11fee08dc11c84dd006205b2027c12f190a2ecc0378c4f045a2d541178c81209a1b3426e822317fa143c01880af03e20bac1768c1922c64d9463983010ac2013a0b6c50f05460a942b1826f0496003400380cf0fba05b410981d703a60a42109c09503c2269a097c06f189e088c5fe822f1902143c1168b5523062ecc82686cd1f0a086436886d90da61c0c37880af1fee08dc11c84dd00620b6c0f88b3505c20bb412e826118322e1461982a3054a032c137824b095e159433e804b02da05ac0978f9c82db06dc38f878d02da28ec82c852e82db199c330829280df2ecc05782eb00de2ff47e68227044a31bc6408b550a1a0e4426e904d230600c43b386d50bfa182c34c8c8526be026c5c281650582097c119935d186501be5d980af03e20bac176806f053630648b1836b18e6460c018830102da321412f857318662e1412c816f019a005400e81fb0d9a1b5433e86af009a44f40768c6b18ee04b47ed416d80de0a6c60c836b176600c417682eb22c631cc270877b0ac21b4c3c88703186605b410985bd18f9084e2c0829282db2ecc037829b18320dac17682eb22c631cc018877b0daa1abc8dc8b8518664c8c63b80af0d9a3dd47c2856109c20c048c181f102da1b24103821682db02bc254821304160454023835d18d501be17682eb048e30648b18c7306022ecc1b58031230602bc0f88b3505c230cc0fd86cd0daa1b4c7c286990e26085410c8239046e1444379820504ea09cc007806f018e09642b98c85058a05b40db878d05de181416342c585920254162860503c23d62379c36b18660bac32882ed0cb631f4379825f26c51bce04582bb05d606fc0e282ed170a066c0b789a4848f2ecc0578247186609bc0fe84a50de5091e5d980af0d9a1bc4619826f23da000c1235369a2a64d9e7c286cd20994d9617582ed22c6096c63980cd17094d8e64285d70b7a28b29b0c5651eb14d7e017816f01354c8e12f9179190a157c991535d84de306246cc1dd03c223629add2af0c614d66287853483e707cc038867c878315841e05357807200dc6b74b5996b23d7a9aac1eb028d3ee697b8fb922594d4e0ac81e908da067a9a8c0ab0d814d3e2d283e8a69b11ac7c8415d82c2057298dc03b26354d2e3b98464a6933ef49568fa4a42b17c42668379089115be2b7857124294d1e0b185f905694d1625d84cb0b2d4cce272853ca5130c1c2729332a3432b148d08aaa82bb057401643c5878a16a49444f95851a3e529a1c03d25494d060e483f0a67f070c225533d8bda112a837c16320dd4cee23f847d161d17c62f885f509994c7e26f931e95eb120c23f8af4a673005c0148106a0eb004c83a53378a5a320a99ac48308fa2bda999c51909994cc61188b3ea65f00cc9898fb706214cb6241847f00ea144c1bb532b845e3142984d3152612118a994cf8b1666324a993c01d020d0d761ae9325807a050c03453238b7e44da989c48308fe4c4a990cff106254c7e1898ff1263b11fc24085610775118e23f847d08c54c6e03e802c862b11fc240856126360c52231c60908c54c6e7f883baa6333e2c19453178ec61cda98ac48308fe14341b74b3389061204599531380e60dc2988c037061e3fc4986530f82e21192986c47f090203341de530b86e24c267c68770a60f037c016530588720f3c1e585a921b54c0e2868374a3db09bc0fd86f30d9a12b48f651af85da169c32f4f95880e3e52300c6cb0c0215626b1c087235d35466a28d51069e358a7e1cfc31ebd4c061c38bdca5ff16b41f7513789c244da2bac5790aea197a97ec5a90cbe15e41f84c418ade15b432f4c3f988230fc0e750918ce6079484852fb8b46168426650c185ee06c438d86b3026d42c60f08289218242c2957c539255d44560f09114a5f304740f585a72066051c12f91189ff7078405686710a863fea88ad115018504de0ed8136a5ef19bc88552f586f60eaa979c66922161e043c187c30f56171c322c6450ab54bc61478fb2a5df16941f750cd872e4332976c4fd0cbd4bae33c841f09414ba60f092d0a5cf078417a52e5a09a45448ab52e385b24b8a3d4c5010a8a1ea489052e38202068a4cbc669132d4b8688a80c09f3b00d47af8f9d01d90f262b883c8a5bf150c968512f815a44ba7bdc57304b11ea63d4855a808b01147bd51fd8a420df25f3c59105b618da07bc4e323f903c607b800301e1154e5f381fa873b0da42a186630a5a11542f185530f5e1c543a78433035b06b41ce4a2b819a032c7434a01810e3f34515802c938b0afc50049b9937227127d4c4e11f5147ae26a91ea8db700bc36d52d584364b52965c4e325954b160ca92c4a53314a494c52b783b64ada931c28d24c535de2d58d76a0c317b483041298b6204a27f1c51d1fc543be16b90eea3cf0c048f346a989061aa291dc0552475483e1d3920e9fcf18bc314826a9e7b19ac24848bf9e3635841c58f3c917b295c7f38b18903b207445f8826903b207441083ff1179207620283f710394b7655f8ac307ee2aea96dcedb12b2381292ed25d162d1dce3b98728a5b3115c22e8b0ea5af282c50682bd134538067008d02a5ab057c95952d387f62c2a92fc1d7259d4046337901124bd1ec63d8912ca4bb49744c850138cde)))) (q (q (q (ReplayFast.packedGroup 6 0x1c8a52bca5710fd335e120824f24c6217a52bc8b9199e295c40d4ccf83ce04040cf4a57a1b222a422887d1025f12341828307051e0a2445a885f252a093c32a812f03920eac1d94665a1b222a47b481a3034203ac08081d103d2206c43f87fb1156333c4368a5711721144332828f051222d442f824f025d199618283090cca22941f583f32061295e455881b060a0c2493387090bde217c12f82890c66193433a83f1116622d452b8fb899a70e2c44a4ccf834207a445587fb21b232ec45447c7851e1f1c8b58ccb90be43b44524cbb912a22cc34788509967054c07e819e995748ac7134ca783ce4a12650c65f087e2692648c5930bb532161d091b299030a1c63ec4fd0b62181a63bc15f254d31ce672839716dd31be227845d13d531ae1cb838b1965317627e85a50c0d313e1ca838b1955145628a85170cbd29ee94e9282938f0b640d149c58b2613aa4ddc9c7138a26ec1618a7a938b0af44e24a019f9a0b345004c3f8ae20f3a619c6590c9e1772612d2c9259638642688e16983338bc2de8e3298133d4c7a84bfd82460fb25ebc7b90066433a2c3d03d0b0d2f0e2d283ec9767481c1314b91806e0c425c2c4db06192d9e6fb85bb1bf505a604f9074819305a406480f496ab00dc1ca91fb06212d463149332967b047c2d2841907d915563088ffd0aa92cde21a92ac966b13d48ca4a7389360ed24d8c3a1242526b67e68223056926962ba83ce933302041d2837e91f310ec8fe4877887a060c23a431d96a20e8418e8011002631341a248478ae210d41e748438b4e41a23ded057017d1a4e086869324c51d1e0ea809321111b6e15e905a849b0a24967417d82960b040be404397ae1ef2004c009184a459465d81cb039a06fc0e2884719ae15840218c5d04b62f0c5c88c3f09c200d47af86d30f2215746674043908e335c0048c2522ca32ec126804f0086334c305874717222f0c2b0884280871b6c1268043009d1b6e4238cd7001230948b28cbb049a013c5b386db19a6139c5c8802f23723e6c369877b17851b6e4238cd7001230948b28cbb049a013c36d8b910e8f45e425b8746908f0024612824d009e0bac176857304b200547bb484389c200d47e1400990860024120826290870934027904b00121fd61208264847301cc0ba838f013500265e180af037e07140e581cd001230fc137826119ae13840fe86cd1eea1bc49008007041a13d46674009849a013c01f822f19a6088c6048bc3045a2d9c82686cd1eea3e1416c82db05760904126804f166e02bc17082ed00e23fdc8a98239199e13d4004826f04ce237c64884e923ad09363fa8cd3045e211c5e18843184a00e427187f519a631744cc88f910ee3d7c36686f11f0a01c414d82190dea401c2568cbb194e09342b88435018e0f3a4cccbc31086309462e87f519a600e405781cb039a06fc0e28b670456302414d91ed187d23e66658bc310f30e545ee48479786210c423826490ef089c60448478fea08bc6694843a2ca32ec4218cd70ac200e45f2913690870c2c1b584e30afe097c5c88ca104ba46d462e4835872e2f72406c07d01451fd640687f5072e0e241c98b67194e332c40fc04100fa4612406c80d072e1fd2406c30b0451201e26183ce8feb2f745e14489891242823eed09904b114ae331852a8f7f12dc29e477f87160c3a322ca591331069e27191d4818b00f498340bf817e069c06245cd8cd21c6c38e87c30f5619142e6476783820ad2219c44f06d210ca379c0ad21a60e7a219c4930efe10ca154c2bd20b6052c15446c78be63b7a30bc6630c2d1ae67c7909e8d0316442ed46058b4e1772301c5450cde471497b4581a55a43b21b1c363218514be43c887700591446181816d00dd13de26b81fc895f14641c1435d8ca60ad2177c81f16790b1e92c81ce858b4ab489a826484eb138c26b8eae84e7136c26a84df1ead091e26a92cc842b0afc539409580623d7c8a880948417260456b83ff15bd082626384bb0a7905b626284b90a7904be2d3828481ff094414040cfa166066a037c4970f990036340820a801300c40fd86d50d321b347c281f124420a8c1528237001a0024121827904ee0814007806f108e05b404d406f8a1e137401881fb0da21b6436a869900de033c04981d51fa606dc331878c819f025c1cc878f0cce1fd2037c4dd048d002628784dd006207ec36a8699025e00243b3809311f100260048399012623bc0eb87bf0cce03fa004c03103f61b347c29221046e143c26e86d10db21bc47ba86d703e23f2c7e981d50cc601bc106800900964d84363406f895613dc125878d019e06da006c03103f61b347c29221046e0a94151850f09ba1b4436c86d50d3207c48cc8563001a1b24104820709ea13dc00780cf019601bc097c09b136214b44d6406f806207ec36886d900de180c898878d0d7206dc81681d511dd01be26e8a3b238614ba006c03103f61b4436c91990d9a3e149108237054a0a8c28784dd0daa1a64378800d240209e413b806f025e0854123c7670126203210ac60322621e3435c81b7205a07543fa412f908e025441a86032262078438b87be80df01bc097884702db14b4421412f82d6024c0db88070fea19c43c6406fa6b2455c301816b1eb1013e17682e1015e2cd45d9806f189e088c116822f05b20b6c5fe8b551902460c0978c85009e) (ReplayFast.packedGroup 6 0x7041838d7b0ca6112c515870921da217c45a881b11520b9c391847f115642e441d87fb03a6053422886928d57178c3338614877f01cc289821880570efc355819707e600ac00c83050612041c12d8a2b114a33fc6698cff060a0c1c18483fb069a3a346f08e8f1a3a3a4427185612076488a67fc303060a0c2474383d51d09334e66983d520f23782669d0791bc928ae18283090f491aae1df86ab04cd1dfe87890ba8d571dfc40d82bb099200ac355844d07e604740a381eb0f831fec455905310fd1dfe16d84c900560c1418383090efe22d41ff88a521da096483782cf08f11dfe39188ab07e6132401591190b4e1aae1668258877f098412e830306121f0466983d50efe377c68d8d891cf200c4515913d0d563e6c3a986d3077e129c8fb477f8f82334c9ab834d0efe41e46b7477f869a0c1c27c8ddb19fe378c89e90050efd334e1818305060e3a347428de11b16347473d935709c64774802913c8f830c0c18283091d0e379474784f9869a41e20e3c1c70cbd0f062d3828286db3dd446f432382ae0ac217ccee3069e3bca097c12f00320f041a5802100d104be17c830507820c8c01c84e306060db4096812f004e00641848f5f0daa1cb41e18d5109f20d3c7a58ff7014637040b280cd1f3913e618183051aa20c247988ff701ee36da1e1c4e324450db618283070f810c8e70e834f1c5d0c86240847f07850be61818e131f960c241818f1519a603542b58e1303de0c1c78583051dfe0f0417c84f914c23d7c3668753178e0efc190832306da1b2227cc3031c4e3c841828eff1d56384c727914f09f1389e1818cd31c26138475581fd06120c0c78a856b0da61e442ae8f1c9aaf07bc7134cd38606384c7448cd31aae3c82713c03100e63eea6abc30906063c542b084e11d56355c02185849aaf0c0c2de8f1c86db0db433e4cd38606384c1e0834b04be29846d78cd306060c2478a80cd004200648a44cd386063f2a217c1ef09ba143489c412f86060c1c1848cd3085e3c2c0978f1489f3013427c820d04de097c744442f99a60c1c184842f1e6e4c04715442f87820c14183842f0f833cb41a78f3e885f334c097c42f060e0c2445487c721b204bc22188b90372192c25087c099a70f0418183051e363ccc1a78f4c917f009c00c80a28eb705b43abcf411f0e3c2c1c88d448dbf22fc6ab8f0b071e35121e0cfdb1c4e3f6c6698d0d060e388436f875b000600dc6bc8ff71c5a3f0c1e0875723c21d0c7188245045637623adcfdb19a6343436f875b1fee38b47e183071c420c3c3928f8d0ea60f04122800b1bb24c0c1158e309fef009c00c918487830c2471583071c423f0c8f183c11bce097c719475b9fb6334c68683091c561b7c01380191af20334187872f0d621d6a669cfdb0dbe0c1c6698e209fb741e436f4f8787123e1a7e5c4d71e391b7e1818e13060a3bfc43f8f1d1d56393c27984d703fa1b343678f750d061b7c46f4fc3860e0c24710842f1c553e3e710838b1a19355e1c383951aad3e1e1cb8d568ecf093c14182810ca61d9a7a9c6790d693cf618c83129dbf070c3324e2786060c1c7098e2107160e247c38d0c92a3137c4a848df89f2237a66bc6530c61333e17382e9109132ee1838309267928be0f180c0919b11ac3e348c98fde43b43ff48c5918a232433788cc918b19a433588c48f8f0c1c18491b68f8320ec22f88aa8f4b047c1f5417d812605f2384c5a51af51b0e236812e8d8307ac9754433838206ec0cf412f82b2436205ec83b086622ac05e85c7025e0564454847f02ae21b42f382e5038606e445986650d821b0c40d88b30a520c1488992eb02da229445a841d0cd2166c44786cb0a021e92361c1db0ff51b063fd812f0292055c43682e502b222a423f80bd0346070c45986650b8e14a422886c11e7a040440d46c1836e1ebc501887e886710cc43f4665860a0c1c29f85430756227a219c12f03861fec05e85c702b222a40ab886d0bce052421945c786060c1c3e68894886714a433981e3060a0c1c44a88b3089e10cc44f83ab0a7e404a05ec12f02b222a40ab886d017a22ac65d87fa817b04bc0bf808b02ae21b40dc83050ff6114443f81e10cca3cf440d911325d6229445a859b0cda1b0415f88b9217210741f9888f017a1a8413587c30afe171c28088b28d8311443614665829207840ab886d05ca11440ac88a908fe022c360445181562142097c87f112a199409788b90cce333c40d81dd01161fec459852d21122142097cccf103604bc45581e9033e03ac33290b907e6114438482310c6d1c260ee8305061215fc2c887c71169114633888b2825f333c40d866508a21c8c517886d24ce1c2442f887f025e335c33987c099af42ac11586368f8315fc2c888b50f82335a517c87f21b222a4517844f112928be33990d9115205441728ccf10361c8c22881df1e7a199423f8edf09221df43448e270c9e28ba391c40507f21c8c45a85a511493cf61828309021a043c6654edf82a20b940ef847f060a0c2432986550e4612443be8e270d12042408783f11149389e1828307014a0eac44f8a57815a1fea391c3f307f235ec4524451999e206c86c88a909920c1445c845114ae21b439188b510fe0afc80f83f307f222942d292688e47295c43690d9115222e42288ccf1036077c2028f3d0f121c8443f82bf051e)) (q (ReplayFast.packedGroup 6 0x11c4455802b089a123c80187fa83b305b445c8309060e009c436906f11520c0c41d845705aa1324455847503b2179c45f87cc8bcf22cc294822720263b7c88844c982da22e433b883b1166009c43685ef116a1c8c31a8529044e444491781c310be199443f828b24bd05b61848307004e21b483788a90bce22d433087c11166178c23f885105d21aa2013c16d112a1f040b680270992179c45a866110761b0c454847f0bca0b9442888b30d53151485644c9916a05b433085e505ca179c455847d0991171e68d88a11095132601588510ff622cc97b85451f89131617286690ed512e6120826682db05b445c4027804e225425c816d099112e60b288be804f05b40b284b9004e131400c80a30a7a05b40b2847b0b8d12461a583b482db1ea4184816d090e1fa435488cd107e078c01588b50cd61f1c22686a309211ea60b68cbb0292233445a88ab112a1fec33587c9057a21fa384c6690a023e520b6c89502da1ea438480270032059405188b506060c1c03785290ff6214445986690e8d1ea60b6883b08e20b7c05e478d83ba44b22f3c8b5060a0c242f3476b8a861daa3adc65907e1179e2cd859d19950e762a287ea82db225445988a91156179c23f88c505ca22d4015844f091e1e140b6878d0a8a21420b6c59b0b3a05b4347839c8e47125c384471586ca1c26015812e8dff02b466946bb8ea61ecc96146a9815620b22adc6690f510da6166824f04c506b63a7871506d206b482e4511859e435a264c02b06060c1c288875a88a30b04815439d860a0c24464416d860a0c2442490ed10a500ae1f9816d14561c8c1f98305061205b41f581bb005635ec32684a11456226c411416d87e600ac1ce816d1ea611421fbc679094105b645283f7073a00ac01380190d52114420e80a302d9114635d88aa87ef0fdc1ce88a507e600ac88b88ab07ea019c44743f7873a059401588a50d520fdc45580bd0ff6107415d88b910fe0eb444a88b303c2227c29692de82db05b42e3439d914a00ac1f9839d14ae2dfc37f8679075a21fc25088d105c606e40de90d91036043c41d88b311521fec44f866508a222540a6927a873b295c01583f3222e2dfa015c39d0ab62294264802b1155156e033802b073a156a354c88f07f622d2015c02b004e0064051889507e642e40b6839d114a1c2418288b31172223c29688550d520d3479a4709912a00ac04583f3004e006405190b9075a22cc45c87fb113e150c056887f03c214aa1cec3f30e122d7468390b9116a0e7444a4b5d917e00aa461c1e70336228e0e081468e471c8c40d43f787ee22d235dc6bb00ce132445246bb891a156e5bf88a4805700ac46144c987ea223a13dc6710ab500ae01584c902da22541818305061209ec5ae88a30722333c6a1427b860a0c2442a827b0716357c1ea8d52805700ac46683ad112a1aec67f87fa8d771aec44f4cff87e642e4049883a8d77132435d8369115100ae44a802b0ff5333e1ea8d3e91470c0c18283070612228a5aec39707121aea42ac303060a0c2478c83d51e091aa6181830506a64952015c8550992024c0ea8b5d0d5200ac12088a9029a223c24083fb116a40cc42f8ccf10a2045c9a84b5d919a1b0c41d88b910a242d445946a98d521bfe40d83fd111d1aa61d686a910351aee18283070612353c1ea8d548d53043c240844d060e0c2444a88b30dfe1fec44f81d5012602b42a186a9115241bc466886d11720b940a586bb02f91aa60a6836916ba1aa252bc8b507fe206a264c4c91129226e39188aa8993229468388a514ae226c1f98709116a0e760b6830507e635ec32c830706120fac0e483ab0382194c2258709099212e4454889f116622e42cb8369073a14b42dd8f4891370fcc44d4a5787e622946bd830506120fac32c830703920eac0e08653089633fc17381091a16074c454889f116605341b4866514ae1aa2685c3f31456206a683c3f31456206c68384051155341e1f987091169334e1b4905e96ff22ac1fc881a805700ac42a88c3889a22ac43f81e511663fe43c18f6f10a21a443fd485587e6215444dd0b91075215645c88950ff622cc42886630a5a44cc43f86a70ed91f0629688b284f70c14183830904f51bfe1f98305060e0c241fe883b111e1b0c85c88a9112a0eb445c88b302da227c296836904f73cec1ea8f2e805700ac13d83fb1186215444a427b84f62292015c27b114a1f0401586ff10fe0b0c15e88b50cf221b445c85ef0b2218c444a8529116619c43fd874710a1215604987fa8dff00ac42a889b0dfe0e2c1848b7f07aa0d3483c8e0296ff0c145ee8dfe8f8311343e08165060e0c2443f82bd10da41bc23a48c386060c2446183d51a1641e46a148c386060c1469f90791a0d228e78483d51df9226e181830506123b641ea8ed490ab0c141848d3307aa34da409cb7f25cd1e2e04990e88dff0c1418383091dc20f54773427b87e60c1418490ed0e1228ac409878b07e61c24182830907d607241838d7b0cb20eac45181c10ca6112c4618599021233fc13d86ff0e9e226c84f88548f170fcc6bd8599060a0c24876870914560fac409810919fe09ec37e82e719a60c141f9830907d607241838d7b0cb20eac0e0865308961664454889f117211fc2f186610f16346e2a188b2914315144504cff860a0c24876885e99a70fcc182830907d6) (ReplayFast.packedGroup 6 0x1daa13dc54504f51a8e1c5932e878b12fc1e2466f83ca3ee2301c6732561172e018877a8b93137c8ea424789c6091a2d0c4d723ed131e0f288d881ff048407f44bb85a248ba18ec35706390276336809c888b0b9c87343c182a649fa191c5a125250a9680a848685431fe443d88af03c2111425d8323003e005c15288870e2a19bc15042a5854a12ec0fc8323109a007c00b84c70e2a1df441388091196076c2a283c1225a4aac7de806924da109a263c2a507e619b40fc8715098e172c3f281dd051e44b438d87c30b921fb47de87fd251e09922e5c4c70c061c5435181e10b960a3c3e088208d4712ec191801f002e19be93680688c070784337884c898f1c544268805104a02ac14786a8854b180c25d83232172213445785450e2a1f1c3be82a10d46202441388c701560f047d992ab054a131a351c6710efa1c5425d8323217207e40fb90290fd61fa4896871b0dfa1bdc35186b90fc91bde37b884c8fd71c5425d8323217207e40fb9029109a1f0443788031042218414782a521d60a6c73e47c18d461f9439cc28f080a4242351c84d0a8a02ac1e08fb30b8a131e35192f685431df438a87c703f207dc1919029110a21a43f988171112131c39c82a110b51df619181f90b22099239cc4050e720a342e487808543221442680ab08fa151417481f91f7a0a943e4888125ee22247d3859b05421df237bc86f10062084875829b24c5180e25d8323217207e40fb90290e2a1f1c3018871110e172c37b460389760c8c85c87eb109a22143f988170c0610143e088890fdf16942ea47eb909a1f1c2a285cb060d1bde0fc81f71cfe0a6c73245cb864607e4132857f0b22172c15286f68e2b12ec0fc87148b9721343f585cb051e20843f2860310491fae42688c71012180c46546f790221fa443144bb90721fe443d84bb115d1aae33b908a8977075425d8445a0b2111442644bb89760af443d44bb83f207dc19190290052005c35584bb10b11aae0ea86aa8cdf151433746ab909a07e40fb8323205221a443882650a8a1644439828b0cdf0f0489644c78ce619bc44344c18a8a4b4225dc263204e041a222c54507831c743d5871f0d4a21340fb8a030976421a191c84d05d207e401481f7002e098c13286f7078222343f9888710d202ac2a28663092a0acc15884c10646220c89a85e10292216c419847f088a43544408107167a4d121e0c6f703f20994131884d0d560f043f785450ce207e40fb88310562052415985e104ca098c24a9135098221341748029002e041c9a284c7167a1fac3fd81d70586202c46080ab21a91fee42682e90fce20f405581e121a91fbe42082c3119d1fae240847f11750f0607581f9064604043f88871102a4d140f083c110b20a24086912d0e361acc09946ab8dee1aac191886a8d571bdc0fc82650afe22dc3f587190f4620e4355886b092a229a3f5c66725ce418c3f347e985120a2c41346f783f2098c0758265109a07dc37b888d119e202c2a2867103c21fa4973871f0d7a1fac422814b02ee022c11a852925a11fae37b880b119e223433881f904c609943f492e70e361acc0f080eb020220ac9a283c110ce043414481328fd322340f0884d01560a6417481f91062040441593450782219c086828921d644b414d829f0e3e30540db46f790f607e4132857f04c603ac33382bf0fd21bdc3eb872125ce0bd43f381dd02021f9237bc1f904c603ac132857f0fd20afc33385e5053207dc30a86130a5208d437b808b109a0afc333906b0fcd1bde045844d02024d143f58667109a41ac37b845b0fed1fae00f8017222e106c03447e9857e199c2f281f703ae418c0a5871f0e321af43d181770976184a263c1f910ce098c08084c68f9307e41e047c790ca22140ef88168def213443786f710051bd60199156899715ac8c886f4898f216c161882e898307e40fb82b30562194c93244bb8a521322152c1f91f7a132c25d84c70982409c1e0881c85430a843654279854a09dc13c8f588f83221440b83f911010c160f083048f530784896476b857e4b9a391c5ed0c651aae22c86aa864707e40fb82d306451c560808262892b058c24a46c383f207dc16890288d7310142e446a98cda4452181c303221917262ce810d0d661bf43e1813524c6172407591068ccb17442e9865e8cc301f47e3460198fa41a22e3c4f509ae14222cfc5a309fd12560fc81f70bf20ae2222c1d703aa1fca1cec44b088a17b423d43098032072405a80b7018a051a183c671238d0c16905912c825f137c18940a58ce242c2015cd2b069e348a013c41f25f1006645980270b8e0062013c661005621fc0f292610f063dbc1828307003214fc1ce83ab014a030a00cc661005621fc0f292610f061eac7b7849505761df423e8671004e0c2400c8b3d025e0b8c421814304d6164433286010eda1ffc2cf880e8c031984015887f03ca49843c187ab0efa125423e8671004e0c2400c8b3d05c6214c42b859f8b3e1802332c84920061fba330c02b025e009c00c841f1155006600c881a8bcf151435c8a028993022c11a40198e2a0062010c6752091006601080191fb1123e32a863286073dc43b642d78cf2106c2ee42d58b4e0a1a013c027112907667b38d2882db194c31940bd9e4635241c78f0e804f22d4459866902da22e4013886d03b2214416b8165017a))) (q (q (ReplayFast.packedGroup 6 0x41401641c7838a071c0ab85fa9a0f040c07d802c99ff456c7af442f85fe10ba0c4cfe9031133f615081a1034600f43f54cf98382022430842c78fd60b1a678c4e50b2d0bbe177822898fb139463e4cd382ba226a667d1d31319185e56d8a870c2e40c2665c0d9020d22fe42988be99772a1c82a8ada9943093c8364c6f95b617a663785e898fb217c2cb486390c64bfc2664c418072340260ac03719e1295e2d68a56951346c456f4a3f896612fc2cb4985825210a24bfc11b005a03640a3495792ae34d21efc05707be073a4abc3911dad2536230894c913322644bf8957051625aa2bdc57b04c925b62d2812a9133462c144828f147d20664c28899103225b244cc8991511302626f84e3253238ea5fac65b03960fba5efc8bb245117e62fc92388bf714542fd4b7f804602e2437c86f0f992d764e9865e96ab185c56d418983121f32586c5a700412bae5488a87089e2a4a54fc90511ae0a244794a7b8a2e17cc2664489891216b42664a5994b238341a88e1694b30d4c1a68e1e9197232c5534a57866e13fa51bc905125e0a2c47943e7946e0f9c54f41df83be23521f0c429093e0f840e74a459da6302251dcd630f9928ce07190149407349c2dd8d2a913322645014a2ba54636f2504ccf719fa0e2467c4a03851a28ca500ca9513220a24528434589f60d124e9c5af0b5613324dac5f10893057422445218a42197a4d2c7910ab9265e6f58df7069e37b24cace2f1c260d3c70e43e7851a25d202cc05907cd2556504828912a9258e4b18edd06a23b524b1c34d06a63b924afc7e90bad250609d8141039d23c6319865309fe1df2464c8c90ca6008246cc0852365233e29b8756919b169c2eb48cb94760a344bd439d873a11d2464c5910cea18c2463c1c3037a067a325c6530c96175a462c191030e073a460c255005922fe09581ce8f831fa43e043df87be0d0a45dc13d028a073a45cc7eb039d22de06e802c916b046c7da48b391e224641458902915f47cc89348ab811200b21b6c26d06d91bbe25e822083f71bbc0fd464594b2257c32248a98bc60faa453d317081122963b184089143143492042ad810a020442c42ab85560ab411a45338c1e14ca44fc03117bd22766808df502e235c20afc15f02b600b21f3c3e7217d22260208139027e218444480a302fe214a44dc08507052266144828f148922562019090911f0bb408e81ce911b46ec95645f586f217d499f83aa9113005c430804101f2028a443c67708d61282442c3e3086e10e432f8057241d220e0f5811f25712206271925a90ff134c7b9487ba04e21ce09483cc8bb305fc0e744198b4a10642ec48718106073a437c38106fe1484223486d8b4a10542ee486b86b60d941f7448b89ba07f202bc48b00ad13ee24584fa8ccb122c3324869891629ea28ac48b0a29219e2458ca090cb122c4d242c789160b1a3eec48b0fb9218e24592fc90c3122c94e4575891615d242fc48b1881216e24591ae90b3122c7d6485789164262071c48b01c51f1e24587c690ab122c84d485389163e5a3e0c48b0f8121462458fae81b3122c06c465f8916197a0e7c48b039d212e3f485d89093122c02b83448f2b134c3ca8584908b0fd4586484189ae45ec2e340258ac2009241dc971132a0afc4b24833869641e2415c5611f01208e1cb895890170d441ea880117ea44fa402c36d0d99132e14d84ca87a305c45aa438587a20e12400c3d51c851fde01891368fe313849634495892a274a3f3c4d5006e3f523e8cfab006e46723d3c3fb1611185e7f68ad688a7114c22f8aea8bd348f44ea4587879e15c42f48632890b0bac24286770bde13ea2acc45b0fa114be0569096892b26d44df446192c6250415f8942880b164c2c684cc8053254c2028a20804b138c01c8586803f096412e91ba802f0a8400b801f05b6202a00fc01705420b6416d801f108a233c41d889c803f0a8416d888c802f118415082bb109a005c44c82d91082221c049866720d5005e42682a1057600a400f8025002e20ac24a88370a5e07544119058892b21342a282a1057642d429692e91065118615082bb109a1fdc40285450cc614b47ff855910021e9c24a87a30fe2185c23082d90fcd20fe22d9080907b198c2969132907719c415082bb109a024c83548398b4a1762418c3ff24f120be055881088631164218417d83aa11840be478b88ba1e2a416c1e3015645ba415c2d90541209e3388825a5ce208e38f86a50ed9015e02c805682c7058c2fc82cd241120860b185f922360f3415a481d88b63fe240dcbe30706148431a4817816e00b2168c2d10ff608748af84cc902b028404f85e2886305342189243248d20460f18fde80871384021855c901f198c29690e49013196432785d68aa707bc2a9480383b61ffe80489968ffb0b7c0d146dd8dba237a27dc4fb25d9006600c8a008ff7006495740c5803203123fcc01926351fce00c935a8fdb006490a45f1803217c20aec01902b9033e00c80ce8fd7006485947e980324bea3f2c01920e5152e00c854a8fab006488140f9803203e23e3c01921891f0600c8ff28b1700642c5477d80323f92308c0191ed5046e00c811a8bc700647b6402d803200b2266c019099906b622a85430a5a198c2f181ad0faa18423b5c563226d1c561c883971c951bde0fc9026838f07140e346b98cce) (ReplayFast.packedGroup 6 0x3b5c0084de58f7e218c2729289256a0eaa4c6c09f014200b2347c965131e26344c8868f12a535360e181bd033529ae04091b29293101c1fd8948892b12545358de505320b0424a43bf9cea35341df8f129f0f344c70d479589ea1e5240bc0b5102d153628a854d0cbd123e327848e9e3738b478d40e581ca1f720b6c64d02d93dce0d186c49edb40dc8e0493fa40a24fa7b5c89b07d93b5e0c78183039d3ae68e091b30f9641d2698c183020a38a40e7424d849a235a3a6ca91141a297c3a68a8a91e723cc75c8b1e91e74b3c2a28543142d0936482892d11e609344764d039a0641e46984e298112178a455c33507520e844554d139c52344a10ac215164131be150853b0efa18ca542c16f1ad1179e1d68ddf2576179a52bc24709c2135c79446558caa295a4eec41b08220d0a2f3c9a3138627bc4ea89dd0bce27aa535ca6b150917a62f48ed718dd3d9e5708a87057e29b22bccfa511790ace8178586856346ec95682b3056215e49264f579e4635a41c58f428f4f1e9c96e4f5385d24d427a6c36509413c2e04980be9db3150c2954ed599ea0e2c6d14e719e1639c41df8d4493d327a44f84e818a324812714c38b1c51391676d8e451daa3b74740880b1db138ce71989591e41226e32986590cb61222422c51911351e9e42287a69c5b41e468683951c59223644691629e9713ec2664d1ba55a346c1e742af810e0abc1104f4787160e5c7a34b2b91fe0af44734a9d849e328432982b288b7116c2278a9d051e2caa225c5f108953bd68488ada9cd32a4c527828b163126f6287850d1cd1215642a89bd1de93d261bc84749e831df4318484980ae073c42480b500593cee4e9906890e301fc4384ef590aa3bd279bc5a524953cd6214812911313cce0559114934f294c1448a96927f0e940e7457b8af625a2146c93f134e250c14689c89e5f2b0c4be828f150114c6287853099f3072467c4f198102073a767cf191a5b34b41ca83971d9d34b669683931a513b0687991bb23f9337e7608f2f0726337a760ceb11d9e0e1c7604f319d5a25646fa48c1a5aa23041594bfd84b2458c5fe4f2f9d5a0e347534f2d90c2028a78cceb11d5a0e646904f1593aa2a1c15e8a6c843b087495949bd843a13324b4c26522ee09aa4a6ce9512b237a206cc0b901b11186230894d12f60af44b449b7937a26da4f4c3ff13d1016602c83aa9e1318b423d4f059be625647554efd93a60a1a1a0c1290682484c27e82868c7318e443f4ef5a11a1332008c011264d3ba626a84db1da1354e0658d529a5f21cc8b148a581ca09622c4c72b0b7622922c1c589094e160a501ca031a5d3b9e0dd90209d2f151481f4aa78fba096425b92b494cb27b454982bd14dd26de74b8a6505822a9a3ecceff2072393a362c7d9136e1b1454c4ee38bf2088c9a34ee195022b1416189cc8dbb0f5436e47d98fb226da494c92911ae0ffc4974edf806229f276bd2d913d92a3e5478a9707fe25c2766c41525dd379e715856b1bcd3af62708f56909714e44254eb9857e29c20e3c1c703353a5e4de89c89d2319ec28a4831838220c2747c15d08953a361508193267116062c084269d0b00dc8204dad805a039607080e494af295c3be4a598cb619442ee499594b22652302c6790c09349632d86510bad07667b381d91d0a0e1c692488b9ca2222a504ca09145728ac1c883971b590df628e837c9d1314b458d4bc38a3a0e0a2c5c91b15ba2a1c1828ace8a43162c2ed451d8a3a14821e3c3c717850f2e21a83ca90c712cc8bf463d8c7a218a743cb4d072e3122742cf671a4139467288eaf069a3ae273fc53b12bd39461a883531d4933de01c8cf69c97392c728838f1a2939f632783aa989b0e8462692269cf719d43194b5d85da2d7271dc7eb1155389e5b390791d5e16ec7594e23a4d222f2425c53b109536fe4d589c3128e27bc12689a29ac335840b78dbe9c430eb445e4e1f85b6232270ec5a70f9d30560198c1499ef00c401a8cf69c1f358c9a38fcc9bdf0fbc1f48123108d37961618a5c9bc70f34131484b8cea212a4dbc9b713e60afc4e14de1837e066a6efca1515ba2a1c520824d1301370678d89591c5936f674b8e9f069e3a52407c66d101d16ae14185ab0b2d1efe26187be9b6f41e47c74d8b9c5e362683c8f1c9a1334246c48e15071e34126c4c3870716343a684cd091c1e0e547114d7b9bde34041c58dea906306ec0cd480f851e20c2184c1bd061109360ee824c819f0a84067445388ba114a2fac455101d007e2b9801e8be700cc86642578be6095a2a4c5490be935be1b090669aaf019402f80170059204e0ea88128d27198c2aa400d83e2003217fc2ff1aad0b9e1738692849b151412647d581ce4c123e7c7cf0fa9357e45e80089aab079c81188b49aa700dc8ce830e8dd3158c3744d51a032112a021c561008525866f990791d5520a6147828b12c10f9e41483e699bf0e2475e40e581ca073a12bc25705652dae5b58393072a2dca5b5ccdf072e2daa3d3c7a7163103ee07d81469a9f09541584d439dd23bd41c48eda9a7f2c6c53782bf152534de68683911c4134d62f183ec94d70af45354d33891a4b74422c401108928c60718864935326a41618a309a470d3c76644898912197a425c7e91096186432f4d1d810a0dfa68dc57104d1071e0ac81c69a17195431a45fb81fa)) (q (ReplayFast.packedGroup 6 0x941b28231044e0d2c00b824d0c5214e430c86210b1e1fec02f806700ca230419c809110323c14544820b1dce3d32048c34b017a005c6698091090e0d24239826322c60cdc7108f6c890f3b1469383951d550246294834b11b6191404883491b7e2cac681901b25ae170c3a3409191b613b40048e2d1b1613ec6a28e4f1c263bfc595809109ae013485c8cfd16b239a40e88e9688e741d49528f91095d0d2685c8f69204222f2126c18922ba009205ec6df1a12076483c80bd1c9617144204189804a0d941188227002e2964619900f1096017c03288c1031106b61ad859e83131634032806700be30cc52c84e50a52005c8b08473031219e41f083ad1bbe218c272916100ca019c02f85290696005c12684cf136a3d340ec81b9037a02246ab80c7035a097c7b984fe835b0d2c2f381ac849b13948b088630a52113424d81ad154e2dfc07241ad869215fc00b8263215e3f0c126874d0aee078441d88f3051228045268a47035a2952163c4d722f614220c4c01722c211cc43185b50696062426789b50bd2121c1638dc116aa16945fe8fb904c50b1e1a586df1a123d5c1ad84d703fa1b3c3418b350a1213cc72c4189802e403c0c482c70b4a21aa27fc6df1a1213fc09888ae8aef391483c8e051bba37446ff8e091016380a239ccf905a90626239847b234e46940c48de289ff3b546cf402586ca176c01240d9a0ea036408344cf83463d8407e8e3a896b12d48ae433989ca0ce42c784e5025203fc199918d1ed912d62e985d10a2a4cca243c1d91e61116e29c86271cfd114e22988e8889f14dc760442586b6313219bc5ad066d0abe29282ae87c319e479b421d8bee08721e3c123078d0b960fc88b684f30b9413c41f787c210920c4c5f11aa100660fb8018830b06140c443bf80fa206a168c6c305a10dee15087f2867333e477e433592aa283a163c1c1039238a2152c24702ea05cc67941fb806207ea129c7eb034102e619c80b8848f363474e81711a3d033e0f480ce842b19dc23587228397348483c8d008087211478c84ae804b2ca47338b29004a49b4594826b004a08c43e582c5044e139c07e810503d2005c43187bf06f608544b4829921e635743298a7b1aae19540e48817099e0d2c24b835b10d6072c02181ff0b16389c71e8d7a8087206446d8645048e0a9412981fd00861b343678f850d0639c419a85bf151e3fec1448988854b36dc2df8a8f0512264a123cf87048e07f47fa83be8397072c36e82a5103236dc2df8a52842b08c41bd8b2904d600943e582c509ce099412782148397072c123820b1c65091e83c8f86842b091c136834b06ca3e941ad86dd089e0a9416390791c023e3c2df8215151d113e0e582c720f2344a1bdc26b004a0eb475c40439c9a010c72942539c22385c6e9856104a50b1e1058f6725b50a9615281fd0d9a1b3c7ba8683058e237c78183358b7a21fa163ce531c9216f493942a59c2e374c70685bd0c72237a129c5bd0f29072e70d8e571e0e20140fe402584ca0dec5948227215608c413584e7020a14a400b81cb054a094c1d99061058a17f407e81050696205c32a802d066a0eac29f865d091e11340c78d31084e22f422d8024854b1fec4b485af19f20a1a0e5cb2906f6099411390ab046214ec29c85fd04d6139c07e834b002e0a9412985770afa121c8e081cb1ed23a8421388bd004a3c6c734881911b62bac227868f0e722c4a0e5c265002e2ca413580fd06f614e429d822721560a94129857d090e12bc00d81052382205c2bb818f0c4e0d940e5865d12020b1a0e5c8570396357a22dc3e720221912152c969066604a415291c086f72ca4118867b1ec2089c13580fd020a005c1bd91610caa017c016437b965208c433d8f61044e09ac07e837b0caa355a1bdc4b504622ca433d82270f7e09ac07e8105002e3d9422d91bb12d2438c3f2837b0765116e13287bf09ce0d2c29482c52382226c4b484ff1f4a22f47cb8f1b03fe34fc41d845b1ecd226e12792b30ca60d2c45583651c4607fc6ef8f1b07ce116c667467b8462089c3df917d04d62ca400b818308e646ec4b4867b0f7e218c8b08a570be216c46a8467b8f7e11cc8dd896922fa099433d80fd020a005c552889b1dad2a9613f8aa50c21226e40b83b28b03193444d44ff884e0cc42c0433393a613342a5833309fd3a460f19280935726ac4f8828b138526d6431916113692a961438cf908760dec552865e804b37cc7658eab004a3b0a4a8cde91d2a25447514e6d8c9a4af271ed0791d5e348476f8e409657236c049828c8dbb2cac83c8df11b9e37cc36e8dec96573aac7528e410dba3aa2594c067121f09ac01e925092033c341f448e9a5422ca219bc33707d1237648788dd12020af4474465582aa02220e5c655039645947b54a579d2214f24b1cfab09292436595890c85f3258c17c8eda831b14044dd4181831a0604429424794ae091c70d84d31c2d2f6e0188bda822b3e147ba87871cda045471e4fc382ba112a7ddc05506b6483a7dcd075254a34d205cc33101713ebe10d82551aad3eb60f4819a9933013c0048353069a3262354c0ab0d513eae2308407136d27a64f4894696532bc422b8b289f4f013c83c80d09e373c6c6e04f9d820a178c76b42c7820a0b1a32ac65509113e5e70290791db53e5624c85150a793c4e4ce928c9ceb) (ReplayFast.packedGroup 6 0x1cc402a80b90762379434b85b50dc60e4c64a914319b51b8e64e914319c91a5e17686e30726312464e869719c91b8e1768c43192a336c34bc34f1131185e825808b06963e9a265cbf9185a304c2658c3c8bcf00cc8ef4421806e03d48028fd485a7079c0808421028e079c00b82d321ea408c050811a88ef24ac8408904889f005c3e3442188422422213c15d079d03960e782b701ca197a0fcc1f9212a021c6d6437582be35aa199d15f13a5072682686d50d321b347c680310a1a01cc1ba876f013610b423b4141837a07240a3413b828204ec796431f87263e0a142c03d02864a920e5c0710dc61a5c36c915301360b049ac418f810a2f7a0c1c489068d04663de87a8820b0a8440a883081730464237810512d2387c87b82df02aa098c95680b903060ed4612844d02ca0d2c1b2818f039635e48218e2a839722f491a8fa5146e0f9c40880ab0051063e7098d751c2e04c48f8418385be25a405c8119020a098c87b8c2524ae113470f82a102aa060c1da8365031e09446ab809f046a20c410f8efc831f0d2c0fe86cd1f16236c1f38645209e1e0c7b783b312020e6c3ec885d0eda00a20c1c1191066356205cc11908de041416f8263255a25a487b8c251c3e05540b280b908560d2c0c190451ae1060e83c8d8f24ee3aa205cc11908de041416f8263255a25a487b8c251c3e05540b280b921f237cc6ca92771d8502e6032815512d2387c08c90f708de041416f8263255a0d2c4b088bd031e495c15081830cb6160405c8525046a027c7f58331115102e6929809f102a0fac05c88c4831f2a247824183823211bc08282df04c64ab487b826b0c4611344b48e1f054205540c182351062072c90683ed1ec6185a0c1d2ad0116027c1b58d35178622f48954119820a25a470f90f705be0a840aa8fcf21521ff4219858f0142027c3f282630232060c0c785e7117a2a245fe87e1089e337a0c7d0a91c3e109c112888c830710ac87c85e6823325a470f81050ffa028416f82a1013e42a43f2815507ce236c131808b086608944468645076a0ecc75088bd25ee1e0c7b780be820b25a416f82a101fa041418f8119013e062c0bf87c6823325a40828fcf04be43bc16f90a901fa387c87b81550bfa3da411a82851f9a41843e68c3f15122064213889e820b03f40aa83b51aae0b7c4b48195023211bc4b490f705be0a840aa83b506b60d941d9810524ae1604455410585be0a8408280fd102e063c0c189691c3e43dc0aa88bd001222fc92b92a90665253e7f381a2866b0cd44a78a0c913f3b246f98ebb1d8a227c693496985be055401283b488e3193466b433f838a378205dc1e1017505b626e8cfe82ab0554238816d0ff9067e4c08aab15be246c4748a8682db25a400b816d02aa42e424f867708e225ac6a082df239202840cf8635077e070c3f583ab067e16543be496d8daa1abc078496b82da11c47e74969a4da0ec24abc48108fe2b8a3b9c59108510f6e1a483b082db055423882df0462068a0aac16d02aa14647b290b9093e11c411891ce85670f6c0e742538ee63f520b6c16d05be0a8483090b9093e11c40808cb3020a0acc4ab8f6904a6055429c853b217249b402a85e90851055616f84712172127c4ab81a102aa2d1433b86350bd6429a4abc2df2172127c2388cb3054205fc04f8231063e1f1a0b6c2df217211c401085d102d90ace33b8471226a0aca4aac03116823f02468c54311a101660e48058928b00f40a3427f96ce17142df8e3881cb09fc07249438c5231f2415c3011055242620f83b492030d6c1da48f388360b5c64887e88d1b216c4b6458d8b1a1ea209bc10f07fa04da2cdc1dd07fe166c147868c900702ac2a2880291d3076c203866d051e430488a48d1815a076c14790fb01834b3c38f86a50e9e48c406048b78a1e0862457c03323d122ae16283e8913733dc60a477f8efe418a13dca7904f521fe6358fdd16bd21ce0278bdd01a121ae6fa8bdd1d59215e41d8f4e8bcf3b147648eab0bce37ca425c64f1a1520ee41d927d1e3d20ee1ca83931ac9206e0718846901711b4887480580d248ec4ae842900111fce439888c87df0cec1f747d587fa27e2384ca97146a2a54482870912e105e60ea809302f1109e21589b3084d1f061c58e548f2b1d4c1de474d928a0b0c4b547478e8e33ec6b047479b4a34e40b88ef08e732b7c203898088ab115495d89ea8ddf27444e783ff12890f6e1ed8a328233087c11a40fb823203ea36fd1130faa1e921a3c4fb068d1b7615090170dde3d0222dc62908b51b1e1e682668d870d7c83f468f953229541458b208cf7290456f828b150d19565408a3d05162b0a31ccc091e5517de945922d0a95069627481a4884704a442184228bd316041f8431f8ca20c7a2f3c39317b9174e21e8d1c8b9b3d1c1c88f0e8b87255c69e4385870a35246b683931ad10e161c28f27072a3d521c2c399072e3c8a073c0e7010a11041c2458d8a0217322c5c2a10d8e444410e88630999131e7af92c11d79077e26381de8afb131c2be81db121115f626381df12e915de220837e8a2b0e246dc430d89aa0c3227fc1dd03c2235a0efc1e303bd13b628a8f4a899f23444a1445388fa12042418afe869308bc01243398b8a432219bca3f22da112a126c453237906260b48fc8817b2ecc13540918a721f02012c3610312))))) (q (q (q (ReplayFast.packedGroup 6 0x714176812d0466050c0cd84c100ce22cc19f890d0a022042260d16505d634942c888dd067f2ebc5c180f718b507360e481f5009e073411982738286098a119c6510cb6177400485c506a6019c48c41cd8a5202bc17681cd182e09bc46988f511de23ac0ee84c0839b0bb446d8d2509ca0d249148a5901160a8417581bf038a098c2c888a111ba01540d09161039a44a20fac2ef06d609920e4c04f04e6460417782eb011608d47e681f510fe07245e58c63195e08cc5cb41c9809e09cc177808b05d608d47e6887f006602bc27a81c900120d4c19c895917550726027827305de0bac04582351f9a21fc19f8c67175e315c43981c918c10cfe027827323020bbc175808b046a3f340fa887f067d08ce0b7895483eb022c43f8033015e07d46248ce5179e13d44ac8339069e00243d68c9c83eb00cc05781f518c630b45d78c5709ea21cc19c8c610012072624b81c883eb097c05784c9028623f40fa9193179632bc622876f12aa09bc2fe8165058208ca47ec03d174e30844ac89550696059460381068993097c01980af0012132427a81f50672304a264cbdd179507d605784f500660bec0f884c9177601cc28688fd06221e74457872505823e3436481f52606157c5df842d203923f61a9834f00121eb45db44c9807a25641a58353069e00240a184c912aa05940089324899345cc64442ef91fa0bba139c04f015e09cc1b580d1045200e42248b6f16922dcc5bb823509ea158c107842f231d09ce027808b05d613247e6887f1222013c04582eb1f9a21fc1399193179633a4631860b0edd09ce135804f0066022c1758fcd10fe253c01e814304e62f745d7494f815e13d40048be5219109ce175804f01163f3443f8273129e182c5e98cb712aa0594928494f809e022c1758fcd10fe00cc4a789590f3a14345dd494f809e022c1758fcd10fe0d2c1a782eb00d248a402a8221176e142c3b7491197ba2f3a485c51916a123f62248228867f0aec19f8f1491cb125c1ac83b4917f0f5c8c648ab97ba367a454c0710bcd1f6e305829b0fb5201e21a8d628fb71f6c9124075853601d445b4173900e05cc0b88d3a900f2a1477b41d783ae146a0a9c1530882201c7b2489f9b0e0e246c2489b85b608d2106d0a3000e0832284c4f306a2142230bc4dd233d05b60b683890722173487b8d488b9b00ec0e8c16d0712074487b86171e52013c2e684dd0a1a005c1128e7300ea08b476e889f02ca06540c381911b62214c01a86e511363d7c745812d0d9a1b542b98f850d5e22dc0768299018e09640168077111d227e26e82251ce601d4027875900f201dc44d8889117636c47578f1d006a3d7c36a86af227a3c5c03388e4913708b476e82251ce6013c3d388a906960d6c78e8e531e06122c3668f851f1622dc400829b1e2e1fcc7454617973e226c2e6c16d07120e3487b8f2283a305b41c490f71c2d05b60b68d5b0a5243dc2e6416da1ee3c3c1c98f431156185c787889f1b763cfc096803709b6389445f875923ea01ac73b850f1ebe1b3436a86d31f0a1abc38188b7042e0a6475f913d01e2452c79c80cb1d26458c13690bd0522074424d82bd04f611ec2fe816c91cb26748c68a73023e21843ac48d58932188c23d48bf82ca25b46464617a1ee3c3c1c986171e85105e20b83b48c2f125c30b8e24915743dc78783931e863894657907906961e9a454c3650f4d227e020889b832a222432b47e59f421d7436b87688f930b343f242a58f920a921bac2a106e921ce26e88728def1bdc79d46df88261b7a444c44911112146224885090ab0d6c44f40598cb201621f7c5ad07dd1766185889a8afb02d497a415b82b6353a0efc57d091a077a2bbc0850aed0a8e0c584490bb107960f28e9084f30a8c13c41f78cb607da104c2091bc9211615088548fcb0a84460463d97ea18f2242cc6f0c6d0a962d387e483a7074c0ea81d711a9091e15282471a5205bc6cb4257869208c42428a7f15662444338852904ae4b9c38e87ab22662842242c2db017204044a74257844e0b6c150853b1e2a095c88891bb0ff6070c42283b10a960eac24283b4814b2a1c5208add123602944c048a19a0e438243ed00f1866149a261c87d086a130c4cc83cf2432038a42ecd7d115221746e288a11b9636746c185c514f922a642e8dc521ee36d41a98dca914343dc6da80391af9217687b8db510ba373445083932346371a450cd7d21ee2f746da489f8742489a439c39100e64134450850d0722255422c876e90cb466c3a4485d845e09aa40ac07d002e00ec5ce87a702362312408c8e511fa0af448547fd874245a23fcc519086a487447d8023079e219425b862722c11ef675a91a50756194c9a041cd839a19741d547a791ee1cc40288053118917e67c485f9032e11e234bc12505011126265822d01160dac22482648caf05a4051461790660ed2265c3610089112630b81a5009e022c0688c8d0d9e1a0c3668f8d04be1a5c02d81430012296411682250462112432b84cb1472464c67244cb89c602bc2658325165e318a32bc81f032a08c4112822d002e0bac89a80c5085a01ac1da86ab07621b141cd8c5718ce26f41bb44498286002400b86570ca206fc32d804109421e9c80580fb226a1fe4224469782d23f2430b81a50d2e022c43946979d1a022c30b81a501a2013c0e6804100d2) (q (ReplayFast.packedGroup 6 0xd561d68a16813b02745108a13141a285c4768a1f0a023fea04eca2114260274203895307f628642008a1d07e6287c3348a15054e283408f8f1103d623b4426814700c2016c07583090752073c0fa814901da05744d192d71436115c4094309823e0fac18483aa854f047c0f583a1074a1b7c0e7409d942628841538a1d143e1404476866b22161e2439087830f561e043e18a0d25e241549798557013a254c15d857f0a52182c5038a2308e2328473392d68553283450592d7057e055451142a7943e283451088ed142623a44a9858d0516281c0948a19023a07ac426806100b6180415381f501fe205a153c8ed0b1a23a44a9805b00c20a2c50385010cd2213c4d1853f02860da450592d70db6470c38d871f0e2e1c7432085410e7a1f0c35287070f560aa41aa9121017e0a9c2ab84df0dd114fe4d1811d109a051c07d8d07102e2ce415692d7075614fc8e147c7851228f21bec2b30bda0df21efc49f07bd1ea62f5861d214d131e4a486ee8403080426342a782960a9a3d3c7d512950c1650b830511d9130e834806880130024261479d80122292072c00901c91e5e00487f88f1f0024665444f8012113a388c00917bd1c3e00488148e0b00243d342ad80120ab209dc009027506060048180831f00240c74701801221c20c1c00903051bd60048942868f00241a346f18012206a276c00909d91b8e0048c7c896b002425a40d980120362048c0090121010e00480428d870024796466580123e7232fc0091ce919760048f948cb7002476b454d80121532328c009127d15d600488c48ad30024424456580122f0a28ec0090a390df6004837c8a9f00245184489801212221efc00907bd14c6004897e89f700244a044cf801222ea1a2c00906891326004888480af002402b44c1801213ea224c0090cc90f46004886886d70024433433f80121f7219cc00910c10c96004857485df002442f42ed80123dfa175c00910b1038e00480e285c300243e342c98012214a159c0090cbd073e00481ce852b0024159427f801205fc2fd818b00ad08860048871044109ce0ed80c2818307842a180ad01821ea2124c009007a1f1c09f81068467090493142298b1e1654266420d801221c44bf41f58012079c45c41e5801201844bf41d3859a1d9a0e6c0171aa9072614d84dd0c1e143c164870f0e263e14369821900023d7a0e3c0350e2106fe0df90f71b3d06fe6b990791b5235cc1a783531b4236940df8bdc838b198c82841bf837e36ac0e28d9f063a368c1c886c319e907160df8dab07260e246d382131b4506fe6d48d7309ae08c467a80311ebe36346bf86cf0d0635bc6cf83251b4a35cc1188cf50692367c8a08da7072a22aa0d3c931125a14b448d419b84fe30646f940f78b9a38da076c05b00c2057a068c0d1186e256c145897081a3269c4c940af82da3c9a052c0090c5212d2004c0a521860022052c3610011013e0e992b7099d005602d8061005900360b286f480130024006822908922dba006c00d045e013c045800901ee2f2a004c009002a00245d5804f011602947438bdc814b08bc0064009801a08bc06880a5001a08b41118067025a02bc27a804f09aa0bec17582ed0066069c19c819b0012050c0df8b31179e2e8c5bd85510a9e01c428791870fa22f4c12e8ba704de03b414a85010b72289c45783d10f1e1e72076c071015e13d417087010e0a3e147c081f30d5e1a6445b85650ad2012402580ed228a052c0ea8f58837f02940278067001a08b45ee81a7809e00cc05784f5072e31ac5b583b507622f3c24b83a1001232642e28bf083372f740198bcf0a622e8a052c00d045e013c0688033015e13d40cd833905da02920d0ca3f10a9034605784f5009e0dac17780d1045200e410084490d9a2ddc5a48f7504de08320cdc0af011600cc1cb8c6b16d62f3c10086cf0d060c94004849704260d9421585b50dc5063626a90ca81ef31cc5ee400d809e0724113800d04622eac6228b4d0072080436a872d0692069c62191411472002200ac22908922d32006d1810392013c17581bf038a00346318bcb00723d7c36686d50de21cb400a836b034e022c07b8cdb1a4a097c314819b0d8903de8b28bcb0392013c17582ed0cb607348b28cc1025a063407b8b96831b050c12f917919d22f942af87f6802b30340578c29165e09bc14d84ad049100368c081c9009e068400681f5025a02bc019801502860024054c32506a642dc3cb401584c60d248b281bf038a022c0cd82eb05da09ac19f857304b2008c00a86290a723e4478a8383189d005617589b7031a1252006c015034204b405784f5039214a402782fb05d606fc0e282ed0cb6349452c841f05de0fcc0a1808b0066066c13991650ae6096401080c7067e26e40f289bb25ee3a5c3c18f6f0186029c054800c8343071c1198d2505de098c52c917514b2022c0df81c50022068402f91408467071c0e4804f015e0bac1768263069222648708645069e01542808c53183a3004137829b1459071e0e482eb05da196c8b281c7039b0d2460382590ae609ac01e8804838f0bac1768d2514b215cc12c8365180d00560e482eb0cba19440df82ed0cb607d404581cd046613042da8d250ae6164412c8015003a097c0e384c9015e2ebc6768ede89930bac46e44c185da236a119d16503ea022c02782eb037e) (ReplayFast.packedGroup 6 0x120423e855f18fe00cc186812f072e155c3518c9b0e4a1ca46588f8b0db20c9c254867f19ba10d41b783188abf0d2c18e855f006604bc2ab840d01ae4ca4392455f863a13641a5835b06ca31b463c855f1665134e59984d30abf16ec7c587930a1115767e08bb4895b03c42ab440d825e0c341a5831d006602542068133193d103626f86a300660e5c2ab87250e563e2c3ba8b331916101c2318c96880f11fc23e8435092e2ba21b7c3ad15d10c662418ace825f0c341a5831d09be1a8c0198095090611fc1ac812f06de1cac6738cb10eea0e5c23183a1063233721b7c31d09be1a8c0198095090611fc09780d70e5633546548775072e118c1d08ccd063310d4569430d86960c74019931f012a33142ab87251f160c3464783591986035c65e430d86962ccc66142c197fe4cb4638423f890211f42dd83530812472c186421780aa4c9206bc48108fa035a102c47f08fa0e3c98741b387160dbc98941afa63a15843a987b30ab904ce1a7812f01e30c6459940d786a616240974095869208c418e82270dd2419c04a8b4716ae4cc48a0873d07622da43668f8d20f24cb41a68b6107422d6a04ac31d06921ba4833822f01e20254628914118be41e41a98c64812b0c74374834920ce03c4117826b0b961b343a98f8d044e0d2404a931d2282302c65e932d0f2e32a204ac0eb0b961b543b286cd0ea600c4113848108fa4c7406b9079012a0d4c20685bf188d035e2fa879718e902562e586cd0ea64c7436987030f223e1401884e1035206cc0da82fb20f20d4c203876b226e160c2568c0f00e2351c06b82c1026641f404a40d79f0a00c40f78647035e06a40d981b500e2085c6a382c1057e025406186a10d3a035c375867d047e081414940f1845e089c1a4848108fa2ed45d28bb109be45045e28bad0b7e03c45be855f08120d4c5e6455f8ebe1d847c687530f6a4cb498e8585177a2f042af8b6281e3120423e816f0262103435b80f08dd30d24118831d0f12419c11386e9176a2d5c01885f48dd3089c11786e90ef61e040ba933126022d82374cb6d179232b41c586e88f130d24118831d20ce0ec41d08789179231ec64b9079069e33723c4c22f044e1dec3c0817516ae4cc45ad9079069e2dc23c0cc5116a621e45d8477b8ef631445a98bfb09be0e54454477b88fe11f430684670ef21dd436b872b0e7a2cfc2e48bb48e7b172c6468b568dd300c45ee85f597fe31c42fa877a8cdf0e540ba85e68cd7104433c88388c2711fc23e815520c22c3a2ebc34f16650dc61d788f909320d1218ec31d06e22de218ec31d046233ba1b8c31d19de184c3358ceb0cde32e46b78c8717aa138c02a848308fe01cc1c585d706e20d4c3a48cd90dae4c948fb885c8cdf2f54335831d19de35bc6438613190a1ff41d08ceb010202145bc83af23ca0f7c36a8cd90e5a2a8a335cbd519d6328c18e8cef1ade321c320c34f16663e2c39291048c270c741a48cee8beb3ec499645d789c61a8a18ec31d17a9175601985568b1b157c12c455789b646222a0c34b076113261c4931486df3e343929222863b33ac1b78b79063a321c1cb904d0d9a1b547c6872d262621d465c834b069e0d4c6518cd9084a063e040818e863b0dbc5bc803109ba33ac2648cb9063a328c5fb853f89e6120c240804d1ebe47e419744c986de2de4238c483170246ac3a4436f86de43dc643436f86de32e403e84710726338c7e4800910ba332464686cd0ea64c32238c36f197201f42128ca308e225621b7c48308fe14341c4836f1fa21d22238c34f19d50fe6209900b21b607ac33c84c90d810276444809c80c7018c02e80f911690d566f583971bf10c160d8849725c606c424b8101002e028404f811b05b2231c0fa42f183c24b820fac01700c2016c0fa42a9802e0ea402a81f4839b358c11a41b182020b6408cc8c3013b00ec0e64029805202744a98119141a0a245038b0d1446287c33888ed03a6282c15f86b90bca1c643d181b10afe184c2968a14836300a408c809d12a628341448a070b4e175c2ed867907e6415450e4119941a23b404e895303b600a408c82f10e361c7c38c86b30d4a1e8c0d88679060a284c09b8a19082202fc50a8093134605544058a23143617d450f41b1813a254c50e81b1055228620d8c09d12a6287444a8a13023200a42d284150362175451142a987f242420d8c83f142904661aa871f0d4a1c6c35988ed013a254c0ed8a1f08e2287415480c3023206c4045813301d605bc4d181e921e90c162388a1d143e0eb41824471943e0d5438f878511da02744a981db005222548278a13089a0d245f38a23103a28521aac09d12a61e3450f409d943e23b40148a0d03c2027450e86790d82107c226835513460b4c0aa880b055228545118a1b0a5a420a1aac029083e2834426847114460c8c1aa447188e223b21aace1f0baa168c3fd409d80522834426835520aa027416989a320e2288c22bc6751c3e164429d853912bd0d561aa8a0c87eb047c0f3894503e90d56014806714260fd450c85a5023e0fcc2ea8a2320e2268c0808fb4813b282c0148a0d057e4b5c51185911ccd00a65068a1f11da115c29f812d013a2874014866e813b115c50f8a0d11da027450a80c106a914fe4a98067013911c683d8a1488af02745068a21051e019c4a943fb85b635dc54e82d11941))) (q (q (ReplayFast.packedGroup 6 0xe4c5b688e516b60e245b08365025d06ce5b48b710366256459f41b381022cec1a5834f042e2d6a0d7c09509ca020459d848308fa06bc857857107b2094c31486190c5618840d98b6d05660a841c3854b16c229ac57b8577093e0a52129c0811676025485783d716b611f48b68b7107c210541a78abe836706bc0d980811676184c14241b381022cec04a90af07b244d4241823f087e2b3c31083a3056506be04a8081167611fc5b281b3035e1c943a98bc704be2d2a0d9c09509ca020459d848103662d8428c8203047e186431586211eda0a841d18b5d0912292c12f8b4b168609bc5a7423f812a13948b04203814a02520d9c095070e02945b641af91024cc2074c35309aa0c4a042c35309aa4c84986408196e206bc0408b5b010a06645ab4085a2760252040c1af01d22db404a8481053a2d5c04087e70e4a1d4c9868b6507ae2b5a040c095053a2d5c1ac848308fa0e1c5b084250742020404283df15ed06be0748b6d09062da406b8b5716e20d4c0998b5b06b62aac55a838707422d82074c0d716ae00dc0748b5b16e206661a7813381e247fa097c09508fe11f4097849722522c3c1d2843d0876133c21583a3089104be23f847d16d20d3455e8abf086a10f49a691a081d32d5c4728fbb06b6120c23e80e916ea0ac45b08855074213f457b88f909320aca074cb6916ae0254240847d0c522dc41a98abb157e12641f086e281af0a7404ad0f7002e03a40978095063a11fc23e80d716ae320c63d8609033231c45ce81650266119c5c383250ef106661c69308826711fc23e816502fe062c23382c90ee23e343a9813b263a031463a40f580a6014415140d78332005c074809501ae338407a8b95179200e41588cad00fa19840bf818b01fa0b8207ac09501d2338418e8037056232b403e8425192e04cc66e40d78332025418e81b3006e03d4673803b063a00dc07a8017012a035c0998cd5193e0d9402a8069025a04f40a28339189600b40d780c7198a1f44073823e8367080c12982c1007206ca160c095063a03d40998b9b19aa1eb464f4253812a0c746738bcd007203d20d9c095063a2f445e28b7d036645d43b8805517423e2c2548bb88407025418e820317a200e41b7423f870e32d2101c31d072603d411f803917990666074812f033200e459f40f589be03d20d9c39308c5066618e84df025e02545ba8b6d01eb0e4c129846281d30c345da80e903660c7418680f5170e1da43668f8d0eb204ee03e807b058103d607a81b311124b1207ac31d02760c3463a931d0ea61ecc2b08c79047631fa074c30d063a025464184d9036611fc0ca8199170e314430580e918ea1aec7d040e9861a0c740d9819918a206545c380951906059407a8bff0fb6306c050809f0542061c0c8800901d231c4016932d00ae1d045f08c6d0e6612a207ac60b090611fc5da803504063ea436686d50da631d47c686af0f22201c07a87d318e2002c8d4413b861a06cc09d8b87063a11fc5da83430d9a3e343a98fa118ea0024638932d044a2ffa1a1c76906390c9636b8769176904ee020819502763c4a186d1a303660c341a5870511120c5419283531962222404a834317360ac401c8b7c8687025401b82b119cd0c9604a8cd5172632a401b82b0862b1c145ce870f060a0e941d7430d861a41e45e2430d83660c74186819511121cc41ad9079177210345e6430d861a02545cd8315171613247db9216862b0c740d9807d084a2e242068b98861b0c740d98095006e4c7c06b8ce719860ac40048cb0836704bc18e8b5703662cec01b830d062a2da2186c12f012a2dd401b831d05622d8423f8497061a2d943f28b3e861b11fc23e8435161d0ac62648fb7249d06ce097809516ea2cfc1868b65064a2da424b82b116c214341c484c91f1a1e6c0d942b1886a47641584325825e0c7401c831581ae2dc2186c039025e02545ba831d0c2e4c72158c12f16a611fc23e8435100e2cdc5b188fb168e0ac45a583250536126453b41b3825e02545ba831d0d5a2d4c0cb8284825f0c7423e812f068613641af8033072e0c547ea81b30e561dd41868407194a32fc3dd8cbd08fa0a9c56d440786be0c741a183970abe101c01984d9072e3f5439786d7036632345de455f806613641cb8fd50e561dd4186872f0dae41345e4440788fe10d456c435f86be101a153c48309022b5c5558acf07420a9c9a78738880f157c6388343063a2ed4203839918f6161463a84350b124ab460d4589863a2ed41a1855f18e2101c2c28c75073231ec82686d30f2210d423f87f10a5a2c42203c40718ea161698e8583a3561d72203c40718f6118c8d58778880f101c18c8c79074231b42068c7e8abf0d0c097848317021d2436b90c309a741345da44a9890612045f5445387220e5c638420580e6120c23f838f26160812206c48108fa0d442dd88a716650d0e04a834319060d7e09790c28687025418e803306860dbc66a4343863a137c097809506be327c2068cc501ce06cc65a40e787ae0e841a1845301ce127c02b440d812a0d7c64f831d09be06cc98e8cb51efa084c39585c919c10d7e04a8ce7006604cc18e412f812a04bc1af8c83006612a466a840d19cd12a604a831d06df035c673435f8696025418e835706be327c67384d319a904be1b0812e861b0e64231412f863a13641a5848308fe) (ReplayFast.packedGroup 6 0x37bc9a787a50c9a1bd411c83971306290c5778343951226ba101c87706820e941d1821301d613ec1af820306850d7e1f980950afe11fc0d4863f08fa2ba44c18a43087626bc2248aee868702541a083a1228e08240398081072e327c6628c2b035e1d5439984a917e50d0699a8209012a451c1a0830d0a6e125c6f7934f0ada4554130823486830d0404a88e500e60204241847d15aa0e5c4858238868323942e988f900e60204241849b0932015c1a2834904720e5c5674239810201cc0198cc51856335467381af1fe203a2109c095228e08e41868fa5042643b2186c48309022bca11cc095228e11fc24083a121da08e4192830d160d0c96240847d16110c361a58379087a0e9424d8651111e04948704239812a451c1d090ed074a0e8c039808108fe120423e8239061a2b1c5648aad04c210ec21e8379092e126c24c846d08d60e5c5a88cd5111e216c4b18c68861b02548a383a121da120423e83ad161108e604a9147074243b4104847f090211f418683ad047210ec591430d812a11fc2408ac704c24d1a11cc2090102120423e83ad15ca21dc49a82b50126065c4fb420984be0252102c07301020e5c1ca8ce0836701548704185800a4c62097c08100e600cc1a784ac81632f241028bbc80e702c4039834b047102c663f80b11906020409786d309a504be3ba80b1190602040978c6d176a13440188184825f02c40974183874229ac46c83df075d02c604080b100e6060c6368bb50062135c0c2c53f17c1060e1a5809500aa3eec25a86210c320d1c1ee82b2816301cc63c835118da061404081b30ee21de47c686d70162134c64140b19f76015463d834b012a1394186862b0c42186415083b1068e0acc0c183a107c6142c63880b118e906ce0398c7906a231b4104812f830a31ec039834b010202546418399025e31440d98855064a187431284c0836702040d98c82864b30d404a848308fa0e8442a91bf06822f8451f83e1149209741378c1a841301cc63c835118da06141048080864331742ee420998f60d2c04a847f08fa0c342fe862b18a20ec40ba83a1041211a2186c0950696218c8ae83210c0d0616039834b012a061464184e50c521efc5a892b510c6145c1868c7918fe0d44636860722ce0c861f083b4861b18a42248cf0852b0e8402a8370830b01cc2a0807306960ed40398081030a06ce63884711769061624b818518f1067623f848113ea255c0498932830b0e84636835118fd01ce06b81b30692320c04080d700e606cc0c2819d052a0c3418e847f08fa2c3c58b846f1d110c7623e8ada861b035c0c281b3061a005c14a808100e606745c3809508fa31ec90883650fc20fbc2b6820518e24a24641839915b50c361d98295810201cc06b81b3030a0674241847f075a05541a48c8302b22c04569852d160506765c38483033a0eb4567848308fe0a544f089e50692320c1cc852d18f611ac4f34295812a120c0b8816f012631ec62889230c5a0d2499b8926833b120c23e819d13c602542bf816f0c8618fc0b8848308fa31ec628862d160a18543eb872120c62a320cec09508fa06744ec817102de31ec7848c50833b005c04a847f08fa06744fd89fd0692320c1cc84530a5a31ec1d18379087627fc311862d0566457c244419d812a11f40b8816f012631ec62889370c5a0d2499b8938830b06cc040848108fa06140ce89f715ca024c49a419d890612041d689df15a2024c48f41858366035c241847f090206140ce83ad08da2bf20cec47f090211f4591846f15ca2c9c1a49337164906160d980d700e631ec14a81a3090612041d681e906922b440c2819c836701cc040847f090211f40d98ac715922ab448b8093139e0566236815903d206720d9c1b301022aac160c91501262732151c47d157d06ce23e81b3157e11fc2368abc8367035c040848308fa31ec0d982a315720e84638838f15610a8e06b8c7b00e60204241847f03d206740ac8ab707422abc104c38f18e106ce06b8c7b00e6020404a848308fe06cc0aa81e9033a070c0ac8ab7155e08241cc8c828367035c63680732422020404a848308fe11f45658ab9112215bc0ac8ca7033a06f415184e503650a8e3f6854b097a0fbc1d585e9085610fc2244295889a068c15d80810c8e120423e8ae507322c9449a92e915350a161d6846d06fd08e68a6809480e70204142823900e6120c23f847d156e2ae42368aa91396024c4894073812a01cc129847f090211f41d083a9052a320c272862905462b2c4488ac908f6469c19d865b07ca112a151c0950c520e9c27284990cba317437a429588a62aaa11cc081050a025403982530472320c5da8c7b0732413436a8777025e09846284239812a01cc1298bb500620254039825318f608e43db8c7084730e3c98987490d3608e4995428581020d6c039425386ae0692039c09500e6085e8258c6c825f11fc23e81750c1e11a2039c12f00e606ce10b8c8280e706cc0978c7f166601cc1298c7080e71cd43a1873b0dae120c23f807306ee12942ae42538a320254272848122c22d4430c862b0c4231ec1508c5102ea0ed41d88155074612244e741b3825e06cc10bcc7f16661cec36b84d10ab906ce1a48c82825f412c04a4081812a020459d812f20962d5a097cb3f20f204bc1a98b70835f15ac06a8320825f06cc5b481af16ea)) (q (ReplayFast.packedGroup 6 0x25405885190472443c0398081072a05c44ea40e7800a0204039803308fe11f41028ce119aa339c101934b01d10016058808100e600cc23f847d03420e5400280f102e211943b887750ea61cac98687b90fce0c3c1a580e70306326a073c0b1193e039c66240f1816a04cc5c44005810201cc1ca80b501e22e640408073072a120c23f848108fa05c423287710ef21dd47c5869b0e564754251832f000a423a0d0c0b500e62e540998c9703323372099c36502061274058809507420154907868713ba0d141778af50bda165a078c07309aa0204019834f01e20c42058c08102660a6c0d093131f1a1c9405a8073110202c45be41a182660a6c05a8073010211fc23e8cad171605c423287750e5622045de4133820602d40398081092e06840d38b9319520e2c98987451efa04cc9868cbc82670204039838b26263e343928103092e334421b84390206125c05a8b9302b2126424d8073012a13545c8834b069e0b2464983471f7604ca0d3c103034211ac22680730102069c1c593131f1a1c948f5808100e60e2c01980950afe191c32182b115c21a4c56e41a78206068423580b502b211340398081012a15fc32181a9036a18fc5c58209196a0e5c4ea8ae102de185434f81a6841301cc24183490412084c55a4209820606842358349012a139424b80b51716126c240915d0cba30ec02c85a50262051c4c541a1820601cc040809508fe12040d0838b072e32d42728629160e45742d2865c8207040c18e4133886e0f8c46a82b282070204081809308fa24aa081c08100e611f408189d9072e120c4f1848113ee02d41da834b06920cc45cd8c9f0266339a097c0810c8e05c40b78c97025e470a101c0b501022e6c0b88ce0820702d40d481b50c7e11f408181a30576080c102891d150e45bc17a4203816a040c11781a28207040c0c2c3490769040e08183b482470d3c673410388fe11f45879335069611340b28073010202542bf86470c86120423e846f020608245728aed15e20cc40918cb50d2613543514123810201cc01984830902136c2ab86a30e4a22bc0c28c8a820711bc99a834b089a059405a808100e600cc2418481074210d408184db072e155c3928f8b115e00141948b892622323a081c0b500e602542bf86470c8618fc23e8b9b193e04cc58b8555163502d603980810246040c124838b072e32d405a8349075d02d6081812304920a6c04a808100e60e2c1cb8cb50c52469c23d8203064a065c15084e5016a112c19d87bc816b18a4272819705420cdc2d28571086e152c05a86650566022410f8238816b02dc05a85fa8493040c18e420382064cea0cecf79035d040e040848308fe080c1828103033a24844f0809315a506760818123090606741048ace833b02541018103002e0c140f5819d0ae2406406f8413023e05744438a3f19e2098491386df04920b863808234833b025409182030206067424b846b061a0f140ae87a50d0e165a0cec443061a194c209900a820706741d6820302460b8408184130631040e0f583191e220d0406f810282bb16941fc4103823e0fbc00b8103061215a419e815c8683005c3d2900b067a194c0818e8e8633120456b42e1824601cc040838b0536125c6548bbd147232c20cec203060a07ac09180730102025489a819d167a104c805864d0942459c0d0838b072e32d214dc07301020e2c1ca8cac8407048c10183ad06320826039808107160e5c1a48cb48407048c0398081012a080c1c58397072a32d4656849704c232a462c820904270d4c6584209812a18a4091825f184613942409333223e459c32e85f9180a169414d8a688407068404a8209047d068623f8ad8824711fc1018213040a2b6409180950342082613087ca8343080c1098205024606841d083ad041208fe00890e0841312048898ad68343048c1098203012a09840e686ab0f960c34104823f0d82068211fd07507c212c41c042098426048c04a8261039a1f2c1018213040a048c11f809504c2082424186ab268e0c347de898715161b145238289185d08fe241848122262b42091c48308fa2bdc1018213040a0824091823f08fa3ef4521412387420e941d182030426081411f80eb012a11f40919135087e11042be889705c20bac1a085a5007a18ea1a0c47d15de02542bf81a90c7e0d0c4c142e181d602542bf81a90c7e11f41f9844909f62bbc4d7898282470e841d182030426081411f80eb012a15fc0d4863f08fa0d041f9933b0afa048c1f885a515de26bc20b89828247080c109820508fa225c11f81c10376048c170434188fe11f41f483eb0ca607042238b0e854f0fa473683ea847f120423e8ae48427025428c823909ca080c1098571203244d4130843f08820a842c0848909da0e8c94f8a6b256a004c11f84fb21b508fe4b484728427025428c82390692084a11cc4e50c4214f2109c095040608e41d18213064a1464272823f0c5618641508488847314642728f6d0a79084e28c809509ca080c0409333002e055433b86190912067422381b90942050c3b94203841202548a3834104060eb411c890b042508e624b8081047232f45e28c270b0606ba11cc08100e60e5c24b82a684270d041018497074201cc5e88c9f09f23352101c48108fa2c24101834107420e8c1098095228e08240758073010215fc0d4863f08fa) (ReplayFast.packedGroup 6 0x6e009801b055a01a2097c2b30be21592091c7eb07a1027616f809c823f0fcc2bc410386ca108a04ec10304be02e408f91a30139047e6a6883103e9046e7b892f6820715cc05c810103ce0b748548433118e1444143879c800300047a940f9800209e207ac0011eb1035e00082e681ab000489840a38002434204ac001036d0216000868881030004324400780021b2a002c58f0b2a152a001c05321c10006003808509aa000c04a8bc500721cfc00180050002324c06f8ca9265a132404040958002001406a8095171245d40a180f500210256042800101aa2ee4002836501ce16843668753261a323c0008bb9000a00ec003808509aa025405181651e4a031c065918d183e04a4112822d11190356002836500ad02160038003000200146688c9b179a0d6402a803b09c645d4034801701ce2e64096802d018e452a003c001012a001c89d8c6d176a0d9402a80d522ea1d245c386d70b4231fa003c003012a31e4274800680af039c0394007800600040028c9300ae31e2001c085000a035c05a812d179a000c0038037090211f41a991cd01d101ce00b80b506b600ec039408581ae001404280df80fa1092042c00501ae000c0038037016a04b4042835319620ac41188ce681af000406b800706a6326a06bc0010006001c5dc8085026230e2003c001000a02540038a0518d903560028017016a00ec09d807382361d6418282a9075d001e0038005002e02d401d800301d60fcc5da8c7f0b421b347c6813b116a1d62003c00500e60252001c001000a02540018007170e2e24039c4e900af0d5c7cc4007800a001c0c58057027e41d202bc00503163f1a003c003000e0014039801701aa035c0bf805701f1035e0018073000a3f1c06ac005012a01dc03c82ed04be42bc502813b18ea067460d4073800a05a4003809500e6094c04a800500824a9463a825f183630d406a856b035e1d7437c824b04de2f82039c007000a064c150827e800f000410b809480070fcc0008005012a000c2b880070082406403980d701be0ce4081811f07ca31540c992a481bf0014020809501ae15c480c801701be00b4091844f00aa1b7a091c0170082035c96292a5094209fc326863a8207001404a857120320004241807700fa01e403d825f06720bb41f292c5183e325c6018c8b070e456206bc1eb03d24a92039c0050082035c039818b027e4a9206bc005002e037c0208817266901ce002804100e601e40bf80a280e7001404a85712032005c02081cf05da05a42f1400797320d4c0028001171202d4096808516f9000e000800508fe120423e8007171e2e2405a812d17320d4c039840b00061e543af40b586b62892003c0070002326c1ad800501632144444875901ea4382042c48108fa47348824073890211f4205847f09021d7c3b187530e560eec2538312800f001451c888900022ee41ad81b2800300040398001179a02140034001800e175c39b876300020d34058848108fa2eb42e284088163190400340859f161c94000834d22090006003800119a2175c39d8bc50dae3042040ccd50456302a003c0d7000231e463f835116661cd43a180050276001c63a80170eb202045c380f50189020606b8c7f17c22ed426b80350a7d00060408005000208c406b8122800302d406b808518e202c439d87350dae1d0c0004085800a020405a834f0b9a32c498a80850e8102d608180810696035c05a812f0247048c641412f800a02545ce81531fc62f8c28c9169087e08e41d284490566133c0fb40b58206035c05a8005001231ec5ce8165044a08b45da8bff18a207243f98c1a816b0014081836701020d3c26d80b5044a08b45e68c0f18ca143c646868b063d040e04080d7000e31d41a78cc281e30d9418a4081800e035c0788c75010232940978103178104be00282311989040e1c484c91f6e21d2040c00701ae03c463a800517820d941188315198a32fc1c989588003120c23f850d06ee00045da80811ebd03c6002836501ce00ec04a8571014603c424f830511ee301c94382c881e30d9415140e780ee01e438840b5800a32c40048cdc8103135c63f4007800e02043aa87330952035c5f040b189522f82040c007261a06bc04a808104be412c60d4081800a02545028b86800f001c3928f8b0101001e241847f090202c498681af077a0eec0018007094e12ac189832f069e1cec36b8b99012a097c6468ba881631d54042c7330103175c039c4a917dd001603980b50206001424b80f1010a02045c9819919a1020605880f1010a02040398033090611fc240834d01ce0ef41dd8007094e3cf419440e780e603c4042834d010200cc24184810eaa3df4399872b232e0c9a058c0f1010a025405880050206126c07380b500e62e3c0cc8cc281e302c4002810309320e8447c84c110a9021604a80b1000a040c24d80e7092e02d4040807300662e246498c8f010a326a073c43513321bc2002c0b501ce2e640408073016a039c5ca8395000a2e4c07883531555039e040807301e2039c1cb8103000a02c423f83b107460e8409782a72226067c56c86790b4a0f1c1b5412f810201cc07880e7072e040c54380b50902255c5738159025e275a099c289222903c60818483075a0d241028ace81cf001405880730906039c0788ccd19ba0d4c0cc8c9707422ad2078c103000a)))) (q (q (q (ReplayFast.packedGroup 6 0x4d603c8aab03ba067c56f828f001a146c207871b0e2e2b5c3598707021e166c09a857f01d60684520826b198e0da413382db13aa29b412090bb15c1068637e84b924c5067e03c8aab083618140068289148101e60148491069601e40cf830513aa2b7456f8501150e246c0f0854505c209ec1838ae11e2a01a433d407992362a1c248889300f2068401482e108ae2b8203cc981150e246c56e8671061a2754014807905c214a470f8ae0861b246c56e8a870ce212440aa8ae1061a42c452082b714da1ae438f86a50eda00a2186c49107fa0f8456b4309860600a203fc07f010e0eaa176c1c3212505160a2870100290b9e14681f50019046608081188143028404f8e1c847b025438641e39526263c1478b1883630a3c545415b925e235c147890481a348fc0ad8a9701a228dc0618e69060a26ac0ea80290156151403387ff0ca9056e91f80d1146e030c73483051356075433d907b1e161a3c34e8f6f0dd61c7436d905905ce0b6c91f80d1146e005c2f792d5005200540558545047a083c0ad40c381a248fc51b80670caa078c01480ab0a8a030c3ff8f6f152e1e0c0688a3700ce195433981e30c06124c1f98401036227c422e867a85cf406c1458a2885c302ac0ea916f20c501761a4805d027e04e4683833905c1014e029932485bb050c11f42d189ee32348938db08123167c04842cfa31a1b1a07ac14b0bca03d2160cd67072e3c82005cb910e5e1a6c0b7935f00163a120e7c5c51d65038e0e780e3084d01de95d8076856f0b3c3b342b18c62018c319415f8cea164420c4123802e048a020c2cd049e0da459c86970082057c1ae87ce855302ac01442a3844609aa150ced3148a003214dc353001901ee03d8ca0836f0e440db41a1860a068213cc5a30bb9094e2ec8252840719c4101409d92d2027211bc48f11e10816166858a81b3004406c41d18d1a0aca0e6c2a10665024629d80908307093c14041818302004208ac22d01cb08c477c407b8b5e0fea03cc02901560814899407788aa27ca03ac9d504f22b82034c2db25524a5c25d85af05a100d65ce8231006a43dc3ac807b0076309475f8ed11d5e39940e88c8d13aa1b343688f850db208b45c68e9e806b01d41a590f709ae00ec3ac899d0b8201a4058806b00f6039c02b888b001a00d48fb83530d9a3a9c72f8f850a26401c14c82311d6208b474a8e410dca13d42178e790c02163203ad0f709ae1d64035807b00ee01e403a888900ce133c02b800d23ee060c3668f8520f23a9c72f8eb3200e08b414c8e95092a098c1188067002e0ed41d881cd03d6337c30d8623000a039203ad0f70eb248a41a480b500f601ac116804f039a3a6473090791d4e3ac47208ea509ea013424586cd1f0a3e2c7ba811500ea401c19688df046e0a7c22241cd92b2253472f8eb11cde3c5414c82191f0a1b3427b40a989aa02a2021c04303990a1617a9059040509fe46d833510321914146878b07cd09e622c8ad884e719e44664271a5521fea001c1390005094e67b8d05005e35d2016c5e3005a205c19e875b0755092e29b85250ca109260338992847730cc2cf423982860d9401e805300d108ae02d853083ff1514055869120ee08f2095c62f0c5202e448740638692018c12b862f0542116c3148d59076a125c1188ac30582280a031c063092e1242031c34b001a018c8338e5080c7187c31786290c4e13041bd80630b52181a031c6270c3e1532006c1ff00c608ac1a583171d560ec4006812b1d92222c1d086e11d750036115834b076207fc1a583171d5608ec1cd8ec711160e8475d82391d9208c4113822f1a4e398c74d8f5b0dce1d2414c869b001a3c5211ccdf30a1a21941b98b8100d601cc693422b847208ac782423b807237ca11cc1ff047209c4755423980c607fc185812b1d920d241188d27090e0e2c75d849b22c23a04443861f02aa18bc6b182b714ce273474d82bd150104ae185852907120e4c9488ebb1d8a01f45ce82850629018e00b81ff04e224041da83b31d8e3aac445834909aa3b2411c929107120e4c01d8ebb1d8a0e9403e8b9d103e061c0c8857502ca018c02b82c90bc6184409580c71d0908e648081ff04e2222c782422b83fe09c210bc3ad15f1084e2e68dc8840b1a9c13942038cda199c59641f5898e1e9c37741e78156030c3a5909c836f13744aa405780ae43dc6c7405780ae06dc6cd40579b320814679820300ae0e246c981f50629015e0fa820519e635c40f389591b220d4c02b8d9484130d6c14a4205872e0812101cd97040633cc87b8d8f072a0812101c2310405079e6cc834f03cd080e1018d8f1b36365c1c9820597ba35c2101c36120fd06de1a483b520ce363c6cc8203045e08c46b88959069e0d4c6c88d9500aa06da101c3b51b32419c6c784d5046235c42ec8cf3191a0e5436a8eed0e5a29d20fbc017096612f479d41f586c2363c1a581e7a0f235c20dbc497093e33f40dac24713a906ce200910a835f00ec8b841a98c36188c15941a7a0ee1f7a0d0c9c10342019c1d841a191c6276c4d08671106e209420f81eb01f619e41d682bb1e2a016c03080ed005a205c0e785dd201e43f402c419d8372228a0ccc6770d69064e1a48234830716ec01a876917e21b4c25587910475014e0a1805100a6197a0acd34f0ae249a20a9c87d080904ee69083531a55) (ReplayFast.packedGroup 6 0xf402d8375002e04e477e81430bb615ec1da867701a20ac2051d0af079a0992050ccab000d02561aa8d00811f45b42cb856d07d901de16c823480eb01dc03a408d886a211c011837e810b481c2d5407b92e2259415e894680f3023403d807900ce02e203dc07b14de0084549892b1636021435c408d952624ac03d8a6f13da008436d808d16361c7c35e817c811b2a4c010807b14de24ac4f686db0e3e1af40a58a650cea16440039125089a4b6416d8722810b001c38e87ab107a00a203dc021152619c44958017005202ac0e98a4f0266263c16989ed05c2115c58d4021952a07340508b1d004201ec04292d300ce2b02042c0a1163a19b4079871b0f8600845858f450afe1bf403d80c313de02340518b1f0ea20b6c3fa407b80f6028458e407b93220b8c06189ef01e61c6c38f86fd00f6021458f4021818627bc047899100422c74079808500422c74079871b0dfa1c7c04782e3163e01ee4c8892d018627bc0ea80bb05b601ec528810d01aa0252010c5a50206008458f41038bfa040c1f08b16811f030c4f7808f167a16941db815f163e040c2188b1716220b5c0ae408f925a030c4f781d5163a19b4079871f0f0a023c0f58105162d023e58e80f30e3e023c58e866d0f0a2c5c49680c313de0754082c49308ba001a047c08f01d62c74079871f0d7a030c4f7892d0826041458f8199110e11345888135000d041658e80c3011a27ba047cb1d01e61c7c3c2866d011e24b403381b3158103ce06181d713dd030e0798a95125a041456080c3162e100c18440c3952a0414560892d01862c7c333810b02222c2c1fe810f02260adc53882bf03420bca089c10515820ff454a892d01862c7c33390b114a1044654a810b0cf207a4082892d025a030c58f8667002e10442d2866b10160c8c2c981590762152c1d4854f1f4a00a45008f3282172a540828ac1125a23a458e40c3820a2b040aa8079162e2c742008a952122415406182bb00f5041608280f393220c140798b16820b00a40798b1702aa001c54a8b1f0cce24b40ed80ab05b2063417882f701161c7c3e5874f1622427c10b40f3800e2a540c690910ab203cc58f4103963e156400340f387e6123407992350fde4972079c3f3002e040402d806702820fd403c8d3280f72a5401482e9125a0784055807b1322040c58e828f0a361c7c05c89ef020a03cc04a41038cea1644464864b025618ca03dc1f7152a24b400b82711c3e2c743368103005201ec4f741058292052c9338a7081e7043c0948b0a81ab0aa4496408d925a491c042899105520232042c71b0dfa1c7c161892d03c20b8c05d808514a20aa404a810f161649d42d8819f14e1021638b81e105c6043415480848177052c0a68a7116220b340b1934704662942046d2470e361bf433680a3011a06ac0a5814d243629c458882411dc5023633680a3248e1c7c35e82c3125a078417180950176044408b8b0b011a05dc88480eb011f220c58b408d825a22b4458808f011a1a142a98f9b1bd203cc02b817b04c2117c0cd8413162d02ee08581131322028e0c18a50814324b401480ab05d2005c45885b508ae2a5458f81e1039a028c3338a7105ee0afc050871f0e2e2944352870701760b644f7877f029642148438243012a0844047811304ee154c6e740bb9d3e37a427b84d70d9e1a0c28284f109de0352051c1cd002e115c58f85b50052074c1668a51014627bc1618e9f1bd213dc26b86cf0d0638fc103850481470b340e6892d03c2005c22b8b1f0cce0bdc38b86eb0e3e1a9438d86b300520b4c0ab8991043a028c560834911e602ec57c8105161649748324105882a21b41988ecd269e3d7409380c50209028e1a5813702f20f8458540a18bca0afc0f0866705ee1c5c2d380a32246052c0a8814f13de2c4416c80a10f9637a468f8b17107e07ea0e6c017031a07344f78457163e24b41708028839b06344f78b1d247e0a3c336899103070474496802900f62c7c8138183048207720bec17d000d01ee6bb81f7002e0b6c03d87fb14e20af4973871f0e2e1a94375870701762be40fb90690252409c43d81cd0482019c303854906362c4205dc0ab0a5e083c11a808b017507763bf8a708343210c1548a0113220a3c58e85a7031a074c4f78a7102960af40cf8b0d163d067e0f085e50d72028c38b418d952a0b644968029031a28041828119162e0fcc181418d85b224b401480ab031a29c40f08103132202e41478b1f163a067c35c85e50b4e1c5c89180a30142054458887cb162e20fc0034103860a040c08c418d85b206320cfc2bb05860afc4f78a71031b063408082d306d248fa0c6c767140105e658b8895158104d60a6817881f313d40c640b380aa0d1a03cc5911ab2192c16f8e7a800f01e4555800700ce2602003c029150e001c096807915560d240598a4102522d5407c828f15be387c0e98f67197503e6096800702522d5477a40b3800e2b6c1448fb3000e2b6c416891a800f0774171807915562b74338813507e6067c5208289021a0bdc38d871f0e2e1bf437580070cf221b4807891b15ae09f43a8824100521514055900101f20252003c6eb0e9e043403c8aab15ba2b7c1ff859d24c644041d68acf0a86001c2f080b324de0e7c48d40b3848202cc8e88bed01f3083c07c8149057229b20cfc13507e604b430281290415)) (q (ReplayFast.packedGroup 6 0x394475284f317e209840d040a580c608e400680471bd609d4757808d041214dc4038e511d4a0e6c75484f307aa0c9c5ed873a811b02347584063a346018a046c1b71d4d018e75780471d6202943cc87490e760034045806306960d6c75284f301c60e6c060800724a6023475488011c8103060068deb04ea3abc75985db0b760a8c03b850311ce272406089d481c73abc279800d064e2e041e983d51d4e3aa421a83c91fde099a052d1ab1bd5018e0068deb0062011c75880631d2a088c72f83b10736038c8d680a481c7022c7588ea724a62e0434a9156814b0ec41cd800d0412394475290391c81018e6f5808b008e3ac475782bb23ca08d43668f8b1f1a177c75382090a6e201c7288ea507363aa42798be8808f37ac13a8eaf03de061411882271a42397c018807106920294117800d1d2a479436686d51f0a3e2c7c6869901c6026c00e83db00c629cc1cd87bf028611b41e08305079e48a475484af1c820c0475384f50a260ddc36483b923ce011c79290e100ad050e43187bf030a126453983db028609ac13184e52666057c0a881d50a16016410c81b3028e0a6419f82d512c5050e0c28017047d038e1188d21030a3abc0b7805707b6005c720839b21c213d402380551ca20cac752402f82e200bc8ab40bb8bca3e7a041c165115d006e068801c802f07ac0a1803d002e0bac07d817b0761005e0a181c3002e020c0b0801b0d6a0c14444814308f202ec34091671135006e06d81c30c9e0ec407183ab00360052071c03d00aa07ac09c83b10742126433b864d0386222402280e303bb1f3400340e390c61efc30380e307d9076620986b4815b02b476c41d78b2219d4464864b030a18cc095841f0d0106360a0818c83ab19740c241b3869206ca0a2c13d0289074e1a487b6839f18643d4418d80b606320e6c52d12ed046e08d8a2e838b08c4113822f014a00745ee886b1bae34046f480710cdd06ce0c29355180d06c6068800c835743dc6fe41578b4a055a0d1c3610185068604885bb039d05b61bc83b2824f05b47a84017802e049a0a2c0170289017600b805c802b005c00a40e3802e038a0cfc0170451010600b8040805b005c0164199802e17da0a9c01702a504be00b812e832b005c4c64005802e00120c6c01703c9062e00b85fa81db005c0764183802e08da0bfc0171df905f600b8e8e82f7005c40b4179802e2d720bbc017091105ce00b840482c7005c3fd40c5802e03120afc0172511057600b87ea82b3005c3f44157802e18ea0a8c0170a95053e00b877c829b005c308414b802e13320a4cafb0362261a09bc00d117a25741d6892904162a3c01080c121fe261a09ac03d01b10456014802100f220bc23b40a9806e02a2080c2fb1fae1752078c2af1c1d03960d4837d0f9902f626b84d11c1502d60ca803480e713a405e40099d3e040407290f71dba0e5c1c9816d1a763bdc07880b5037e43dc76e80e5072e34ec0b6807d07263bdc26d8ef302620024777807305f24092072d0f71dba02d477c8101022a34ec072838b1dd614645a8826a820343dc0a48edc81cb3bdc87b8edd016a06fc69d817303460e544ea40b5816a039409a80e51a7643dc76e8e0909c604da072c66101ca43dc76e816d02960d2c05840b5a1ee3b74080814d031605fc05a8e09059245d417c9078829b43dc76e8e0909c634ec09a81379f821b5439681368297256470441379c12138c69d813723aa3bda09bce0909c634ec09b82650c5213948b092231dd504de1208e09026e097c77d84e1103e08941188eeb1cd63be4289816d17b207f436686d11f0a3e3436c8787200e09147ad85350a8e0c6c0e2870a826f382469d803104be04d477d84e709c23a7c76e8f5f0d9a1b547ba872d20f20f0c1a58eeb052a04da0a4cbdd1c1104de1a58edd1dca0be40298e471dee237c2e4826f1df6097c74141359a76382477c883521ee3b72099c01700760894460412780c207ac1154117885204a406841138852443a088c4f309ea3922087c361121204368a685da821704a41e690df2029041671a8d0f072e3852081c5a502b103ce4be87c71501035671a8d11072a3862061c16d249102460069245054216f4160402b872e2f5a00ececf07b6076476783a101aa007401583951a463ada00ececf045e0764767801d0a320d241da818f07061f2c1d083a3002e089c8dd809105ba03ca048c091266612544a8401d9d9e076428c8349076a0e841d18017111608bc00e859f0a410076079803d0036030c1c1801d00b61f2c08340f38346091c47089bf13a21aa44cf40c38186438206ac3db06920e841d18d21014a0ed47568eaf001a222c07984e50a763acc2ed85bb159a183406a40f3801a005c28c8ead0a7a19dc0aa8091033212840dd863d03ea05d406ac22f1d2902961178e95046234846f582271cbe0d2475791e50daa1a6406a80f304d608bc74a82311a42089c1a48eaf1cbe37ac8f286d50d320354079805702de1ddc27280a51d5a07641da8519031e458424683830bfa10b423340f3807a014c0a1932503b248a402883b50a320e0c24f87cb0f1d035601891ef22823ab205dc2db0175030e09f803d0286005c15683a50a6102ee05d805b008a13ac31b8139027e00f40808143002e1b0c11a8701041a0b9406281c31c1e0e7433b86dc817708bc29d8539044e) (ReplayFast.packedGroup 6 0x26741098d1b0b9e13dc3668f8500d2013c05b8fa523ea1d64069806b0212031c44f850f0001031e83c8db28003227c90f8219053e000449485151b5d02de131899d04b24b543ac406984c626742e090bd02660962012c1551e2a019c00dc0691031004e16d801b214a19dc31a863702aa00940ec801320ea3f1c0e740138cee0b6c00d90a50c6a1aac31b80b71136358c29180131eee077205bc677004a0b6c00d863502aa267413181292069009616d8677003618d42f5863702aa009406380b7133a165413186f7206902de012801b0cee1ad416d86350bd6429411a81eb027a0882012c2db0036429433b863502aa009483a8fc70a46226a012c2db0036429433b86350c6e05540128263206a008c4ce81ce804b0b6c00d86770c6a17ac31b8155016e00942e081ae816f0b6c00d90a9109619dc31b81d7016e44ec21483ad01ca001a05bc2db003619dc31a85eb0c6e009625081bb0b2a05fa00dc2db03ae19dc0aa80250a7214ec00d80b7077e074c1c180230b0e037c35a84a1054e257483a81bb0e8e05fc17340df80360b6c29c80b7070600940c740b7816e038c2f786190ca60b6c01283b101be058c0eb83a9067603c4082849f08521e740638268820b19dc16d802503ae1ad44ae81b081e30b6c01283b101be058c19d81d70cee41a414384292579038e05b86190a760b6c33b8182816f14ec16d80250762037c0a8816320ce14e40eb867702aa13040bc83ab037a02dc11884a122ea034406540df85b614e433b84bf033e121200dc2db004a0ec429d85ed042a006c1d1929b02a1006e33b82db03ae085401285ed20ce14ec29c8155056605e417781770b6613f441082310036037c16d81d701a1037e00e8f151b79006e00d825681bb164406840d7820a0e6491b40d386721d62065c01d0369031e20e801681031afc04040c5919620a452d40bb86ca020c0cd85db04d6001c497802105b60b645908a9720f627c2041c05d06ca0d2c0418361017616fc2e290791e5102ee6c485bd20f23c82041c05d06ca0d241a5808306c236245308bf114fa080425586d3134a3972041c36101060d2c05d90791b6102ee1a58a3910823602041c05d02620d942ed8248806b00d4018405d819600c40418057006e0d941a4834b1bf2136c18987250e4e3e2c34180671b9e37dc27a8d4b0b6a0d6c6f68e4307a604da017c6d909b600dc2878fbf1fa600bc2f981cb228a14d42a8816b00ba02ea041c34b0062019c06380cb018a1c947c5805f09b60d94006834906b637b40418dce818b17545c28d01072606246fa4083900237c404181690189032e4198030818f00c41a4834b20f237e2060c65701fa0652041c03d00620c2c6f880951a020314952806b0105029e0188ee9208e015a052cf032072394a00cc0f10031027685d8451048249c2043c08708d6358c0aa862d0c5202d2043c3b506ca18b404381190171021e052862d010e186c31489ad0169021e3168629013a029c05a8525010e089485340b5973a08d2053c09d014a0ecc1d283b52222019c032805f03da07e2052c0a50c5a06e40e0824b0c5208d2052d20503820ecc1d285751e920eca04dc0ab03b6035a04cc14f0a4e052a04bc1e921ad01f60e6897a80db136c3cf4063829a0a0202ec0ab014e487a026c0ff020d012e38a87c11cb5012668b8d1907123452023c1ab1c0640940df40359bee3b444118d2a806700cc6204031a1ee003e0238eb11bd609d40f7806302ca00d4690803100ba015c0b7817102d63a541118e5f00e2012473c80cb209a1b3436a86d11f1a1a6436c800f1d4e494c0698b811f46012c17f804d0de5003e75682091d4a0bf4007804d1c81012687b8deb00c6059401a8d2100ba015c0b880491d523ab459b90f71bd609d40238eb100c6059401a8d2100923aa402e805702de3a541118e5f0a1e4d9c6a38299209a1b4436c86d50d321b347c68f7522c609b40b580311d4e494c0698b811f46012c46f86f2809343dc6f58275008e3ac40318165006a348402e805702de059c0b58eaf019a0122025c0710d9a1b547c28f8d0d3248845c080970a8e069c3e2404986023a541118e5f0a1e37ac01881ef18623f0472093690d9a13d436481f30ace0124025823c80bb43dc6f580471d62018c0b280351a420174756801d00d901766f580351a4201741118e5f00fa3aa49a182db08f60236033801680fb011c758850f1d5e01f46f5827503de0c047e086cd10561b24759856b04be39e203ec4f51c8101766f58275008e3ac401a8d21046a39047e086cd1f163e3411c800d00ba08fc9a1834b06b63aa44008ea480bb04fc09c805d0496177c753406d82ea3a541118e5f0a1e05d474a876f0c1209847594063a1ee37ac13a80631a4201b405a803500ae06440c382c9032a031c792406d845a3a541128e5f008e3ac46f582751d5e3ab430781c91cf2390403680df00fa3a940468057038e49dc8fb82991d521b341b69162811b03746ab80b080db3a547588ead0c1e37ac7538f930f421b5c27b4063a1ee022c0318ead003a02341118e9521ee011c758860f1bd600c413a8eaf1f82026436a86d30da21a6438986d9013614cc0368551222a0b2a046c08b00c600746f58031008e3ac49728e5e80c7022c0238063014a08d40cb8239001a37ac018808b008e3abc04689d50412))) (q (q (ReplayFast.packedGroup 6 0xb6c1b2805d0696010c61280d102520a0c2b688bd021638bc7188dd51a1a37647098de703e213d4287810080870174274808501a1004e111822d00ee019c16d805d0086016401483ad008e004c003404785762a7c41380208087019c111822d00ee0b6c15d836100520044027805d06b60eb400380d124d632ac1b38013050a1c7c352874f0d22427446b891f101e2492016c01101ae0352011c011014100660088009017a011a00ac479000211d2002c185000a33c2008c01100ce005400b8011802a132c008805f002a00f4060801100460eb41b28349184a07f4367868300ba017c1a58015007a001c01682d902ba01dc00c88cf0092030a016c107254a41d406c80db093621ba008c01521c2015402880030162008c1d8802d00220b640f487cb0cb612840218e7c805b0ec400a80230072127c0019229180e02c4870803d030208fc21487cb058a010c0164039a1c2015402880030162060411f81e90f96010c1d881990755008e01183610769008e0c28015007a30940fe86cf0d060ed41a5836500be01740608023000e00e416c815d00ee00640d1875700932cd402580488073013413f4023802a00f41da805f01820d941a58185184a07f436786830b6a176c619826104be08d4707835b076608ec037807f075605cc02d80a30316070c2a4839d01c5005600a8361002a019c16886d50e5a00541b28349184a020c000805d069600a4048835b000e00e416886cf0d061b347ba8c2500c202642e28f271e06394c01188df051601f204ccf1d1dfe3c7c72785070a5a237c13680c4812300a400a8365069201741a585b506b6001c83c806185a21b4c38186cd1f16018406380af00460d9c46b829703c2079a041c015010601947bb83b3073600541ad82d10daa1cb43668f8b06ca0d24612805d0696018401cc0390625018603087d90b8a0292037c1030afa055a030c0c70149016e4ac8b551e3a171c72740239e3a04c46d84015a186005200fc88303d60c1420f86c1138a03ec16780b2802b0ed4037805b004e01ec1358263060a00041d88015044a1d644ce80e7003e01a47ae84790d690056030826304d60c14000802301da0954863801502f64ccc63b821b0169008e00080690046457425890a680f7098c13581eb060a000408e90bd04a2034c8ae81450469016e1da806f00b608b4111822f076201ec01880dd24a602641d0888b20f101ee03783b5110603440f583050cf2107c36089c50bb603ec13c8153079602ca02dc223045e07ac85e80259aee018402d81f70986409c07f86530cb2097400a818f004901be1da809100de07a407883b5012201bc1d8826b05a21b5439686cf0d0602b46038069025201ec1438c810c9a196405387050225029e0008fad09620bb2037c091076a0b4436a872d0d9e1a0c056873104a601bc1b480d10062032c06e8497001a41e409d80e91ca20e2c55081d31d7d01be398809104d60ed416886d50e5a1b3c34180ad0002001c8ae806e812726dc46e89bb10061182037c001046a3f3403785c312c61d5a048c029076a0b4436a872d0d9e1a0c05686d30e06000411782cd05b208b40038091006202640534091809e0aec068826d02522574214883b248a024c04885bd04ba03d2053caa1001a0d4c05340f5809e03441368281050604242cc80930042013c082829101ea240c2ad890681eb151433482e9100602ac56289bf01ea2972082c669051e209446b40938526080c17a871f0e2e1c6435e86a50e0e1e8c3b6893b127a23fc04988e6815b301c05680df03d2039403480f1812e1c1487a40e580f60b5206fc26b0b26001c1f08c07059e48a400087310166037c88d80e3096a089c10281b907ed038e51d8234815b0ec40cc800707c2301c16786790b6a48a4000822f059a0b641168c25138a02b412980b3070a1f34212859f025e05cc2e8837910ae01d407485091e0102ce1d883e10cf2000424b8479201e1774059854902b1037e33c800100d218142d384b500de1474853402783d609ac33c841f004e164c0ce80fb186601a413c884481bb2f7401840b78cc602da063c111058d02de54f8825150102b613388090cf209cc19f409d849a045204cd1411a59024e2f2809d0afe4032046c9791296266c3bf8966802f005c1da406980d209aa043c97312ee1bfc4b7407b824204940ca883080d33dec1314013920a270c0498021120a2a64545801312e1016620d8604804b149c275814a803702ac08d401383b602b2000c001011a00040aa823f0002004c24d8155075a04d2002c00100260d2400b812a8003000416d826a800343dc00280670026006c2c88497026e03442c8801b0026125c09b8001000a4afc0aa8013000e0eb431680870b2218a424b846b089a093c010814902b600940988a8f13d201ec049912e804b056c0108d43024e01ec80d85b911a2297c2628a9080370014009849708d601749a480dc800b163c2ca8013010e1644314849709360ec400281a900b2051c003801b0b6216b404c80d1044a494a00dc95d0e0a1d5a000c58f0b2a004c31680870b2218a424b849b02aa015c0df80010762453400281a900b2051c012895d1b8636bc6dc838900363c52012c0570b6216b440c8099044a2822000d0f70b22015c009862d037e00941a58155092e163c30d80870c5211ac24d8a2b1412) (ReplayFast.packedGroup 6 0x2e1b180038052004c00380210a8a00940008ac5000a002c008800f0036005c046800d003a0184006895d0006438404780510cbe139400f401d8042182c5618a810b7613fc3d8401b801e009400280130071003e008800b002e003c0068057011a00dc135809d01d21cbc35880c90e4e1a0c26a82630482001c01280050026301c03984f5223a006c0b293531d0a033461f80848037004c0128001000e2b140148005009e12543a683691352498c04d86fb12061c5c28d40178016001c01280050026007430280f28023002c0098007004200940008ac50cc600a42a282e9000a08b4111822f05b2013c00b80eb04c2096c31c801b001e0034019809100fe0044041806100fa01c48ed85ff0ac6179c7df87e308a216dc040401b80363cba00bc22f044608b4005800704a6008c007800d00ae01fc0088083170a1cbc34d87251f0a1ca40488017006a16ec0174023804e008a00cc2d9059a0062013c22d04a608bc15d800b002600940008007158a00a400285b50c0a009c0088016804f02dc0104023800e001400ec0131e5d006600980250002001c562826704822a04533877f1399002e00980250002001c5628005004e002c001805300323cd4018809d003e13540e24019802600940008007158a08bc130825b00320a04068400b804e004c00280250002001c5628023092e002c118801d003f023404c860f01050076003800500263cd2005c013130a0344018809d011a024402b801d09aa002a00ac0450002011a003d0f7004a00a40028013003e001c000804d014e015401588f721c2034400a8263049e32044188092800f007c0128005002608b4117804d014e00ac0688129190248cc02d8041000d00ae33c8320803f009c0028013003e1eb408b80a4803f007c0098005180e0094135802b0062029404e808d00ae015445f84d511ee021404880cd092e05bc00e84208057004c0028027022d007e00980052452009c00f803d04b61eb4031804a803f004c002822f184a0094116801f0446009c0148253085204a40688031012201fc041850f00e201b401585e705c21c22013c013000a009401c802d004e008c0128001096a09aa016c0050026009401c8005002648a401d82a5004a301c24b802300d2025c06f4027802600140128039000a009433c8013180e48a40118235004e01a413182ab1f5a037a013c5a70ece0b54891851f0a460742011c025045e08b4003801f892e00b200bc031006a03e40394005800a004c00b401981060184304809880132a0c4128918800b007c002802700490016002800100490016012801f04d6098c2b98005004604b40098305110628fc1e68607001201ec0258ee0801300240248019069e0162011c01f053a09aa00fc013045e008c087801f0769008e0118024809b027414d8030804b004c1da402385b60b341168223045e04b400988830046009412e914d147e409c303804d009703440524025825a099c69790c3004a034424b80570106003c0488085014603ba011c1eb110608b4111822f025a004c0a0819d031a03ec0a390bd0112008c025825d009a016e4d880a6809b034402b807d006200446a9404b802602bc7f084bf1586181c068888a8047004c18b84b709d23f8200dc2610bb5005602681bf00120124054806e80270d2400d83651866176c807801300ce017c011801501fa062c0ca8235043e06b40b9401584be019483a8107254a036c15a83611f8e019402f81d7069208d47e6817d01423c5400a80750095008e032805f00520d2400d83651866176c807805d0026075c033826300d6016c072806901c2008454f8545015601dc0458225000e02fc1ad802307663dbc2cf81df00f21e0c0b981530a56480c1bc8b1480ef00844e380cf089a20bc03c405b8692006c1b2900f0026098c035805d03ae0d2c02d406b80ca017c7d787c880b7098c69786c5009a06fc0988018808302b402d401b86ca006a011c1e9075a048a00dc01b0046027c02e80290692019c05c80131aae03fc020402380460d240098235003601740148067017205941a5835b06c2010486e8c250ece03fc7e68d57014201ac45e8077115e021a011c349002608d41d6853706c2008a00dc349003500460088094815f00440cd40ad802234da053c0111329029600889968147004444e40a1802232aa04ec0111bed02660088df481230044680408d802237a2043c0111c2502160088df0810700446fc407f8022375a03ec0111bb501de0088d0c80e700446e7406f80223742030c0111bf5016e0088e3080b300446ff404d80223812025c0111c0d012600881aa8083191446d80c50082022c05f88190d4a1ebc41e404191b619140c9820f008240040ef81e103b61bb41d687cb000e1d3c043401b80ca019c00d804d00ba00a4025800104fd010632281ff11b5006e02e802900ce004c13180490116089402080010fe603440ad81e30042047c00d404180220194406824106c20d9402e804b0082001c2e780f714c604c42e2808c80930044131836103263ebc024404b8c8a236c14680c5216a001a024cfcd0141011e039826a8087018c0684013844608b41b2805d00ce004c01e82610bb601dc02680d08027088c116807705b60aec009804306ca30cc05d835b0b3e054c0b9816d0139010e0088013017609740338223045a)) (q (ReplayFast.packedGroup 1 0x2c0868015002600a4012800300160434003802100022b1433182bb000a06940578008800b004c001800b021a001400c825d061648a401f80430061) (ReplayFast.packedGroup 0 0x980250006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27697 : (runProg 6 (evenMask 217) (s27697,get4 s27697 0) p27697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h68 h82 h84 h86 h88 h90 h102 h104 h106
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27697 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5191 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2259,Z6314,Z2259,Z2259⟩,⟨Z3186,(R Z7240 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z233 65),(R Z4530 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z5710 u42 42) u96 96) u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6562,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,Z7578,Z3319,Z3319⟩⟩,⟨⟨(R u90 Z497 90),(R Z4848 u72 72),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5829 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R (R Z6905 u82 82) u92 92),Z2664,Z2664⟩,⟨Z3581,Z7737,Z3581,Z3581⟩⟩,⟨⟨Z703,(R (R (R Z5022 u42 42) u102 102) u106 106),Z703,Z703⟩,⟨(R Z1920 u102 102),(R Z6122 u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2987 u26 26),(R Z7058 u83 83),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4106,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u87 87),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2288,Z6418,Z2288,Z2288⟩,⟨Z3214,(R Z7267 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u86 Z290 86),(R Z4640 u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1457,(R Z5749 u96 96),Z1457,Z1457⟩,⟨Z2503,Z6598,Z2503,Z2503⟩,⟨Z3394,(R Z7641 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z550 79),(R Z4878 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1773,(R (R Z5852 u42 42) u106 106),Z1773,Z1773⟩,⟨(R u113 Z2743 113),(R Z6972 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,Z7762,Z3619,Z3619⟩⟩,⟨⟨Z721,(R (R Z5093 u87 87) u102 102),Z721,Z721⟩,⟨(R u104 Z2004 104),(R (R Z6171 u82 82) u83 83),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3045 127),Z7119,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4178 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1235,Z1235⟩,⟨Z2339,(R Z6476 u92 92),Z2339,Z2339⟩,⟨(R u63 Z3238 63),(R (R Z7333 u83 83) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4690,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1510,(R (R (R Z5771 u42 42) u106 106) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6662 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z7665 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z604,Z4909,Z604,Z604⟩,⟨Z1812,(R Z6038 u83 83),Z1812,Z1812⟩,⟨(R u63 Z2811 63),Z6993,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3663,Z7810,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5139 u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2108 u42 42),(R Z6211 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3089,(R Z7164 u116 116),Z3089,Z3089⟩,Z3858⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4454,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u90 Z1333 90),(R Z5659 u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2368,Z6518,Z2368,Z2368⟩,⟨(R u63 Z3265 63),(R Z7426 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4758 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,(R (R (R Z5801 u42 42) u102 102) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2550 49),Z6695,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7697,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z659 79),Z4990,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6071,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u49 Z2920 49),Z7027,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3726⟩,⟨⟨(R u15 Z766 15),Z5167,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2225,(R Z6255 u83 83),Z2225,Z2225⟩,⟨Z3124,(R Z7218 u82 82),Z3124,Z3124⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4042 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,(R Z5441 u87 87),Z936,Z936⟩,⟨(R Z2263 u42 42),Z6330,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3194,(R (R Z7245 u82 82) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z244,(R Z4546 u96 96),Z244,Z244⟩,⟨Z1400,(R (R Z5723 u96 96) u102 102),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6570,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,Z7592,Z3325,Z3325⟩⟩,⟨⟨Z512,(R (R Z4855 u72 72) u96 96),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5839 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2671 u20 20),(R Z6909 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3591,Z7742,Z3591,Z3591⟩⟩,⟨⟨Z707,Z5034,Z707,Z707⟩,⟨Z1930,Z6135,Z1930,Z1930⟩,⟨(R (R Z2991 u26 26) u42 42),Z7097,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1111 86),(R (R Z5591 u42 42) u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2292 u106 106),(R Z6438 u116 116),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3220,(R Z7271 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4656 u42 42) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1471,(R Z5753 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6611,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3405,(R Z7646 u92 92),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1787,Z5865,Z1787,Z1787⟩,⟨Z2753,(R Z6978 u92 92),Z2753,Z2753⟩,⟨Z3635,(R Z7767 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z730 15),Z5117,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2010 104),(R Z6183 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3056 127),(R Z7125 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4320 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1257 u26 26),Z5628,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2345,(R Z6486 u92 92),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z7353 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4716,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5775,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),Z6671,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R Z7680 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z618,Z4915,Z618,Z618⟩,⟨Z1817,Z6050,Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z6998 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,Z7817,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z751 79),(R Z5146 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2130 u106 106),(R Z6219 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3094,(R Z7170 u116 116),Z3094,Z3094⟩,Z3864⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4470 u96 96),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5666,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2372,Z6527,Z2372,Z2372⟩,⟨(R u63 Z3269 63),Z7436,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4767 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5807 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6706 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,Z7707,Z3525,Z3525⟩⟩,⟨⟨Z677,Z5001,Z677,Z677⟩,⟨Z1873,Z6083,Z1873,Z1873⟩,⟨(R u49 Z2930 49),(R Z7031 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3733⟩,⟨⟨(R u79 Z788 79),(R (R Z5172 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2236,(R Z6274 u83 83),Z2236,Z2236⟩,⟨(R u127 Z3151 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1037,(R (R Z5464 u87 87) u102 102),Z1037,Z1037⟩,⟨Z2274,Z6346,Z2274,Z2274⟩,⟨Z3198,(R Z7251 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z260,Z4574,Z260,Z260⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5733 u42 42) u96 96) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2477,Z6582,Z2477,Z2477⟩,⟨Z3341,Z7604,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4859 u72 72) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1735,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2718 49),(R Z6915 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3601,Z7746,Z3601,Z3601⟩⟩,⟨⟨Z712,(R (R (R Z5039 u42 42) u106 106) u120 120),Z712,Z712⟩,⟨Z1934,Z6150,Z1934,Z1934⟩,⟨(R u90 Z3004 90),(R Z7109 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5598 u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2318,(R Z6453 u92 92),Z2318,Z2318⟩,⟨Z3225,(R Z7285 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1494,(R Z5757 u102 102),Z1494,Z1494⟩,⟨(R u49 Z2524 49),(R Z6619 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7650 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z581,(R (R (R Z4888 u42 42) u72 72) u106 106),Z581,Z581⟩,⟨Z1796,(R Z5887 u82 82),Z1796,Z1796⟩,⟨(R Z2776 u22 22),Z6982,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3642,Z7782,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z735 15),Z5126,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z6191 u82 82),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u127 Z3063 127),(R Z7134 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u90 Z1264 90),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2351,Z6495,Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R Z7358 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4733 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1533 90),(R Z5790 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2542 49),(R Z6679 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R (R Z7685 u92 92) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4955 u87 87) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1826,Z6058,Z1826,Z1826⟩,⟨Z2870,Z7004,Z2870,Z2870⟩,⟨Z3688,(R Z7846 u116 116),Z3688,Z3688⟩⟩,⟨⟨Z758,Z5155,Z758,Z758⟩,⟨Z2135,(R Z6227 u82 82),Z2135,Z2135⟩,⟨Z3100,(R (R Z7177 u82 82) u83 83),Z3100,Z3100⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4502 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1345,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1345,Z1345⟩,⟨Z2390,Z6539,Z2390,Z2390⟩,⟨(R u63 Z3273 63),Z7448,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4828 u72 72),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1627 u24 24),(R Z5813 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6884 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,Z7723,Z3553,Z3553⟩⟩,⟨⟨Z689,(R (R (R Z5005 u42 42) u96 96) u106 106),Z689,Z689⟩,⟨Z1893,(R Z6091 u116 116),Z1893,Z1893⟩,⟨(R u113 Z2946 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3742⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5176 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2241,(R Z6286 u83 83),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4080 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5488 u42 42) u87 87) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2278,Z6410,Z2278,Z2278⟩,⟨Z3208,(R Z7255 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4610 u102 102) u120 120),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1447,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1447,Z1447⟩,⟨(R u104 Z2494 104),(R Z6590 u116 116),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3378,(R Z7635 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z539 79),(R Z4866 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5848 u42 42) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2732 113),(R Z6930 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,Z7757,Z3615,Z3615⟩⟩,⟨⟨Z717,(R Z5054 u120 120),Z717,Z717⟩,⟨Z1944,(R Z6159 u116 116),Z1944,Z1944⟩,⟨Z3018,(R (R Z7115 u92 92) u116 116),Z3018,Z3018⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4162 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,(R (R Z5605 u96 96) u120 120),Z1142,Z1142⟩,⟨Z2328,(R Z6459 u92 92),Z2328,Z2328⟩,⟨Z3229,(R (R Z7291 u82 82) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4672 u42 42) u106 106),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1499,Z5764,Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z6627,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R (R Z7657 u92 92) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z593 68),(R Z4900 u72 72),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1800,Z6030,Z1800,Z1800⟩,⟨(R u86 Z2788 86),Z6987,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3649,(R Z7805 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z742 79),Z5134,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2102,(R Z6199 u82 82),Z2102,Z2102⟩,⟨Z3080,Z7147,Z3080,Z3080⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4422,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1287,(R Z5650 u120 120),Z1287,Z1287⟩,⟨Z2358,Z6503,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7366 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4747 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2546 49),Z6687,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,Z7691,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z648 79),(R Z4982 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1849 104),Z6066,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7012,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3703⟩,⟨⟨(R u15 Z762 15),(R Z5161 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2218,(R Z6242 u83 83),Z2218,Z2218⟩,⟨(R Z3120 u92 92),(R Z7197 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4520 u96 96) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1356,Z5704,Z1356,Z1356⟩,⟨(R (R Z2399 u102 102) u106 106),Z6551,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3296 127),(R Z7568 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z486,(R Z4837 u72 72),Z486,Z486⟩,⟨Z1659,(R (R (R Z5820 u42 42) u106 106) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z6893,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R Z7730 u116 116),Z3561,Z3561⟩⟩,⟨⟨Z693,(R Z5010 u96 96),Z693,Z693⟩,⟨Z1911,Z6099,Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R Z7048 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3749⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5181,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2249,(R Z6302 u92 92),Z2249,Z2249⟩,⟨(R u127 Z3166 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4034 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5192,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2260,Z6315,Z2260,Z2260⟩,⟨Z3188,(R Z7242 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z237 65),(R Z4534 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5715 u96 96),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6563,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7585 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4849 u72 72) u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5831,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,(R Z6906 u82 82),Z2668,Z2668⟩,⟨Z3585,(R Z7738 u116 116),Z3585,Z3585⟩⟩,⟨⟨Z704,(R Z5025 u102 102),Z704,Z704⟩,⟨(R Z1922 u102 102),Z6126,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7067 u83 83),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5493 u42 42) u87 87) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2289 u106 106),Z6419,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3215,(R Z7268 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4644,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1464,(R (R Z5750 u96 96) u120 120),Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z6599,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7642 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4880 u72 72) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1774,Z5853,Z1774,Z1774⟩,⟨(R u113 Z2744 113),(R Z6973 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,(R Z7763 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z722,(R (R (R Z5095 u42 42) u87 87) u106 106),Z722,Z722⟩,⟨(R u104 Z2006 104),(R Z6174 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3049 127),Z7120,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4179 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1247,(R Z5621 u102 102),Z1247,Z1247⟩,⟨Z2342,(R Z6478 u92 92),Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R (R Z7338 u83 83) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4704,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1516,(R (R Z5772 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R Z6663 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z7673 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z606 68),(R Z4910 u96 96),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1813,(R Z6039 u83 83),Z1813,Z1813⟩,⟨(R u63 Z2814 63),Z6995,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3665,(R Z7812 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2109,(R Z6214 u82 82),Z2109,Z2109⟩,⟨Z3090,Z7165,Z3090,Z3090⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4462,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z5660 u96 96) u120 120),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R Z2369 u42 42),(R Z6522 u116 116),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3266 63),(R Z7429 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4759 u72 72) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6699,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3521,Z7700,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z660 79),(R Z4991 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u68 Z1859 68),Z6078,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2921 49),(R Z7028 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3729⟩,⟨⟨(R u15 Z767 15),Z5168,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2229,(R Z6258 u83 83),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z7219 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5447 u42 42) u87 87) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2264 u42 42),Z6331,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3195,(R Z7246 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z247,(R Z4548 u96 96),Z247,Z247⟩,⟨Z1401,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6571,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z7594 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1712,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1712,Z1712⟩,⟨Z2700,(R Z6911 u82 82),Z2700,Z2700⟩,⟨Z3594,Z7743,Z3594,Z3594⟩⟩,⟨⟨Z708,(R (R Z5036 u42 42) u106 106),Z708,Z708⟩,⟨Z1931,Z6139,Z1931,Z1931⟩,⟨Z2992,Z7098,Z2992,Z2992⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1112 86),(R Z5595 u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2294 u106 106),Z6443,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3221,(R Z7278 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4660 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1479,(R (R (R Z5754 u42 42) u102 102) u106 106),Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z6614,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R Z7647 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z562,(R (R (R Z4885 u42 42) u72 72) u106 106),Z562,Z562⟩,⟨Z1788,Z5868,Z1788,Z1788⟩,⟨Z2756,(R (R Z6979 u92 92) u116 116),Z2756,Z2756⟩,⟨Z3637,Z7768,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5120 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2029,(R (R Z6186 u82 82) u92 92),Z2029,Z2029⟩,⟨(R u127 Z3057 127),Z7126,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4340 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1259 u26 26),(R (R Z5632 u42 42) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,(R Z6487 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z7354 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4722 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5779,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),Z6674,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R Z7681 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z621 15),Z4919,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1818,Z6051,Z1818,Z1818⟩,⟨(R u127 Z2849 127),Z6999,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7834 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z752 79),Z5149,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2131 u106 106),(R (R Z6222 u82 82) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3095,(R Z7171 u116 116),Z3095,Z3095⟩,Z3866⟩⟩,⟨⟨⟨Z194,(R (R Z4486 u42 42) u106 106),Z194,Z194⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5671,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2377,Z6534,Z2377,Z2377⟩,⟨(R u63 Z3270 63),(R Z7441 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z459,(R (R Z4800 u72 72) u87 87),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5810 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6707 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3536,(R Z7709 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z682,(R Z5002 u96 96),Z682,Z682⟩,⟨Z1879,Z6086,Z1879,Z1879⟩,⟨(R u49 Z2932 49),Z7032,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3735⟩,⟨⟨(R u79 Z791 79),(R (R Z5173 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2237,(R Z6278 u83 83),Z2237,Z2237⟩,⟨(R u127 Z3152 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z3992 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4072,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1038,Z1038⟩,⟨Z2275,(R Z6402 u92 92),Z2275,Z2275⟩,⟨Z3199,(R Z7252 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z262,(R (R (R Z4594 u42 42) u102 102) u106 106),Z262,Z262⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5734 u42 42) u96 96) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2478 u40 40),Z6583,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3342,(R Z7609 u116 116),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z529 15),(R Z4860 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1736 u42 42),(R (R Z5845 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2719 49),(R Z6916 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,Z7747,Z3602,Z3602⟩⟩,⟨⟨Z714,(R (R Z5040 u42 42) u106 106),Z714,Z714⟩,⟨Z1941,Z6151,Z1941,Z1941⟩,⟨(R u90 Z3006 90),(R Z7110 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4146 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1122 86),(R (R Z5599 u96 96) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2319,(R Z6454 u92 92),Z2319,Z2319⟩,⟨Z3226,(R Z7286 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1495,(R (R Z5758 u102 102) u120 120),Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z6622,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,(R Z7651 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z586 u4 4),(R Z4889 u72 72),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1797,(R Z5891 u83 83),Z1797,Z1797⟩,⟨(R Z2777 u22 22),Z6983,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3644,Z7787,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z737 15),(R Z5127 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z6194 u82 82),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨Z3068,Z7135,Z3068,Z3068⟩,Z3842⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4348 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u90 Z1265 90),(R (R Z5636 u42 42) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2352,Z6498,Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R (R Z7359 u83 83) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4738 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1534 86),(R Z5791 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2543 49),Z6682,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,(R Z7687 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1832,Z6059,Z1832,Z1832⟩,⟨(R Z2880 u40 40),Z7007,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3697,Z7848,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z759 15),Z5156,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2189,(R Z6230 u82 82),Z2189,Z2189⟩,⟨Z3109,(R (R Z7178 u82 82) u83 83),Z3109,Z3109⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4506,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1349,(R (R Z5691 u42 42) u106 106),Z1349,Z1349⟩,⟨(R (R Z2395 u102 102) u106 106),Z6546,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),(R Z7450 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z4831 u42 42) u72 72) u106 106),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1629,(R (R Z5817 u42 42) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R Z6889 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,(R Z7724 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z690,(R Z5007 u96 96),Z690,Z690⟩,⟨Z1894,Z6094,Z1894,Z1894⟩,⟨(R u113 Z2947 113),(R Z7042 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3745⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5177 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2242,(R Z6287 u83 83),Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4096 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2285,Z6411,Z2285,Z2285⟩,⟨Z3209,(R Z7256 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z272 u22 22),(R Z4616 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1452,(R Z5739 u96 96),Z1452,Z1452⟩,⟨(R u104 Z2495 104),(R Z6591 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3380,(R Z7638 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1761 u102 102),(R (R Z5849 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2733 113),Z6961,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,Z7759,Z3616,Z3616⟩⟩,⟨⟨Z718,Z5056,Z718,Z718⟩,⟨Z1977,Z6163,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R Z7116 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3810⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4164 u42 42) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1151 u24 24),(R Z5607 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2329,(R Z6463 u92 92),Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R Z7292 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4674,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1500,(R (R Z5768 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6654,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R Z7662 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z595,(R (R Z4901 u72 72) u120 120),Z595,Z595⟩,⟨Z1808,Z6031,Z1808,Z1808⟩,⟨(R u86 Z2797 86),(R Z6989 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3651,Z7806,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z743 79),(R Z5135 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2104 u42 42),(R Z6202 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R Z7149 u116 116),Z3085,Z3085⟩,Z3848⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z4426 u96 96),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u90 Z1320 90),Z5652,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2362,Z6510,Z2362,Z2362⟩,⟨(R u127 Z3259 127),(R Z7375 u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4749 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2547 49),(R Z6690 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,Z7692,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4984 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6067,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7013 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3704⟩,⟨⟨(R u15 Z763 15),(R (R Z5162 u102 102) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2219,(R (R Z6246 u83 83) u92 92),Z2219,Z2219⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7215 u82 82) u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,(R Z5706 u120 120),Z1364,Z1364⟩,⟨(R (R Z2400 u102 102) u106 106),Z6555,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7569 u92 92),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4838 u72 72) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5821 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6896,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R Z7731 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z694,(R Z5011 u96 96),Z694,Z694⟩,⟨Z1912,(R Z6102 u82 82),Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R Z7051 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3756⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5183,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2250,Z6307,Z2250,Z2250⟩,⟨Z3175,(R (R Z7237 u82 82) u92 92),Z3175,Z3175⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4038 u72 72) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R (R Z5432 u87 87) u96 96),Z934,Z934⟩,⟨Z2261,Z6319,Z2261,Z2261⟩,⟨Z3190,(R Z7243 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z238 65),(R Z4538 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1390 u92 92),(R Z5716 u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6566,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3323,Z7588,Z3323,Z3323⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5834,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2669 u20 20),(R Z6907 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3586,Z7739,Z3586,Z3586⟩⟩,⟨⟨Z705,(R Z5027 u102 102),Z705,Z705⟩,⟨Z1923,Z6130,Z1923,Z1923⟩,⟨(R (R Z2989 u26 26) u42 42),Z7072,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4110 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5587 u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2290 u106 106),Z6430,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3216,(R (R Z7269 u82 82) u116 116),Z3216,Z3216⟩⟩,⟨⟨Z300,(R (R Z4652 u42 42) u106 106),Z300,Z300⟩,⟨Z1465,(R (R Z5751 u96 96) u120 120),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6607,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z7643 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z555 79),(R Z4881 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1785,(R Z5857 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2745 113),(R Z6974 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,Z7764,Z3632,Z3632⟩⟩,⟨⟨Z723,Z5115,Z723,Z723⟩,⟨(R u104 Z2007 104),(R Z6175 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3050 127),Z7123,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4186,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1248,(R Z5623 u102 102),Z1248,Z1248⟩,⟨Z2343,(R (R Z6482 u92 92) u116 116),Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z7343 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4712 u120 120),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5773 u42 42) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2535 113),Z6667,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R Z7678 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u68 Z609 68),Z4911,(R u68 Z609 68),(R u68 Z609 68)⟩,⟨Z1814,Z6042,Z1814,Z1814⟩,⟨(R u63 Z2815 63),Z6996,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3666,Z7813,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z749 79),(R Z5144 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2121,(R Z6215 u82 82),Z2121,Z2121⟩,⟨Z3091,Z7166,Z3091,Z3091⟩,Z3861⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4464,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5661 u96 96),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R Z2370 u42 42),(R Z6523 u116 116),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3267 63),(R (R Z7431 u92 92) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4765 u72 72) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5803 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6702 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3522,(R Z7702 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z671,(R (R Z4995 u42 42) u106 106),Z671,Z671⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6079,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u49 Z2927 49),Z7029,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3730⟩,⟨⟨(R u15 Z768 15),(R Z5169 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2230,(R Z6262 u83 83),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7221 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4047 u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2265 u42 42),(R Z6338 u116 116),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3196,(R Z7248 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z249,(R Z4550 u96 96),Z249,Z249⟩,⟨Z1404,(R Z5728 u96 96),Z1404,Z1404⟩,⟨Z2454,Z6578,Z2454,Z2454⟩,⟨Z3328,Z7597,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4857 u72 72) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1733 u42 42),(R (R Z5841 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2706 49),(R Z6912 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,Z7744,Z3595,Z3595⟩⟩,⟨⟨Z709,(R (R Z5037 u42 42) u106 106),Z709,Z709⟩,⟨Z1932,Z6146,Z1932,Z1932⟩,⟨(R u90 Z2995 90),(R Z7107 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4132 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5596,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2295,(R Z6450 u92 92),Z2295,Z2295⟩,⟨Z3222,(R Z7283 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4661 u42 42) u106 106) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1490,(R Z5755 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6615,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z7648 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z565,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z565,Z565⟩,⟨Z1789,(R Z5872 u120 120),Z1789,Z1789⟩,⟨Z2767,(R Z6980 u92 92),Z2767,Z2767⟩,⟨Z3639,Z7771,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z732 15),(R Z5124 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2061 104),(R (R Z6187 u82 82) u92 92),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3061 127),Z7129,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4342 u42 42) u87 87) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1260 u26 26),(R (R Z5633 u42 42) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R Z6490 u92 92),Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R Z7356 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4724 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5788,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2540 113),Z6675,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R (R Z7682 u92 92) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z622 15),Z4920,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1820,(R Z6054 u92 92),Z1820,Z1820⟩,⟨(R (R Z2855 u87 87) u120 120),Z7000,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3682,(R Z7843 u116 116),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5150 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2133 u106 106),(R (R Z6223 u82 82) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3096,Z7172,Z3096,Z3096⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4488 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1341,Z1341⟩,⟨Z2378,Z6535,Z2378,Z2378⟩,⟨(R u63 Z3271 63),Z7444,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5811 u102 102) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6710,Z2594,Z2594⟩,⟨Z3542,Z7710,Z3542,Z3542⟩⟩,⟨⟨Z685,(R (R Z5003 u96 96) u102 102),Z685,Z685⟩,⟨Z1891,Z6087,Z1891,Z1891⟩,⟨(R u113 Z2940 113),(R Z7034 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3739⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5174 u42 42) u106 106),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2238,(R (R Z6282 u83 83) u116 116),Z2238,Z2238⟩,⟨(R u127 Z3153 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u22 22),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2276,(R Z6403 u92 92),Z2276,Z2276⟩,⟨Z3200,(R Z7253 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4596 u42 42) u102 102) u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2479 u40 40),Z6586,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3372,(R Z7633 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1737 u42 42),(R (R Z5846 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2727 113),(R Z6922 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,Z7754,Z3613,Z3613⟩⟩,⟨⟨Z715,(R (R Z5041 u42 42) u106 106),Z715,Z715⟩,⟨Z1942,Z6155,Z1942,Z1942⟩,⟨(R u90 Z3009 90),(R Z7113 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4147 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2326,(R Z6455 u92 92),Z2326,Z2326⟩,⟨Z3227,(R Z7288 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4668 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1496,(R (R Z5761 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6623,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,(R Z7655 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z588,(R Z4890 u72 72),Z588,Z588⟩,⟨Z1798,Z5915,Z1798,Z1798⟩,⟨(R Z2778 u22 22),Z6984,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3645,(R Z7794 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z739 15),Z5128,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z6195 u82 82),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z3071,Z7136,Z3071,Z3071⟩,Z3843⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4364 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u90 Z1267 90),(R (R Z5637 u42 42) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2356,Z6499,Z2356,Z2356⟩,⟨(R u127 Z3254 127),(R Z7360 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4740 u72 72) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1535 86),(R Z5792 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),Z6683,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z646 79),(R Z4964 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1844 u4 4) u40 40),Z6062,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R Z2881 u24 24),Z7010,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3699,(R Z7849 u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2191,(R Z6231 u82 82),Z2191,Z2191⟩,⟨(R Z3118 u116 116),(R (R Z7183 u82 82) u83 83),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4510,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1350,(R (R Z5692 u42 42) u106 106),Z1350,Z1350⟩,⟨(R (R Z2396 u102 102) u106 106),Z6547,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),Z7452,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4835 u72 72) u120 120),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1630 u24 24),(R (R Z5818 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6890,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,Z7725,Z3559,Z3559⟩⟩,⟨⟨Z691,(R Z5008 u96 96),Z691,Z691⟩,⟨Z1896,Z6095,Z1896,Z1896⟩,⟨(R u113 Z2952 113),(R Z7043 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3746⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5178,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2247,(R Z6290 u83 83),Z2247,Z2247⟩,⟨(R u127 Z3164 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4007 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2286,Z6414,Z2286,Z2286⟩,⟨Z3210,(R Z7260 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z273 u22 22),(R Z4618 u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1454,(R Z5746 u96 96),Z1454,Z1454⟩,⟨(R u104 Z2497 104),Z6594,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3392,(R Z7639 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4872 u72 72) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2738 113),Z6962,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R Z7760 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z719,(R (R Z5091 u87 87) u96 96),Z719,Z719⟩,⟨(R Z2001 u40 40),Z6166,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R Z7117 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4166,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1153 u24 24),(R (R Z5610 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2330,(R Z6470 u92 92),Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R Z7297 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4678,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1503,(R (R Z5769 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6655,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R Z7663 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z600 68),(R Z4903 u72 72),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1809,(R Z6034 u82 82),Z1809,Z1809⟩,⟨(R (R Z2800 u102 102) u120 120),Z6990,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3654,Z7808,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z744 79),Z5136,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2105 u42 42),(R Z6203 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,Z7150,Z3086,Z3086⟩,Z3849⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4428 u96 96),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u90 Z1321 90),(R Z5653 u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2363,Z6514,Z2363,Z2363⟩,⟨(R u127 Z3261 127),(R Z7391 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4756 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1545 90),(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2548 49),(R Z6691 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,(R Z7694 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z657 79),Z4987,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u68 Z1853 68),Z6069,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7014,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3706⟩,⟨⟨(R u15 Z764 15),(R (R Z5165 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2223,(R Z6250 u83 83),Z2223,Z2223⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7216 u82 82),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1366,Z5707,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6558 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z7573 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4846 u72 72) u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5823,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6899,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,Z7733,Z3575,Z3575⟩⟩,⟨⟨Z695,(R (R Z5014 u42 42) u106 106),Z695,Z695⟩,⟨(R Z1918 u102 102),(R Z6103 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2958 113),(R Z7052 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3758⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5187 u120 120),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2251,Z6310,Z2251,Z2251⟩,⟨Z3177,(R Z7238 u82 82),Z3177,Z3177⟩,(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4039 u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R (R Z5436 u42 42) u87 87) u106 106),Z935,Z935⟩,⟨Z2262,Z6326,Z2262,Z2262⟩,⟨Z3192,(R Z7244 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4542 u96 96) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6567,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z7591,Z3324,Z3324⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4853 u72 72) u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5838 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2670 u20 20),(R Z6908 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3589,Z7740,Z3589,Z3589⟩⟩,⟨⟨Z706,(R (R Z5029 u42 42) u106 106),Z706,Z706⟩,⟨Z1929,Z6131,Z1929,Z1929⟩,⟨(R (R Z2990 u26 26) u42 42),Z7074,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5588,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2291 u106 106),Z6431,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3217,(R Z7270 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4654 u42 42) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1470,(R Z5752 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6610,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7644 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z556 79),(R Z4882 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1786,Z5859,Z1786,Z1786⟩,⟨Z2750,(R Z6977 u92 92),Z2750,Z2750⟩,⟨Z3633,(R Z7766 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z728 15),(R Z5116 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2009 104),(R Z6182 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3051 127),Z7124,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3827⟩⟩,⟨⟨⟨Z88,Z4187,Z88,Z88⟩,⟨(R Z1256 u26 26),(R (R Z5625 u42 42) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2344,(R (R Z6483 u92 92) u116 116),Z2344,Z2344⟩,⟨(R u63 Z3244 63),(R (R Z7350 u83 83) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z406,Z4714,Z406,Z406⟩,⟨(R (R Z1522 u22 22) u26 26),Z5774,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2536 113),Z6670,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,(R (R Z7679 u92 92) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4914 u42 42) u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1815,Z6043,Z1815,Z1815⟩,⟨(R u63 Z2826 63),Z6997,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,(R Z7815 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5145 u96 96) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2122,(R Z6218 u82 82),Z2122,Z2122⟩,⟨Z3092,Z7169,Z3092,Z3092⟩,Z3863⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4466,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z5665 u42 42) u106 106),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R Z2371 u42 42),Z6526,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3268 63),(R Z7432 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4766 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5804 u102 102) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6703 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3524,Z7706,Z3524,Z3524⟩⟩,⟨⟨Z676,Z5000,Z676,Z676⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨(R u49 Z2929 49),Z7030,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3732⟩,⟨⟨(R u79 Z785 79),Z5171,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2235,(R Z6270 u83 83),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z7222 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5462 u87 87) u96 96),Z1023,Z1023⟩,⟨Z2273,(R Z6339 u116 116),Z2273,Z2273⟩,⟨Z3197,(R Z7249 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z258,(R (R Z4564 u42 42) u106 106),Z258,Z258⟩,⟨Z1413,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1413,Z1413⟩,⟨(R Z2475 u40 40),Z6579,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3335,Z7599,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4858 u72 72) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1734 u42 42),(R (R Z5843 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2707 49),(R Z6913 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3598,(R Z7745 u116 116),Z3598,Z3598⟩⟩,⟨⟨Z710,(R (R Z5038 u42 42) u106 106),Z710,Z710⟩,⟨Z1933,Z6147,Z1933,Z1933⟩,⟨(R u90 Z2998 90),(R Z7108 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5597,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2300,(R Z6451 u92 92),Z2300,Z2300⟩,⟨Z3223,(R (R Z7284 u82 82) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1491,(R Z5756 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2521 49),(R Z6618 u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3418,(R (R Z7649 u92 92) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z577,(R (R (R Z4887 u42 42) u72 72) u106 106),Z577,Z577⟩,⟨Z1791,Z5879,Z1791,Z1791⟩,⟨(R Z2775 u22 22),(R Z6981 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3641,Z7774,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z734 15),Z5125,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z6190 u82 82),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u127 Z3062 127),Z7132,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3831⟩⟩,⟨⟨⟨(R Z113 u4 4),(R (R (R Z4343 u42 42) u87 87) u106 106),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u90 Z1262 90),(R (R Z5634 u42 42) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2350,Z6494,Z2350,Z2350⟩,⟨(R u127 Z3250 127),(R Z7357 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4726 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1532 90),(R (R (R Z5789 u42 42) u102 102) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2541,(R Z6678 u116 116),Z2541,Z2541⟩,⟨Z3489,(R Z7683 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z632 15),(R Z4953 u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1821,(R Z6055 u92 92),Z1821,Z1821⟩,⟨Z2860,Z7001,Z2860,Z2860⟩,⟨Z3686,Z7844,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z757 79),Z5151,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2134 u106 106),(R Z6226 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3097,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3097,Z3097⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4498,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1343,(R (R Z5689 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2384,Z6538,Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z7445,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4827 u72 72) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1619,(R Z5812 u102 102),Z1619,Z1619⟩,⟨(R u49 Z2595 49),Z6711,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3543,(R Z7720 u116 116),Z3543,Z3543⟩⟩,⟨⟨Z688,(R Z5004 u96 96),Z688,Z688⟩,⟨Z1892,(R Z6090 u116 116),Z1892,Z1892⟩,⟨(R u113 Z2943 113),(R Z7040 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2240,(R (R Z6283 u83 83) u116 116),Z2240,Z2240⟩,⟨(R u127 Z3154 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4078 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5481 u42 42) u87 87) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2277,Z6406,Z2277,Z2277⟩,⟨Z3201,(R (R Z7254 u82 82) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z270 u22 22),(R Z4606 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5736 u42 42) u96 96) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u104 Z2491 104),Z6587,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3375,(R Z7634 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z531 15),(R Z4862 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5847 u42 42) u106 106) u120 120),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2731 113),(R Z6924 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R Z7756 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z716,Z5052,Z716,Z716⟩,⟨Z1943,(R Z6158 u116 116),Z1943,Z1943⟩,⟨(R Z3012 u106 106),(R Z7114 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4154 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,(R Z5604 u96 96),Z1141,Z1141⟩,⟨Z2327,(R Z6458 u92 92),Z2327,Z2327⟩,⟨Z3228,(R (R Z7290 u82 82) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4670 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1497,Z5763,Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6626,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3439,(R Z7656 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z4898 u72 72) u120 120),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1799,Z5935,Z1799,Z1799⟩,⟨(R Z2779 u22 22),Z6986,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3647,Z7803,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5131 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,(R Z6198 u82 82),Z2083,Z2083⟩,⟨Z3074,Z7140,Z3074,Z3074⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4368 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1268 90),Z5648,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2357,Z6502,Z2357,Z2357⟩,⟨(R u127 Z3256 127),(R Z7361 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z429,(R (R (R Z4744 u42 42) u72 72) u106 106),Z429,Z429⟩,⟨Z1536,(R (R (R Z5796 u42 42) u102 102) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6686,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,Z7689,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z647 79),Z4981,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),Z6063,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7011,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3701,(R Z7852 u116 116),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z761 15),(R Z5159 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2217,(R Z6234 u83 83),Z2217,Z2217⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7190 u82 82) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4518 u96 96) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,Z5698,Z1355,Z1355⟩,⟨(R Z2397 u106 106),Z6550,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3293 127),(R Z7465 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4836 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1631 u24 24),(R (R Z5819 u42 42) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2609 49),Z6891,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3560,(R Z7727 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z692,(R (R Z5009 u96 96) u120 120),Z692,Z692⟩,⟨Z1897,Z6098,Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R Z7045 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3747⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5179,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2248,(R Z6291 u83 83),Z2248,Z2248⟩,⟨(R u127 Z3165 127),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1059 86),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2287,Z6415,Z2287,Z2287⟩,⟨Z3211,(R (R Z7262 u82 82) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4624 u42 42) u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1455,(R Z5748 u96 96),Z1455,Z1455⟩,⟨(R u104 Z2498 104),Z6595,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3393,(R (R Z7640 u92 92) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z545 79),(R Z4877 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5851 u42 42) u106 106) u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2739 113),(R Z6971 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,Z7761,Z3618,Z3618⟩⟩,⟨⟨Z720,(R Z5092 u87 87),Z720,Z720⟩,⟨(R Z2002 u40 40),(R (R Z6170 u82 82) u83 83),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),Z7118,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3816⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4176,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1154 u24 24),Z5615,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2338,(R Z6474 u92 92),Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R (R Z7332 u83 83) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4686,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1504,(R (R Z5770 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6659,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R (R Z7664 u92 92) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z602 68),Z4908,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1810,(R Z6035 u82 82),Z1810,Z1810⟩,⟨Z2806,Z6992,Z2806,Z2806⟩,⟨Z3661,(R Z7809 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z745 79),(R Z5138 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2107 u42 42),(R Z6210 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,Z7163,Z3087,Z3087⟩,Z3854⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4444 u42 42) u106 106),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u90 Z1324 90),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2364,Z6515,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7424 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4757 u72 72) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1546 86),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2549 49),Z6694,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7695,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z658 79),(R Z4988 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1855 104),Z6070,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2912,Z7025,Z2912,Z2912⟩,Z3725⟩,⟨⟨(R u15 Z765 15),Z5166,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2224,(R Z6254 u83 83),Z2224,Z2224⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7217 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R Z5708 u96 96) u102 102),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R Z7575 u92 92) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z496,(R Z4847 u72 72),Z496,Z496⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5824,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6904 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3578,Z7736,Z3578,Z3578⟩⟩,⟨⟨Z702,Z5019,Z702,Z702⟩,⟨(R Z1919 u102 102),(R Z6106 u83 83),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2965,(R Z7057 u83 83),Z2965,Z2965⟩,Z3759⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5189,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2252,Z6311,Z2252,Z2252⟩,⟨Z3182,(R Z7239 u82 82),Z3182,Z3182⟩,(R Z4028 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27697 ok27697)

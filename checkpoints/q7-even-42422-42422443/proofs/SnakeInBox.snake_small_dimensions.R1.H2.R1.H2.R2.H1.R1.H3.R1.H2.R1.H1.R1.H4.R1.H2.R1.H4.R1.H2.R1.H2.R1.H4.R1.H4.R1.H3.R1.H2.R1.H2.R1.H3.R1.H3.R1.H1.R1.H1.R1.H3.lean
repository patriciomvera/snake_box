import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657969217) (lf 7305649324896429572116) (lf 57349)) (node (lf 121508719730837) (lf 16107044899) (lf 114354578554928) (lf 121508719730837)) (node (lf 96718788228421268019740704) (lf 9150422830154240180278) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258149) (lf 1004411580500721714) (lf 7047258149) (lf 7047258149))) (node (node (lf 145136608681988) (lf 3195179) (lf 8707800032884510294036) (lf 145136608681988)) (node (lf 125355399856260) (lf 864783497096069136) (lf 936849883469054008) (lf 125355399856260)) (node (lf 14832722061) (lf 860290892048072712) (lf 14832722061) (lf 14832722061)) (node (lf 16980484325) (lf 134155384815684) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222791) (lf 3277139) (lf 909817289648930852) (lf 11745222791)) (node (lf 1369155863667154960) (lf 8043618171436002656284) (lf 9002956974950468698186) (lf 1369155863667154960)) (node (lf 12470512453668770955282) (lf 1004411578487455764) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028069) (lf 6936642379230459625480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237139) (lf 3539325) (lf 1098969576328691750) (lf 1237139)) (node (lf 106115288719529) (lf 117659421818926) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810651) (lf 105014501081126) (lf 1810651) (lf 1810651)) (node (lf 2072701) (lf 7748299120674179547148) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204359) (lf 3219847) (lf 7748398204264028389396) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 134148203937840) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1004413779926663224) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 3359031) (lf 7305676355290286866468) (lf 1138699)) (node (lf 8486322021408760414342) (lf 136349106503696) (lf 103359999148092) (lf 8486322021408760414342)) (node (lf 43435743043599) (lf 1098983321566609416) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 1098989367538212938) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429028706310520840) (lf 3375457) (lf 7748542328248197529636) (lf 82209907429028706310520840)) (node (lf 8929061901273685835922) (lf 9298167905236374257692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155184259220) (lf 860280998322323492) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880279) (lf 6936723444023752441864) (lf 16577880279) (lf 16577880279))) (node (node (lf 828750302433935496) (lf 981891930814890000) (lf 9002812842170206535722) (lf 828750302433935496)) (node (lf 94905178124558541550665754) (lf 113262583201856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 860288695306485802) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 765688907030675468) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 7305712375291212873748) (lf 2483200005)) (node (lf 1318945) (lf 1008919577168183374) (lf 846774593460338738) (lf 1318945)) (node (lf 13893165191) (lf 9298167937122211463254) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 122608163684412) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3522881) (lf 990882084149395492) (lf 1155085)) (node (lf 10994736881380117200906) (lf 7896134284241535614992) (lf 9002956967253887303740) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 860290892316508172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837136) (lf 1098993765584617535) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1204243) (lf 3260777) (lf 90166933520420) (lf 1204243)) (node (lf 7852204053) (lf 1080959579355742254) (lf 7852204053) (lf 7852204053)) (node (lf 1108007568553853078) (lf 1004411579561197604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 6936804508817045258248) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550643867) (lf 1116999920441557020) (lf 1098971775352111146) (lf 12550643867)) (node (lf 68723839311931) (lf 123159932829786) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 1062972119015325738) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872510601273245884) (lf 801717704049704972) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 846758098370002964) (lf 4765048839)) (node (lf 15101075617) (lf 1117012567442522202) (lf 846777891995222072) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 860268901815189512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 122609640030276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 702640716170477700) (lf 3260747) (lf 7674674287159932289060) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 95667980976156) (lf 114355115524164) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 1098983321835044876) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 134153237332072) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 9002812839971183280166) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 981902377785966678) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 122606553202724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615723) (lf 1062924286098440200) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 11677491246) (lf 101160975794224) (lf 51131384569869)) (node (lf 138551351550108) (lf 7896071250339426730030) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925349) (lf 122610311200816) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 76972793823244) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 548869) (lf 17249050849) (lf 738671709728833556) (lf 548869)) (node (lf 8117414157133615939732) (lf 16643981347) (lf 6979878960) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 9150666024534118629430) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 1004423675128807474) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520455) (lf 3359023) (lf 9003074038853966594068) (lf 11342520455)) (node (lf 10847144907794593103878) (lf 1080956279210246160) (lf 945857082723811384) (lf 10847144907794593103878)) (node (lf 15906513037) (lf 122604673859592) (lf 15906513037) (lf 15906513037)) (node (lf 7584211023) (lf 1004423676470984774) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 3178841) (lf 990882084149559332) (lf 1187857)) (node (lf 7717969971) (lf 9150449837458353291292) (lf 1062963868517204048) (lf 7717969971)) (node (lf 14430134419) (lf 945837291984273428) (lf 14430134419) (lf 14430134419)) (node (lf 1135043461982863588) (lf 9002677715489687502856) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159251) (lf 3441023) (lf 9002947947960004640806) (lf 12282159251)) (node (lf 136901614297257) (lf 136351119769646) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853149) (lf 1004417077253636134) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492573) (lf 6936714439023520940044) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597579) (lf 3293443) (lf 81368424251412) (lf 1597579)) (node (lf 1564833) (lf 981891933365026870) (lf 134148204068912) (lf 1564833)) (node (lf 1459221259480481796) (lf 8265105228598277226574) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 1004423675531460664) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3522871) (lf 8117333094534983532580) (lf 5033271307)) (node (lf 101716168335497) (lf 8264925050528321617936) (lf 1098981670956597308) (lf 101716168335497)) (node (lf 114912858300615) (lf 1004384090159480844) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856913457) (lf 114355585351760) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79724190736521) (lf 3490145) (lf 8707773020082839044132) (lf 79724190736521)) (node (lf 7852204083) (lf 11678318638) (lf 7852204083) (lf 7852204083)) (node (lf 1761367) (lf 860285396368900132) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 765686710423339016) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165808402568) (lf 92369446002716) (lf 828755796904312874) (lf 101165808402568)) (node (lf 138001394393267) (lf 131954281152576) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 93463052279850) (lf 1843423) (lf 1843423)) (node (lf 141304224719069) (lf 828739301008605196) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 8707664924895688933396) (lf 10000343173)) (node (lf 4362346513) (lf 1117005970372755534) (lf 1062947375842623538) (lf 4362346513)) (node (lf 14027382921) (lf 9298276025712291807322) (lf 14027382921) (lf 14027382921)) (node (lf 7449960523) (lf 1062972120223285308) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 6789203550022498926628) (lf 9887580933094851559428)) (node (lf 129204361715851) (lf 9150548910053085855760) (lf 1098981670956761148) (lf 129204361715851)) (node (lf 62127843434513) (lf 122604942295052) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541456) (lf 6980100184) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570224147) (lf 3195245) (lf 1062939679261524004) (lf 5570224147)) (node (lf 7852040213) (lf 1080963977402253366) (lf 7852040213) (lf 7852040213)) (node (lf 189122443157590) (lf 936838888822538276) (lf 189122443157590) (lf 189122443157590)) (node (lf 113643749955258445145505848) (lf 8707691939896383438856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627467) (lf 1376323) (lf 97861098684464) (lf 12550627467)) (node (lf 4362575901) (lf 131956428636256) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 105015708942384) (lf 876645) (lf 876645)) (node (lf 1007679) (lf 7748461250260765179916) (lf 1007679) (lf 1007679)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 846758100785922068) (lf 13355786375)) (node (lf 417827) (lf 1135030264486920288) (lf 936849882932084792) (lf 417827)) (node (lf 13893197963) (lf 738665112055087112) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314408036) (lf 120959097602116) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3408207) (lf 8707691955289546227748) (lf 5301739535)) (node (lf 131403384938639) (lf 113260167282716) (lf 1098993765584617540) (lf 131403384938639)) (node (lf 1974481) (lf 1004392886789505044) (lf 1974481) (lf 1974481)) (node (lf 16846315699) (lf 1099008066416705644) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 3408249) (lf 846767993974652966) (lf 10537312403)) (node (lf 100617327796375) (lf 1008926174573494362) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1098983323445657636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 8707800026287440527368) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736230924) (lf 12482797626) (lf 1098979471933243440) (lf 85837127663781805736230924)) (node (lf 516143) (lf 9150449847353957941294) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 129749620351024) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 8707800028486463782924) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 286731) (lf 17249018049) (lf 6789149498030877360148) (lf 286731)) (node (lf 270363) (lf 16912449571) (lf 1062958370958917680) (lf 270363)) (node (lf 1153027620231119008) (lf 9150512904345811009594) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676901) (lf 1062972119552196658) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907717) (lf 3522863) (lf 7674593222366639472676) (lf 9731907717)) (node (lf 96218610196615) (lf 100065222246416) (lf 1098979471933505592) (lf 96218610196615)) (node (lf 129756332376204) (lf 936823495659749384) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175194343) (lf 1099000917913403462) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143082815497) (lf 3342681) (lf 7453376408669798318116) (lf 18143082815497)) (node (lf 63225878437907) (lf 9298086840443081441308) (lf 990907372917162066) (lf 63225878437907)) (node (lf 133605092909203) (lf 105013293416468) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 6936714436824497684488) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 1597475) (lf 1062940778773151782) (lf 14429905047)) (node (lf 16711688377) (lf 131953610063926) (lf 16711688377) (lf 16711688377)) (node (lf 16980386013) (lf 105014501376038) (lf 16980386013) (lf 16980386013)) (node (lf 68727329235005) (lf 7748371178268217606156) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3178761) (lf 945837291111579668) (lf 1089541)) (node (lf 1564827) (lf 1135014320695902262) (lf 7305739413381651562546) (lf 1564827)) (node (lf 47834057990151) (lf 8855446074954330406990) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 1099000916973879352) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3506491) (lf 828752495148138532) (lf 11476770955)) (node (lf 92919873962120) (lf 7896026197850478526480) (lf 9002902924058358759484) (lf 92919873962120)) (node (lf 131405532717255) (lf 1004393985764278284) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186161) (lf 122609505992784) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 114909770817677) (lf 3195235) (lf 936838889426518052) (lf 114909770817677)) (node (lf 3422855189) (lf 13825802318) (lf 3422855189) (lf 3422855189)) (node (lf 48934106488855) (lf 1004403882979688484) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440295481) (lf 74771354484744) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946378251) (lf 878301993364799516) (lf 909820588183814186) (lf 1946378251)) (node (lf 138001260109995) (lf 123159127523406) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 1004413778987139114) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 945832893065068556) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 7305739396888977145876) (lf 11074183301)) (node (lf 10805813393) (lf 1008923977362178134) (lf 9002947954557074407474) (lf 10805813393)) (node (lf 1622152) (lf 122605479125012) (lf 1622152) (lf 1622152)) (node (lf 16846266603) (lf 122608834625604) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094371930116) (lf 3162439) (lf 7748434241857140441124) (lf 1206980094371930116)) (node (lf 1053944578863022218) (lf 9150666003643397701648) (lf 1062952873401057340) (lf 1053944578863022218)) (node (lf 1513271052884099088) (lf 76972190007308) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679219) (lf 134155384815704) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 3285391) (lf 828753594659766310) (lf 10134659219)) (node (lf 1499191) (lf 963875884648546368) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 1004418176631062564) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200477940) (lf 7674692286165279014920) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1286173) (lf 117660831776854) (lf 97863514603568) (lf 1286173)) (node (lf 106115557187741) (lf 138554572243056) (lf 106115557187741) (lf 106115557187741)) (node (lf 843843) (lf 12818350128) (lf 843843) (lf 843843)) (node (lf 2105591) (lf 7305757406889440149516) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 936830091722784788) (lf 13355901063)) (node (lf 1466531) (lf 1135039060579942512) (lf 101162049634360) (lf 1466531)) (node (lf 129207314800843) (lf 860280996443275272) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399517284) (lf 12818645060) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301723143) (lf 3539279) (lf 7453331372673524531236) (lf 5301723143)) (node (lf 1071961176664227982) (lf 131951865233436) (lf 120953259130948) (lf 1071961176664227982)) (node (lf 16175079633) (lf 105013292957716) (lf 16175079633) (lf 16175079633)) (node (lf 8389566579) (lf 6789032397843495747592) (lf 8389566579) (lf 8389566579))) (node (node (lf 1286293) (lf 3539321) (lf 846767996390572070) (lf 1286293)) (node (lf 9076653869361651925142) (lf 1135030262674980960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 105014500917286) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 1098953083654569992) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 12885450816) (lf 945859281344233520) (lf 121506572230797)) (node (lf 1564847) (lf 9150512897748741242926) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 134148203995184) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 1062926485121990668) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 9482761497348356702400) (lf 765693303735009300) (lf 1204357)) (node (lf 221199) (lf 837765192699297838) (lf 1098992666072973360) (lf 221199)) (node (lf 614467) (lf 9150666026733141884986) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 105015709040696) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342585993) (lf 3326257) (lf 8707610890496253411364) (lf 11342585993)) (node (lf 100617059360903) (lf 117657408552976) (lf 891816085010546748) (lf 100617059360903)) (node (lf 44535523139655) (lf 122604674023432) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 1004423676739420234) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 3539291) (lf 891802893152731172) (lf 44533509398537)) (node (lf 837769598262853778) (lf 8265123215508996046876) (lf 1099008059235991656) (lf 837769598262853778)) (node (lf 16443400341) (lf 1098959680724262932) (lf 16443400341) (lf 16443400341)) (node (lf 16712130803) (lf 738665112659066888) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805747849) (lf 878297594512916496) (lf 93464394334250) (lf 10805747849)) (node (lf 33539064487979) (lf 123157785346106) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810589) (lf 1098983323579875366) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672658288700) (lf 747674507178983436) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 1062930883168043028) (lf 4630585349)) (node (lf 1826967) (lf 1116999922454822970) (lf 9002839868166017318962) (lf 1826967)) (node (lf 12027736546106338197510) (lf 8855419057754612645974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 1004411581171810364) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476885643) (lf 3408193) (lf 909817289648767012) (lf 11476885643)) (node (lf 1400875) (lf 7896071233846752313360) (lf 936852083566051388) (lf 1400875)) (node (lf 8781650092566125297862) (lf 122604942131212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 1004423677276291154) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936828446616682632) (lf 3342691) (lf 945846088681275428) (lf 936828446616682632)) (node (lf 4094107669) (lf 16107503728) (lf 4094107669) (lf 4094107669)) (node (lf 118211661586583) (lf 90166329376804) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 801715505026449416) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644171) (lf 1008913529384468508) (lf 1062942977796112426) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 123159664394326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 1004423674591936554) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513900345131196) (lf 1062926485121531916) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 828743701202665492) (lf 2617319431)) (node (lf 1581217) (lf 1135024766928781398) (lf 1098976173398753330) (lf 1581217)) (node (lf 58829979639883) (lf 122610311200831) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 114362027737156) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3293511) (lf 9002812838871671652388) (lf 86321394720901)) (node (lf 61026184060971) (lf 1008898685977493532) (lf 936859778536783940) (lf 61026184060971)) (node (lf 16174948559) (lf 76972794044428) (lf 16174948559) (lf 16174948559)) (node (lf 111830139851395719213236274) (lf 1099000919389798492) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013723795) (lf 3506545) (lf 1062940778772693030) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1135012670488936512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 990896932388569124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754200477880) (lf 8707709954294892953608) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129505521685) (lf 136352529449080) (lf 101159633616944) (lf 51129505521685)) (node (lf 105565801365660) (lf 7084387489496965791790) (lf 105565801365660) (lf 105565801365660)) (node (lf 942147) (lf 122609103093808) (lf 942147) (lf 942147)) (node (lf 2056439) (lf 8707709956493916209164) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1188959098322862084) (lf 3227943) (lf 1062930883168206868) (lf 1188959098322862084)) (node (lf 92370051022980) (lf 8855139796094808195088) (lf 891813887195267128) (lf 92370051022980)) (node (lf 14832771275) (lf 801715506838388744) (lf 14832771275) (lf 14832771275)) (node (lf 16980484331) (lf 129749620613188) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745239183) (lf 3293521) (lf 846766896878944292) (lf 11745239183)) (node (lf 62126769446929) (lf 7895990175650529263644) (lf 134148204068932) (lf 62126769446929)) (node (lf 50033618214931) (lf 105013293121556) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 6051198663690790535176) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691175955) (lf 3391869) (lf 936839987327434790) (lf 3691175955)) (node (lf 4362543159) (lf 100067235512366) (lf 4362543159) (lf 4362543159)) (node (lf 1567320846287716380) (lf 860288695038050342) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846315707) (lf 6789068428839538032652) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 14631067738) (lf 1062952873400696880) (lf 103914654638221)) (node (lf 96716463925156082222497824) (lf 8855446057362144362542) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 1004406082942500914) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 6567779561946705330196) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 90117) (lf 8657838145) (lf 7674584206371291693076) (lf 90117)) (node (lf 121508719730829) (lf 16107462768) (lf 115454224400432) (lf 121508719730829)) (node (lf 106115557171361) (lf 8855301946572114755638) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852630117) (lf 936846585403932722) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907719) (lf 3244331) (lf 9002947938064399990804) (lf 9731907719)) (node (lf 1368103) (lf 927833891879370768) (lf 936849884542795832) (lf 1368103)) (node (lf 15906463885) (lf 1004406080123928584) (lf 15906463885) (lf 15906463885)) (node (lf 1135039063399416036) (lf 1004418178912763974) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706439) (lf 3359063) (lf 936838887815807012) (lf 13892706439)) (node (lf 1466419) (lf 9150422815860589019164) (lf 990902974870650954) (lf 1466419)) (node (lf 102158438020456222074355730) (lf 1004413777510744084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980582645) (lf 666607516205088776) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237127) (lf 3359103) (lf 8707773021182350671910) (lf 1237127)) (node (lf 12953526455) (lf 119858445107246) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 122606687125542) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084845) (lf 666609717644263436) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335431) (lf 3252619) (lf 801722100888240148) (lf 1335431)) (node (lf 1319067) (lf 1080971124630487086) (lf 1062970465587003440) (lf 1319067)) (node (lf 178127595151426) (lf 9150593972437638709312) (lf 178127595151426) (lf 178127595151426)) (node (lf 6912794663) (lf 1004418177973239864) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3408183) (lf 7674611236765148987428) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 138548129792016) (lf 990895278289092668) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 1098953083654496264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1099000918181838922) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 3408225) (lf 909817290588504100) (lf 82209907429036952849072140)) (node (lf 4094107699) (lf 9150666010240467468316) (lf 4094107699) (lf 4094107699)) (node (lf 16376283284) (lf 1004396186398179364) (lf 16376283284) (lf 16376283284)) (node (lf 16577880247) (lf 8707610875103090622472) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970997764232) (lf 1080971122617221136) (lf 7305739408983605051434) (lf 87970997764232)) (node (lf 94905178124558541550600218) (lf 117660629778496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1004403883382341674) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 765688909446594572) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630683653) (lf 3326221) (lf 7674647256766074994708) (lf 4630683653)) (node (lf 2214830097) (lf 1008919579315667022) (lf 9002857882564526833714) (lf 2214830097)) (node (lf 15503909063) (lf 9150593986731289870426) (lf 15503909063) (lf 15503909063)) (node (lf 8255283307) (lf 1004423675799896124) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944059559947) (lf 3547567) (lf 90166933192740) (lf 15944059559947)) (node (lf 90068884532267569981440010) (lf 8855364976076177129488) (lf 990895278289256508) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1004406080392364044) (lf 1712209) (lf 1712209)) (node (lf 140753663541484) (lf 1098993765584724050) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675923) (lf 3309929) (lf 1062939679261392932) (lf 1543675923)) (node (lf 4093943829) (lf 1116988376374771758) (lf 4093943829) (lf 4093943829)) (node (lf 9076798001593970114710) (lf 909832139095752740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 828737102790721544) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 1062942977796407338) (lf 14698127515)) (node (lf 4094124061) (lf 131956025983066) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397716005126304) (lf 1099000916034355242) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1056887) (lf 801717706465624076) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 7305757411287486660628) (lf 9597689991)) (node (lf 303139) (lf 1135026965952036954) (lf 8707709980683172020280) (lf 303139)) (node (lf 12175328519691862294538) (lf 666607518017028104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 12818513988) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3293515) (lf 7748461263454904713252) (lf 1171471)) (node (lf 96218744414351) (lf 100066027552796) (lf 114356189265988) (lf 96218744414351)) (node (lf 123709085573265) (lf 1098955282677751820) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880275) (lf 134148204068959) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 3309941) (lf 828753595465138214) (lf 1220629)) (node (lf 135802102669491) (lf 1080981569588297814) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 1062954526426628132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 1098953083654275080) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 13087653934) (lf 990893079265738800) (lf 85837127663781805736280084)) (node (lf 532543) (lf 8043645202929371578414) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 12818645040) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 1062926485121695756) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 90119) (lf 17249050817) (lf 8707601874500905631764) (lf 90119)) (node (lf 8117414157133615939724) (lf 16644333688) (lf 129749620391984) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 8043645209526441345082) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 105015306682418) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122439) (lf 3408175) (lf 747687701318516772) (lf 1122439)) (node (lf 10847144912192639614982) (lf 1116985076229275664) (lf 990893079266000952) (lf 10847144912192639614982)) (node (lf 15906611341) (lf 891817738707189768) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 122608834904134) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 3211609) (lf 90166933356580) (lf 9346855575561)) (node (lf 3959840787) (lf 9298023790048298139676) (lf 1062963868517335120) (lf 3959840787)) (node (lf 16309248211) (lf 1004418175557320724) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 738665108900970504) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 3473791) (lf 1062940778773020710) (lf 14429642899)) (node (lf 16711622839) (lf 138550143057966) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 1004418176765280294) (lf 1843421) (lf 1843421)) (node (lf 70926889492541) (lf 738667309266403340) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335443) (lf 3318163) (lf 891794094777827348) (lf 1335443)) (node (lf 1826977) (lf 1008913531129298998) (lf 1099008059235991600) (lf 1826977)) (node (lf 1459221259480481796) (lf 8855401038958056620110) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 105015709335608) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3359035) (lf 765702103586127908) (lf 5033517067)) (node (lf 101716168319113) (lf 8855220860888101011472) (lf 7453376421863937851452) (lf 101716168319113)) (node (lf 131405666967755) (lf 860277698176778252) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926084186217) (lf 990906273606893648) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114908697059469) (lf 3514795) (lf 7748569349845961801764) (lf 114908697059469)) (node (lf 4094058533) (lf 12215189558) (lf 4094058533) (lf 4094058533)) (node (lf 48934106587207) (lf 801730900001177636) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 8707628889501600137224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101165808386184) (lf 107213659275292) (lf 8117414162626811232298) (lf 101165808386184)) (node (lf 103916399583387) (lf 136352327729216) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 105014769516586) (lf 1827035) (lf 1827035)) (node (lf 141304224719037) (lf 846753699786522636) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 9002812830075578630164) (lf 11074084997)) (node (lf 6509830161) (lf 1135020368882270286) (lf 1098976173398458418) (lf 6509830161)) (node (lf 1704134) (lf 9150666047623862812768) (lf 1704134) (lf 1704134)) (node (lf 8255266891) (lf 1099000917242314812) (lf 8255266891) (lf 8255266891))) (node (node (lf 1206973497100812292) (lf 3260741) (lf 6936777502612443775012) (lf 1206973497100812292)) (node (lf 837765199679471754) (lf 9150566924451595370512) (lf 990895279094595644) (lf 837765199679471754)) (node (lf 62128917192721) (lf 1004411577950584844) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663525072) (lf 14966128728) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 5570256915) (lf 3244397) (lf 1098968476817358884) (lf 5570256915)) (node (lf 11363464596172407341076) (lf 1116992774421282870) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 189124053770326) (lf 1004417077119418404) (lf 189124053770326) (lf 189124053770326)) (node (lf 113643749955257345633878072) (lf 9002839845076273135624) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111115) (lf 1597608) (lf 936846584397054000) (lf 14698111115)) (node (lf 8389140541) (lf 136354475212896) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 122607894986800) (lf 942181) (lf 942181)) (node (lf 974959) (lf 828739303156154380) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 8707709960891962720276) (lf 11208351879)) (node (lf 1351843) (lf 1117024657037197347) (lf 945857082321043512) (lf 1351843)) (node (lf 15772377291) (lf 1004392885984198664) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 120952655151172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154239499) (lf 3440975) (lf 9002839860469435924516) (lf 3154239499)) (node (lf 855780147877691534) (lf 117658213859356) (lf 120952453791812) (lf 855780147877691534)) (node (lf 1712273) (lf 860278798225293332) (lf 1712273) (lf 1712273)) (node (lf 16309182643) (lf 5460866824533992112136) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220755) (lf 3424633) (lf 7453331373773036159014) (lf 1220755)) (node (lf 135801968418983) (lf 1135026964140097626) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1098968476817285156) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 9002947931467330224136) (lf 8255266875) (lf 8255266875))) (node (node (lf 86322065875085) (lf 13087752250) (lf 103358656905264) (lf 86322065875085)) (node (lf 1581247) (lf 7896134300734210031662) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 129749620613168) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 9002956940865608237068) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952545) (lf 6936723450620822208532) (lf 77978150488493595035746308)) (node (lf 270359) (lf 16912449603) (lf 114355115524144) (lf 270359)) (node (lf 1597507) (lf 9150566947541339553850) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1098976173398679602) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520453) (lf 3211569) (lf 747687704002871332) (lf 11342520453)) (node (lf 127005338443943) (lf 102264245534736) (lf 1062950674377801784) (lf 127005338443943)) (node (lf 129757137682572) (lf 945830694914506760) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194319) (lf 936859779543466058) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175837705) (lf 3359067) (lf 7748524313849688014884) (lf 26939175837705)) (node (lf 102816619585683) (lf 8043744272225569259548) (lf 129749620686936) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 81370840555540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896951) (lf 738665110243147784) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659209) (lf 878287698908119056) (lf 9003074048749571244070) (lf 10134659209)) (node (lf 16711622825) (lf 136351656640566) (lf 16711622825) (lf 16711622825)) (node (lf 15101304989) (lf 122606687420454) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 738667310608580620) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 3211529) (lf 81369766428692) (lf 872488965)) (node (lf 1826971) (lf 963877535123947578) (lf 7748461271151486107698) (lf 1826971)) (node (lf 56630687883271) (lf 9150593980134220103758) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196226605860044900) (lf 105015977476156) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3522875) (lf 846766893926055972) (lf 13624254603)) (node (lf 828755251310133384) (lf 8855256889685120040976) (lf 7748542341442337062972) (lf 828755251310133384)) (node (lf 113813078204559) (lf 860280996711710732) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 1062963868517261392) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114909770817673) (lf 3228003) (lf 8707800041680603316260) (lf 114909770817673)) (node (lf 7852154917) (lf 14362673238) (lf 7852154917) (lf 7852154917)) (node (lf 103367511432038939215151126) (lf 860290893927120932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122665) (lf 74772696662024) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959660571) (lf 927848736091652124) (lf 936842186350690346) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 131955220676686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 1004417077522071594) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664395965) (lf 76971719917580) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 738671712145571973) (lf 3326229) (lf 7453313349478921994260) (lf 738671712145571973)) (node (lf 12953329821) (lf 1080981571400237142) (lf 9002956961756329164850) (lf 12953329821)) (node (lf 13960265864) (lf 122606552866852) (lf 13960265864) (lf 13960265864)) (node (lf 15906726091) (lf 111063492804676) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720907) (lf 3211591) (lf 801730899531415588) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 11275567132) (lf 1098981670956892220) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 122604942458892) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986896979) (lf 120953259155548) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403094675) (lf 3375473) (lf 846767993437683750) (lf 10403094675)) (node (lf 31339772796967) (lf 1008911880922333248) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 105014367027236) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284664) (lf 846751502642413576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944730714125) (lf 123156577386531) (lf 1062947375842476080) (lf 15944730714125)) (node (lf 139101174472891) (lf 138555109113976) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 6375899184) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 7453331359479384997900) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 945837291111743508) (lf 13356032135)) (node (lf 1351717) (lf 1135043453861691459) (lf 1062950674377506872) (lf 1351717)) (node (lf 120410416439435) (lf 105012487651336) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868452) (lf 6980100164) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5301985295) (lf 3178833) (lf 7674692301558441803812) (lf 5301985295)) (node (lf 35737416622097) (lf 136349911810076) (lf 1062970465587003460) (lf 35737416622097)) (node (lf 16174948497) (lf 122605479002132) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867109) (lf 6936606350433440595976) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220741) (lf 3187075) (lf 8707709970787567370278) (lf 1220741)) (node (lf 9076653869361651826838) (lf 1117024660258488432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 122606686961702) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 9003074032256896827400) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 13087801408) (lf 103359999082544) (lf 121508719730843)) (node (lf 1581121) (lf 8855401021365870575662) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 134155384815664) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 1098955282677825548) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 6789167512429386874900) (lf 1335429)) (node (lf 778267) (lf 864786790262095907) (lf 120952453791792) (lf 778267)) (node (lf 680003) (lf 8265105220901695832128) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 122607895085112) (lf 7986815079) (lf 7986815079))) (node (node (lf 1187977) (lf 3375413) (lf 765702099828031524) (lf 1187977)) (node (lf 6715398561535624495238) (lf 119856431841296) (lf 909830483788464188) (lf 6715398561535624495238)) (node (lf 61028331806795) (lf 1004423672310235144) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911055) (lf 122609103339594) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509529617) (lf 3244381) (lf 8707755005684329529380) (lf 44533509529617)) (node (lf 1089973376620322978) (lf 9150566931048665137180) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443482261) (lf 1099000914557960212) (lf 16443482261) (lf 16443482261)) (node (lf 16712130791) (lf 8707601867903835865096) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 878301992559493136) (lf 1062942977795948586) (lf 12416458901)) (node (lf 67623924949035) (lf 131953878499386) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 1099000915765919782) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672121417788) (lf 6936723446222775697420) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 1098959680723877908) (lf 1409392645)) (node (lf 1564815) (lf 1135014320964337722) (lf 846774591044419634) (lf 1564815)) (node (lf 12027736550504384708614) (lf 9150566962934502342742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098150) (lf 1004413780195098684) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624369291) (lf 3440961) (lf 936838887815643172) (lf 13624369291)) (node (lf 32438747488267) (lf 8265006115321614434320) (lf 8707800054874742849596) (lf 32438747488267)) (node (lf 8191291231262545068174) (lf 1004400582834143244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 115455701016658) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936836693155233932) (lf 3178857) (lf 8707809048879858073636) (lf 936836693155233932)) (node (lf 7852236857) (lf 16644374648) (lf 7852236857) (lf 7852236857)) (node (lf 1108007568553951430) (lf 122606552907812) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 801715507442368520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 9002902914162754109482) (lf 6107389979)) (node (lf 1548349) (lf 131955757547606) (lf 1548349) (lf 1548349)) (node (lf 106390194929471083827036192) (lf 105014769811498) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872513900345000124) (lf 1098955282677366796) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 828743702276407316) (lf 4764803079)) (node (lf 1843361) (lf 1008926174237950042) (lf 9003074055346641010738) (lf 1843361)) (node (lf 50033081278475) (lf 134155384815679) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 114355585286212) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940485) (lf 3162443) (lf 6936804524210208047140) (lf 9731940485)) (node (lf 61026184060967) (lf 1080956280015552540) (lf 111056580591684) (lf 61026184060967)) (node (lf 14027448465) (lf 122604942589964) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 129755190755432) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 3539313) (lf 1098969576328527910) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1008919577503727694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1004423674189283364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200461496) (lf 9002857859474782650376) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 33537050976269) (lf 138551552704636) (lf 909828284765110320) (lf 33537050976269)) (node (lf 138551351550138) (lf 7600896323561772761134) (lf 138551351550138) (lf 138551351550138)) (node (lf 942115) (lf 122609505796144) (lf 942115) (lf 942115)) (node (lf 2056431) (lf 909804095509397516) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1188959098322862084) (lf 3309863) (lf 1098959680724041748) (lf 1188959098322862084)) (node (lf 125355601207458) (lf 9150287701274697891856) (lf 9002902921859335503928) (lf 125355601207458)) (node (lf 15906513099) (lf 1004400582565707784) (lf 15906513099) (lf 15906513099)) (node (lf 139104396091621) (lf 129757338239044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 3162451) (lf 8707709969688055742500) (lf 13892722831)) (node (lf 1369129474381430800) (lf 9150368772665060474908) (lf 1099008059235991620) (lf 1369129474381430800)) (node (lf 12470512453668972421186) (lf 81370236354580) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028083) (lf 666607514862911496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 3416479) (lf 91265371242534) (lf 5838659603)) (node (lf 8120639543) (lf 102266258800686) (lf 8120639543) (lf 8120639543)) (node (lf 15101305051) (lf 1004403883113906214) (lf 15101305051) (lf 15101305051)) (node (lf 16846250203) (lf 6936642381429482881036) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719763613) (lf 14631329882) (lf 1098981670956531760) (lf 121508719763613)) (node (lf 96718788228421268288241712) (lf 9150593962542034059310) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 105015306387506) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 6789140490831622602772) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 155653) (lf 17249050873) (lf 7748371182666264117268) (lf 155653)) (node (lf 6936696433977169445004) (lf 16107044931) (lf 5906137136) (lf 6936696433977169445004)) (node (lf 141300197728441) (lf 9298023804341949300790) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 1004417078058942514) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454791) (lf 3309867) (lf 1062930883168501780) (lf 92918464454791)) (node (lf 56628540203047) (lf 963862688898400272) (lf 8707800052675719594040) (lf 56628540203047)) (node (lf 15906611409) (lf 105012487815176) (lf 15906611409) (lf 15906611409)) (node (lf 1957999) (lf 108858027212870) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3424599) (lf 945846087204765732) (lf 13892968591)) (node (lf 3959873587) (lf 9297996768450533867548) (lf 1098989367538155594) (lf 3959873587)) (node (lf 14698602707) (lf 936830092729516052) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 666607518621007880) (lf 16712114405) (lf 16712114405))) (node (node (lf 1499287) (lf 3383707) (lf 936839987864404006) (lf 1499287)) (node (lf 136902151184567) (lf 123156980039726) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1004411579695415334) (lf 14832853149) (lf 14832853149)) (node (lf 68727732019293) (lf 9002677717688710758412) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597575) (lf 3260675) (lf 828743699055116308) (lf 1597575)) (node (lf 1319063) (lf 1116999921649516590) (lf 1098999263142838320) (lf 1319063)) (node (lf 178125514752004) (lf 9150666030031676768320) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911047) (lf 105015709204536) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812045835) (lf 3424567) (lf 7748398213060121411620) (lf 1812045835)) (node (lf 101716168335525) (lf 6715398548333900709904) (lf 103361072889916) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 1099000913752653832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 945870277333106768) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849072136) (lf 3440993) (lf 8117477209723059650596) (lf 82209907429036952849072136)) (node (lf 3825623077) (lf 9298239962830412316700) (lf 3825623077) (lf 3825623077)) (node (lf 134155184259220) (lf 105014366699556) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577781975) (lf 9002758780282980319240) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165808402580) (lf 1116999919636250640) (lf 7748461266753439596586) (lf 101165808402580)) (node (lf 103916399648939) (lf 119859653066816) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 860290894329774122) (lf 778327) (lf 778327)) (node (lf 139105067180221) (lf 8707628891700623392780) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 7748434233061047418900) (lf 4630814725)) (node (lf 4362346525) (lf 1080977167783411747) (lf 97862441009202) (lf 4362346525)) (node (lf 14430036103) (lf 9298167939321234718810) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 105015977771068) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3178821) (lf 1062939679261065252) (lf 15944059559941)) (node (lf 102816082649227) (lf 9150512881256066826256) (lf 103361073053756) (lf 102816082649227)) (node (lf 62128917192783) (lf 105012756250636) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990160) (lf 1099000918718709842) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3422724115) (lf 3342697) (lf 990882084955062308) (lf 3422724115)) (node (lf 7852236837) (lf 864791195288076342) (lf 7852236837) (lf 7852236837)) (node (lf 66526963769431) (lf 1004413778584485924) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 828737104132898824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627475) (lf 1376291) (lf 828760191729549360) (lf 12550627475)) (node (lf 8389107771) (lf 136354072559706) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564843680) (lf 105015306240048) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007735) (lf 9002812825677532119052) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 7674692292762348781588) (lf 10134560903)) (node (lf 319523) (lf 1080987068958376032) (lf 9002857885863061717048) (lf 319523)) (node (lf 14698537163) (lf 1004384089891045384) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 6376063044) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973579) (lf 3342667) (lf 828752497295687716) (lf 1140973579)) (node (lf 131403384971431) (lf 102265050841116) (lf 1062963868517138500) (lf 131403384971431)) (node (lf 132505178595473) (lf 1099000914021089292) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 134155384815720) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329107) (lf 3252619) (lf 828753596807315494) (lf 1946329107)) (node (lf 101717107859607) (lf 1117010366607327318) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 1062939679261450276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 8707773004689676255240) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 13087719478) (lf 101162049536048) (lf 85837127663781805736280076)) (node (lf 516155) (lf 8265006131814288850990) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 6980100144) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 9002902897670079692812) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155655) (lf 17249018097) (lf 9002749779680795328532) (lf 155655)) (node (lf 8117414155484147122316) (lf 16643981379) (lf 134148203774000) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 9150449853951027707962) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778560549) (lf 97863514972210) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907717) (lf 3457327) (lf 6936723459416915230756) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 1134999474738790416) (lf 101162049798200) (lf 88859811120685952352403462)) (node (lf 129757137731786) (lf 1004411577682149384) (lf 129757137731786) (lf 129757137731786)) (node (lf 7449731119) (lf 1062972120894373958) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854093) (lf 3227993) (lf 1062939679261229092) (lf 26939175854093)) (node (lf 7718002739) (lf 8265069172313467502620) (lf 1098992666073170000) (lf 7718002739)) (node (lf 14698569875) (lf 122605479329812) (lf 14698569875) (lf 14698569875)) (node (lf 8121147507) (lf 6567779555349635563528) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 3506559) (lf 8707854085975643488294) (lf 12282159239)) (node (lf 12953526441) (lf 105565330604086) (lf 12953526441) (lf 12953526441)) (node (lf 16980386013) (lf 122606687289382) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366109) (lf 7305649320498383061004) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3326211) (lf 909808493555744788) (lf 1597587)) (node (lf 1269911) (lf 1080971125167358006) (lf 6936804531906789441586) (lf 1269911)) (node (lf 1630279) (lf 8265123242996786741326) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 122607895380024) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3391803) (lf 8707628904894762926116) (lf 9597722763)) (node (lf 828755251310133384) (lf 9150368766067990708240) (lf 7748524327043827548220) (lf 828755251310133384)) (node (lf 131405666967751) (lf 1004392886252634124) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 1004423677142073424) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 3539297) (lf 936838888352776228) (lf 88520417976457)) (node (lf 4094058517) (lf 12483625018) (lf 4094058517) (lf 4094058517)) (node (lf 65426915254355) (lf 1004400584444756004) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 828737101985349640) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 10940022812) (lf 846770195413827626) (lf 1269787)) (node (lf 138001394393259) (lf 138551351017536) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 122606955561002) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 76970377740300) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000375941) (lf 3391763) (lf 6936804515414115024916) (lf 10000375941)) (node (lf 6510092321) (lf 981902379597906006) (lf 9002902918560800620594) (lf 6510092321)) (node (lf 13960265864) (lf 9298276029010826690656) (lf 13960265864) (lf 13960265864)) (node (lf 7181262891) (lf 108864469516356) (lf 7181262891) (lf 7181262891))) (node (node (lf 1206980094371930122) (lf 3293509) (lf 7305712384087305895972) (lf 1206980094371930122)) (node (lf 1053944579064422562) (lf 8855446040869469945872) (lf 8707854098070271393852) (lf 1053944579064422562)) (node (lf 1513271053890756686) (lf 1004413776973873164) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 129749620613208) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 3309933) (lf 9003074047650059616292) (lf 5570453523)) (node (lf 11363716799950966112292) (lf 1080966176425508922) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 189124053827673) (lf 945860936114782244) (lf 189124053827673) (lf 189124053827673)) (node (lf 136905775554745) (lf 846751501300236296) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 107214598897718) (lf 97862440861744) (lf 14698373275)) (node (lf 68723839311901) (lf 138553498501216) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 105015977410608) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 828739304229896204) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 9002857866071852417044) (lf 13355835527)) (node (lf 1368227) (lf 1117024657037197379) (lf 101160975892536) (lf 1368227)) (node (lf 14698504331) (lf 860278797419986952) (lf 14698504331) (lf 14698504331)) (node (lf 1639371844329750628) (lf 122610311200836) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5301723147) (lf 3457359) (lf 846766894463025188) (lf 5301723147)) (node (lf 1071961176664260774) (lf 119857237147676) (lf 6980042820) (lf 1071961176664260774)) (node (lf 15101206673) (lf 1004393986301149204) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 6051162634893771505672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 3449251) (lf 7674692302657953431590) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1080987067146436704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 1099000915631702052) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 9003001974662858768392) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 12885426211) (lf 891816085010481200) (lf 103914386186389)) (node (lf 1564859) (lf 8043708253324154880046) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 129757338239024) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 76972793987084) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1106053) (lf 17248952513) (lf 747678906567671828) (lf 1106053)) (node (lf 270351) (lf 16913031292) (lf 114356189265968) (lf 270351)) (node (lf 565315) (lf 9298140900131284402234) (lf 565315) (lf 565315)) (node (lf 134156258156708) (lf 1099000916571226162) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 1122437) (lf 3244337) (lf 8117315080136474017828) (lf 1122437)) (node (lf 100616656707719) (lf 105562780467216) (lf 1098979471933636664) (lf 100616656707719)) (node (lf 129757137731724) (lf 1004418174752014344) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175194287) (lf 1004418179181199434) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 3391835) (lf 891802892078989348) (lf 44531361882121)) (node (lf 133603213631667) (lf 9150548916650155622428) (lf 1099008059235991640) (lf 133603213631667)) (node (lf 16443482323) (lf 122605479460884) (lf 16443482323) (lf 16443482323)) (node (lf 7986798647) (lf 7674584199774221926408) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416376981) (lf 10939924496) (lf 828755793683021866) (lf 12416376981)) (node (lf 1116998273120780456) (lf 105565599039546) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103322218653) (lf 1062954526560845862) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 738667311682322444) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 990873288056373268) (lf 1409359877)) (node (lf 1237135) (lf 1116994970222805027) (lf 828760193877082162) (lf 1237135)) (node (lf 12027736550504854511682) (lf 9150666037728258162766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 122608163520572) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476787339) (lf 3350935) (lf 90164517273636) (lf 11476787339)) (node (lf 101166412513416) (lf 9150404794865009737744) (lf 909830485801779260) (lf 101166412513416)) (node (lf 131405532717199) (lf 1004396184787566604) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129454063665) (lf 1098992666073096272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 720655664502898824) (lf 3260771) (lf 9002947946860493013028) (lf 720655664502898824)) (node (lf 7852154901) (lf 14631108698) (lf 7852154901) (lf 7852154901)) (node (lf 103367511432038939215052822) (lf 1004406082002976804) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926621122649) (lf 1062924286098276360) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6107144219) (lf 963877533110681628) (lf 93464394498090) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 136353267253326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010280529) (lf 1004418177033715754) (lf 70925010280529) (lf 70925010280529)) (node (lf 139104127525053) (lf 990868890009862156) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1105927) (lf 3375389) (lf 7674674278363839266836) (lf 1105927)) (node (lf 15100813469) (lf 1117010363385823267) (lf 1098976173398622258) (lf 15100813469)) (node (lf 1704072) (lf 122606687084582) (lf 1704072) (lf 1704072)) (node (lf 15906726059) (lf 111057050353732) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 3227975) (lf 801730900605157412) (lf 9731940491)) (node (lf 1433647) (lf 963862689703706652) (lf 9003074060844199149628) (lf 1433647)) (node (lf 1712335) (lf 1004423672578670604) (lf 1712335) (lf 1712335)) (node (lf 8255332435) (lf 122610311299164) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013707411) (lf 3457393) (lf 91264028901414) (lf 12013707411)) (node (lf 31339772698647) (lf 1080969474960392256) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 90166329540644) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315284664) (lf 8117414143935113560072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025421) (lf 123158389915744) (lf 1098976173398310960) (lf 33537051025421)) (node (lf 139100906021021) (lf 7084369475098456277038) (lf 139100906021021) (lf 139100906021021)) (node (lf 876611) (lf 14965833776) (lf 876611) (lf 876611)) (node (lf 2105567) (lf 7748479264659274694668) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 81369766592532) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 1135043458626453624) (lf 1098979471933341752) (lf 1315106069256880132)) (node (lf 129206509461643) (lf 122604673695752) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104396091627) (lf 14966128708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956875) (lf 3211601) (lf 846766895805202468) (lf 9731956875)) (node (lf 62126769446959) (lf 138548935098396) (lf 1098999263142838340) (lf 62126769446959)) (node (lf 1728595) (lf 1004400583371014164) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 630578719186059272) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537312389) (lf 3219847) (lf 9002857875967457067046) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 1135039058768003184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846489067610) (lf 860285396503117862) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 6051198665889813790732) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 13826023502) (lf 990895278289027120) (lf 88521223348365)) (node (lf 35738222010417) (lf 8855419035764380090414) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 1004403883919212594) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 9003074034455920082956) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 6936741465019331723284) (lf 1597573)) (node (lf 188431) (lf 864786790463569966) (lf 6980042800) (lf 188431)) (node (lf 1630403) (lf 8855401031261475225664) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 891817741928415288) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342585993) (lf 3391797) (lf 6936741473815424745508) (lf 11342585993)) (node (lf 8486322024707362447522) (lf 123154966773776) (lf 936852081955340348) (lf 8486322024707362447522)) (node (lf 44535523139599) (lf 105012488110088) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 1062960569982378058) (lf 16040911023) (lf 16040911023))) (node (node (lf 82208726765350394861289480) (lf 3277149) (lf 9002902910864219226148) (lf 82208726765350394861289480)) (node (lf 1089971177395601554) (lf 9298140883638609985564) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16376365266) (lf 860278799299035172) (lf 16376365266) (lf 16376365266)) (node (lf 16712130775) (lf 9002749773083725561864) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416360585) (lf 927848735286345744) (lf 1098971775351783466) (lf 12416360585)) (node (lf 67623924883483) (lf 136351925076026) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353181) (lf 122606955397162) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792886373586534460) (lf 747674508521160716) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 6789203541226405904404) (lf 2483134469)) (node (lf 1826959) (lf 1008911876090257472) (lf 7674692309255023198258) (lf 1826959)) (node (lf 14430101703) (lf 9298140915524447191126) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098148) (lf 936852082962071612) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 13624500363) (lf 3473729) (lf 945846087204601892) (lf 13624500363)) (node (lf 10994736881380318601250) (lf 8855301925681393827856) (lf 945859282820808764) (lf 10994736881380318601250)) (node (lf 8781650092566125297806) (lf 860288693293219852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 122609640210514) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936836693155233928) (lf 3211625) (lf 9002956954059747770404) (lf 936836693155233928)) (node (lf 3825508373) (lf 16912810108) (lf 3825508373) (lf 3825508373)) (node (lf 999917328870719638) (lf 891817740586237988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024345) (lf 8707664918298619166728) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537361555) (lf 1116978477548199964) (lf 8707800044979138199594) (lf 10537361555)) (node (lf 4362575931) (lf 136353804124246) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564942032) (lf 122606955855914) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513899808129212) (lf 6789203536828359393292) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 8707691946493453205524) (lf 4764852231)) (node (lf 12953329809) (lf 1008926176385433690) (lf 846777889579302968) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 860264503768612872) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 122609505796164) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537279629) (lf 3195211) (lf 828752495953510436) (lf 10537279629)) (node (lf 91277957943850287122169894) (lf 1116985077034582044) (lf 111057654333508) (lf 91277957943850287122169894)) (node (lf 15101206735) (lf 1062954524816015372) (lf 15101206735) (lf 15101206735)) (node (lf 16846332147) (lf 129749620686943) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 3424627) (lf 6789203551122010554406) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1080977171541786702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 105014367158308) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 936823494653018120) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 11677319203) (lf 936849882931986480) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 9150422825756193669166) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 122609640030256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 936825693676273676) (lf 2056415) (lf 2056415)))) (node (node (node (lf 145136138895364) (lf 3326247) (lf 7453376399873705295892) (lf 145136138895364)) (node (lf 1026913085091496068) (lf 11275468816) (lf 7748542339243313807416) (lf 1026913085091496068)) (node (lf 14027415693) (lf 860288693024784392) (lf 14027415693) (lf 14027415693)) (node (lf 16175177957) (lf 134153237332036) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 3195219) (lf 9002857874867945439268) (lf 11745222795)) (node (lf 1369155863667154990) (lf 9150404801462079504412) (lf 9002920943954426413126) (lf 1369155863667154990)) (node (lf 12470404365078690807826) (lf 122605479165972) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114419) (lf 6567707497755597504520) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691175943) (lf 3441021) (lf 91266444984358) (lf 3691175943)) (node (lf 66524816023607) (lf 105564793733166) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 860290894061338662) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 666609715228344332) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 15033720928) (lf 108856349327408) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 9298167915131978907694) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 97862910771250) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 6936714443421567451156) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 286725) (lf 17249050865) (lf 738671708655091732) (lf 286725)) (node (lf 8117288054694580748428) (lf 16107724912) (lf 120952453627952) (lf 8117288054694580748428)) (node (lf 141300197728417) (lf 9150566945342316298294) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315693605) (lf 122607492595762) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731907719) (lf 3326251) (lf 1098959680724336660) (lf 9731907719)) (node (lf 10847144912193109418018) (lf 1008898685172187152) (lf 9002947957855609290808) (lf 10847144912193109418018)) (node (lf 14832771213) (lf 74773166587912) (lf 14832771213) (lf 14832771213)) (node (lf 7584211047) (lf 122608834773062) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 3539287) (lf 90165859614756) (lf 7600842263877932630150)) (node (lf 3691405331) (lf 8043645193033766928412) (lf 114356189331536) (lf 3691405331)) (node (lf 16309215443) (lf 1004417076045676564) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 8707529810309797806088) (lf 16980549861) (lf 16980549861))) (node (node (lf 1761431) (lf 3408255) (lf 8707800042780114944038) (lf 1761431)) (node (lf 12416639145) (lf 131953073193006) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 1004413778718703654) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558125) (lf 738667307924226060) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204363) (lf 3285391) (lf 846758097833033748) (lf 1204363)) (node (lf 1319055) (lf 963877534855512118) (lf 129749620686896) (lf 1319055)) (node (lf 1459221259480481796) (lf 8043744299713359953998) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 122607895248952) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3506487) (lf 765702102512386084) (lf 2885787659)) (node (lf 92919941079177) (lf 7895990169053459496976) (lf 1062952873400762428) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 860268902083624972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946225) (lf 1004418179583852624) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82209907429036952849055752) (lf 3473761) (lf 909817291662245924) (lf 82209907429036952849055752)) (node (lf 3825623061) (lf 9298275991627431346204) (lf 3825623061) (lf 3825623061)) (node (lf 16376365204) (lf 122606552743972) (lf 16376365204) (lf 16376365204)) (node (lf 16577781943) (lf 765686708007419912) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165137297544) (lf 1135014318145765392) (lf 828755795830571050) (lf 101165137297544)) (node (lf 103916399648923) (lf 123158187999296) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 1004406082405629994) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 801717702841729036) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 801722104512135188) (lf 9463472261)) (node (lf 6509830173) (lf 1080977173353726030) (lf 97863514751026) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 9150666044325327929434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 122608163815484) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887580933094851559428) (lf 3195205) (lf 1098968476816900132) (lf 9887580933094851559428)) (node (lf 129205167055019) (lf 8855401004873196158992) (lf 1062952873400926268) (lf 129205167055019)) (node (lf 53331750412305) (lf 76972189843468) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837136) (lf 122610311200856) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570207763) (lf 3178861) (lf 8707854084876131860516) (lf 5570207763)) (node (lf 7852236821) (lf 1008906383364194358) (lf 7852236821) (lf 7852236821)) (node (lf 1549304248956297302) (lf 936853736860024868) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643491687329514818043960) (lf 828737105206640648) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111123) (lf 1376419) (lf 846774590507466800) (lf 14698111123)) (node (lf 68723570860061) (lf 138553095848026) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 122607492284464) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 7305739392490930634764) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 846758099712180244) (lf 11208302727)) (node (lf 352291) (lf 1117015865977405536) (lf 891813885987291192) (lf 352291)) (node (lf 15772278987) (lf 860277697908342792) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 14965997636) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154255887) (lf 3359055) (lf 828752498369429540) (lf 3154255887)) (node (lf 131403384971407) (lf 105563585773596) (lf 1098992666072973380) (lf 131403384971407)) (node (lf 1843409) (lf 860277698713649172) (lf 1843409) (lf 1843409)) (node (lf 16846315731) (lf 1099008064269221996) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243008891726479364) (lf 3375481) (lf 8707691956389057855526) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 1135024765116842070) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1062972118612672548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 936823496263729160) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663780156267462668) (lf 12482723875) (lf 1062950674377408560) (lf 85837127663780156267462668)) (node (lf 516151) (lf 8855301942174068244526) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 14966128688) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 936825694213242892) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155659) (lf 17249018081) (lf 747678905225494548) (lf 155659)) (node (lf 8117414157133615890572) (lf 16644595832) (lf 945864778902454320) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 9298023806540972556346) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 122607492726834) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 3506479) (lf 747687702660694052) (lf 92918464454789)) (node (lf 100617059377319) (lf 95667175669776) (lf 1062950674377670712) (lf 100617059377319)) (node (lf 120960239353996) (lf 1004413776705437704) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194347) (lf 1098987168514957382) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398543) (lf 3277145) (lf 1098968476817063972) (lf 44533509398543)) (node (lf 63225878470707) (lf 9150512887853136592924) (lf 9003074071839315427408) (lf 63225878470707)) (node (lf 120410953375891) (lf 1004423673115541524) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 6789140484234552836104) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 3539327) (lf 9003001991155533185062) (lf 14429642887)) (node (lf 136902151184553) (lf 123157516910646) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101304989) (lf 1004423674323501094) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366077) (lf 7674584201973245181964) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 936830091722620948) (lf 7158066364012550996100)) (node (lf 1269903) (lf 1116999922186387510) (lf 828760192534904882) (lf 1269903)) (node (lf 56630687948871) (lf 9150566958536455831630) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1062972119954849848) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3440955) (lf 801730896981262372) (lf 10403029131)) (node (lf 101166412513444) (lf 7084369458605781860368) (lf 8707755018878469062716) (lf 101166412513444)) (node (lf 131405666967695) (lf 860278797688422412) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695729) (lf 114356189388880) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697043081) (lf 3162467) (lf 8117504231320823922724) (lf 114908697043081)) (node (lf 7852236851) (lf 12886278208) (lf 7852236851) (lf 7852236851)) (node (lf 48934106587159) (lf 860288694903832612) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 846751500763267080) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1946378259) (lf 13087506460) (lf 9002857878166480322602) (lf 1946378259)) (node (lf 138001394393243) (lf 117661569302606) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827023) (lf 1004411579963850794) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 936825693676109836) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 828743699860488212) (lf 11074117765)) (node (lf 1319069) (lf 1008923975214694486) (lf 9002920932959310135346) (lf 1319069)) (node (lf 13960265864) (lf 9298276037806919712880) (lf 13960265864) (lf 13960265864)) (node (lf 16040960235) (lf 108858027065412) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094170578948) (lf 3342661) (lf 7674647265562168016932) (lf 1206980094170578948)) (node (lf 1053937981793255562) (lf 9150593946049359642640) (lf 9003002003250161090620) (lf 1053937981793255562)) (node (lf 1513262256791076880) (lf 1004418175020449804) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7852679251) (lf 129757338239064) (lf 7852679251) (lf 7852679251))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 765703200681836582) (lf 82814444134824463330082835)) (node (lf 11363716799950966112276) (lf 1116994973444538426) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1794139) (lf 945846088077295652) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 7453331357280361742344) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 107215269986368) (lf 990889780730806320) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 136355548954736) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 122608163455024) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 846753700323491852) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 891794094777991188) (lf 11208417415)) (node (lf 1400995) (lf 1117024662070427760) (lf 990893079265837112) (lf 1400995)) (node (lf 15772246155) (lf 1004393985495842824) (lf 15772246155) (lf 15772246155)) (node (lf 1639378441600868458) (lf 6979878975) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 3154239495) (lf 3490127) (lf 7305757420083579682852) (lf 3154239495)) (node (lf 1071961176664260750) (lf 123155772080156) (lf 134148203937860) (lf 1071961176664260750)) (node (lf 16174948497) (lf 1004396185324437524) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 6272523563778688778248) (lf 2007157) (lf 2007157))) (node (node (lf 10537312389) (lf 3506553) (lf 8117414160427787976742) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 1117015864165466208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 1004396186532397094) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1062924286098735112) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 12886237248) (lf 936852081955274800) (lf 103914386186381)) (node (lf 1564855) (lf 8855364992568851546158) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 134153237332016) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 990868890815528972) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 8707610881700160389140) (lf 1138821)) (node (lf 221207) (lf 837765192095219747) (lf 1062963868517138480) (lf 221207)) (node (lf 581699) (lf 9298167921729048674362) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1004406083345154104) (lf 1892455) (lf 1892455))) (node (node (lf 11342520453) (lf 3309873) (lf 747687705076613156) (lf 11342520453)) (node (lf 127005875314855) (lf 113259361976336) (lf 9003074058645175894072) (lf 127005875314855)) (node (lf 1695823) (lf 74773166751752) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 122609103208522) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398541) (lf 3490139) (lf 8117459195324550135844) (lf 44533509398541)) (node (lf 133603213598867) (lf 9298122869240100470812) (lf 1098999263142936668) (lf 133603213598867)) (node (lf 14832787605) (lf 1062972117538930708) (lf 14832787605) (lf 14832787605)) (node (lf 7986667575) (lf 8117306057544056471560) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376969) (lf 13087408144) (lf 93463052156970) (lf 12416376969)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (node (lf 2072797) (lf 1062972118746890278) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658419772) (lf 8707601870102859120652) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 81370840170516) (lf 2483101701)) (node (lf 1564823) (lf 1116994970222878778) (lf 828760194950823986) (lf 1564823)) (node (lf 12027664488512300269574) (lf 8265123247394833252438) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621357445551800420) (lf 891816085010505788) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624270987) (lf 3375425) (lf 891802890870849572) (lf 13624270987)) (node (lf 101166412497032) (lf 9150422809263519252496) (lf 7748569363040101335100) (lf 101166412497032)) (node (lf 131405532684431) (lf 105012756086796) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184976) (lf 122609640079442) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7674566190327676371080) (lf 3309923) (lf 945846087607533604) (lf 7674566190327676371080)) (node (lf 4094107685) (lf 15033761888) (lf 4094107685) (lf 4094107685)) (node (lf 135804116164807) (lf 105014366863396) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 1098953083654111240) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644179) (lf 981891931620196380) (lf 93465468239914) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 138552290541646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537184) (lf 122606955724842) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131228) (lf 76972793659404) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 7748461254658811691028) (lf 1543577607)) (node (lf 1319057) (lf 1117010368419266646) (lf 1062947375842918450) (lf 1319057)) (node (lf 1663051) (lf 14965792816) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 122609103093828) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3260743) (lf 8707664933691781955620) (lf 10537246859)) (node (lf 26941189349415) (lf 981877088213221404) (lf 1098987168514752580) (lf 26941189349415)) (node (lf 15101206735) (lf 105012756545548) (lf 15101206735) (lf 15101206735)) (node (lf 7718199347) (lf 1062972122370768988) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 3482023) (lf 936839987327270950) (lf 14161191059)) (node (lf 65424767508519) (lf 1116998271979421760) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072629275) (lf 122606553071652) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905708437688) (lf 846751503716155400) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888187405) (lf 131952670957680) (lf 846777889042399280) (lf 18143888187405)) (node (lf 139101174472861) (lf 8855256906177794457646) (lf 139101174472861) (lf 139101174472861)) (node (lf 876579) (lf 122608834625584) (lf 876579) (lf 876579)) (node (lf 2105535) (lf 846753702739410956) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1122313) (lf 3211559) (lf 81370840334356) (lf 1122313)) (node (lf 125905424130181) (lf 85771570872336) (lf 7453376419664914595896) (lf 125905424130181)) (node (lf 8634058124478159274122) (lf 860285394489851912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 129755190755396) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 3244369) (lf 8117414159328276348964) (lf 9731956871)) (node (lf 62125695688721) (lf 7600842270470639566876) (lf 129749620686916) (lf 62125695688721)) (node (lf 63228026216531) (lf 1004406080929234964) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389566565) (lf 8707493781512778776584) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 3375485) (lf 909818389160558630) (lf 1237015)) (node (lf 1515577) (lf 1135043456814514296) (lf 1515577) (lf 1515577)) (node (lf 1567305453124927516) (lf 1004400584578973734) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 666609713886167052) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 14362894422) (lf 103361072824368) (lf 103914654638229)) (node (lf 70922862534705) (lf 9150566940944269787182) (lf 70922862534705) (lf 70922862534705)) (node (lf 8929278100447367282850) (lf 860290894866645042) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 738671705970737172) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 7305676346494193844244) (lf 1138823)) (node (lf 778263) (lf 927848737299611694) (lf 129749620555824) (lf 778263)) (node (lf 1663171) (lf 8265123235300205346880) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1004411580903374904) (lf 7047274535) (lf 7047274535))) (node (node (lf 1384585) (lf 3424565) (lf 765702101170208804) (lf 1384585)) (node (lf 8486285992611741450374) (lf 131951059927056) (lf 945859281344299068) (lf 8486285992611741450374)) (node (lf 61028197556295) (lf 122604674154504) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 1062972121162809418) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907356971112272592904) (lf 3318163) (lf 7674755351953225105444) (lf 82209907356971112272592904)) (node (lf 1089973376418857106) (lf 9150593952646429409308) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14765670548) (lf 1004393987374891044) (lf 14765670548) (lf 14765670548)) (node (lf 16712130743) (lf 747672308155727880) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458889) (lf 963877532305375248) (lf 801734196724121642) (lf 12416458889)) (node (lf 94905178124558541550665770) (lf 138550948364346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1004400584847409194) (lf 1826911) (lf 1826911)) (node (lf 139105067245805) (lf 8707610877302113878028) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 6936777493816350752788) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 963883583041880142) (lf 8117414167024857743410) (lf 8191210140627507527822)) (node (lf 15503843527) (lf 9150593984532266614870) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 1004418178241675324) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 90165859450916) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 9150449830861283524624) (lf 8707809062073997606972) (lf 10994736874783047434250)) (node (lf 8781650092566125265038) (lf 1004403881369075724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 1062972121699680338) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155217544) (lf 3228009) (lf 990882084149723172) (lf 936836693155217544)) (node (lf 7852204069) (lf 864786797241565230) (lf 7852204069) (lf 7852204069)) (node (lf 1108007568553951382) (lf 891802892548751396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 9002812823478508863496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 1116978477548462108) (lf 9002956957358282653738) (lf 10537361547)) (node (lf 35738222026781) (lf 138552827412566) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714698912) (lf 1062954526829281322) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9335178535360133824700) (lf 6936777489418304241676) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 9002839851673342902292) (lf 4764917767)) (node (lf 15100813457) (lf 1080983770423492698) (lf 846777890921480248) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 1004379691844468744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 115455096930372) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246853) (lf 3244363) (lf 7305739405685070168100) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 1134999475544096796) (lf 1062960569982206020) (lf 91277957943850287122169870)) (node (lf 16174948559) (lf 1062972117002059788) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 129757338239080) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 3195253) (lf 8707664934791293583398) (lf 14161436819)) (node (lf 101717107957927) (lf 1117005968560816206) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 90166933577764) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 74773770567688) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569877) (lf 11678277678) (lf 945857082320945200) (lf 51131384569877)) (node (lf 138551150198940) (lf 7600923345159537033262) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892581) (lf 6376063024) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 76971720081420) (lf 2056383) (lf 2056383)))) (node (node (node (lf 145136608681990) (lf 3162411) (lf 7748542319452104507412) (lf 145136608681990)) (node (lf 1026913085091496068) (lf 783718703803252752) (lf 909828285704781880) (lf 1026913085091496068)) (node (lf 15906611403) (lf 1004403881100640264) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 134148203995204) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706443) (lf 3227987) (lf 891802890871013412) (lf 13892706443)) (node (lf 1369155862660497424) (lf 7084387479601361141788) (lf 9002956972751445442630) (lf 1369155862660497424)) (node (lf 12470512451469747699730) (lf 891794096455729172) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549875) (lf 6789068426640514777096) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838921751) (lf 3506557) (lf 1062940778772856870) (lf 5838921751)) (node (lf 8120705081) (lf 113261375242286) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 1004406082137194534) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 7305577262904345001996) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 15033983072) (lf 111055641018416) (lf 121506572181645)) (node (lf 96718788228421268288176160) (lf 9150666020136072118318) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258181) (lf 122607492431922) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 738671707312914452) (lf 8657969249) (lf 8657969249)))))))
set_option maxRecDepth 524288 in
private def p37237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17642e985cf010e028401385f90bce178c9a993d30c2a231440e887f2776469c9ecc2c1072e0c7a9ddc03f277549e693c9353251d4f5e9e993d5919a20ac9c2c871265d4d4e2fc926d27a6233441588710c2243949c2932ea4f3021c2fc926d082a4f4c46288c9103a208c4979353129649fc05e91a704ce191c2ee866d0c3a1ab493c844925014f4e20a8422a6a74d4c322808724da105401393af252217e4497844924f218742ee93d527a64dac92f53d384ce09a48d393a724694d4e94085f90d5a021c9e990e524da105400b85e726a6108a9eac4150bf2252c41188c908454f4e33193af27a309cc30a53cf8bba4f364a38973125d4f2e357866ca78f1b3c368928902be48d29d0c6ad025319143364087825243949d79291010e01241a49058810f04a48728087275e4a442f385e5005e0d24199905902aa48d2094c1291f964e849e3442b882a10aa9e4c6470cd94f1e936803f082a012c2fc85e708564d4e9a988c6a74318449d0928ea78b09640d241298c224a3c094925f2742184494793af25221e3c337804b0bf2179c9a98948a6b71abc31b41299c4e389402580870bce1794017812920b249b420a8611251e4ebc94885f92732478446386af26a7208449e8279054e18dc30f9164825304b40fe815102520382043c5e70bca00540108087270a4a3c9ad925f26a649b401f80431f9641640fe80e1010a09e29a9c087270a4a3c9ad925f0bce17847128e2721ca00f47e59353234e4f141685353810e019c8b29385251e099403492790c3a01548f082d726a64db29c2c611278d4d6e2fc93af25220154033916500d249e430e8021010e4e148d386470f1e4f2440e935aa793191c00182650bce178c43a887f05160b041978351072e0c8491a5385810e4e149e3d0e5008a49b29c2c08700ca018c00a93af2522179c2f08e251c4e1844936928f007e010c7e59059059e0b549c280e103d607d411f538582124e148f053c580ca018c00a812d27870eac11f4087810e469c033916524da01a493c861d082e01542fc8427118a207443a82650bce178416782d505114eee2fc8427118a20744978611251e17749e086d10f1e48d49d3925e84eb4d3c4a34087a77649b413a90e50c224a3c323806924f2105c9d792910bf2021c92f878f2783109c33893bf91924ef64b2894a810f4eec033916524da09d48728611251e191c034927904ca105c2fc80871f96029c21388c5103a21fc9de82be810f019403180151c4a389c096823f03de021c070412d83f204b4070427580ce459413285f904e94eee0349279277649b29dec2d723c14eee438882b119a105c9dcc5f908514ebe2fc861321ca49b420a8045275e184c872926d008a17e499753a5a74a21fa9dbc497095249e430e805b08714ed6160887f103a4ece462842aa76317e49d7c8711056233421553ab8cc60c0c13485f90bce17942ef8e250dde1b4430a85dd0c3a187c93c916500e6111c9d582a1275b1ca40c88370a7570a9c7a291e12753044c06553a78bce178c1d2831e91b7236c9d2c97311894e8e7a2811323c14e8635791e0a73f236c4b98868a73b00fc133860d04e94e6e0cc8193047d4e66304804308554e5e39481910a7d21464a88850a72b077406846c78d261b1a9c9c227044a0bc43f08372a7231a54178538f8ee615929c6c0b101c119ce2d485c48cdf19cc2e4866ea717066c365c195047d1b1636287d30d954e263228670a2e7498c1529172a70f17dc35086dd0fd94e1635785fb0f1e0bfc44988951042208c4a4893f02a719ac2e6863682a3054c0a8823ea70709ac1528278a70318e49b9d37310e94dfe34f84bc8f830fc417747bf8f7e1f3c3e0533584e24cd29aec00900064d729bec5af097921f630992f8905f20bc43e48d9923e23629abd35710fd4dee4c28952a6f325cc46d5377903a23429bac0070002187c144537392e624ea9b8c97310fd4dbe46988dca6db001c0018647057d4dae3c78670a6d3061c11f49018c8e19148d84827904e24029b3c0090002187421c53658c724d8e410893ca6c318e42e786f891a72084469535f8e6e3eea9aec64508c14d6e4a38670a6b300cc7c5535792e6251a9aac6710cda1fcc35d535391020a2243bc97510ed4d4630892f685d70fc417548e39056238a440c87712ea22029a7c97310e9220e4b28882a69b09ac140534b8c3e18e29a4c927108f255c423534784a203641035345831a0624017534383060604017440f87d6103a9a0c0e705e6049299fc07305414cf62d584d908ca12f299dc3d104a6103a5a5c8ab130a25da1ffc3e307fd023e0aa831c810b0214047802e968b2d141bf837916952d165ab837b16894ce626a8446a66f1ad43599292a66b0554370831ca6670894116820aa663089c117820aa65f098c13a532b84da17ac18a82a2a64f4cac993932f21fa0c94921532ba6560cec191833721b14ca6994833b066e431a997c329067e432a996d0b30666471a993d32726574cac197834521914cae875832b24714ca6858834523d14c9e86d922d06664992992d3250d661ab48fb5325a3f21ad496853238fae1f54990c06b00de08fa98fc2f505f22ab298ec7d50f9e07342b24f75870e06140d34425882a1092775d31d1dd600cc01b8f749dd74c7477c803d1dd54c7601a803b00823bb298dc24d07f9) (ReplayFast.packedGroup 6 0xfac20445c18b52170299ec693267915a62d585688acb16ac2b245638b56158a2b3c5ab0acd16fe2d485be8b7b16a42de45c38b52170aa3fc41d28fd51e61c59478a86b09bca1a54a38c2609fa9ffc25327fd4e5e2d69396906709c441953ad87de4eb2a50c5a90b165152a4fc13d00d64eda177c29b0542189c177549da67e1142a4dc17103455266863878d2181525e275813890c7218c110429f8bbe234414f415182ae0544a0d93e6a92b010c21554938bd61c22452c96d11495246035823ea91f1a54361548d84ae04f2a45c1c10409258e4668962a913094c207548784b2103aa42c06b28fa4edaa41c6750cf617da468c06711a152063f682e9047d51fe039862d088d51f608080fd005d51ee2f68025276d51e61f7871f030a0dc2a3bc5a1100616daa3ac58d0b813ed681a91f503b63ed2a39c18728b951c612283bf28df06cc0f1546d848e24b40f1885f9186217aa35ca7d05f22ce2a34c2c7076516ee2d085baa8cf1a4434785f6a8cb0fbc0c2836ca8c724944b5c96d12d551863e887d90f6d517e2108522a8af515c579545d8b5a1c942218540a8b716b499f944b0e4a1502a2cc25b0349515e5d583bf17390ed61f683b4a8ab096c2e054538c8e029c2ee82bf1272221e45a8886a88f511ca28c24f045a0822a27d449289551363e9864f0f79512e03382a0a89318ac31387eca88f093c0d0544585ee2fa2a21c775076951063238267105524f6403893ca87f202c206543d8c3a016c31c807d2877250c41bc91f106d4dee12b81a891134dec444543981ce0b821dbc3ed076d50de1f68775076d50d632f80bd05a150ce3f886f50f310bc61f882f0a8630fac1298408850309ac3098280a85f17fc31c542d85da50ae34e86990bed50a6295854a8b8b099c05382c089e313c440985c4a84f115422884ad088d509622a933908a1104640b8410885317fc214542384d60a941b882a2a8434dc441d541f8fb21f3c3ac541d8fe61e62a0dc1870a7d109e01f8426a833088c11681a2a82f099c05582c0a81b09aca0654158dbe147a9dac6050c8e105413380a7007e4ed2466c91f1199504e111822d035150463098708a81f013c13c540d809e0a02a05c60f0f621c22a04c8cf10a722d4429533f8c5a4cfaa03c80b0f79501640b8261081d500e34583e905ee039c16f540181f204ea9ffc3d71016103a9fec7f707f94fee2d087ff099616e29fcc25d081d4fde20a84278c0a109a9b5c60326d54fd69b88868a7e71dbc40287eca7e310742d785ad088d443e40b910e827f02ac15f4139827e089c09c427f84d6014413f510f8b5209842e241ab8356182c30392fa83574434301910e834f069c11281aaa7df057c289435b87ce0d6a9f6c039084e01e49f5c153118d45961f19164a7d300e421353e7883a01b40828446a7cb0d7c99f53e3809e09f29f0c8b727bf261444453dd92464f664bd8856a79b09649e3c18703511dbe3b8876f0bed4eee12e80f902794ee632b86a084fb09ac13e53b784da0a7a99fc26d267d4ece1f58811070a10429d8c3eb08214ebe10c8122a757107412e813d00da03ec223537f836a156a945c5af020a4dfa25ec41d05e212f40398446a5131ddc2858564a503168412691650b7249e645f8929925624a28b2c24d080141660c28259070606a24a5c76d03760e8249ec68f0fd921d62d4858f0b8120ce375815f0639083e07c825d026908361068223041d20ae2ee93cd0ce1208e311806108752076435815392ea20ca043d28d0bf2179c2f193af2522021c7a2882b02a649fc20c882321ca098c49e91650c3e016493693b3103a21d4145835106920ccc82c808f246924f6043882321ca4ebc94885e70bc649b430a893d12960d241a2833320b2497c91a8155063e0c741d28191234e4e747e581fd0352096434083e09297021c7a2926d1056054c93f8419276124f604384510bca177c039933908a9234603984509047021c7a2926d1056054c93f84190bf2184494784271192208c4a586452796478243fc48708a91d6e3ba87ec8eaf1d6c3e88756905700e4936415382a61054936415382a649b2410d3bd10d9054e43f80871e8a4ebc94885f90bca17849dc88c5118e2324466881d1042208c41588d1127a252c438927925164a2423b93b725024eac308928f0f1a1ab40a953aba75e4a442f385e321ca18542418349068a0ccc7e5905924be48d49ce8155063e0e948d35289a4f24ebc04393b91192208c48d928920b24eec2a7928b25224a3c3c6857903ba3f2c23e8454a513153c9d7929110fe4ee446388211066231440e88fb277618549d58141278e055c2809288a777021c23d8454a757021c7a285e70bca0144017935380aa01f293cd3b9118e208447a858110fe021c7a285e50bc211dc23f84790902125c94792811f96045435684d090ff17e493693d3010e3d140598fcb006617e4466882b10e221fc947861127b121fe4648823107e231440e892f11a221fc0438f4524da10540598fcb006602f48d382670142009c9d792910c8e108c9dd9281246a4edc9d545db8f1a19c2211c033022a032a043d26d24f2176404385f90846231440e887f26a63f2c05885db234d4f6e9bb88c4a7b34cbc87245dba75e4a4493c86d1246a176c2e980870142009c9ddc5e70bc64f629a9d3af252249e436892350bb6)) (q (ReplayFast.packedGroup 6 0x534e40494d2aa9b0bac178869905a1552e43988ceaa9308d40d0554790121642aa2c77f0ad1550e12c838d276155060d781e2aa7f1c5c0bf8534aa7b0264a9dc257026954e626582f929c154de0c28370aa6b115ca6dc68929b554ce273910eaa63178c18e552f87fe53dc09143178ef2071418b83b8aa5b256c35c552b839a159aa94c85f1301549e2cc851caa4b089ca91c235034554860c28372aa3f10fc2fb551d80ce4eda9d7d4bd0b71170e9d781e48b2b09542ca85c2a9670954a59551b885a01dc22855198c2209eaa8bc1c30acd545634484a2aa27198c24a5511836a15c43b1855aaa1f11942b3550d904219c2a74c24729d1542e1278171040d53bea7784a2aa131194945550788ca54160e6877f0acd540e21e84bf2a031f842a053ed84be4fb2a7fc26127d953f61d182b90f8153ee40083fea9f3198c24954f7909222faa7ac0f90f8153ce40183fea9e3012c13e54ef88ae124aa76c68129d71c1c3db54e9a7f6539e9ee81e4a9cb24a444754e3836a0792a70c80329ba0ffaa6fc1a7030a0e52a6ed2790b71536e07484a2a9b3255435d496392c64f4a2c8c59128a9256e460895aa9af206c46254d58ad613b612f84ed0b85534e12f8984a9a353342dd54cf8b7253364948958a9971a543e054c98d3e1f02a63c8e70949216e423885aa98b209c46554c381d220b2a60c1710a4d52fe11a81a8a97b1e6ca5dc961124552e69fd94b7a6920492a5ac4e90d895006275940088230fac20854b38b26170aa58c42b295f233443054ad82d60692a55d1e7232a47649da8fa8a953039c09254a7905a2482a52c06300ca08faa42c16d005d52064148860a8eb09649d85469844224daa2dc24f2935514e06b802ea89f10f42a0543981d20492a16c04b04f1508e0af831ea7fb1fd42b985b6a7db139c33953e9916624b29e0c15f0dd60c7a9cac7990c061e6a0a8c3f102a112f61f884bca7270fc4a40537f84ce514a9b0d423276d4d0620a93c0a67317f49b042ef84da0bba14fc26d053d4c6e1f8942ca50309b4a27498f882a4fb24c6c26d2909262e136945a931300ec9ca45db8c06176a4c3c3e3250126162d4947493070fc4a344429807210a249ec771127925ee1f4943892f30f8c9fe4975882a4fa209fc64d027d25ce2d1937e92db08a49c9412d808e04b24b2c71b0ea1255e300932e88030f8c20042df87d20b7a15ec26705790b0613382c08587099c16142bf84ce0afa495c249268116e62d085b8886b105c21a443b882e10ea1aec3e706b90a2e132828a850f0994143428984ca0a22146c26505190b861f482e088c31064230435987ce0d621cfc3e5073d0b761f482dc923f0f8c98d43fd87c60ff21fdc3e307f50fe61f183f8922f107499c48c38086109227fc41b09fd10de20b84368873105c21c44fb883613ea281c41b0a0513f620d84fc8ab7168c2ad44a38b4e128a426c8c31099230646188c09167230c45948a9918622a2448c8c31121212e461884a844324ac110485d92562172477c92b11dd22d64958916909324ac4244013916a004a44cc8b5113121ce45a8872908722d44214839916a20e2414c91f105123e648f88f89083247c420495592ae2552476c95711d922364ab888c8db325b436c489f92da227a482c96d1209053e4bd814e92c325ec4bc491592f62452456c97b115922764bd889c92672614499482d930a20b2489c9851225240e4c2890291cf261447348ab930a22aa450c985114125464a88960923b254448e490f92a2243a48dc965123523de4b288f691bf259446f489592ca225241fc965107d242e4ba890a91eb25d447a489392ea224a433c97310cd206e4b9881a91f725cc47d47cd93161f324aec98f0f9924e64c387cc926f26343e6493593121f32499c9830f991b664ae86d88bbb24d42ee493192661772497c9310bb9219e49785dc90cb24e42ee4861926e1772110c865044121364338220905b2184110414f909a053a009c82d002520a64148012904b2094009481f903e004a40dc81b0025215e12385a10b72248c4bd88570366078c4bc87650f3224844c288ab066a0e861f283a087470f941d145598b461562299c5a50a6514d62d28534894f169c25344a58b4e129222fc41908bd118e20c846288bb106422e4501883614022dbc5a10b6d51de1269476a71f16ac9c744f18b5213c2a1fc3eb287d10461308410a8ab16a4a2a544d8fb65132a25c26d2895506e2d6941aa8870fb4a2153e58c5a4f92a07c26b281d4fee12593faa2cb200c8b254178c9a505aa00c25d28014fbe37593eea73310549cc487584aa21d24a5c3e51295208e20b8822a51316ac944539187e24e429c1c05127050bb61f882ec84f309ac13c427b84d609ea260c5af09810b2e13782ca859f09bc16742cd84de0b322b0c5ab0ac111de20f8476811f09c404744bb8b5e12ea25cc5af097112fe2d784be86df0fbc1b7437387de0dca1bac3ef06e90ee61f683b887670fb41d942a184da0a8214ec26d05390a8e13682a285a309bc168431984e20c6218ec2710639144e2108512853709b414d45438b5a150a2a0c5ad0a8114fe2d6853e86db0fbc1b6437187de0dc299dc3ed26750c861388320863709c418d431f84e20c7a169c26f05a5111e20e84468a7716b429d453d8b5a14f2205c3eb081510361f5840c8813) (q (ReplayFast.packedGroup 6 0x4f7c499897b0506222c1ab8afc911728dc0d692890aca508c1b7430b85ee132c4df89bd108a0c2c56e48258496132c5819509161e03a434488252ada2bf4182888b035a4a2418d923d080a550c56e488b87ca16841d088ad12721c2c4454825aa122c3c34480e916060f9412584cb0b424ec43e887cf104a2bf4182888b035a15942b3850508ae2c5425187172ac5222e1f283a1116223bc11084a502ee05fc2168541162920969d887d30fa2575456e41b98eca0f9412584cb137e26f43fa85a127f606e4a5e89211246249c333866512c22554ae395cf26aa2bec07395cc85b31fd42d0857305b22b4455b83e503661d9442b84c5158a2094556868b11160e0c55a8305074222b449c870b12e5222e0d983e50b424ec43e887d311162ad418283a1115a24e44b9c717159224c60c3944e911706cc12385a1111621540f181632b65222e0d98913146e038c9be845708ca25cc5654825a516532422b846505722b2c1d189310ab50b662b982470fea16844458a6d14d630641f281b30eca215c2638c3505b228d45ff80e7169e2f746048305074222c4494885d044216dc0b281e502fa05fc06180c50a96243c4124bdd87022dca5a7cc190eca06cc2b982470fea16849d887d1169e21544bb81e30f32058c3778341066a148c9e091c4969f22ac51b83a1060a302251bc3e5115620b41d0817706060dc251ac1b32516532422b84650572311c1d18973126322d445842d983660f9408b810f03ca2154455882d07420e8c0bb8303060a0ae460494c917fe0b645b9893307021c2c1b8488b8ae61fd42658857173904360868af28e2b08bc2b341b98eca0f9456e824b05ee26fc4de87f50b4216e451b94bd1242248c49986670cca22ac4b095c703720e0457e83050e2a0e7c498888311160e820dcc70b15f626fc4de93b12ab21f4c1d0839f2baa06e415f8afd11061c54498410d821a2a82497d42f0ec34d8c497410d979e57245d58573146e0bdc12384c32aee248c9ec810d0ec22cec5c4838d146a4ec251bc7c70d4e52f251ac7d10fa657545c987cf0986091cabb892111ce28d43b18bc5039a1604ae585672a9e2ed251ac3e7141a28242b982472aee248c4b095c727b20594493884712421fd42d094bd272a24cc33287150e2e21945de8a35023e01dc9e34a3587ce030c062801302fa20b40d681b5178a160428285648ec3130c3fa857310ae2d3c1c684c30fea15cc42b82f717ba2d3c51a8a37048e55dc49189612b8e4f64086892712aa211c49088e727621f443e995d51802576c06080c32bb21f1c3b087631826572caeb8c110cc61e7435b86f72af9577604f93ccabb30f9c26187f50ae6215c17b8bdd169e28d451b82472aee248c4b095c727b204340b289210b4252f49ca86630d4e199449987152bb22192aedc1e9023e058c03b81a6abb30f9c51a8a3711ce091c2d080c101860314009817d105a06d460995d78b02572caeb410d843204340f255cb8b021f4c3e7810508ca0bc4260856105260a44ae5557d894a128c30e957d08c5575e26194ef1821575614782f1046a0dcaae4d5c915e555b61c08adca63b0734ab6931caba70c6c18c815b251157462829396ab97141448b555986060c1457e828f06dd222e0dc82be86171a2c07387650496049409180331116254c9ef88ab28060b84ae582bb00b220ec40d830b036f06dc1d0488b8496039c091812500661a2c3b283e50fea1684acc86b90d76222c4468667115a1f34ae5861b2ab1573e12587f50b72249c4aa892312c2248445589bf137a16841f28765297a4e5433293552b9a03a4a7e869f161d57364938847124222ac09281230066572e06781b9014e0e8a9aac83b1082219c4a6868726aa186c49955c989861fd412385732aee2484491892711ce4f644b0884712aa05945048aa1141a2f3c2e180c3018a571cae495bea9930414a6455c981d21a2425184a5024a1ae435d86450c3a016c3339480ab8f1bc43af941cab8b10acae1c0cb2b83210c4675541919e10aa0b2c1652a8156fe26a8bb4ab7b18e4addd363118d5666073868b024a25ec03b9598ab730124a52802eab6f52ec2db550f8ee6543aadac8b5036a1d8c110852f0ab1205e40b8672ab6706140d254e1849a5382ad8c61304f554ae16782cb0cbe54aaad7c04b2b5b18449a655ab920a2492ad4c441097d569e21e844aab4b245449155a390ba22faad0c8070d91552eaa5842aab3f198c248559d85320c4c01753f9902a4fe2ab7c1b32add566e0de81bf005d566614182b4ab2f071411f556f878e55baacac9530d71564e0de816d041154d6a9a8566ab231f443ec87bcab1f210c4a7558d8e421fb2ac5c68d09451b9637287ecab13014414054f9818253e2ac3c0512699561631c9583a6c621aaac0c8bf2aff24a42dd557d91c62182abdc5050aca1f6429f5579879a1fdc1ff55778ae655d63fa85b8aae7202ca4355718fb60edaab7c765074555b641983b4aad7195416653698b5a4da2ab4c8150d91559e4b088b8a90b05bca42556589d21b22ab1c8ef126d165640484e70b29558640b9542aabf164c12a955d902e1702aadc0cf2ab318e49b1883ca9fb038c10c94fcaaaf070ca8754d1a9a21ae2aaac5052835554e3e787d30ace1594a1a850d28fa1f02aa8c0df02ea081aa5ec7ff297a4feaaa7c4570945) (ReplayFast.packedGroup 6 0x44c3578a9eac7b0fb41f583daac6717ec9e54d7587da0fbc19383411ae936661f683eb2c660f6c6758d7d9afa0fb41f78d98ac6733ac6c08d1d07da0fbcb198d7d1b330d1c1968d759b3235d4b1dc6e1063558ceb1c83ed045208c41f587b52c6558e6308940cac47588c6cc83ef07da30646ba96392c760fb41f583d8ac77588c1f783ed183235d46c08d1d00a21f7c3eb83eb269a1844b1d82010f6e0f6ab1dcd992c730cbc6be5637814e033ab11cd812b123472b0fc3992baf191c2e24d81ac4635d41928d79066233ac0ce8c6d006e3604438961f265d3606b118d75066233ac1928d79033a31b401b88cd2bae3602b1ac8cd085558ce10383d8ac6302c4165430f861e219ab17c86b26c621b49de86010d5e58b633685cd0c6958ae30e805b087558a630e942eac4f027c0d456258dae053427f562387da0fbc18d8c190dc233ac1a48d98ac430fb41f7831b0632178c00c827cac3358641ca561f8c023642b0ec7b107b5586e3eb87e50ea558663eb87e50ea1584eb098d7507da0fbc1f596191a3a0c941988333065635e46758d991afa0e540b8870307b95866b098d750fae0fbc3f283eb2c3236641948d790ea20e52b0cc2370452528c309827d0096068ab0bc04b2c2b184c13e561387da0fbc18d83191832178c370801919d609f46cc83491a3958461f783f100ce0a6a4dec68b1379583e1e58978ac1b0f943b28932aa5f200412482f92a5d582e02293d6ac1309bc13682ecac0f2054aa15605901a1b0a372c6e90dc9580e388830506f60d62943d055250e0d2487056018dfe1c1ca1555ff84b6061c2e087d10a8128363578a0d08a157f626a928aabf703ccac545dd904e1772afcc187034557de3e887e10d8557d649488b50b7208442ad4c098ada1d8c3fa82472aee0f3c6045289849603a494485baabe7096420455f180b200e403e93eb084957be0e6877f0ac957b640287030ea930363fa8c0cabd7203c3aa55e981ea03dc017408d811a020c01755e7a9ee1002af2c1b30eca0e82af1c72706e957863fa856d0b71074e1218921124e20b442381d3023d4c8e3e9932305e1577e38b817f06b9573e1c795ceabb70f1c5cd55d98ae60792aebc60d0855574ea5d879cab9f20449d855cd924a249c4b589550e921f2c35b54e7848e06d42b794e70b6d4a5e94b92930e764c6294bc7370e7e4a5a1d1c1b3078e1d941d155cbab922f1c2b78af4ab9315b42b98aecab8f1d8c50555bd8e1e1d12ad4c4eb277556661f681c1047d526e08186932b51312e0e083b6985f1f3c3644acb985e131c5654c35849e2c54a4d4acf81ba04e2562cac518962b442638c34958b2b1426584c918652b1656784c51589565634f8105097d5566aac8bce960705fc581556d98324c9aaafc0b12a3d55665e584cb1541555eade842aaa3f195416754f3849a53ca1d1c8ab07452ad61bc8ab4aa1f165c3b984652a1e53b42b0848d045e142c33c951f0975554e4999594aaa31784308801708ee124aaa7c0e90486131cabb9535a692048aa84c17f0e2e0884453835aaa0f05ac0b9802ea63b1f3c98e54bd808e0382a29c5050a7d508e3078708a75f01641454a0f8d3e283a9cac65d05a14d563b1879a937b0bdc35c45c38b86078a086c10d137a2eaa944c4a3247b23b44934c47837a05b4103494b860a252a611c305074130060bf8c009833055418c4c1383221502608c1870a8130362db8c09a9761e624ded55f137930062d283e50e2e0c141ad88a912b926f64de8aa094171fd49d749bd979e26f45054bdda8fa0bc25dac421083e158a5a7c1c30b3205b4286820708fa158a505cbb514162f2a507c10505e1282e9d8840907a2092c265856d0b32283c5058bc503862d3caa8955311e22e24425889105ee566459d4bb5979626f49fd892312c2248447388ab0996092c2d087f30b3210249d883d10fa21f4c5ce87650f322d3c5e281bb12960ca418291e317260bdc51b94fd17112d3e5058a0f0f9e16640e195570ace5544aa98bb508ae2e24074958a962b166411681830302542caa8945296071c5c1ad4afda51650d4a644817924216e2086c10d102e308c536c4e714d92b262368ab78396159a556caad0352069c0b99342955b02240499343295a00ba536c58b0b7d28262328a08902f205c2738bca946b21344784a0d80ee0492504c7cf0fa6159c4dfc22f26f924e63b287631825216e092885b03c522c61c093b10fa21f4caea4817902e2f2a2e1c85d11610436579810d154106e62ff842a821b06e40868bcf175615cc9fd892312c2571c12393d902ca249c4aa884712424f7c26587f5127226fc2e180c3018a28245068b8901ce1a2ca01812505c21aec02c86b90c8e17ec30f9480937f0bdc5c44939927226f61c68b3a927315cc9fd892111ce132c9d887cf12721f1c3b18bc5039a54245da80e90946115c4b9c5810acd24e62b993fb1242239c26594bd0cc624e45e281cd2a121604a9a8bb492734fec4908913036a156ca74888b88ae03042484857809a4e32412c5812a0d0c2e02680e0837304343fa81b9157e30946068b0909960b662b9885683731fd416c8b2314f62c0c2658765037215ac2b68b1b104a2bec17b830b2ada2bf418295d323950c2e34582f701ce2c0c0dc856d163615ac3b283e50496132c3fa85a1276247743e887cf0616)))) (q (q (ReplayFast.packedGroup 6 0x353614482ff112a21e26a1d4c508552c066738b0099f32c046738cf89a4321cc6904cf9960231746fd833119f134ce1f683eb2c3934a641688b699bb053466e4d218c1a01149974ce78c1a582a66ec6d70a0132ae17b828898db183460bc0450855302e41b935c980b10044b8c8c112e12c0662e8d2919ba2c04673832d1a652c0662e8cab19ba34cc69487df0fae0fbc1f5832f1ad22c041e28399060a0ef46908c0518da146c3de4b019a660cbc6b487df07da1f5c114823107d6146428d8d4d0aca35642e08171182e30543de8d4318160f245804c1787da0fac1e583cf15fd305660a8c170ade2c1272ccd47285d35d62e5842a9ac71ff42004d438f5e120c6ac85511a85337662e8d291a6e32ac1f683eb19ba32bc6734cdd995633746b183351ad1358e4a683ed07d634741ed8d210f021ec46b1860519c3191c3384cdd80860fb41f588cd066a35a41ed87b127ee358a662c5510a0132ce41788ce994f58d443d4c5d9cb231746558d7507da0fbc60c831b0dc2329c1f683eb07b2080c2924ca79ad2339c1a38d3298bb0fb41f796530636178c62e940d19c131761f683ef0636178caa58c5d068250346534c5d87da0fbc18c831b0bc617c41f8802705a61b34b108cdd2c9a3174a068cc498bb503420a832304ca32f465982ab0c8e317466b84290c3e52ba66ed6531cb23b9cb27967319ba0fb41f7831b0bc65032b39c4152a960c8c6759639196659cc65e96210556317466b8cb700b210a430f82d7118a59ee9a78288ace70d04653564d9cb2593430486031a6e593e66296391ced593672c83ed07de5934302963b1dcf35a467096391dcd39661818e590c1a182cb274e59ac163962b37c42b2cdb4efc33656658856531427f565b80b2263ab29c3ed07de58ea72cce591ce15936181964eaa970fb41f78c18a6bb016403e4edb919e39a643989569cb33964731c0452a95396618183ed07de3064b278e4d869233e270cc9010cd931b61f683f10caa5932630c6470bb50c8e6369653064519a6054855108c50c8e63086690646180470c93d71bf538666308669008a37ea410c8210cd9322e356863698cf033c2b8938898c3318433483230c0231b4b098c8b265e21c441b88cd18ce59547264c8b98c219a41918601265e318433483230c0221c4466842b10d64d8c6368323191619a43008c852cb638647318ca18e7e18e264ec6b50c6d31863348037008a0c946428c6d2cb63862191cc6d0646596c7158669064a59ca191c3230cd209ccb36432398c23b6c3348273064631b263bc0a908c1319e3348037085531863348c9d006e181c6308871119a10ac7384c618cd2181c01b932e8cd331b4b378c672cf63284633967f2cca19a401c80430c0a32746308c6d270631da334d67f18da584c738866908fa113a334cc6d2c26394c7268ca10c8a1874b328c6700624d7472c84871cd237442fd86af0c6e24fc9de86690f1a0a0473e535d89324d749b79366accb59fc63396651a6d59fe636966facde34dc636966f1a4a32846ae86af0bf60fbc1f880670546185cb3ec6371a8f250c69ec8cd27a532866338c6d2c2632846ae8d3d1ac61874b3e8d37090612242ff8d431a8e126469293670d6a4ddc49d8636acfb319c6508cab007e34dab3dd67b007200cc662567b990a00fc62e567989d604f2b38c0a9019620f40a9807aac93187431b4d53ac922522633cca118ce34da561c6c902761ad408b8ac298cf31b4633966f2cda357421588c726c659bcb2d8d531a5d319e6338ca1ace231b2633cc6d2c2659b46ae8d3d1a4a319c30e805b12ea233c463883926c601ec31b8ca102321abc6a384891ac559de3c69388accf07f41855665808a00e46334ca19a4a044c6554c7d8072597263bd66f18fa3284309934d2cde01446309653064e31da650d66f18fa3284b3296671916555ab3ad6351285599eb378031008631849a685e32cce0ca463b5673aca6382ab38d61308a259be1539610acdb59b430085ff1a6d59b6738860d1ab959ae59482f3165d59a69b18634accf0fb41f781550641222617b89bd111225ea6a9d6131a7a58a439f8d52accb328439c8c7cacc717ac14e56598be21c22191c3ed07d6594c1918d371bf659641958e7d2c3a38ca191d6532c26582c69e8d29064634bcb2d8c670072598602d965f88565976467883900f9031e089881b1076031a191c3ed07d60ca41918d692c3a34cab2dc2a92c21552eaa58956ac330fbc1f59618acb334dcb2bc3331bf5595602d807caca70fb41f783f106360c642f5965180420a8ab27c3ed07de39f4b1d8dfaac9b02c4169564b814e032ab24d3630c6d322eb0983ef07e2185c30e82a300ce322ab23c7610c715916ac18636ac87191c43356418c9a1182b1ec2a504fd235e41388d6ac63207499756238bfa1cdca1e561387de0fc4ad1c62d00e60a8a6ccc86910e221b49bc8841277a118406584c90cd93656ad181e29af302a46bc4d918c3a10d26c0c6ad0cd935f605480ce9af321c442080ce9aeb0fb41f7815f0dd60c826b8c6c909121b0a68ec3ed07e258c2675c3ed07e255aa657c1fd07b131b6b118ceb1afa588c6cc8d811a3a58f463687df07da1f5c1f5940d07b2184c10187b698db35c46cc8d9519d6360468e96130fd208ec3eb8229195e35d46bc82ab18da04d46c886c32c7f) (ReplayFast.packedGroup 6 0x7440ed83e11c8d176e76f85db1daa3054772830d1d3602a409b87d50b521f8c2d585af02e6145c73a8ebd1d961d4401f860908562314b6e84f9188a310c242845501362b2c7584c458b5216ac37a85450b2e3112b6ec5af0b5a04dc2958e8b28fe364c132830d1d36106440d805500b24fc464f85df013e067413e8e2d067e358260acee50a461084b6e45db9dca0c3474d80a91dbe5bac2ed8d1503ba033c42188cf1829176e2b58ee50bb61472b75c03f1ce9379e2d485ab1632151458d4c15a73239d22edc5ad0b5610849f78e0f2d5a0ccc6b0430d8b5a16ac2d796ef1b7a176c75e830d1a2a055c28b85191cea144c76a8ee50bd617c43048477003e02cc9f88cdb007e10ac46493bd18c23b7c23d844a95ab17c4289430d8b5a16ac20f85db1d7a4fbc70785af061a3b7c3298ad4861b39d42d685ab083e176c75e93ef1c1e16bc1868ad588ee009c28986df08670cd4772430d8c0a1054b778dbd0c8e2b5466d803b014e16b42d5841f0bb63af49f78e0f028a099c09b85e90be2144c0108427276a4fc44628e8b103610cc186886695ab16b42d5841f0bb63af49f78e0f0b5e02cc23b85e106622b522edc1370b5e16ac2ed8cdb08fa02cc23b85e910a12b56a068d6090a316b42d78ecb1ad22b522edc41b2dde214468a8de71dbe5bacb788ed52df236f43ee87d50b5208ac11985ab02e2176c72383b70f26078460a8399077a383c5858c19070610322edc6472df63b94b7a85daadf705c43ea94a31cea550c9da839707b95be66f38edf2dde36f432387811cea00fcb7bc60526815bc64288d151bce3b7cb788136adeb39d4b79c94d119a109ab78d6ef1b7a191c20d82670b5a16bc28d84791cea3b2c7728605084e14ac36788c51d16219c30b8d68add75bac6b0538590824e12b77c5ab0b5e5bb605e865f08ed5bae6f38edf1cea106c01e860727aa109ab74c1552dcf1b8418f4de78b5616bc23d86531d6211dc73a80a1007e109446788430196045c6f34851828e00ec4288edf08fe39d476a96db83ba5b6ab72c8cb08495b8e01d8147083650242134851adc600ec0a3841b02ce214446584271ce95b8e0b18137047216b411585ab0b5e07740ed8ed51c8e5b8c77287b308f23b2c0d281a30a563a2c6b4809f012a177c2f485eb04fa11dc3848d61004e0e2c198831d1c1d5b8e27a86ef2dc3058c29156df803e0382b6ec5ad0b564fbc28b8e0f066a3452b6dc16710a2232c46140ed81da03c440d56d992a21be2b6bc61328195b561d283daada71494b68c5ad0b565ae2b67c3a507b15b36303960aad975ab4b63d5890f6d58d6af88c9e977b58e46b04ad58a563a2a09bcad5026e38b411c87d50b5a08ac3f18ecb034a1d6428d8bbd0e763b9256ac13715aa08e461fc22b03492b5676a82390b5a08ac2d58171187e06a456a856f013e2d8256ac09f15a930fe71687d50b5216b411587e30eb230fc1bf93b1183530f601f9634977330ac2dc4137ad8e04dc2d682330b562ee4b668489090a19fca858ed52d9630f42b78b16ad9b5b1409b56cb8b5a16ac2b6857316255026a048166977316a42d68bb8ad93242c46356c7ad8e04da5d7c5ad0b5e131c5d756c78fce1f5436456c58fce1f5436156c3907e20d2a6cd4d9080153363ff84cb27f630aea6686ba95834fdcae09684826f16a42d68bb90b5a2eec56084c3185604da560ceb10b5a379c56084eb15312b0617c8b33071a2e8a09bc23d0b5a08ac2d784c509962b0404d8136ad83026c22a4c2b9d6216b42d796c11daa122c2408edf1cea3a6c3028c2b098a132c560809b2d86113a615c5ad0b5e30ac2638499158e3a2c04d96c3a8fe327cb2d8d92ad8316cc76556b590020feaa6cd4d911795ace12688030ec615b41e5960f2ace1e62b57d63101015aae66d85ff19a65ad4b5796ab0e7e32fcb60842b119e21ccb59860f2b0d5b060228039195a317c15594a2ad57336c2ff8d472d555abe6698cdb19ca1cdcb5756bf8b5a16ac36686cf199e5af60ab8512ad5f17fcb558943119a5abc21556b599a6336c2ff8ca9008610ac46393632d6a339439b96aaad6b32a466d96b50e5a010c2ff842b118e4d8cb5556b59952010c2ff842b118e4d8cb5a96aaad770cc465d56b59952010c2ff842b118e4d8c4678839118a4d3c669873f197e32a4b5d8cc328161b8465d83312d6a32b2b5dcca90b5a16ac1a1832d195a32ec37094110f5e147c0af8512ad7310849f756b78c2253c2b5ac61104f60aac1528cb918be32c430f8059195718dc655807aad674cbc65656b1999651fc65856af808a010c6568ca92d5b1844ac356ab8bfe16b42d79629199651fc9a58cb0ad5317fcb0556a78fea1e72b52c6452d471814b3756a184b20e449d8569f84da09ac1574b078ad615b42b28b06ad3b137c25f569ba8c61d12b4cc80d0eb11d6e403875aad2f0e1c1b95695ab7618dab49c5ff19415a4603082889e1b045c06548ad915a0e8277ecefd06660cd477c4efd9dfa0d24786568f8ba614026ccc0a90c8a3662b46c3a528695a2e27f800d08754f3e9e78d80ad131dcc2b056878ba619aab42c0a901955a0e30f805905115a061d2831eacff02a4b2756738c3a016c21c564f8c8a1182b26c35f0541588630f93aeac3b187431c4ef590ee207a773c35f063935a6223806908a9356601e80371de9)) (q (ReplayFast.packedGroup 6 0x316c73a87390e6e389c7438e9b1932016464c803f00f93a6e7458d57066630547034e8b80920aac13c4e878b5a16bc6c6947f1c8d39d601f85ff0856231c9b18e2d285d36c62d685af1b1a51fc7434c5b801e316c30f861d1b81316e0078ed1007e17fc21588c526f23a8c6d888c726c6233c41c8415285e1cf4397873f1c6214746da85eb18b610b4723c19d08a1316e62d934f001e16b42cf85af1b823a4413288670c9a1924325895d112235a49f8844900aa329431b807b28060a22716c5ff0b9e187c30e8dc10a3a00fc2d685ab0b5e10849f7842b1196254437c878d1c5a51fc7468e012d5a0ccc6a04e2d9b2e35dcb5683331a3d37062d685af1b3651fc7484c338b5216bc22c8c330ade05c45874db58b5a16acb5e4db18b5a16ac2e986cd0cd25af47624d618026003c76c85fd18ce3584736842b118e4d8c7638737285d358601f8e6c98cf16b42d7861f0c3a363ca3f8e88963316b42d7947f1b1e112402c8c9a91cb00fc06788432a81221e32a868280270304007822b0466004c6878d03040e02a44438d1719fa17fc01f842b118a233c42180cf03c2239467b4b078aa23372472c7b111f64de41ef88e51a1615443348cdd0c9a33d41d28cee91cb1ec430787dd0b5a08cc2d5842127de1b7c1dc8cfd281609bc32a85ff007e10ac39685f70d06231c30b86a32cd1221e054800f0bf6191467e803f0856231446788c926f2210c9de8c6680272c640078519160e35840538267110e3b1c75c8e991cda106c32685ff007e10ac46288cf26e223ec6da96e91c12053436b84ff0026219c29580550c2e4fc47444887801e14645838d61110e395c2ff803f0856233c43996ad273a3512443c64d1b6239842a8866911ca2384443882719ba37fcb748db5872e17126d8c64d0bfe00fc21588c5119e4de443986692b12255c6a84d9f82aa0c7a6b0c7dd046636b46d88db51b7217fc01f85510856231446788c711924de447d884326c64ef43348cdd1ac217346cf8dc10dc2055418f83b72816379e396942e960f030458384929ac302a43228c6788c602a46334b198182124a583c519001e2c1cac48d3b1ab635446a285ff007e10ac2a880a9118a233c47d884319ba34b43708155063e0e9469a8b1383c2033a583c6550c1e03040078d610a3203043ee87d50b5216b411582330b56082c7168e671cc2395c7368e350aa207845898b191bce1c0c58e840f07962c1a716c03d1c1f18046dec42b007a3b6a6bec35f266935863d8868309d2123a68ac2ab29e12b2e21288cf126b210c6be48db8c2610ca428c6e12d01176e0ee96368867012c9a6430dac6e57049fb413792d624d2008c59d0411003e1868e9b0bb6191473a80111daa04dc75e855119b610cc77286cf0a02003c002846311b64fda219c1371d7a004476a830d1d36154473a85db19b6337470784331a2a4cd456588511ac1336e32288ff104e237c465846300064fda565c4331a2a528c11c822b0fc60e1cb4b82a7035121462198d151cea004476a81371d7a0c3474d85510bb61814322804527ee2314464937911f64ef42318cdd0156383c6de86e102aa0c7c1d28e470f2619c2219ce7500223b5409b8ebd061a3a6c2a885db0c8a010c0a393f7118a233c9bc88fb10a619a42318cdd0a02059c66d80ab1c1e1b3436781d103be36f47728e47074a5b5c1ec831b1ac20e0c19e8e2c826f004476a85db1cea16b42d5842127de383c09b8d15008605149fb88cf10a6059c0ee83350662336c77296d71ac104de2d685ab08424fbc707816b0a32144c77285e30666561c6b0401180223af428b84331a2900461868e9b159602a466d80111dbe23142ed8e750c0a191420c81371d16345428d8ee50d9e219c30b848710a13a2e565800f00063b7c467885302ce07440b1830d1d3602ac6de80a919b608e411581a3193f011c04d938c95973b7c46293790bb60c3474d8645047208ac2318c9f1a2a10cc75e8ecb1596068a219c5ad0b5610849f785150866383a565c137159614ac75884491d15327e1868e9b0bb6191473a8edf118a4de42318605083204dc0b985170a363af47658ee509f213dc29596dd1d16001c01c8867193e185cb1ac06927e13b7e2ed8e75177b18149e94acb8bb639d4302813709f213dc5658c9f177a311646293d2977b176c73a8605061a3a6c32284190b5a16bc9bc846109323a2ca3f80691b264fc4132861710cd2b2e2ed8e750c0a0c3474d8645083216b42d7803912ea23149bc846109323a2ca3f8d9304ca016440d45db9cea3b2c2ed8cdb1dbe16b42d58acb1a2a311421093ef1c1e0cc45de4c458916147a565cacb0bb6336c76f830d1d3604dc11c85ad0fc616bc28d85191daa58e475e8d610aa214ac0228e8b084a51fc4628d9311f63374707933506e60674b1a4acb8bb6336c76f8acb0ad63b942ed8cdb1dbe58e46b083331c1e3056b68851c9597122c76a45db9dbe176c73a803f15963b542d685ab182a3af421093ef0a32383c68a81452db5305656580c10466542c73a803f061a3a6c76a8137047216b43f185af0aa23054765852b1d1651fc21288c511f6337470793350dc20dcc1c5940b1bce07847234c1589ea147a565ce750a36345401d87af0c1e04dc11c822b0a2a3af476581a50346051c2958e8b00d210949f888cf0bd6214c38481670722) (q (ReplayFast.packedGroup 6 0x3c2fd82670f1217642e786cd1b6a20ac4978e609057173c2fd803f2aad1e26763800f0bf61f743ea87e30f121edc3a8882b1daa38b4633482b8c8e099c2fd8c5b1cda3a043c68a7310551e2632382670bf63b946da87891e1924be75e893b0c711e2632380a70bf6167c01f892f0c32186c30f8c6708564d049da88c5119e23243c4878507ca4dc442193bd12ba0afcb2593cb112225ea772c64704ce17ecb7787eb0fce08f411c87e30b5616bc2f585f10dbe1b8423b801f27e23c34497861f0c3a3b92497c4150c8e099c2fd892e9e1b398462d841b2c8d3b966c287c126c13b5620a864704ce52bc213470d8c8e029c01f85fb0b52167c2d585af26823b7c21587890f0a1c3446288cf11924dc442193bd2bae0afcb1b964b1b0219b41f285710ae6039c3528c2d2ac6562a763d6ef001e3b5439b8db71cce3b1c630c4152de6318276ac00f2dde562476a4edf8c8e099c2fd8415085623144648867277a18bc3364ed58bf63a046e1803f0856191c46493bd279637ca009c00f00263a362ff8e7a8027004c01f8e7a8027003c06480131a2e359cac48ee91d1a39ea765c35f053534366868af09d7b191c9b888672bae1b5c36783971bfe5ba47404eb1979a15bc5e340c9807a003c3008eb1119e10ac0644eb1807a39a400740c9819237526ded645265d34362d485ab179204462b78bc2819300f40078601000e16ac2d78d0110e2210446680c90ca611ec23b842b01423c3472e40c9800e5bbc0078d0110da4ef443888cd007a18042158e7b1b5a191c9e54013885639ea003c0130192001c007851b007a18046de81109a0300f44ab4111807a180462d8e811cce1cdc004d585265d001e00980c9022200fc603800f007e145c73d8e610bf600fc00480071cae375462d86452796251c4338baf8d9e3432088c00f022234045d785fd1cf610ac746c8c726c63b3c2d685af0e6e50bcb14861f18812ebe68086ef00260324060800f0fce1f543f196ad175e1d44746823d0b5208ac2d7848502762b146a54e95ad5a349a746c4850d91340600980c90222340428d96ad1ad9343628d8e809a03146c77445d58bfe044cae241118192004c00781110a363a8c6f98e810d5e5a92088c00f022217ec2e685d50c8a376472b8e970d5e109c39b885bacd2231a088c0130192003c2fd851702223a546ec8e5708361abcb36842682231f8c37787d5002603243a887e70cc61b0c00785fb0a2e15ac20c80a91a0210acb52885b118a233c46486ad0d5e1a9403b937910864ef46ee967f08c65a14067936b0aaa03a4088845103c610b4a6388549a0317ec7308c5b1cce3754367873727961abc4a38a6b10cd216e05485fb08565a9446288cf11921ab4357937910864ef46ee967f08c65a14067936b0aaa03a4121885a98a3232c487942898833a34a3f8d96975f1cdc6ab4ac38caa0b423c5c64d10cd1cce30f861d060f347ca3f8d408193004c68180c9060e341c24c8d070182003c3f3823d0faa08ac2d78ac319e50c1e67e803f001e17fc21588c9277a121468b8645279633ca078c26910ce1b5c3688d0b0a2a346a064ccfd0026165c681803f001e17fc21588c526f223346808013060e16bc2d6947f19da099420c8e9b18a203042cf80c919ee1ccc68b84910c8a59fc261886126825a943b3878b0d4a03c2399c8c726c63a6c2428d070c6e1ad467940c99a0600fc00785ff085623149bc88cd1a02004c18385af0b5a51fc67682650152106474d873310c211840648d03001e00fcb5286af19e503c64639363118a4d3c31c870d126e23bc25280f101e60a22064c7670776231c9b188cf108600fc2ff80a91d3631442b585a90b5a167c68b84851a0e126c31c86370ff21c3426489371266032445a8977036a15643cd84f7098a3102399c03f001e17fc21583071a0216a42d7863f0c8a116468b84851762341c46388f526c6003c2d685af0e66134435186830bbe35a2399ce9b175e132c31985451a190c1e67e800f0b5e16b4680947f19da02a474d85ff007e10ac462934f26f223ec23185d30c8a345c1838d1b0a2a342c2428501029a35a4006814119ea17ac18e835105150c1e054803f001e17fc686842b118a4de422f88c726c616bc2d68d0128fe33b474d8c510faa16a42cf87e30b561bbc18387370ea231943198c430892131468343078bfa016401980a90856231446788c7269e4de441c936305160a24231845f00f618e431b871101e61a2c32581150e66558c252401380260c1c2934e9b8b5a16bc30f861d19da3a1ea3f8d009ceb39d439c87371c4d39d6768873f1c6128d651a84a29ac3174c2e6968a98b716b42d7861f0c3a30ce6c1947f1ca1301eb568d3a860f3584009800f0faa1f8c3a88c5b1cae3a047338737060e39d46c18c331b0608e42d687e30b56298428e93ef1bfe0dd40ce8c0706a6386a619c61f04ca1cdc2fe84190aa239846da8c330d9a591a73ace811cce1cdc2fe84190b5a16ac2d7947f1ca2187473a85511cc210849f78db51bfe30cc36682692c8d39d611c85ad0fc616ac530851d27de36d42f5819d013e0dc4a254307801e02a420c85ad0b5e322401983071b063266a3f8450860f399c74087370bfa16b42d582650c3e016431c893b269e206cb10851d08424fbc1838dfe98b7004c6b0800f0bfe00fc21588cf1072) (ReplayFast.packedGroup 6 0xa8415383251a811cceb1a8d850e66313c6a08d0f18b70cd46e04c4f86621cce0ce86c08ba3185c30f861d0ba231bcb1a8c4f00261ccc2e3960b18b533b6b1a8cee989f187c30e85d118de185c6c28ced0e660a9ca788d0f0bc637041a08347066a32746278cca99db0cc419e8ccb19da3272687c2a72c2d341e28985229a07008418e45d180ee08ac11c85d119e7058c0d14c4f8fce08f46c28e3906be0c7418d8021074a1f0415145d180261ccc01b85d1189e171c9ea4ccb8b5a16bc6654cef9b0a33b615480672c99337e38183e0999b38e4a3f8d7e99973804a3f8d76996b16b42d78d8b28fe3a0a646d35327e131be2d685af191a51fc6374c9d8b5a16bc70f947f1af531862d685af2d61313e2148c5a978f273cb688bc709161472603d34f10611cce2d685af0e6529ae13382d7027d273e3608013000e003c28c8a6b1aa232b4241848b1a8a34ec6ad85ff27a6231447d8b071a5a5ba43709335139e301c3ee822b0466557c1db87b103fa502c9d983e0987702c41674c07a66a0d7c3f3823d05e1273e36093350dc25ba41388007002632b402687e70fba08e43ea822b04661f8c6988373180e34d420683b70caa02c41678d272b3a57541fa89ce980f1f543f1875928152f1e00385d894d7001c2ec84890d8216b42d7844b08aa51fc6b48bc7180e06745354c078bd2183c3f387d50f6203225e3c2390fc64cd40ce837294d729ac19283371bf129ae70b832b1be929562d685ab0e7e14ac61d4a4586be0c6a49cc60119391c362d585af016611da360c01319d2003cb548cfc80271c34027828101e2346c0788939001e17f474d870d00261f9c3ea84810916121c6818cfd1a2e1b0468384190c8a1ab452a85ad0b5e09945228ced09323a1a52acd3d10c124e62d685ab0d9e1b4468596b919e903c638680130916003c009870d14aa24e424380f10a3629ac5e38e2f1dd21ce472c4a6b801e1c34009848714aa24e40788a6b178f16b42d78617175f35a42254a73ab76322a535ca6b0d5e1ab46ed4a6ba7a6231c9b18e750c6503c63f387d5090e1b04240800f14aa145c3f18e7b18b6386c7308e571cba1ab420d86450a361d4c74087390d9e29ac0784a558bf63a3249cc0130e1a24bc24385ad0b5e11546b482ab0bbe09fa497c48708951c360098007001e1f543f18ca90bb2337c2fd892f1996146c67296bf0ea2334c39b870d0d5e32e2497c5d919be003c2d685af28fe32c42fd8517199e106c28d8cc919ca5afc622861f04ca17ec43386350c8a32d4b778ccc8e1b187428b8ccf083616b4669852b0c66295449d937711f63584433463584ce17ecb2140138fba1f5400986352d8e18d400980070e1a29cc5d780510faa08ac1408939081e24ba5d7c7d503fa503caa183e094e7335466f878d2b12339249ccee91db21e4c725492f92721e343c88cdf125e392249cccd51dae1e3c721892f83fa0f8242fc1552a62561a3b0c31d07711c3631a8013000e1f9c3ea86c300a2003c2d487e30b560a0438687530ec2217c6f98dcb0e723134624856f02e22c9a42fcbd10d5e3ba4717873917a51d8676b8de11db238a43578739189d1c3602882812706561c2fc85e10bc636d43868ed70ec23782386c70d10be37ca386c70d047a1f9c178885f197237b46ea8d731bba035c20a861f0d9e0b3ca208d9c90bf16ac2d78bc710be11dc059876119bd217e3b08e9f0aa23afa31acd0f0026345c31a8d1b0f1a1f743ea87b71a2e003c3f387d519e61b0c3b0c6af17a11c362d485ab1d622bd231ac0072dae32a22ecd6ab199103c63b086348027001c00940c98d921a0a009c0132c723322009d6392d55001e00780072dde0324009847b01e21c342ec96ad1a451c3601f8c068bb311ec2ec96ad1a9517660078c070372233c421964b022e3a52078ccef1a0e33f42ff803f0856233c421964b022e33ca009c5d90026001c007870d0a4e5bbc67786471d3617ec20f85ad0b5633f42918415084e4fbc46280f119e91c3600385d9001e004c38685151a16106cb778cef0c8e17ec67e842711924ef46c084791a0d1c362ec8013000e5bbc677800f1d3617ec22b8d0f19fa00fc38695568bb3004c06480072dde003c2ec8d2310be356c69d8c611ada00fc32380a70bf64d0421593b5118a233c1cb88fb10865ba40678d2d0ae2337428c8d5090bf5bbc69186470bf634ec01f842b11924ef423c8d811a95176600780130bf6001cb7785d90a2e2ebc539800f000e004c2ec892f10be5bbc28d89391b85319e3328632927317ec01f842b118e4d8cb77873708f236cc356863c90bf003c00985fb007e001c2ec842b11924ef44678843118a4dc420a8baf0ad61f542cf87e30b56099c05386470a363b7caeb80cb268258dc33688670ea20f941cb893903660f1c12186a50d56186c0f1885f12b92ebe28b85fb2dde174c3668baf007e10ac462937118ce1b3c36b851b1c2a370c0aa95d7072e0c7a633c5fb007e10ac46493bd1b0211e4753492f8a2e24bc75b86cf0a363b425d7c517175e3982497c5170bf65bbc4978a739b5a316c73082670c8e106c9e784791cb924beb778db7082a17ec1338647084e2314433861f0c3a36c2415d5bb285d176600796ef1d8e17646d6803f0bf616b42d7842b118e4d8caab96290c3e36bca3f8d6e8f131e3437c45d99d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc2e88cad197e011462749d3885210b414d805d0026273c36081d7266a0d7c28c87eb0bfe174462d89d31a62388c7178e21008a14ac322842b118a4ddc9bc843b0016118c2a8851b1c51274e214842d0536017400986c10a32075c99a835f18b61fac3f187d50eb2274c6a88d4514aa154428d8d5a93a71cfc2ff85d1008a555a3f5c5ff2c16355a02ec429085a1fac02e844a8fd733bc0eb87eb1c0e0cc46878d568fd7075c677829b085217fc021842b118e4d8c6878d57067a389c3f5872d2c51074e2ac87c9105903b61c181a480bb130c02e80ed053610a42ff80430856232c487854b0a92233c42985d1118a4ddc21d800d02ce1cb4677816303ae08e411581a51a1e1bbc2d685ab05521fac5b0866918121ecc5b340ed80ba145414d84290bfe010c21588c726c617442958ddd0c6e1abc2428ebe80bb130c6778077053610a42ff80430856231c9b188cb121e233c42988c526ee075c2d685ab013e026c6878d7308424fbc36f8d1f0282059c334805d085214c414d85ff008610ac467885302ce231c9b188c5082e17442d4859f0b5616bca1786370e5a1514a058b5b16d2274c54384310d1206d407682431036116c6588a350d5e315a02ec5d10b5a167c2d5843b0a92017c02e863716c22a1461c93fb18b2074a68fc5ad0b56345e36f851299df10a4666c42d08a1332e3708ee69873058c2d685ab0ad615bc28f81670dbe0504289429b885210b42288c3903ae343c14d8d3a9873399c214842d0fce1f542d685ab000e1b044e78cc90a3239ec730852b0a3639b462d8e570aa2375436186af187132d63708708996317fc021842b119e21cc9978d66991b183ca0587b10be21a0a62ac613054a09f2620c8670c7e1c3239ec7fb29cd1aae6ad81df1a6919a63348d2d068637e2334c331065a34d20ebc1d71b19176e1d283de8aab1544b47866883af16b42d58d830bfe075c21093ef1aee155421588cf118e214c9b185db0d820cd46cd85151b1e051439e86ab19611cf62d581d70b5a10849f78d770852360c2ff85550856231c9b185db0d820cd46cd86df0a260514216844b08a2009c00c88cf10a604bc0b381d101c11b4e013801901c11aae0ee81668bb7174428c8c41285d155602180450026347a0ebcd830bfe10a42e88d8b0a56075c47e882711a6232c21d849f800210aa0ebc4291b1614ac6c185ff085a112c2ed8d8718aa17442cf8c8d1962001c01d80a90856058c0a388c5119e231c28f84ff09fa4ddc42193630da61d9c2aa843b086a017c02e849f090a365c06781d7044224dc39e86ab0c653236214842d089614ac6c185ff0bb6361c2e893d3118a4ddc9bc843b1ac2002c2318551090e363a2edc429085a32342ed45dd8bba13fa646c4790895176e214842d18b632c42ed800698b711f422545db9b1e5bbc6b78429085a360c22585ff008610ac23e88cf1962210c2ed4c419b361cdc6c647eb8faa08ac03382a906be59341ca85eb0636103c1af87eb047a33ba14dc7eb047a0d241a1833d06620a6c6cd8e4b1c62385403382a906be59342f58d1685370cc419e83431b0638d470d8dff05521b843f3823d00ce0d7c14d831b074a1f023c5c8d910e11cce01a9654885310a42ff8c3288531ccc6378d69060e004c01a85ad0b5e30cc20a8429119e214c6bf947f0f1632d462086130a2a36146c74c418f1632d469e8dc08f1735a41838013199a332c62d8d7f186610543998c6f0852233c41c88531ad20c1c009878b006a059c62085eb191935ce0b1851e999b30cc20a873318de10a446788531ad20c1c009878b006a36243708c4102cd3186b7787dd0faa08cc2d585af0f7a0edc329831f004e11da620c73318de35a418380131866105421488cf10a616bc2d68d7f28fe184c4639363006a17446c28d8f1b3a33340ed8c61091631049ad8d729b3b35a418385d10f66379ca084d8989ea35a418396e1002534f66b48307002616b42d584211a7936163c5816703ba50346304d7f8e661142183c5ad0b5e0c1a6bdc0370c024d6c7348944988316b42d78c409ad335a465a841b0e6631bc01b8c331db610a26b9c5ad0b5e375ca3f8d729ad316b42d5842127de332c6b48dc10a320cc43604d698b5a16ac21093ef1af530ce2d685af18651e2e0a381450f1632d43758cca99db00dc4ab4ccd8b5a16bc66647338e6633b46a086012c163942676c73319d9345e18d8cef874a0bba3c5c5ad0b5605040a3851319691cce2d685af28fe11246c487330d6a35ca399c5af0b5a51fc6c187330d8217fc021842b118e4d8c2e886368e6716bc2d6947f089236246c1878b0e6617a40b180070026273c6308d1f1b2e1c3402286ad2d4a361a3c5c7330bde17b42f485d10b5a16bc6e085fd1a2e33bca3f80691b0635a40b180130f16347c6bdc333199535a66e085ad0b561b042918d3da7de0cd4665478b882a001c00986c118c2347c02481550e1a098c022802f1b0e10ac05888c50f1635ba68bc5ad0b561b3c3688cb527de332a677cced1a8236146e087330bd633bc6768d4106923702677c6c106660cfc6658c9d06be023a676cd850e66177c15394f08e6758d46c28733199633b464e8cef1a82004c68783411b8133be3998ccb19da3274b1a85d10c0239440228db1189f1cfcaab4733ac6a361403382390fc60c0c3998c9d06e2) (ReplayFast.packedGroup 6 0x4d3c41c968305ee01ea6a6d193231a1e441a3832f09d6405c8af8aa3011e0be41c08bac84eb09d47ec86af1a9a3e247cd908d056243b401f84d50c3e17842fc85df0d42112416a90ef00c23f3e65382889f370aa4788811309d62a7a6a6c6af0fb61f4c30982a505561ee45e8908108f23e6c30f8d4d1de63d347a7803f2d4935362f085df00b23f3c0898a9f1a9a136c16a86a09f9f3f3c7e980392d493e6e7cd916922d64ecc79050818d5e17842ef849322da4204255861f00b21a8416a82891a9a21ec08988cd1b6e3f3a13ac5f90fb61f4c243847d0f7a3f643578bd104ea43b487886452c6625344a488cd26c636dc78882a9211a3b3e30f863684eb178430982a5055642048b6861f00b209d476780b1059e0b54144887b10f223349de8db72c66191494d42758c3e0b5c323828904ea58ca7ecc3770bf24a9c87d82ab22e63d6430f8db700b22314463898f269e4d8c9a396831afe3d640308449255d3dae2f085df25113b3e8d5878d235d04ce7b58ecf1fb245bc09953cb8c8a5bda099cf6b0fb61f4c59c86af1f2e18549e58f1b02663a3459e41338fa64f3c28d8f97201604cc0ed8ad2a79f3e5c8a381e115a652241e58b2ea2df46243098b390d5e45bca1693a082675224597946b078204cca458b2ca313014413c516f96721abc9e585e10bbe3f8c7cf8db70c3e016446284d5269e1a8416a82889fb33dac8b78b390d5e3f648c493cb82264e762758a7c9d9f1f6c3e98ecf1d1a4e729d9c0a90ba94e767b5939d0bc2177c59c86af1f2e4ecc78d811314fa136c35082e9041e04d41289174a76717842ef80672a3a593417283b321ae42b41cc8b2ca73b1f6c3e98613285a1ee49ce53a19ee60d1c783539d8fa62ce459e83cf15a6522459782f528d62ca49a0c0f9259b094409a4ecf9ed61f6c3e9916f0c261ee46da93831d9d4626a168f589d9f2cf48c4858b0b32160459b8ad3166a091c7675189a0d63f6410692cd03ba2b4a7b5c7db0fa6121c3de8f6b281e36d48a38f0d167a2b4c8ba8573280a2cda8bacb3d15a60f34597516f9b6a43ea8b6d16f0f1a45d2681c35f1a0659327b5cdb51ed542067ad878d1ea93daea0790fa9e2b42043ed87d31d1a3dac78a93610d5e45b4897c7d3223f2f4482383cb079e2ea499d8af09e2b0aa415281391e2a44ccb1f8f8e9ed745b42fc925126824d843578bd10f1e1e4c7b59091225e187c240911f0c8a354cb194f6b8c260aac97391891ed64c8e6db861f2645411e5e88b9b208e0f049b5d48917514d862fc91872266187c15592e51ed24d6e01c93539b6e32ae02c88c5119e231c9a7883926c632aa9a3c2f70c6d4d0615482a522663c543578bd10f2644bc2409103223e36dc32288c9277a58ca8b6c5f921e64aec15282ab253a45b47a8861f12ea4c8eadd8ed4a1032ce435792bb2266184c987827900a20d1c840528985ca4edc00f82ce87671f6c1d983b505ca02e4167528185ca0b32928c7db0fa63a32823caf12bb62f42821c5e30bbe0d7cb26802106413c3606e946b29122cba25ed3e70979175601f85d49dcb17fcaab4edf8b4a5422617c7db185d360e1248d828f13180c3c44c8b8bf6322a76dc5fb1b013b562fd935a9d9f15b4ae34ec7898e4a22444c68b11113afe12395d8962b089458a42d9878a0b6275ed6112501334e1258cd296c315bc5b04eb7807a4cba758c5ff29291d6e1f6875a9d4f187cb494e9f807e10aa74dc60527113a5e2fd93a09d2b04049914e8d8b2e53b2743c24b2a71361e40a93b0831b06346c34e83830a5a5a734c6932d3935660228d589c870f1caf24e2d848a55e2700c2472aed379e12d93c693071df44c14ddb90122612213c415084d04fe133813e923f200c48f40f182c603c26c9c4df2935075e0eb8d929baf088c117813a9b970f6c1f081c10771006e00d801d28cd36de2ff89749b6b1abc59c4db3814e191c15f4db18c1210aa609c729182536362c28d8c9b5f1c441ad4d9d816202b43e04d978b7248f42524d8d8a0a070c2b24d8b845a08941034d8980da08fa6c3c29506e53616079868d094d360e17983f927c225ea6bfc61f051135de6bb8331069249426bbd0830666410a6b9cd7324b20d248234d7386660cc48434d6fa8924c841504d698dca0c7a6b0c5af01f608fa667c22d199d1fae2a287ea9a7b0c141a74d1f8d920ac434882a299df1a5c2fb4cd385ee039c265953527f5333e1288207268e034c9a149879006261a662c0e909921a24252426184c25572658c0b105a1316e3e987db0f6d3166402875098af2044b504c4f8d1253325b0c1b516c130e612381e296cf092c26395e096c3091c0f24a3585f22a723f5c7fb2b79177649688c122c9105e75196ef1b850a6e1a483351a5909a60a38cc480bb10a420b85d1053617fc02e800700261b044e785190fd609a46698d571d9e3adc7038263008a1b5ca58863f0c8a1c3474b42698fd6017436085190026001c14d85ff085209a465d8ccf195a1b5c0a6852b008a5992134c7eb00ba1b0428c8429139e004c14d85ff085a17442288c5b04d2011421588c5118e23ec9b1819d0a321744a17873f0a36388c7108df5160e38a2134c4171a5a35446b38d4504d214ac36b814d0c8a17724e9c1fd10ad1fae02e86c10026001c14d81d7266a0d7c3f589d3146929562f28708946b)) (q (ReplayFast.packedGroup 6 0x4cccacc9046a13b09d430986b32262121c13a90810c261acc89887db0fa61ef484e8baca12b09d4840861322161f6c3e98b3d0f7a1acc89890951f2a00fc23c93cb224d329e2f085df0fd2329c09a8d6101f21a8284ac6b3090e44c2840c6130d6644c487c910b0f26451424385150a363e5489c900903b65b8a43cc83f10f11d2601f862300c20bdc7e7427584ea1852068c7110e910336068800301992b062638bb2895700fc560428594fa0be459742758fb61f4c3dc827505560a1425590810f1e4252840c28504ea0aac8409095871a425288bd4630b7542565d682f505f20f2488f8aa315ea03e412880dd0269420643e827505563dc401c86b3261a0a143e98793262e4204207948904ba121c7f98113222d42067b883cb1f3f17842ef83cf090e3fcc08980d1152a20f426d88930d420b5417d428584ea0aac3e992d31eae0a141c7840f04ba3e7c5e886f5179d3e7e95280390d664ae47cf8aa3022644947eb4f9f8d664ae4969878d228e4b2c08984871fad0a1696987d30fc20a147cf8bd0850b4a9413a82ab1eae0a948b892d30bf21acc95c828505ea0be48409094a24b11f49e592b4a1034ae49528f5700724b4c3c692cb224a121c8a39081194e17842ef87e90fce136c35082e72715451e96987d30fc21bd43a88aa0a24b46b423c8487256a3f5c09f94212d090a1635992b90072099420a8bad0cca1e3437886f527ee4b2c5d588c5119e121c1c4886711323f5c5c6828502260bea13ad189224a2cbc13a8b390d660be48408b3ca24b09d43e9840f04ba09e4a07804b1fae0a1c7ab5081a5a64a9483492b90f1a010c9cc92cb119e121c23c88431fae5a1495a4fd382664b448408fd326320cec94950818c2645227e9c13325a23f4c8409148a15303e417550818fb61f4c3dc931905563dbc13b82a50bc61fa43ed87e7095642a4823908105ea0be488f912505ce0f2c55183c9068e0cbc57a908524ae0704128808f06c208fa892c3b7045e0baa88fc3cb171542a63e9840f29120974854938d1fe2044c5519117879e29da854c227044646443ed82eb23860edc16b8b7b078a2e2a840cbad068e0cbc37a908524ae2eac1c4808e9fa704cc7e992d08d6f249c4aa86b69fa71f6c3e987b904e904ce0998fd30d5e1f4c2058ba92102184c85490db079649445e850f187962f42854c61316720adc1578379172202641478a9f211b0bcc5c350818d5e1f4c2058ba90fb61f843dc875317a22f3c80b83f50f1e12ac87550178dea0dfc9324fd38fa604cc20587e11fa643ec87483f50eb2450c39f8baa9fa71f843e986130ea61f6c3dc840b1fa6405c25586b5210242341e5909d85f242562758aa2a11b2eb45d592970dea4c52840d28506764c3a823d04707960ef45cf5047972a0f145d65017a5aa498c39c8bcf17560bd41bc8b8917260a3ca904fd38fc21f4c309875308163f4c597901709d651aa80bcb2f16720fd435a92849fa74b54931873916750ece2f185e10bbe1f6c1d9835f063a00840e282a305ca0eda603cc071735329e111822f0269322e0ac831c980f0f0c1de936b15e101ee01c80592d06301c03d4287822629f213ac7d3167a0f2c1e78b2f29122b4a099c133050e3f4c13a86b5194e1ad42f085f921da322c78882a9013a423454f8f65022e0b5416b8f8918764272645cdb7118e23249b193bd19163f662e696329fa70aac7b64f9f8dea1d445e74f6d898611527b2c61f1ec909d635a8275194e43ea13ac3770bf20aac2558274850f0a1c0994f658c6e24ec4a1934f119a3c569ba842a988b045c54f42878d6a2ce2099c1331e2909d695391731e2e3d62099c1330fb61f4c13a82870d5e311279ec03f1e0f5a542154ca78fb61f4c622ce8d225d12ae3ed87d30c261ee488f4287988a09d42fc82871f2e12ac23c9129221a02a401f8f9b21320ac430f84492236018421588c5119e231c9a7884326c635fc9a380ca8957311413a82871f2e451c783909905623e5c2f085f90bbe4434249803f09561a8422482d5223601846538d7e9e0f07841548f1b022600cc0688843119e36dc8864d4d89b61a82143c7db0fa6184c15282ab0f72353423c828722fe3f8c7b092df022600cc02c9670850f11e42f185f91e0e3c5c9d08ef71ee63d9401f80a91e7a233c143884317a20f3c0674f3d8bf23a7a143c61f118a233c9a7884301960bdc1438351011e0cbc79e4f178c3e4d6a783cf9f23064ecc7914d4d8bc617842ef849309561a8416a8d4d1e0e3f8c7b092f325f6044c0f0879115464d0457a4f078c3e3c1c6db8cb32d053c1e2f185f927423bdc7b9832f1d3e3cf4462808f269e0d441434d4da32646346a6879117a1311613a85e10fb61f4c243847d0f7a3114357904717a20e5c3c787931e0e442489286452c66251c4a69371269e2334a0b8db721523c5c05882a9059e425416a8d7f0892018488b4f078c260a9415592f5231e4c8c7b64c458fb61f4c24387bd08fa09d42fc8f07221a44a47cd9099056231142f09371269e29ac85680b1059e0b546bf844900c2446a7cdc5e10bbe0aa478d8db7118a4dc49bb8f9b0d42125c256967322353e6e16a82e5027e42b2783c5e30c260a94155911f090e35347ec8f9b1ee60d1c1978f071fa63cf27ecd2fb068e0cbc83c92491fa70e1c0474f9b80b200e46db88c5119e) (q (ReplayFast.packedGroup 6 0x3dcc04f8f4a940b01dc15a86af0bf21f4caa18ba91402281493a8f738e6e021a502c039010220e446793f694031ff41f186af1402281434282f304922e1c1fe869f051e22fc45b8bb3172223bc2d387111ee624ca792c10d1b6a0e34042810d1b6a0aac35786130bc2177c5d48c4b179e3c948a3c257194e225c8a34f258ffa36d415582a50d5e0ddc1dd8a9f05e609241fe88bf11de3c927b9c64301d21abc08c84a50c3a3b5449d893f10ce4ef43af866a9e4b2a7c5c3869f176603a43428f730c2617e46678f251eca3d8a7b9c11904bf3334252410d8c2602143e987e1021a097c3a992931ee62f3c59c908586fe3fd6aa18ba89ee7097c9498613263217942f18f7304ee3fd4194834124ae42140aa8d9f2bd20c741d387e90fce06149cd937a9feb184c98c87e10fa61d4c7b992932a8645bc1bf90809ee74a4c13c80510682421212fc25f0c264c646678c4b179d333e3ed87d30e931bd47468bd084bf1d24084825f05563dbc152919100b24d442fc898e912f17943ed87e70fa603e493191ab199d1d2612f8613071a4c643ed87d318963fd48b7425f84f2503c0258ff11ede044c53e824184ae329a086c10d0482184c3f087d30ea6460c5e74241821a184c04283bb0fb61f4c1bb8b3905561d2444b81390986329c120825d04a2097c5d483e117921edc401891f0ad65372653cca7046a04d244bc085021a1d242ef8b3905560a942f08f7308060e3c5e7889709863c5e9dd813d1a9b03ec350489782120fcc1808897119a17842ef92811a9a17848548cb107a63c5a940d2e51b6e3da27b9c085021a1d242ef861316720aac15285e11f3e3dcc26192630d4203eca46526381f252327b9cba9179e1ff40608377010a0eec2f285e10bbe1f6c3f387d31ee61a8407d8ccf0f6e15ac1018af1048a0ff445f892910ba16e40f28bc9036a15fc5e15251a8ee48de93c891ea2d7200cac0891e9fa7045c08c8ef697270e3459c474996721d241c68ba88e933e7c5e78a9f0c262ce415582a506ee0eec2fc87db0fa60bcc12487fd07fa22fc4948b931fa61d2439b86f50b762f445e4858d0f6d3f4e7cf8bcf0c262ce415582a51fa6316c78bcf170dea2f425c9c1191ec23d94791410d810a04348b58b9322bf012c04e8278972745aca4b87e10c261f4c3a9916b231a1ad42f185e10bbe503c15a8b9322be35348d7c7db0fa60a3c10791ab890e1eda5c9c7db0fa62eac17a8b89051e083c5c987b706f2121c942518d84ba4ec28b5c7d322d6550c8c6518f8c3e3b928c6c6130fc21f4c3a9916f23074a5c04391738e724c522eac0a70ba945be5d5916d85f22a828b5c7d328ea0a128afd2850e724c3a84ec7db0fa6425414782e5041e1edc10180e107b2009c0578760841f0b943ed87e70fa61f841ed83e1038207e484e9392821b0214107838d0219451e35080fb223f136c09e410d810a083c15582a50c2617842ef810d1f3e447c09c91399a9a449607c953ca23f1f6c3e9909505aa1d2484082f91fea2a82840c7db0fa62eac7fac6f5187a165c3db410d810a083c15582a50d6a184c2f085f90bbe3e7c08681091ee61a8427092e5230e596c7b44ccf87b6333c1f04f738bca17843ed87e70fa642a407c8cb1199e3fd41f04ccf83fa080c0fc8ccf2b31043610782ab054a184c1dd90810f020f840fc8f17021a1bd4550410d85f21bd40864f178c2617e497d91931e2e3dca84ecc8b0771425684a82f705ea2a5284acb7d05f22a3a840c6b50fb61f4c61e8ff58f6e3f4e2439360987b2eb413ac2f91545083ea078279009609d42018c3d1f3e184c8c4940f04f2005402582750806006400b85e10fb61f4c1078fd3167a1edc1eb83d305a23fd4a91954c9feb1fa43ed87e70fa61f8417482ef06ca4e4c2c381ce9fa72cec53e86f51fea044c7b94f9f8c26312e3e987e10ea130f62f085df0d422ca417b8a7d01f604d23a4d2fb23263fd47b9811300f509d61428b2f05ea2ca4099c0f92a7502163e981331fa609d420580850e922ea487c83f521cd1d2687c87d304ea102c3ed90e707ea1d245d6887d8e0e1ee23a4d0e707ea1acc89887d3081617842fc85df0f264514243910b1f2a2cbc157874905aa0bdc35084db15291d265be82e5215636cc61e888489570a3c74140858fa6102c3ed87e10c261ee43a9808517522f445e784ab07ea1e3c94a44ab8c26405a042c6130fc21f4c3a9840b0bca1f6c2558749167a2eb41fa82f505f2411c94a8b8b15460f241a3832f15ea416c91b8c4b02aa0b94162808505691d263e986130fc21d4c25586b308161e4c3c79317252a21f498683f51756121c7f9803f165e3e7c7b8837b054e3a0c5c644ab881649842558bad06fe2f4a255c61325a61acc25582f90dea2eaa255d2b925a61e3496584871fae11e495a84ab254909d63e982750c2643e43a490811752522457883cf0e0e2f42840c61321f21f6c3e983cb17a21ef41e4859d15e11d2684a838d212a09d484086130d6644c487c910b0bf242747ca803f223e44941548449212e44640308623227202743a48a950b3a0f2453b51398d6644c45d682f505f211e4144912710f62104b4251258c26442c7ca803f21f2178c2f08f190562044c1d98a4525024354855964b2842587a88fcf9521f21f6c3f387d30f7a45145d681e105f22bd455182512662) (ReplayFast.packedGroup 6 0x36363ed87e70fa61f847b8939287af0f5c59c4c0192ee1e5a1ebd3d11e9646ac14283bb06ee1a7c1eb8ad307220e0c595870714fa2cec8d480c124c60a121ebc69f1662169c1dd83770fb61a141eb83d1167a2cb43f983e50eca1c144a5cb3b07062cac3888c0112ba2ccc4598d8d12962cd2931cb3d24c64a06a998b36a4c7090c92b85731c020cc4a748925042e22946d752578ae638049ee81e8a35f1abc3a151ab850a1f4ca4351a994fa13245984f4b9e962ce2142c28516710b663fa82d8a32302f4248518386f62aba541ca89150645ae2628a86a28f4cdc94286af250544e603782a09f3f02bc7cf44b5896a1232894ccb107a24e32892c1bf03920f7a88fc3d12979446e155942ca233161c3db509d839a0ee2842c4eb08a93f3e03993b69f874fac0404f7180de3dc2502c25f0bca177c3f48a05088a4da4afc80fd2a0d3e6e27384549ed703f47e14f1da6e618da782cefd1e393af637a969b0b75097e117825f05d5360e1d3831e9adf1604282851c940b1a7c3f487e7088e4f9c00f8f9a850f0cd43a2410d8d5e4b92042c10d050e0214502809f1671281615b8b38810b021404f8a048bab1fc437a87448483045c7c9406580ce01941ba4085850e02143e98240841f0054b6f4085810a0eec0868287175228141bb85e10bbe1a1415882830baa2f3c1c3820f0d422e1c1518d8300d63c1454f420f870e2e44158828317520ddc3ed82e51ade0914124824d15e22a7c5e48595041d35be3888ba90ffa0eec1fe88bb114a0d64b01830317360ee40e083e10e0e1852502c287167125be06d802e8bab1c1430a4287821a021414387d328ea28142ea809f01360a122eac2b7050a3c9407c87e70fa61f84597837f06f22cec59587530e02095c0c283db2b320f82143c10d010a0a1c2ea44e190725952143cca7050e0e342704287850e0b541c68ca7089217e43ed87e70fa625bc357910b22320e0c0ce8ebd2012425c02180610c463f3a4b7cca708921f6c3f387d32292443488d861d0706067475e900b213201841448cb31d610a1e1c68ca70806138416a869f18ae0e0c275837716760a1c6b786af166229f459587110ff2185422886ef085a1d0c66288ef12dd35be8a48f1b21325a0c02c887b106e01f401c910c850f177c3f487db0fce1f4c7b58d6f0542005402a801f1f3e0a1c3578f1921563e5408980331b6601e47e6c83711090a1e78d82871f2d3e7e0f780e089c317842ef86a109c23d2a78bc5e10bbe3c5a7cdc0712a9a4f0c175488191020a2246cc87b11b2208a7b8c36505413d2e53e82f71651329e7a586b3194d3d2e8a486b522651ac607c86b09a9b095cb3c45d5810a04342ea420f8bc60f841078f4a8bab17546a691490d6613ac8984d4d8d5e1ad42759132999f09348b545d5850a027c84a82d5050a0ac417285d50d5e3c6485586470bf2442c01c842b2dee23143c0937107b60e5c15e45d5a12a0a1415882e522923c6c85686b5226644347cd912908fa17547cb4ca78d5e44c2502d0e90d5e439a44bc8c526ee10ea3a4c119131d1ac612b809b2cf109de01a8f1284bf0eac05c954c82670eac168410d8fa604340998241972651d2099c10d140a184c3ed87d30fc22ea40998753179e0dfc3a49294826704340428a050c2617842ef8f9f179e2ce41558241098604cc12b8139027a225c6a6413382662a7a120cba9179e0ddc1dd85e10bbe09048a38a9e84831ff434282f304922e1c1fe869f117e2ecc47780e904bd04ce08c8ccf1ee104363e9824128ea090408686b3140a184c04282771f9a04cc35882570132329a358c5e10bbe1fa43f086b10b1a037474181852a6e0f6412b828f074e358435046b18bc24a5493892830dea04bc3588f47187600e48d486472ded04ce13c940f1e4a012c0994fcd8c261f843e9875316762eac17a8b8901f2095ca9e8099027a1ac62f1812f235e0ad213bc6130fc21f4c3a985e30fb60a148b782771f9a42143589294a10b0a14741858c9f9b425416a87e10fa61d4c8b78285051e0b9484e858d24e246a47e68db3274a109a2c6c37b06fe2e32120ca05010a16341c68240a10300e46d880592cb9137626e86728b1b02140868a0504820aac35986130b1a3d9c8409085112e3dca842c5e10bbe44e2840cf710fb61f4c625916f0d631bd47468c3c8b1b021450282410556184c358858c9ee717842ef86a11e7703ec782c257223d1ac62f085df228d16360428613021a281412082a5055609dc78283770d621acc1dd87d31e760be41c38a910e221634122824d14ee21d454e458d85f21f6c3e983fd117622fc4b589290e861bd461e87b70ad616342dc8a9c9e77425439687db152a044c1c38f730bca178c79d8ff30346023c0fe830b07b24e3405783b89fe708d49a18fc381620baa7b9d0811fe53cee11381f9271a0baa782c2410556184c3e987e11e0a1d4479d4f4b84a2329a79dcbab05ea2e2444b91249e0b1f4c3f0875122dd090630985e3231209e4a078019009609042018f73194e3c141c18f4a9e0b3dc478286f5066a2cf479d8f8387a60c7a120c2790096503c12082849ee7178c2018ca716760e1418e8f4b1e763dc419a8f049e97178c18e82871fe63e0c19a8fc29e4b2cbc17a8b28940b0434309808507761f4c3f086af1e4a1d4c5e78b39210a281435787d3210a)))) (q (q (ReplayFast.packedGroup 6 0x2143e9825927620e0c2078f4b0c22183c2fc8a05033a360a502c5e708a24cfc5024eef833a11526c1d00d2c1641ea6bbc4c716b930063b2960d180135cea3685b8952f132c54b4d6195822a7a54bc4c5152d30f63fd8b72940330f435a82e99ae60ba4500914a987b35dc89a9003066a433a06dc0db1e09301e4b096a694030cd41a490d491b32364287496f844615923cecbd115e215cc1e6925083631e740d8894f81360a12475c7d329411e7604f81b18362421414246b7845a0dd20a9c153103d19ae40194dd123d0d763ff85ba85d335cc80441b18cd6021430787d30fc20ba435b8751153e2ea4124869f176603a430882b1051e2e4414182b706ee1a143f08bcf0ffa1c4422a84c303620ff445d88bf114a23bcaef835d094a2eec0bb91aa8d6f021430787d30fc21d4404282e922de1e7422a84e705f2183c2f385e5153a1a042428c3d186a29dc1f083cb0d6d1e76174808508aa139c8b7860f0bce17945d38681090a30f461a83e115ce0f3c35bc6f50ae64b3a174c66b010a184415882e91a9919ae7b984a3a12a2a7c1d9d08d1751097e12f823e811b1ffc35b85ba810b179c042808d0737027484242bd806e5aba0d8c3bb0fa60ecc6034085811a027c042808d0f3a06c454f87d3057a1a7c5c382f31fe90af62fc8085011a1e740d88a9f04e60ac414182b706ee17842ef86a117660b941478b91057a0b541cd8eb7022621a4436886b26e24ef49b18db31e5218dc2e6866c87370214046879d03621f4c2fc8273056e0ac414185e10bbe1a8416a828f2a862ea454f837717660b945c882bd129e3bbc7d18ced1af621b443585cd277a4d8c335863d0f02360c50042bd81d20b54342896f265e21a4436886b26e222549b182fd1fa60af40898f6f1ac218dc05385cd057d0af61f385a71f4a3fc409f86370c7a128c2e6861b0ffa23ac47682bd114a1f341cd835883631f4caa1809f03613afeb3d8868836309cc84a82d505620b940d8496f806e00f477b41b18bf2582c6ac932f10d221c49b888cd03621abc4b78db31fc106c68dc8fe31ec2044c0d84e1997420be454b479d811a1e746c6c7d32a85358679582e51e4521663ed87d307aa1ef23cec08d013e0234042827305621e745d48a9f05e62e1c1728859129e358422a4d83877644ba6b0c5f908fa3584997887110da23349de8c6d1c31358601b80451e4d253e2fc88938c8e19b443ec947129e4dc4439936d265d21664498a9f17520bcc42c84548f3b09cc15885f9212a0b9443e86af0f3a3ca401b932f10e223344b7cc6d236d1e7643e86af212a0b543ce85f908fa25bc9978037008a3d7a4b7c86910e24dc4466813f18da4b7243ed09504e60ac4172887d1127470c7958ced10e2233463691b890fb425416a879d10b317e423e8859265e011401b8f6090b321a44389371119a04fc63692de8f3b21643ce85f90d6a3dbc01b932f10e223344ba92f690b317e435986af1ece00dc9978871119a25d4971479d8bf23da4985803712ae21c4466897525c9143e311969089db2e3417c8a9089c7056c6c143d7912621ac99742fb848a0a661e68978811b02341eb809b292d07c62cc950a83d33c9459c41e78b0211da0d8c03d270a592a0d7c03d270a033206dc2731dfa3c241988f3e81b3315c57940d3a73e118a046c3d7010a2ce43e9808d231a034c3e993ec81a73c9434f8b31165e20040608b37049a06bc0698ad301b63c34491892d27b2230406c83bb03ce0cf448f40d98fb61f4c43e40d39e4a03e42f285df0fd21f9c12880d301b20a640d881ef07aa08fc89c954c83633c942f285df0fd21f6c3f387d30f7a07c411f91391fe506be792869f16622cdc2628b2f049a20044e480c104c617942fc87db0d0a2cf406e8ad322ea15cc70092571242248c02088e727b24cbc5b08ebf10d22cd410c81ad035e06c46cb84a31036115c02a84310ad22ccc28780d512dd023606083d7010a13b406e8ad3011a2cdc0f494d3167907a63e983f3167204242f085f90bbe07a4997886d112a0bec16a86a109c6443a0f4d4d504ba103c1dd837700820e4459d879d03cf079c10881e88f3b1bd43f9885910ba25ac4bf94330f3a1f148d7408d87ae13b404280dd0fa61f6c746808c81b71f6c3e9856b29d502360608ad30fa6097420783bb07e62ce408485e50bc217e42ef87e907be2cf46c686a101f6136c06a80db027a4d0c6b081c50119363612382d50d3e0bec5988893098a21ac92b894b80824cba276c377167203041eb87d3165e3c94400869f1662252c1dd8d8d07c22b4c12283fd117e24a442e84ed1e1b1c1c91b4d8d81f217942ef87e90fce09440f780d91b1a3fcc11f494b96722cbc400837701820f5c3e98f0d15a609141e483fd117e24a442e84ed165e2b4c1228f250d3e2cc440087db0fa613144a585b90ad61ef2276cb3709da15f42b594e3166948de26285b91c0215ac62d8b3c9e1b1f4c78642998fd21f9c9a29599047e55340de8299005d252e5698b2f167a45d491b8e0087af02141eb894aa35710b42a0494b9672252c9e88f4b0d3e0a1459891a915a61a14940870714fa03a43778b3d1c0230244908b3511ce1604a77494b9e960a1459c869f0fa6094c9d8837729120eec9ff933b0fb61a145988b2d167a169c1f287650fe6315c4a543d7850a1f4ca3a83d70109) (q (ReplayFast.packedGroup 6 0x1d161828b028e7b512415146ed8a3e149c36f87088b1b108428e455792da148a279c5810ac1114e3b18571036a375a1d9c6f50ff621d21c7c5812bdd04f632c82cc8273007c080954c81ef013c9c640d18b02159200dc0d101ee006c2798f0c8037006c07b838f21520344348868f010a265484240f781a2311c854801a81a3006c0688c570a6607a207ac8ef117d006e3e180d1010a1f4c00d8bcf01ee3b1c59d809904ae13cc794855701e903de00d87d32a862cea00dc7d3294203dc09c80d1010a1f4c04f83b30036095c2798f2901eb503409e401b810a03dc04f81390766006c07a80d11dfa16342298f6d0a8a1bb44ca87451ecd1bb63fd869313de27cc5d08a95171a519c37689e288a72e8c54c82f317010ece1c384531ee9006e04f87e10e963fc400d9467269a09b415840f782721a44349868f01ea034404287e1169a095c279809b1e0a523411a80f726f60e547d18447089904e607a87c301a202145e481e9076604e454f4453ab0e0ada09cc09904ae1f842ab81390a8a2eec0c394730a8257e4222958705460ac209cc0991752155c5c8837d04ae04e45dd855717220df412687fb1402026412b845305623e94ac395232a79114e141947f2bbe114c45384c32afd04e650187db0fa61f843a5818728e6506cafc912f28b6146428b864f0f6e04e22abc099030a0e1c9bd40f5aa661f4caa18f2701ea1f8459b8c470a8a1d2c59940f59e4e1a443e98259081e0eec3f0855704b213cc794809b291a030411a80f701ea516c0d1844d083a4eaca83945313fa26b439e89f88aaf1f4caa1825927620e0c79383770fc22cdc6238b2b0ff61d2c5998557124a1a4c3fd8b3113c629f2793c7d32a863c9a7b9c24507920ff27b3cb7905e62a424f1c24b098e16ea4efc5eb0be21a824cac6910d1e0344042899513c60bcc4ef49e38d221a3c0688085132a519c17989e2988f272c6234dd783c654a4a194c47810a271ca33479d87920ef457241398f3a2ea206ec0dd0b3204e409d8dd7188e081c02495e89e4f1f0c59c4ec79ece2eaa70cc3bd16f534a62638b308f871f0c677c4eb2d8128d628584650ac127fe3278682930b09b4138836e90eb3c9c2db45c39c860f1c0d985c28f8703443e986a31e96550c84a469b887a3dca276c69b19dd0346042869501a213b45018a0728561f0c85486950fa621d49f68bc890eb1a545e780f91406281ca1587d30fc2550c25580990e962ea45c8948d1776130c3a2c24d0e891f0e34f869509da2ecc2d380851406281ca1580d10fa61f8454f80e92a8612ac5d48b9107c609243a58bbb02fe1f0c5e7837d13fe2f2412d85c1130a21d42bd8bd115e22f0c1e68979036a34a24ffca9f049235843a247c38fa61f8437e83930ea91d16401837d0a8a16ec376c557124915f62be8bc28d332bc41e68bd08ad30f3c57344ed91d613b22abc96b0dda1bbcade44ed81a227fc2768ba7073628d2276c0d109da14ce1c98d8c89db27fc3e180d109da03e412b80992cf113b606886990d3a1a7c04287e122de386484684ab09da14cc2a28ba305f22a62299c711098a1ffc29982f9049a0df454c835d124a25ac37686ef0e8914ce1f384c50ffe16843ed8685152a2e8c12580e91d8e05fc1ae8457124a24844828933105a14cc0d6855709ea15a45d247c393fe034434c869d010a1f8486a80f90f8644bc3f0809d0a0e3fd2897cff10bed435634c869d010a1f843a5908ca1531bf4625508d932a0be4842c9ef13e617da7fac53f044a59e27f8c421083a14ea7e9c6fd0bed3e96a0682b09f4706441ba939712db09c421086eb0bed22c61c088b1051e25b21c7c38f1b1b1f4c3f0875893ff363406846b193fa27fc2fb40d18d2a034435882848ddb1c5c0bf87db0fc2241445286ec9ed306141c5937a905f1db40dd855881a3034404d95a88f8709bc13690a88ddb14cc58184f506061bb2068d2810fa609649d8838306ee315c59d8fa30fc21d2c34f86951ed23e8c5988a7d16661514068474b8a0e506a068cb2b0e220f9c12589c9138a1a5459c87fb0b421b3416a86851d8e16ec4928921114a25ac473893301a21d14662864b0c6218bc37788651f4a20bc599850f2bbd1d1e3a587c30e8d3e963ed87d30fc2141c7b9853f0dda4cfc112823503160bac20783a506313e8e0428fa2932b265c4ca85f69f47271c4e5942a9ee7141c29d4f6f8a0e4e5a7b4d1a91ac113c612d84f09ecf2a841798b889dfb3bf454e4f5f8386081a79dc09f056d3cae083823e9e5313cc04d81389e4f2494491896b12c21d143e294329e4b02d41674f238ec606d43cc8f17aa52078a786c09d08a9347e2cc8494827b04f407b8d1e9e0b5474a4f4efd974e0bcc5c24ef786ee0ada6bbc7fb0b75300633e94b4969b59ac53e4adb83220dd2042c085296a19f40424a05ab6e5a9a0d8c7fb0dea360a042c1b1140a0212500c09b1e7502160d887d329fe28043e981b12a862db4042866315b61a045ba4adb8fa6550c12c93b118ae2dcc37a8f4b0d3e103c1dd83830d0a16846bb8adb26761fc45a48b4d0e2230026bbc6f50fe2360c6bb8a8894031f4c0d895431401360e2b98e01079e574a500ca010362281612e84eb01363c5a500c1b1010a184430787d304b24ec41c18681140a058c2938523090a20cc5004a058362315c59d8b3d0dea) (ReplayFast.packedGroup 6 0x13c0704ea18b4e168c7664e8f901e16f26f5c6530bed377e2d385a30b4a168461b843d18592436487894091ef1ad46f544cf9bbe39cc6ef84cf0b4e16942d08e650e6e151c48688f7099a1ad46e94ddf899e17e47478ddf1d863a826efc5f91d8618446aa88f30d6a377a766c8d526ee237c462845f000610aa761c5a50b421cdc9e996c90a8d3a862d385a127a6231c47a84cd0d5a3b326f8c5a70b4637c2747c4cf0bf23a3c2d385a127a6231c47a84cd0d663792747cea10692344c2fc80451d1e3aec28b8ed31d9231b4465891d121e168c2d285a10a8e1bd42ba4ea19dba18446af4e8f885653142d185a50d9e13ea73fc0b3005d3646058802e9a33169c2d1864508b9328e2d385a51b21133e73f84cf1a32010c2d385a11dc617fc6514e13921e1522651c42b118e23d46514df18152117a6b5c1dd0aed338e2d185a5028e13f2267c4cf1cfd328e26686b51be1133e2678ce71ad523ce2d385a12765133e2d385a30b4a16841358051099e338c77185ff2822328c6f886b5099a23cc47a937726f223ec463842b000600149b3845f1d1e3a8420e8069016600bc0ab81551d86384c36b8502899f00fc2d385a11be2045c26788f5118e06e477154118b4e1684a0884cf11ea231c6db8ee2a82304646f853ef9016102a041c08326f54fb6322846298fb016463e53eb86ba56ac29a53e98ae60f3474353e1901e5152986c7ff0b7103ce079930c8cd7093433553d587de1c7c3f645bf84b616fa990d32105454f463928540a72b1084284947c875b0eb49ca53bb8d2a4e449dd82eca79f1b9418d46e78dce1b8c3f653cb8e421fb43738542a7873404436889505f94eee07e82d0a76731b49d984cc87af0f5c17e53b391ee23229d5c6dd0db61fb251ac7771469389e3ba83b882eb05b40ba947c9c4b389c712823ea7431c6c38c85f6a73f2034a4187190df61d4a9c9c68909921ae29b9c24926e54e3638e8750a70b10f4a278235097d4dceaf38124a6d71c7c255536985f242a29b0c7d9262d4d463ff9350980b1fec1bf8c050fd54d6e21e9594a6a3092c26585baa68f1ed410353418df631625aac207018233e2040c71d0a8101fe040800100fd29fe53f8b4115120bcc5aa4b3f8c521fb2552c37b15492a06a0c820694ff2a0417c82f514fd2a0659f82f7150106fe40785c082d305bc0b483f128fa08fc0df9484a677107c2494d178a4e345c28f533784920ffa986c68d2bf64c341705333abce048a2c9c185034109562c98255115b139c2df435b8bbe17a43414213899254ba108c213042222b210bc8bb116e2294455821706b54cc62cd87bea6471f6c3e786c2a63f165c3df51efa64a47ba98bc70318b14c560c28374a61b23bc447530b80ba003a339c25b101e19ca1fdc8012a5a0fea97ac80d0d914bce322963297731ffc1238bb8a5bf07740f09026a52710749494b7185ca45d256ccb710ae22b62967c03508554636306918ca1af198c86b4db1807236c295dc6071d6d1d2e390874a9f9f18b47e74a0d8d5a2832957c5a32b694a6e26a950ea52b402ca1249f9a01627e2949c6250bed4a263fd85b6a5074efc9e95281a10a1cec39f9228a4c7065c11f517580ce45d291bc22d0ac9470e05d855f039d46be308827ca11b23d441e46a18ffe533c35c42bd8c020af2256c625095a1a824add4fb12b642328d5c0ab2c8146a67c38ff703ba430203dc2d700f5463630285ff2291460e30086070c1a4bda8bac627276d12c625893b8a2df4d0c0d44fc392ea00e47e1512f80823c0a86bc605035543560da856f187142a64008400a12b481467390bea11b200435c5085a3c2487439c9220a0931ffca685017849a200c2dd927929e5402e20e84509feb1d940d9879a9e2f1d8c0da85710ab11e6e78b879a9fe338049f4956e89bb1f4c12d84dc9f4b183c65a4f6d8e9644ba75ec7fb1d7930963fd8545222e1faa4aec09f056922b64568dae91670f94388837b060a257445488b3183b36bc10bc2170741300e0e1950a957f52eca1945d592e21752456c8ad11452a9655f8aa496170f0c1e28b0a97f3214c4a24be5879e114a5eac6f50fe209241bf960f12e256f2566c09f05612b1e12685ba957f2afc17c8ac6852b1fa43f3829529220a8a2bfc57f0f6d2afe5668c02956b2ad48c18abe956b0dfc55a4ab392661e0c3a04aaf99ce49b2552caaf154a2aca566c2f717a92b1e1798bd6954b0bd45524ab984c2121c8874aa7958e2ae45534aa9959a2aa2563cac705ee0bcc60e4acd97f20be45f24ac797c20be45f94aa995522b3255ccab905ea2b1a5fccc2105e62fe2568cad11eda30941798bfe9edb4c7ca224ad19eda2b42683d63100f92f9617b8be495631c3c5584abb8b02341a554caa905ea2aea7b6d31f157d1a6e3f0869b09d93d9e0ab851c9e4f4f04b74851e9e1b4b8498496cd22593c169e085229dfb1ff41fe4dd78c4a111a623d2bb0d5e4ae25d0c35f05612e36805833521ad2e06370831c960b03ec25d4a018666412239ec6052cb50a56037873c80eb009c18f40238046007c00a8295268a01d24fec3bd07920f2c58245578dc2155a4fcd4270c4a11424f7c70718b5278e302898e932b0f2c80b473d8fd21f6c3f387d30e7921d605780ad047d097e3f487e705ca0b9c12f413d8fd21f9c09e8f2527851f0e0ad83a70631))) (q (ReplayFast.packedGroup 6 0x53dc0904cf9871a57ca0f2c1b3078e079266ac8111cd12d66123856f261a56942ac4a8d951a0be45ac4cafa82a1c22449c60705ae1acc4494c9b85ae36ca57fc9fd16162bfa589c0a9162532161f683eb195d30ae182922c984316b4ac6438f8a0a0e3a4adc2f90992256a1cfc2b9073d158e40386c2838f071c2868562842b183474f4127804e007c18f8319278217ac9cb844708924a2a090c121042a049a3cac229046e068a379c6f30cce1e52109c0e90425156e2dc95a50ab5307e26a935a983b1dd4a034c1b866a431a5fcc3d3081d05e61e2817896330bdc34587ff26a2132c6154abd8c1a18049384aa98c0a17fc3049318947b4e5c99f4a0586fe0f2c37a834e871320341c4875892f3566c10248b3813e069a386d4670d850a2677a82888db30fbc1f8830516f10e6601d81db019d0c86303882125750c3e36c8dd111660bd41f683f107320b342f883ef0596009c1908dfb0e1a39dca1a8e53083218fc19182650fd21f5c73886c30c3e58cc2fd8b9117360c3c4a348b39ba21c3473b88b30d5e39c2459c3eb0e1a1fa43eb86c317511b661f8839907de2de41f682cd0be20b2c01383211bf60c145bd43998e1a37446d586d9073238cc1f783f116f20fb45bd88b3060a37ea459c7df07da1f5c1f5965307b60f642cd87b687330fc41f68b7b07d62df43ef87d707760f041cc8b8b1bf6594c3dc470d9ba20fb41f883eb0e1a33ac36c884f9c322df2386cdd10646213c64280591c6633ac36c8dab1a6639f44408d37006e1c3410b8cf891030fb4114823107d65ab41ed83d92c724d1a427d5af1c6634dc6998e7d1c9a1c361f683ef1832595a36cc32305ae36aa1acd2df1eee077c7d5413b9102326c007835909861b646ad87e7047a1f542d4822b0b5e378436486b502760a9c155809d05e24ec46b08aa8827704ec427835909861b646ad93e30bc21c34246413b86b2003c6f086b50fce1f5426186c90db2356c4408c9b009608f48d782a71b1e0bc409d955f1b720b5c5c3413b84561f5411e87e706b2003c6f086b509861b2466a813b1889213e1ac84c309290d66756888119360d6466a86d91ab6004cb6b911b109d0d66736800f0bfe1b646ad8013008610ac46288cf108623249de88b31d32012c06080a906b2363c15391af09250d6673686d91ab6004c0218359082a099440d8b1900c23a22459d3711cda1b646ad80130086003c2ff96ef08fa11ec6dc8cd51dae36ccb2593c905ee3782440ce6d110222beaf8930a91031b646ad801301e23b6419a96d31c11213e76c83411c511b666738e6c8b7f570c4ba43a18a5658aa1acc147028a3824b688eb8843f1fd4502421b8d9e140210bc0a7042e17242e38881057d085e997821710d217349b882be842f3afc997417986f60c1438887650fe21bd460e889b12ce25dc69e834d0e861e5c2fd8179115e0e8410d88b30d4a1864108c0411b7905e637a87650fe20c141bd8c1d12ee1e5c33187990ad61c444b387430bf6226c69e834d0082058c10b821112f221141a8872d114a0d646d78b030c3e08740bb821f02f222cc34286a50c822fe46b285bf0db20e349e246d984c601046108a3d18362af43e8941b28a613d460f86d90ae2219c4278166957b198c36145bf84c2096c2df85c10346130c409807701322af4092811f05b64f0a6b2cd6504c20e54a2c4bf98ae6059c5fc86369acb2db45a988150d8508461bd83050421307645088ab183929062b98247181928d69a8927926d11dde3828fd28d3b0fc434e87ec88e7519c364443f8dbe506a068c0d10b16130c2df80d08397072ca1240d18b4a16842d3843f1852168c616850508e211145218a410986115406881cb038e00bc0248a3481a316942d085a7087e30a42d18c2d0a0a11cc5218a4108e2110c3bb80d0949f011c73f4a358b02147a47bc18711e7093c0d144cfa6ee10d2239c4730c26183c2678edd1cf2359447b88f2899f379421f84730986183c2d385a10d8a30c221fc4cf087e130c2c08a08899f133c26189bf8b1616fa267c4c3087e168c2d085a5099e30da38ac7992ace3bf22ded56707fd10fe21f843d08e3130c225443fa70a16f42d085a5149e29442d18c3708e6130c21f8a3508ca123430784ed137e11c221fc5a30b42169461b84650b4616842d28c37098610fc38a44718eee17dc2388566a70b16f42d285a10b46160461b45bd8b16130c2de536788ca12321dac1cd0efe0ed2734c3910815379635986ad1bc937ae38e944e92e7107c3078dea8d3710f473444cf8fa61f449c24473898611cc34d857b0b7d11ce23993670d3511cea08869b099e167c2d285a1098610844b9844d0a0a293c286850b09da12e425f84730abe1574113823b2b72149a4b9c42128221a6c26785a50b42130c21e843f149e1ddc28584ed0bee11c49be822f12e5509e21e89310fc212e2a12c1c7005d50862d085a70b4a35bc61454118b4e16842d28c291ade1a6a9b3c5810a3913ce23584f28d37169c2d185a50b42130c34d9367186e30b46ef853d0a7608d43f084bea767203ca5053678d36162c28e469b8d36296e12d8a6c8d3716842d18a5b0b4e30b42d28c370842133c2618ddf0d3612fc11a93d1289e1f8439084b908ce17da38ac4b909761f6c38a4ee3839a55123bbc7770ef617da769c69326f93b3676a8dd29d87) (q (ReplayFast.packedGroup 6 0x111a180c24f02d2069210dcbab22da2f3a0f3c3f101fa02ec11f41af879e303a096d325188d03362848522813b02440138141089210b4096809d022e06bc8869107211e187c31b893b1286251449f88fb108223e444c93bd019a134c268830105fe58cc74b866f0ae616d424b83cd1b0a18fc3219101221223a423b89610a9e15743cc821b220906be9e98c9b118e42649b18ece825b440c0d79090813b024401384490d8a02749e9910d220e423c7c5861f0c6e24fc9de81e7221216cc337879321da04b45368bc883cf18dc49f93bd1d2e1204880409d918e4d8c31b861f1cfa4262048c091013a17fc6a386b503ce39f49e941e78122351c35a8357013a17fc6c890990c3e18dc4a188cd1d3e3e5c0f390ad05ae3d926c8c0912d5202726a3c357012202742ff84491a8e398c8994d478bfe112435796a92122187c31b893b12864dc49a788cd11da428c0f38e9f1f1d0d5e1ab809d012217fc9e986af1cf9326e35785ff1cfa3a7a49cc5ff27a50d5e20e806904d6012c0178091013a17fc2248357230e4c2430f89391a8e18e449d8943269e233464d80b1237a0b5c78a4d478e7e1cdc8a38a03261d24e6048844906ae461c30f9309083a01a4135804b005e02742ff86c50c6e250c4668c9b01623dac49c91bd0e7e0b5c94282ab1681326e2ff8e9f1fd124e62248357230e1074034826b009600bc36280b11ed646f416b8b4117fe5b5c155875686af024404e85ff0d6a0d5c8c589391a8e18f249cc73f0e6e459c501919286af024435a809d0bfe06be30f967c813b02442248069083a06bc8bf92e50c3e02748dc826f03ce3f8c49c8357221924e649c95831a01027604881af22fe187c22492e505ae0274886918312722aae49d8945269e21cc9ba932e813b06bc8bf82d70122112497286b50d8a1074135804b19363f8c08b8e69168202745554c9b883a01a4135804b005e11243628f6b013e2d021abc04b232200ba0f3c26f00d210740238d90835f06bc04886af0bf61124737861f0c6e250c49f88f9277a326c13783572206441c0f38e9722010d5e64d826f01221abc2fd81af1cde187c31b893f277a1124034841d00960d5c01792e1017a3a5c96d4c9b81221abc0d78e6f0bf6187c31b893b26e24d3c476909f06ae46d2476c2d70c8e35fc00582be83cf11248818069083a293c7c593c90cda045c84f863f09a6134405e85b3092e079c884435781221abc2fd81af1cde187c31b893f277a24ec9b8844900d210b420e826b009600bc0508357149e02c44808c9b1d2e23b46cc4c9ba5b229ac8d943578d5e17ec30f8637127e4ef449d937106ae3f7464d91b3017a04a496c43578142464435785fb0c3e18dc49f93bd1d2e251444c894311f2210449d934f06ae3b6a476c2d7057d0d5e06886430c82191c7d08da9022e19bc26880cb09a60bfc18080cd1b0a00042da83cd11e223b414588c10f9a0d5c48f4e6f8bf61124034841d22f245ec847826b009600bc737863d127e4ef474b9177017a453c3238eda9cdf1cfc39b91632302280e1559616835f024435785fb035e028c99741af883a01a42248091035e011c35785fb0d8a39bc8bc861f140618dc017893b01624dc48d982d726d939be020841d00d2112404881af008e1abc18786c51cde075c80a8a03005e02b4057939a9cdf1abc22486c50c3e24e449d893f269e4ef49ba8e9705ae280c6ccc04700d21074527802f016246c20d7c5fb035e34049978f9d1fba00c430f8939127624fc9a793bd26ea3a5c16b8fdb1dba3e820d7c6af0bf6028e4368e7710d50246224842d0122460c7b7960b25c645f47378e7325ee3f8408b86b3014600f495d81af10e221b46cc88f9112a4ef426882ff060219bc6c280f505f53dbe048844900d210740238fd3005e09bc7b74fd381623dbe7b792e322fa4bdc44991b69edf460cb054091883a0244135804b1cd211248af86c5013e3d2a77ad5890ead39a6a3e801b05e1025e7349306812311243628069083a442c6539149231a4f4c46493bd0cda4f2404b86452156024476e9126812f11248988069083a19b49e486452156449c13780bd149e00bc7ca8097022e2a2276ec26f017a00ba76cc4470bd211da76bc5970a4d11ce4068472810b0bc49c8808513fd393632a8e4c9d7f10742218f6f0bed3ae620e84430e9617da288c41d0886062c2884ead8bfe3d9274cc695083a4e44176823527ce1954288c53f0a2217da744c5ff0c3e3c1a55dcabb0a4d39fe9838ecf230939f646388c91cef4d8c9de8e719fb218da736c2d51f9d39a608b8fec9ca71f443f086c89c9b2b0c16680b505e138ce245820888eb11d49be4e29919e230a70ccfcf267e53249d6947e9c134f049d64dfb8d26375a272c0f905e103ee07d869309ca4df26f2c1871bc31c7429f4dd1848e15bc2dc4dbd8b2e0f826dcc655196135de3bb938c95b7092c6bb43f7830a44e21aac01b0d850c863948ada85b74754198903a814b20ac6db40a3a57621b444a8871108221a49a78607007a045c35981af01960bfc18083210016028c05282db048a0fdc2e6864305160d541ab94689b5f187c6504a3d947a51fa6d5d5851a01053e0a788629b1f0ccc1a28349207d35966b283310686490a6b2d06d0656412a6b0c28f05e1356e11a8227012a05cc0d14d3d84b606141c396269a6f) (ReplayFast.packedGroup 6 0x11860a68425118a4de447d881b08c210c4b124b4185aa402c85f82d72126027ca3d4afd883e448c32680ab083a44542109137220e2334471846308c2154424c913f225a4f4c30284852285085e01e8216904300dc3038821265d2b06408840a95574dc4a0b43898e3e0e22546c51b092528f69ed842a936726cc7168a4a82ef107420f8176940f136429a45598a5a156229ac41d083e14d2350c24b09961a8226dc41d09aa112a0bbc4db160903e60bb80f913e522661c18127074a102212ec5e50bea1c24a2f40f9a80203e412e841d2cf204bc2254177913205dc2cc89ae93cb363c6b249cb8b1626e24cbc3670541259e344824b0d41150e12995ce82ef27cc4b38176824f09641c18185024e0dc20bbc997048604142fa85e50be617b420e842113ea28542d380e9139622c44f283e72ac21ac42638e01124227ac416817702fe550c4fb87d10a8527ae20f8421036a06cc4fd8ee313d5259e2cb889993e622649ff896693af275c53387ff14dd275e3fc87fb14c9259e4e582532b9e17d42f284210e12147244cc9f3113200a400e80e0929f131c2658a46913322644e548f9883e1084b4448999132107c24784e9140d226635185e50be64cec34188959016550a420cff719ce40a2328c6510ae215cc52e4651937215b44db464f903620c403e4641830e14f22dac59709251306381858c820b1a7c20e841f020a130229ac6930971144617a94e089cb177c2f5870c899b0e2cad944bd849e5662253c259102a0e0c9d843f7849e3d7a1ebd06b21f60d2496a430186020d146b24301860240341978ff886030cb41a390d8821f183c08742ff97962f345cc8179171d0a66123856f1ae508462b982471415024605d8476810b02440428211101a1124364864f083a01a46fd8691138e35da108c08518ae253a0a8ca8d16e9046e2b98299079a301c45c40cd8c9e19443f6409785fe07a2042c09b012a0f5c2248211010a2db48878284810b046c1eb821100d20214048844902a22a245b989d7083a025c2a28b6300363d2c1788bdd05da4e5407e816b019a195428f860f0f5e1a0a04bc0971fce4b842ff803f2cea39fa0a8c3d704222a245b9808501221124263811716ba10f45b185451fbe5adc673815084231124048811b09e22cec20e8c010cfe19dc00d86c92ad21f445a6960917ba144453e8b37167a2cbc599854517a905a643a8f2a810b0fdc03480470136046c0488449083a006c36495690fa21f544038b4d010a3dac176960917ba08bc1138235297a36e40b483011802084474c83a52bc60e521fbc069008e026c1eb811b012210744eb828500363d2c12c82f11ed63fcc176822f047a52f432a848b02d244a410443d781361a8c7a583d7023602441fb880b00360bc4176822717f239321fbc3f702361a8c0488069083a006c04282ed2c1203f432a86830c1e02545ee80cdaa0e03321fbc11b141e1a8c048806906b6111a1ebc6a302360bfc3518c0e85ff0a1417ec01b09c9090622187291f45084671989788237046c04d8fcf0122584c034862d27e20fdc20e826d012a00bc108819f0482532451e947f267e0e0c14293952995090617195971585084631683f7267e026c22482111c320dc45b887d10d9251d41424211883a01a41368fcf02360254017933f0892057c189853482a3090489641278fa24ec208dc62d00d20fdc7e780fd004e4fc499f96130892006c3e082c5017a02e408d831f097a08fc0cf93ac82371c8c07e82c5017a02e4093823f033e54da087d42b0bee19543e040a38e3e57b2048c4490122119c420409182a20674048409d953e2b045e4409188921b140a8809105522ce2048c5b501220b540a8837708ce1c0421680a3013a1c048a091492012442c02193f72d4a233c46388c9224e226447a93bd05fe0bf4336866f0236045c08786410fee3e5424082112289028e16a960b014641dc97b92ed00820f5c997887110da23e444a93bd05fe19b4337811b022e043c32286410fee3f8496e848125e208462d98793099a0ff407a84a68147582c10880a3265e000402090150c3e3c746bf4211a2fe084483c45b582a2119c22485b5055221044b342118c3e08424b3c09105aa119c380844912ce582c8bc92e30c3e2aac31b496788ce1c04224809d2261241eb178d0092071784b2c48a9875a10143f645b588ce1c0422486c50b6a2ce229acafd14790a1e5ae84c716d9024623384491082054464d809106ee119c38084490d8a10b404f809b033a2d0453f8a89221e0e0c62b8b6d16922dcc3fd87111b0a351c6c88b5d087a2d8c0bf8535120e240c4548967050e2c0a6c8c4c71e1936163fd824b01ce10b42a28b630a1210f428f8b5d0ad61a342638d969a8f401cb05907486430c84653c15f272d326e1548fce827f4f249ab813e988f203ca594151813e054422486c5129d303e04d8a7e91d3062c6f0447581fe11d2380d183231a44342fd910a8df71bec38085f68b6b16d46534841994e460c2dad60b021b16d435a810c82a3027c0a845b5a5c61acc97b455da2e64c4a0a8c41d02a2024400c8027005609649a194ac89a7132c16c415182a21f44a3a4151a8ea01a431693f11f9e0fac405815101fa57cc12c83f7224a08fa0a8c09500d218b49f8933f1f9e09b420e802f268a09640a881a488cf027ca16435788ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b61bb83831dbe28ba2c8c4db147d154e20e844a82371184012856b0b2e0ff408d80f913e6154c66a8a568aa7154c2c7c41d0b0b13a422545538aa6161423880e919aa091c0da8a2514de275c53a83e90d1a1d8c093852f16b1161620e84eb0ab3026c2264553898a131c23893f919aa29ba238ccd51349046e20e811b14b211c424ec3cd1006091c0da8d730b72058c491945f12c21bbc3cd421d9006091c6b9833d0cd5046e40183e3048e06d42d1841d0842126c04c821d093a4ab42978553105a046c40b449d83a6126440b421d81321074210821d0942154c956449b879a285210ec21d10060f8c12381b50b46107404c811b094235cc335833d21dd0ff62fa85e50be617b435841278b4608844318937122a156208dc099083a108424c849b093a4ab4110852d126d026620e841f08424aac29592b2804b11842fa85e502361cb4012945f0f661c22012c11b040200944da854513950096016851b023617d401285ed07fa0fcc07c809905460c74093838d080a161428189d08b0b046c37a82150a8a276c2c889d4842b165c52c41278bea00b418e841d0842049c39d915d245e3ef491892332192018431182150a56225a093c5f5005a0c7491c850306f6289a04cc02d02c60eec2fa841f08420e0c82c8127063e3e0c3288a591dc62934229824313a202644cf43fd8402058c1dd856b13e60dfc3fe824507fa22ec45f889f10ba28144c088a70a8a26bc2c28a6282370eec2b5841f0842046c1bb86f702c6080445189f30b1e0e2c4e0897d117e2174a38898114723b8c530497d923e0bec7b98a6714ea1fbc2c8458f8402228c4f9816306ee15ac4be83930b1e2742453c41f084251c44c08a331dc629322c7c58f160627322c7c9f3077615ac45388a110ba22dc48f89af0b1e26044d549af877615ac3d685910b0626e452e8981848a06d40f1497d8776295c4e08a2f048a2c0c453885d13d6078a451c38d0722276237bc11b06ee17d42f2945f0f661c2437b947911460e442c7c3bb13e616145268a6314522c0c45088b7123e0bec52e858f136d228e08d945f0dde1ecc2fa85e50e121bdca3c837707760e444f989af12fa29644518b0292fb15acb59879b12fa260445288c116060bec528858f136926be2b58a312d661e6c51589810b1e230417d89b0914715ac45188a112c222dc48f879b0b1629a23cdc7630fee1e622c2c41f08423b8c2c283dc8def517c2fa85e50f661c2401689fa82370eec2fa802d083e10842cc811b063a0c7c771865114ae028c38f86f7099a09641f046f7949a29643b189b5036a15ac20f81630a361d54af587ef14a2091c14c879b0986567a328c5f5005a0c7c1d28397083a2bf428d86f7135e2c1c5a08b490ca23f1c19e8f7e9693107420f907d067a49da5a0d1a3067a407a583c41d24ce0cf483749af883a107c80090ff222242847c68043015219341608885119a109237bc41f084214ac37b8b07220a40148908f91214a4ed44d788c2960f107c210833d1f0241cc83f865120412bf62fa802d063e0e941cb841f08422bf4583852b26023fac89e91bf0ca24ba2583c41d083e4bf47f292d7223a19448dd4afd883a107c57e8b410c160cfc93b8fc723462c1c9334b41883a107c87f911121423e343048b079d3e2aae55588c495fb107c210852b0dee0cfc88291211f22429430493b51d3e26be89d88c526f246ac24c848522551bde20f842124fa438c7e491a524d61946054864d05824e94636411b883a108408d8b07135e146c281833f15f9140e20e842124a614ac926411b8b2e166452b811b0a3651e4513841d0842296462b89f306f248e49178fbd246248cc37b8c511d3d046e281945f0f6629643779479144e26d412386510cc6315c4f9837902352c1e20e8421132226bc19e8afda46214ac91949af883a1084868852b2199264620e8421208a14ac82046d58b3226d2328c41f0b32162c2c08491136a294452684c31811140e2c58a5083a7244c2d2852b0a62074a230c41d0842190215fc0450c1a350c583421f883a11c2014c029003b179400e934c82cb16942d18502825f315c4f94029805210842cc80ab82e2147a014c2bf0156402c014841f084205942cb851d0f62124c246812f297905962fa85e50842118428f851d02c61bbc38493b30b6e402c0b2809f13a905961dd900b083e10840b2809b043e264c32889b704964c449818553181916de805809f13b5087e7718c5707b90596123841f084215cc3fa8a41043e4bac98893031e4616dc36a8cdb0a02248c9ec816488c3402c2fa85e5084226bc3848523033a17d4016841f08c20cfc1929255260a4bbc18f8c6d072e0e944628aab238111862fa802d083e2644936831f18da0e5c1d288c526e211824d7c5f5005a339c4d7851b20ea0cc419e924524da27ee1c5831c935f10848058523033a1d5a4c8d23506664a42230d27f282e469a15fc0ab057e339c95042bf81560cdc1a18ce7201649b40ce9074815700a42f9841f0842448c89b80ab214e0afc87a82cf05a203e477183cb079227ec50a89af0aa2167489f42bfa20e402c01482bf007e010c7c9900703fa026c18542bf8156429c20e9115084244dc20f9123220e00a42f9841313220b3c16881051dc60e944fa89fb21a6116c22c84608157107c89180ab0c9a2bf44428b41057d) (ReplayFast.packedGroup 6 0x1dcc88c425f849a28d209ec25f027915664018ac68107060c041455784924da22a9c719268111d634b847481a30344682453581a2396a298c0d1192114be0688eae8a5b0344755451181a2380a281c0d11a9114060688eb289f3034474944db81a23a92268c0d11d6913060688ea889770074135947c89730f1c7fa44a1848e35ca24ec5eb0aad126e1bb9280827b196409e44998c0e21f2238c3e71dbd118e1de8b0a852b189c14a446190ce231474f4453877a0de4615444d81a238f2217d5350b71109618291ce84d7271c135826d1599108671383d8883f03a49b9441d8ae653820bfc24902fd104e2b8879a87fb2a2c5428545150d0e1635e86bf27550d661ea8208861b187c300863885eb099430f8c6710cd0886021822084bb010c0a38221a81210aa10fc3591f6900a640094d8803b007401441ad900606b210ec4870409085601c965e837f10bc27c9480835b177456341778bfe3ac430e94ae829f0f2c1bf891e825f00fc18640ab849652da012c3c728dd00762308025003a06fc4ea401d93ee02ac00e85f50bca10842a2812f1382147428f81630e1223e453081770776053a0bbc1b5083a05dc40182990986276404f844c82ef27cc405954313b104be055812f004a26aa097c12f077633541e489f2825f04bc00e84210a3a1bbc28f816303aa15bc0da8c3927b2248c0d68247083a05dc2c28a7082ef4c349fd84c5134e05dc52541d58ade091c3fa8f22835b0074260412f83aa06b4401812e83ab00742c641ad8e061bbc00e84210a3e058c0ea81ad0ae616da0eac247003a107c531821f24ae53e46c141ad82c61bbc20f84211dc62ed42b096e9035a1d74a3c8c3910aa2174455897f0f3228ec6118a30837f108400e851d0bea179412d81bf1bb61c220bfc68912b502ae00e84210155007600e841d125d049e8588ce723b1046e1278205020b08b40d24025813e402a00ec01d004903eeb64842481f30e4c45940998fee4dca012c58f01f600942c583fc804b026401283030ad610742a2821f0aa6114427584d500ee041412593fb0236249c49688471182049407480e7024e165c2cc89b301f103ee2c580990b4a0094181856b083a107c532854514de165c2cc858128f229c44dd8a5f145a1fd412381b50ec60f9c0bf81d509221134331809b1346085407d894e842b1d8c123849d141627cc1dd8cd483ab091c26184eb09aa38044d18a47298624820e9c80105ea1aea093c4d5143d046e17c82f701f227cc62b8a24820b1ffc2a285a50ad6107420f89a528f2165c2cc85811336269c4c989a107ce05fc38b82470ec606d4016899d09aa03ee25d84b901c61a14093402d8ffe1314344802c813311844fb402d926e24a46e8402588c200b436a802d004a16642cb89c2804b00b4012858b013216644dc80fb0a8a270204cc105044200fc565809881f733541e589f2805b162c01680fb004a046a0a7c3c92ae627ca08dc5450e5a1074210859714d20f3c12e851b0dea4b0429592b081f700b4230858b14a2165c2c08a59149a0f3c52c82470e5a108407d852302c6114a07dc5f514a900b62c584610ad6107c21080fb005a294452682471dc6160c5198a590eca390c3fa83c70b8622ac0b1897728be1bbc3cc402d81f6009420e8421023600b4110814f0a563e341a283431fca146c7bf414f9f220d141a18feb0a363e02016c1d303b600b420f8421029e14ac890907f068a146c980414f883a107c888907d068a146c97e402d83b617d4016841d083e10840a7852b03aa146c4c8900107920cdc18e831f13e6085482841d58a5610740ea90ff068a4b5a0eac0a90bea00b420e803f084a2314465937912a2118c2e485d303aa140c88e8337079249ec18e838313e507561e786f8829f1074210821d0a36053c97f83452225053e0ed81d5048e14c41e78421029e44141a292e8829f02a42d28413084200fc21288c511964de44a8846308be17242e985d70862128437c881b1d82053a10ec1db0bea00b420f8421132240141e48337063a0c7c4f99057042b3b8c1c28a6083a7107421080990152041401f8425118a232c9bc88fb12a2118c9f6845f0b92174c324864b03a64ab495f8499090a4ada0e9c2470b4a15ac295852d0a0238dc0a3814b03c6418c42a851b12664ac43fa86f8820b107421081048237160452e4105a53e14ac94c40fb823603ec26d8a4281f7046c0da8461004a15ac23881d3147e03ec1e6821481f70414510841d083e08744cf80fb160a294c2618510843b041451082f31d0e538452984c30a69074e0128461036a046c238856b03a60f244fa810502ee26647438a071445074e24d83c90ad6107420f81d301c603ac110821d29c2130c25d8559133908764018247036a15ac20e841f05ea08746b984c30976291c794899c843b15ac10e4221883a10847e8852b1fa908760da803b019620f442188f5119e1344212821d21d9074e110809910060f8c12381b50b46074c1ff82f510c620b49ec892116c243546e880a90076032c84684d084431074210852f0a624ab20e9c5a3083a108445f88b70442074c29792ac8937091c2b580e705e616442cb8a4b09361354743853514e117b66ca93368b230f8c95788bf1c5911c6123841d083e03e44f9859119aa2894524817704b20fa423880e70bda10343e984d50971)) (q (ReplayFast.packedGroup 6 0xca41928d6c8b6f0b143e045798a56208c46b96248aeb4cd4262c3251c0d10a6214800e80d301a4141930b098915466ff833119f9131603485ad0b5e51fc2b58e470a4d09a6652833318f504de56a8476819317a4a8e40698b6e1f9c00781d700d21cb409b8269061a250c4668c6d098a1b0400389cf199258140fe80c91a1913161868943119a31b42b581630a3e0cc44e0426980d21cb400785d1140209a209bc5b700d21cb400785d103ae280409b82699a7607662ff8e58826f003c300830d128624fc46693bd18da38d409b8e7b0686273a09bc79327123384505406983ae099400785b714020ddc0348269026e1b04673819d106d04de2d48163001e0764307813684d3003c2e88d3b1a6a349c2ff93d3119e231c42193630c6e1ad43578d4b1ace122423d89cf0bb235140218b1283b318042e886ef0ad616b42d593d3118a232c463866906864de447d891d26c65ae43708cb51c7e18dc31c878118c2051c71d82690aa2174c2bc857509fa11740ec84c4826f15ac115823304121b0400785d10dde5b14380813719ce16a61a18e34826f1f743ea856b0f7a16a42d6859f0b5616bc6298d3b1a6a1aac6b3841527a61e4c48088c516422c5c5888b1d164e2c9443387ff0fd61c3c3448767026d276e2b68ad6906f34ec6448059106d032673d86af1ba901a603484e909d616dc0eb8a010fce08f417880c9071a276c0b1819d139e1c0450f8f4b1ba9287e9e995f1119e348463549db801e15ac11c85ad045616ac36081a30a3e345c04a96d10282009c50f85ff13b5287e69d83311bfd276e11081d103ba03844ed40c980d213a42758a010ad608e43f180c9033a027c28f83952da20dd2064c23d0fce0bc40eb82b114fe287a034c06914022852034c5b70ad61f9c3ea84c300d21234307940b0f6217c40644069898601a42254a218d5a37b2034c5b71442058c2b585ad0b5616bc22a8d1700d2009c76c4a218ad616b42d585af139e125422a844b016601a476c48238a56208a50fcdd52be231d24e6c5ab0b5a0a6cb5c89cd1a15282e72b96ef1b59240632286471a8a5bbc69145b79402003c4e1856b141216dc4808cad000e058c19a85252da234b2480d60b141633222dbca01141215ac2d685ab0b6e349c1998dc711275ae428e45b783ae003c500823d0fce0bc450489c3112612242db8d3b1ace1e344d98d568b6f003c0eb823d0fce0bc450488930912270c2e88ce71cf61abc6a985b6893312646738dac89330b5c6738e7b12021264b194893938617442b58a1f091a5bbc50a86b50c6e250c46693d31a7639ec4498dac943f1744aaf8483142a1ad431b893b12864dc446693d31b5a29ac72b4a159cba339c6a54a0b8692001a504c00f138635b4b058e80940f15ac293413f9be63a8c6e186af05ae04fa500ca0101e20aac11c822b03452816b5c851e940315ac2d585af04f609e4a07955093f7399c6738d5693ef31f46db49f580ae193a4f9c08b005d11ce12685450e1e11ca4f5cce5066632ea4edccad2d7632a24ecc0590851275e1998d3093ab0e44af649d19c0e0cc46ab44c5898a30924e6cec50692354214dc29b1a3633a41998cf485370a6c70a83311ad9272e02c805b0851270e2fe86011ad92706b688dfe9377165c381946093732e341a48a00936f19dc33e85d6936b02e40cf9262820703fc08186d48a7714ec0c5853c93671cdc9e989999196231c4a8936326711aee45e89550fe61a2c26593e9137a266435d49b1869240f241bcced006e20dc43849af899630924d5c58b0a4d269eaf890b4934b483419991c89347339c90649a18966123a4cfd1e921620ccc8e2499da176339c9004105849e542c0b88104929b092c09148918ffe1aea425c24b01ce0bdc3ff868b11e2239c448884b12a6500c1708125024626f435d80590066191c2fd8671129a20de41b807c9337141429e49998cce0bdc345824b01ce1ffc2d083e9117e22dc494884927be4d442dc81250246500c17087850066029c30f89330e5e556a4c9d03b20460ccc7fb499180ee26362748454930308c41148b5492ff17740d1407180e2362206ec4eb01b925f63f986f506fe1e5cab396b492cb1dcc38188050ac2259428e8e8d0cf2142c2eb49798b3225de43e820692b702f432f82ce86b307041ac494fa1fa0cd4865492f820600ba48aca090d2d23e60da82470ab523d6265824b29711c86264916a8a7714ec609872106390ebe1d783dc915b1f843e987528c7b0a94821827c844b15ec2e0822528a518ee31e85c70c75229e01a807c8bab189459f447386fe1754b07401d803a11ca087c01d021d1bee00e86fa89cb007427248a3803a2f723bbc01d0eed226600e8a4e8e1b007438641cb803a072a44bc01d12f105d600e817490fb0074acd4863803a4e7a41ec01d2741205e00e916e8047007401144ed803a13b206ec01d01b91dbe00e96008e2f007461a46f7803a521236ac01d2a0d1b1e00e942a8d63007458a4697803a4a6a346c01d2b71194600e8aac8c9700744c64649803a520a313c01d28cd188e00e931a8bef00749f945f5803a1dba2f9c01d270d179600e93448bbb00749a1402f803a00ba2ebc01d0bed170e12d88ac8b6f1e343374591983642ba2c7c80d0d8d12762f1849c88270f3420941d38d16074a180c3bb0601163612c88988ac3) (q (ReplayFast.packedGroup 6 0x1c3f186e10c261182063c28900ba001c078822b046605dc102800f002617440638a03261608f465c8c5f006a33242ff9352847b08f4003822b140605dc09a8013001e5bbc1958c8f01520e6442188cf1d623222195d30b001e174400996ef13960d341958dd8869b004c0ed811314ed0cae0548419007609943708ddd028e207c43b93af06a20caa063c1770572001c20b8ce5018e446c65240c783b600ec0548ec5028e106c00389cb069a0a946cd8df304ca031a1a6c9cb007602a4762814708363a046db88c51352206a144c0f11c7e33dc20d81470b5605dc66196ef1c7602a400380f119ee01747258a03190600d402a81a104e60d3444d88a10dc21f9c11e87d50b5a08ac007930b0ba2272c132828910520b5443d93af06a22c0c18e80272a3e1b0c6e7840f026a2a9a2d5c05d1c96184c37080070fba08cc3f183b708c35b9c522831b00323a0c13e405d80260d1c2d78cc302ee369c133805c82ef013c00387e7047a4d34a0785e1054a0bc461d405d8b5616b407884612d72004c1a385af198658e47248e3f0d9e106c00785d10bb618d4462817700ba320a0bbc5ab0b5a001c07884612d72004c1a38e3f0d9e106c00782ab29e238d42ef81772c6a38e22edc0690276191c3268e4908fe38ea2d7c013068e38d40038013068e00ec00785fd292a16bc88d8c828b5f003c4e5965c88c301546fc834719e9001e0d085af1c62001c70b8345068e004c6984007834216ac2d680551bea5ae471185af1c621b3c20d80690276003c2e885fd000e176c3348d31281a32fc3aa8da304ce1d9c717847f1c4219342308e1a8ecf06842d78e310ba216ac2d680551bea5ae471186cf083618d446284271c351d563ea822b074a4ec41ed4669834219a22edc0690b2e04ea003c5af034238c402a8df500d204ec00387b50c2a01a409d87b51c5e178400785d10b5616b4b5c8e230d9e106c0098e1b2732231431a8da3074a4e9c01382d0800f003c0d080690276001c00986111c5e386c2cc85d1034216ac2d680551bea5ae471185af1c621b3c20d9399118a18d42ed8da2800f06842d78e311a620d240038cbf091618522d7c1a10b5e34c4334cce71c3516be0d080551bea1b843f1823926160a0c1b9832b863a0064140405580aa0cbc196832b0536346c0788d6c853701a409d82698a361b0202ac303034209a419a80551c2e19a47258a03190600d4007930b00b201f441c88cf00bb36dc71a405584d20a6c00781a100d204ec19a8e310a2a388c1988d31047a08e4115823300ba015470f85791c4901560d096d7197e00ec30981a100d204ec3d987d50b5a1f8c2d787590e1217ac70d9635088e17fc2158c7f00aa597214dc2690662058c18180690276003c3aa829b0a2a4c2c4e88d510af21d9c6358059114e20e44678db71a751d9e6a0806902761ecc2e896351a76177c2f580430bfe10ac38488c70e5a4d923aad11b045608e467982698d8201a409d851b034203c413489d71c6109a600380690276146c1818755066627ac034813b0916146c134448b80d2122c09d42699be6003c2e88ee9033a35ec134475581e2355c034813b0a3603c46b6800f13861d540ce8c6a8eab174439b8639128623346d88d3a8e6700549db41a186ee08e40d080f1187d15d616383b6898b3544295830683431ccc2ba806902761d9c6b684c5060e145c6a8837704721f542d6822b0fc606843aa852b0e76589c5b247678e6615d4034813b0a2e13141bb833f1d8a37040d0852b1d021834022842b1196243c2a58e75001d1cce98584c5898a1ccc19e86c08e6713146748d3b0086355c00785d10ba71cfc77245758aea35b41a08ce88aeb0cf419f8d1a898b13140d083770fc608e41418373098a174c034813b0a2e08ac007873f0e660cfc7628e1502aa0c740d485eb1d0258d475385751d211cce007873f00d204ec28b83770fc608e41418373045635446968155063a06a42f58d3b2c6a3a9c6a08575921a50a2262c0690a3604ea0d0ced1067e355a0a2c8d1054101a603484c5028a003c0d0860100824f5c70d41a1898a01a43f1823903424c2c1418373001e051430082630ba21b040038519266a32fc70d8e231bea105460b82bf0dae23146208e20898b01a43f1823903424c2c1418373001e05142e885750d824cd4262873f064a37fc0228ee48aeb0cf40a241a1834205142b585ad0b560cfc19288931c2906860a280691c6206841998df4834315ac60a414583420514644857511b615d4009814500d2386c1a08e808aeb34ec0a2c1450086004c00785ff0aea4f4a0a2c00f0bfe10ac46393630e6603c43b38a07028a1ef4753856b0a3e5b4470347bd81e201a42b585ad0b5628146fa41458026003c2ff842b119e214c034814502ce0c9c0ee96d7197d1d9e078856b2616149a399c00f0bfe10ac2bac0691a62231c9b1800f0aea3a9c6ab457580d234c44639363001e17449858d6d0e7250ba0d0c1a1002615d469d80390e6515d6007876703421b042e8806904721f8c01b86010e661ef4141805906e601f419f88391d02251465085748f7b4c2c19f8e808e67003c3b385d1115e36dc05295f1119e1ce43994767801e01a470d8db7007257c446784e119391cce2708dc08d5700d403e873313b1068603b8069047208ac0b181a08aab4de447d85548ba7) (ReplayFast.packedGroup 6 0x1cfc964489b8fae1fa43614893990201ee6d2807b1c8921f641e875290f74994930873724bd21de2cc820890eb02bc0704837915a5812415c611110d20a62ef82a0904718ac4cb481f9dea03e20d0c1a10d052076152940e8fdb0a9ca1647eb845e089c10447e796a62d5c2a28b5086cb426488680390e0245241b289748fc74b3c11088cf001a20e445347dd8be6400a3eac815290d1d2602c87488f7b49941a4904c8f27055411e468d8cf6201c1c2879f0d19068641e81a08f171cdc3b3c9991b611d6e022861d0e691d5675f947e8e6b17fc78346e7833e065c14d46e5833e065c09d46cb8bfe59f2360c5ff1e791aae1af95a28d3b0d0487e4389901a507c1c481d705451a360eb85d68cd35a643ab860f1079193643e813a8c7b055401745918f1a1e4c8fd42db85b61642305c5f50f6d17de19e8341218d17ce19e834122690b6e1a482da8bb7478c0ee8fa881a7191406945d9817602dc131423d847a0c7223bc65b08ed175685f9033066247322e8d3c12a0a5ae22d7c1cb08da02fa2d6c343068a40ea2d5c337064a471a2d4c1c9038a00ba2cfd3630c75154601993a889ff089caa444f387de061409d40a38716028a270c9e5129e3ff2262c50509e512f616281c92ae21f0224cc3a52781122e254947e80df01bc035813a8903057c3758ee688c317f49a54189abc6062428943658c3e32aa1a7c3eb06ce0d941a78429817204ea20cc4490a8101c626380e90496211c4aa8a0d1121001e0038070882f001c2ea440f800e26d21c2c00707090e8600393ce83cf001c0f34169800e05a2066c00701990e6600384bc869f001c454434d800e1a72195c00727950c1e0038d688537001c43a4299800e1b9a144c007275509a6003932084cf001c9ea4263800e4e6a11fc0070eb508f600386e48473001c3464233800e5292115c0071279075e00394488343001c2fb4177800e4e2a0a9c0070be5052e00386ca827f001c3f6413b800e08fa078c24f1b160692063c7b107c101a6003826d0f3e1e9c33c94490bad01761e6866a80ab132c5ad401390d64d8cb24400f836a0a62003c00f03ae001a007c2390456001c07881a2800f27ec003805d00d2031c0078d6d1aa234ec6358609007210ac46288cf11964ddc47d8839121e208c09f400f802632247308037001e50a42708910801f01a40078e80802708e411581a302c601a400983bb00aa0684022860d085623144659377121e04ec762834f194a14ac1d09429113a016c2a487fb12d210ec310874282771834022842b1196243c09d8c952852003e39b800e827718340229660818f001c4fd8069018e04ec7408ca52be2370209dc14b191230cc0bb8839128a04ea0a5c60b008a10ac4639363029657c4214414b98de04ee00787370619031e00380691ada34ec6359081060d001e003819d0d8201a40b1805d0a4501a60098069027614543d9829b018e054c007930b0ba2052c6a88d571a76010c2ff842b118a233c463937710724d8c4118d41046658d42ef823c84671aac635414b800e01a409d851b047208ac0a5415380aa031c034813b0a36001c11c822b1a5a052e50181a2818f052c985800f018e0a6c020826300d204ec28a823308fe17646738c891cc2395c4e5841b028e02a40a981768467339c6448cc91cf64aec40e817682974c2c0638069027614546738cc91cc2399c0a585df0c1e58d473d8e5125761e2c411414b99ce01546ff80c71992004c034813b001e18042e887b3196a1cb46d540c780d204ec2408487091609cc00787010ba2031c73d8e571cba1ab431b893f277a4bcc6ea40c7818e4c2c00785d104e6004c034813b0406122c38087b30902121c14d8eb1118e4d8c1ef8637074a12645108a14818f003c2e8827300d204ec2458701090e0a6c020851b00aa15447088e0514e610aa009c0690276031c009814b068609a20a5c01319ce38d2009c0c70296003c2e8930b0026017402a8069027634b46a8829b1aae34ec02185ff08562314463937726c6208c6a096350bbe08cc6b387af047b32d439686388467004c063814b1aae4c2c02e8d51001e34ec2ff829b008610ac4629377104635042248d4b11924ef44808d808297031c00980690276052c6418c6b0686146c632414b801e031c4e5801300d204ec28d86c1114e20e44678db70b5234ea063c0c700262822063c0c7029505de01b935c8297004c69a834919ee001c00785d1033a390471a8c830e6e20ac6d840c7818e1b3c009800700aa0d141a38d2d19d234ec304800f1aae067439b8c6b178e36c46b388cb0f1e5b6209fcc530d9e01a42cf8307098a016ca1484ff086e152403c87350292052c07484c70496529c2dc40c7802601746a88ec5068a38fa02ec069027613d428a85171399004e02a80690276017400985152da23852009c05d000e01540098e15140631ec007930b1bfe1744078805519ea00d42ff8db71956371a009c7dd0466031c1db805d027e004c01d81d7001e05dc7628dc3194a3a0420d814704ce029c4e594d71b6d075e88d8006827f003c3ee8233018e0edc02e800700d204ec11e82ab1406012ca7896b719ca18f42fc8ee903ae120409f423d8fba08cc06383b700ba003c2e8800702ee3b146728dc3194a3a0420d804f2c7236dc31e8ee9118a366c9a78635275e1b341a8831a82ef)))) (q (q (ReplayFast.packedGroup 6 0x9640c1880b2761060e44d82590352060c9e68a850105095e5a3837b16dd020e0d38171010503565978b2b08a62cb2041c08304ae29aca9d826b01aa2812041c08318ae52d43ab87031599020e49e82ef158e020a177c93d05de0eeca5a81a7050a0f8459b8b3b16722b4c5978a7d09363a1c3d9856f07b229d459a493d85de52d45359059279a353459b8b3b16722b4c5958b3314fa15149a884cb124a229449e8b3d07a62cb41bd8744927b1c44123893c955b2ab422842efa96a069caf98afd166e2cec5978083050a2b5c5664083a96a08dc535808326f606140c38acb05de025a57ed5f3296a069c5638285166e2cec5668b2f15af126c3778ad714762cca56bc51b0a325644a0d4ad584b2205a150c18718264f441504acd966e2cbc59c8a7d15a64fa459e4237845208dc0d44acb966e2cec5978b2b16660df42a291e0958f09bc53581a72a764dec02680b10bb92b0e0b88ac30da92b1659d837b165529ae11394be94cf4ca45338a6b23f52b0e37d83de8efb11543be8450955f148c29385812d712ab609f84170e55073e00f81cf00dd2a9e07d854a950f19e42eb4a8586b64a52541d1390a8128ce519947e95032abc043827b21c9029630f80a4936f26dcb024a718e3629c253ac5192bdd26ee33c89ba94e71a2c8244a718e3226da537c329215d056e0ad83b68f7b1ef486d4a6b867e42ca534c761063d299e99491d68e430c7441988e889c30cc491d43a78be21c8218bc361074e04ea180c30109c10bf63d3879f138107ee34f8dd683e707ec0f9813a83d313bc17e81e8838b071418b41f983f207bc09d46618fc21982532c5df2925298e18f89df060d29365268ff68ec305643b04a61a51a4394b54926c94bf183c066879f0d050026300800894bb40948f483352389295e1a18a568bef17dc51a4a59825e465252bc331238d29568598ce723d5294e3d893ee94a3339c4c2465b8cae196a527d42d05b529265248043007e3dda2fbc5f71fee0cfc81d4a4d868e431a510ca212165264e24d8ac48eef1d3c3bb42db85b6264a195d501065527061f789c086af1c9c39483570e45292e3ec87cf0ea1279659b8a7d09962ce24b9c80513c91c862f186828937126c84291e50e6e47a2143c973091d0156541828715061c8402a4a499f5a00ec8144a2b9446471a47cd03721860cc48e847778e9a03343bb40698d0201a2451c56f11f11aee17c86ba821f09ac087489784d6225a425c4cb10951deeb0488a2893b17c424e462384d6188a374c6e91455131612393fc897b1dec26240fd81fa12f24dbc26b136d291e26494da80eb0e942f185e100ea0b42521c26b005d075e14181d685eb17ec17a45ed848617b22dfc0390b7d00b62d1802c947f1fe4ae642418482304a379c7f90de528ee1268c049473093c5404a35a04a42c41a491e894674a2c7e74a3186860d1482f4a158da24dfa4c2d029216a0cc48e4489b902a51d243ec0b50172098a431d0b1204a0cc48e24837a41a42d41a490288be7487c9029199276a3eca2f2c5f3250d0dc61b889850bc90db650a826d06d91c563f887148ec3056c09d46fb804e07243b04463810a112a0d7c463035d1a361bf8b3a89df13bcb60464987962cf2272c67b100e19242fa8c2084571394b4f822b0d1a28ba115d69f100e226c11544e5900e1b2443186c4845757dc272883704561bea346c2830646201c33d86750d1a21f2431c69104d6218a517c2af2b5e0ad24b4c969027d1d4e40684e485b7058c16d45698ea615a45d64a2d901a1b24347c6910d1d279641e89e50f3e04fa515c3a9063528961f091d690b7154c38193170fb21c6c3248a248ea70f2c1e48af4884310841f042518c0a4a0c33640dd84a203720ebc32303ad00764068e53003a183c3a9432b86564f442eb45098bfe216c9e9418b8316142215fd1d923b6478c8e291df057e42c2514d0bb205e0cf48ee49a5934a42d2513c0451d111cce13d82790bbe1cca502ca05102d0b3632e82cc944b201c3dc4a23a3f60cd48134a21a04e0d248fd4a1f8bfe17ec90547dd80863fda2f9c7dd0be60cfc8414a158e460dc2506c7232a6d04ce05c813294170b1c1d2872306e928261298d868a13142429e4a079066148a502c04d034d2806304860d21ae45324fdcca727591de63bc83b88cc31f6433049eba4d21ce497349e5907a1d421c4c2af00ce0abcb4c87e50711276606686828cc3198439149d78efe4272207d51f0caa3c9420749d18c1e240c34149cf8d0219e439148af8512508a347c68f115d11a6234937c826b08a411d813485970b2c16680170bc24d324e6d47f1c124e5a4e5d589034d270e0c395f905361b52098d651063904ae098812b02752706391813e80d701ac15049b5a1d6432419a8ffa869f100c1a749a9900a099a414c27904f600544144999a21e265e242826092eb0b8c1ba453b906614ea4b4cc210e4a175a4a7c711127b0dec75e490da4920cc483c49018be20b4246bc4850a4d1df626f947e82eb09ac0ba4317862e0ee43be85d680ff044c03f455da52e1572391c7270e46175a1d5c26b07e20b141d585dd0275072e0e58566915f1ddc625465b8cb604fa456c7070bad22a63a6874f027d228672682ec913b19542eb41a184d60fc432a82e5034121ee1d580b915851cee43d889d25a61cec962489d8e72) (ReplayFast.packedGroup 6 0x19dc33e815303130d7c1208aae82a75adc180413995362a742b68aa280d31154003c1390c920dd43cf87af000e09ac0ce808b012a11241ca8c1308f6072c33c83ef0f5e1bfc0c1851f00d2062209cc64906ea1e9c3cf87b10c1e001c274826b08a20e541f7841709aa19e44e782fd0656175c0a98dd728fe0c5409c437595fe001c1ca8649090a09ac228847b09aa19e434089cf030a147475c875506e9192627483a728462bfc00384e9090a135427388d7072a1144142835b0cc609ac38b83e1095a23449db947f0daa574407e8b0902fd12b63248b12870b09ac543400784d625fc00387b12846240c1c289d0800f25fc20283eb070613a4242800707a61e9446b819d08a24cfc20b826b0cf21a042eb851d1d720a6448b81390959001e4bf84e9090a0e0c4cb840307d6130c1d3847b11ae023c0ce819502e211441d383bb0cc609ac1ef950502e62c0428e8513088a1b54892800707721d745698b3d04222cda542cb2d167a2cac0bc8b3a94172f945e0497f89d225fcab989d092ff1214ab985272a3205c458245e58bca0cfc1948d9f219d22762d085a50b4e30a236ec58115911afe3f087c08d7b022c4bf45798af247ca1c2c6dd0c1e1afc35e838513820fac1ca411d8492579c08e487d89be3b4a32cd4730cb120f643e86d48eb320f43ac47538ea62a140ee83311f7d1d4e87b8331247d12e619b84b88cb32ab47b641c5aada1a72015c02b03890b4e32f82d28bdf17bc3a942e78cb20b9a31ec2710c7909be137889c837f106c0df40718d1201c23f8c7f11565007600e86c492cb09bc505440f99d6103a2c3c58712c925f61e5897c90b709ac42d455d86ee157258dc0390e6911a65e68bc10ae22bba07fc4d501fe11a20eac1d5163e2c9c2b68b1a952f0aac22a4441ab5e115213acbad04ea2f4207fc44101fd027604e8a97153a13245d84c0797162a8c17b8bd091430bc4450822f288505fea2b817f23e930161e78b3c97f30f0c5964b0595a62cec5828b3c82ff07540bf4b058dea2c120eac1d50ae615bc624415b863a056c18d4bdd95c20bdc5784bd5841206f40e18512978f2b9c5778af104be29da4d9c5fd13652ed654e8bc905f22e9a173c2e71e492e662cd8526971b0cbc8574a318e7211823dec4bb0d8e1f0234ec7bd173228c434e8ffc94630cec19c900c8f7b1ef451890eb068e3fea556c7d115592dde5c68b7697330cf419b833f20d92e365c6903b067247ea5c6c33b0682409a5bbd1d723d20d1c81243fb8f8e0fea591d02f24322c3e1a490ba961306bc8fb91fb0e6e47ca53dc25b034505fe53d8b09164605fc5874b75a6be3eda2bcd1ed22a647c42bc91c6968347dc39b91fa964b2d041ca45eb80323b9c2f5964c95ff12140ce852694ff2c9485b43af87e208ec57f8a7f075e373225fc363075204fa07fc0ff097d2dc6830834925512d961f6831888d300bc07f846887bb482467390c2875f0f741f683ae96c741dc1989246875f04ec1d7813e96bb1474580851284ff07d413f4b5b99ce20da5acc06d020d2c067b385268d6f2c0418743158e460c5435b944296af0c3c5aacce71a4907560ea8c4c95bb2ddc5b7857315b92d4e41982da96a33cc46738f0a831317acb5c8188969300e40218ef88b7f002c2df4b4785620e1cad14b418e462c2a59fcce713492c9667391fc9347268c8634b219f0e339c7d640a5a3ee3cbc8f580a522a52c7614782b090f3588401988792c6d29d6659962091272bfc191830f1b9a29d44494205845e089c10242a391a20a8a066c0cd08a92c5e25d87c0962b430467392069627454c588cf2f2be247aa066c0cd08a12bfe1f583ed035d27f605485be835f2bfc4fe81ae925f4cd4419851e8eab1d5499f45d18d1624da1bac5d106e903fe07f892e819b0334256813e96174c541ca4b05879e2c12583c343068a41ea0edc1db1fdd2c1687e8ce725512bf66f2939707292b5e0c3853f0fa21f643f08968959b05748e14acb99ce492a563c52310660c02556c7d90fc21f944b44a85a1ee3ff40ee8f8887634cfc22542d3817a0ec41694a83856a020a53acc811b9a044c66047418ff6445c3fd87408d1b1a345974a05808600e47804007800e04ec05a802e885302d421449db81be035c2ee49a985360c2a49ec155060d247e9d18fca8ec3008408387608c931924597421d843a0822456caef14ee131c57447b5a3f647e43c691f48eeb34a459b44b9868a49d221fc03f2d450af63ba83d884ff05b40f58007005d07562b88c42839f15cc4ed41838dfe22b206acc131505031e01081ce81073e6ca0981a702c608dc0418663030609fc3ab86ef018e2cdc5978803049a035459e817115a60af41e6857303aa3da425c8b35266a0ed459640d584d61d5c307941f1b1a25cc4d48655266a50dc06a42bd95a62cdc597824d100609aca0f8663167a2b342b984b90cd22cb432a83b6818f1d5c0b880c684ff060c0d38b37165e2cec21f810926f606140c38b2b16660df42a280871e8a4a3413f82bd21c910fe53e8453087e0eec5698b3b03062cbc59b8083034e058ca0983e107b20dfc3ba87b5123e22fc42e90d5166a159caf784830a0a2ccc2a28f45199e04547e5445382e2069a21fcb3b03062cbc0d38ad323120f241bf90db19ce4972195c18712d20cac3f0843f25250bbe4fc8aac8307)) (q (ReplayFast.packedGroup 6 0x2b9c6778a77049606b457a819f125a23040a7423f86ba129c57841ad95a60d74578960715ce08fc25281ac8ab31bbc3a044a586ee08ac579960706fe2b9a11fc35d15e2581c5738559125a230449288a5100e33bc53b824b087226b41798ae10cae2bcc36186750cf60dfc77e83bb047e2ab43918aeb15c62c0caef83030506228211fc3f1100e04fc11f85f505264eea1aec4a515e633bc35185b106ba2b9c1bf8bc686bb2b4c44a84a515e633bc53b824b06ba24b44608af50d1e2b8c0a78ae70dc622c456946e399de29dc125835d0d1e249c423892127be1a8c5708bdd0a661a2ca0180e7163225ec43c81228d1f2bd42528af319de29dc125894e894b33bc53b824b06ba24b446086a30b621a3c57184a515ce0de45e3469392622ba2252c25909491a3e3ff80a318ae33bc53b8ae705f215a499b465787e2581433a867b12e514ce5708bdd295113760b186ef13551296ae78ad2887326b426e8af108721a3c5794439887233bc26e8af109e222b45778ae9094a29da26ec7d309ba528457744dd89ba10e45748cef14ee1324252c0e90036092c38484a5024510e624b869315e223ac5778439099614ca21cc4dd087214ce6778a7689bb2bcc2998ad288732ba434f8ae101ce006c3f084dd15de10e44a68931108e2bac493854515b510e6574869f15c2039c3498af100361a143f0824b12622bac2a28adb1632249449089270c5e24149ef884715a625ec092828300b200cc03e8e8310622b8c9bb84392a7d129612580c101d2195c00d824b0e1250e4074868515b62484473951b0949195e3fd87db0fa61a143f089ad0a8a2baca0d8c110e96141421684a51b2e239cae589531d1a1b8c32b92928e1303a434287e1108a211c4738927094a2b6c216854518222baa371c01b0d0a16d4331867f0d722bc236fc3770ead1b6e2618455013e2b4a35fc7630fea33bc66a8a770776092c3cc94bb2bc11a6634c87ff18791a665b687f916dd0c6e18c831b004e24022d7c6470581071e2d781c7005d1a4622b8a468a7f4e5c29f86bf2b45197600d8b17169908962bd8505044a17043ec896e874304fc1b183a08cb300dc68341078e5a1bd44578f5a80c7018c083406f80de208a312c7fb0c490b3e32e82ce8c935bdc86246258ffe2f3a2fecb7121d916ee2ef85e3026112c631284b08b232bbc80b8ae68abf1a645d4455387860f245ca415d8f3a057229dc487152d14de3c8859124551496911878f2449148e2cb84ad0b69138630f828a895b158423b87b688d314dc31486e30e55082e2ce820a887b1f4c3ed87b8882f181ca8692ba825b04b48f7440f86be598c77343b19372496c8a68331211106ae50081aa875f2fe456942bd8f6e0af43df4385866a4b4a1bacaa906ea4be430192f686eb17ec2fe92fa869b1c0c98f432b89c243b218ac18703490c0660886410a32518217ec58108da124a0aecb9507862b9a05dc15d017504de3ec87cf14bd02ee05d855f026d0bbe2ee86d503490326a3280c906d90a8e2fe87370df10906ae58468847b0f4cab941c98e222ac20d7c4e900d21b120cfc7f50b75062659a8b370ada2cf20a9cc130a7501a6003809f00d21152066c01b1ac2128a05ccb530a4901a603480b90dfe1e7c3d3860f131a09ac0a983ef0cf2273c2eb834d0199054e03480b90dfe1c0c3cf87a70c1e001c135867902a6175cb56934d28e61e5400a82ee82ff006c25183f1027d02e60348485000e09ac29396ad0cf21a0426a82b10cb23262034c98d04d60e9c1ad8489090a01a430794230eee34cc44382310452082c4494069800e0e4c273848909aa11ec242819f0312001c158898d031202e4293835b000e198c13583870e2e1474468929507c214140349095035e2d040bf40b9931a001c13584a300360ac41f882910a4e2c040cd81730daa12ec58b80b90295067e1c6800683135ab429341538bae075c158413da04e295c85940bf96ca08f2035d035239e0cd4912406985461b540b9939503920b1405f4007800e01a4381800700d201ac22a96b71dde1d343a7860f027a067c0cb815313b227fc1d785991301054e003806b04d628b209ec391000d01ae003806900d60fac1f883ed1a662d348238dcc80d71d343a7860f09d22762034c00700d2154c62c871b0d020e12034c00700d21154225808507163bbc29188332a320b6a034caff000e0e44625838b08a24cfc46b817302e205ac3bd83e1169a12b2015d4cb00d60bb2003c13d00561e9c3cf87b100d2183c003826b2ae6022c2258679072a0fbc4e0832b252607ec3708fcf164900ae01589d1027b01a4003802b089602140ce9519027a10f459189bf00a904f60348007089602140ce9519155e0b6a015c00704d600ac307813d0fc21a4c34886270dbe506c5d7413d8056001cad0860f0e1232d436d956916163bbc3a58caf089611fc519402b8cfe01a4015819702a6001c0ce86770cfa0f841ed8395073204f461781891b9504f620782e312c900ae0a98069000e0fac2018197011602541c183b1027a3e7c33b802b277605a43499568827b01a40a980950116100c0ce826b005625e41ef402b8cfa19dc1c1808b102a0fac003826b005620cc56b844b1bf61b22015c67d012a022c0cb8403102a0fac135844b185e1b2420b813d077200ac892802e82a701a40ce87d5072a) (q (ReplayFast.packedGroup 6 0x2a641808ba2817302e48fe41fb872633bc0a0839102e207440fd9215205e42ec3008221240107ee00d92f50509018e2f383a9049e05c4266831d004e20cc261839107262bf42c881970732093c0e083ed046633bc10188a903f6018c25b844a83f707ec225420382e20e4c2618cef0a42080c0038d1e8bcf093c0b885ad838221da1eac1c107aa00422c8c26b0e2d14ce13589da89e309ac11c881689cb025c22a44d98e061d5a253c227094b08d40d24419954a2b42009c6010026252a064c18501910ffe1ff8acb21b10ffe92584a51f8a58e4a07925b1552496420c8f3f054e47548b086af0c3e3a2431b893b127e4dc49a793bd26ea23b409482d507fd106692584a51f8a58e492d841924b112969259259094a3cfc6db88cf107201fc8ea44a5a4b2492c01f942d2b5e0a9c8ea925b22c21abc744443982261cf220fc1dd00e1106601c91d5081b1abc2fd8b1b0b9a59ba1ffd24f12b64682067c0a7110620fc9de95d7019e0f1c670435d83fa066c0ca89a883d307a45a64355944216b452642118eca0f1c108430185f234dc2ab42f3a9ca500a173c4d509290ace3fe874284cf2c1c2fe423f80b21962115d1e71f5229648ec41e7807a35e475b41c7875a0b9c09f41afac6e563c67041ad89b2569a04bc4eb00d2139c340860f0eae025c59d86111e75025e33e860f0bc6179c30881ad035e0fc40c381070892027c045841918260a843e887d9012e09640d2840d107a2b0a04bc097093506be26a8611035e027c228947f056506be23d8485035a122430785e70bc6020c04a808b07e2149c580883d16ba12ec0e341ad8c1e13ac0d6867d0c22177c26186630d02135408381af013e54720d7c757055e3d2c24d8b5f15162dbc5b98add12cd06b630784852981067e24d8b3a829f022437b41258bc6177c6814107856e020a06cc4ef035d02e6815825d241d020600d9605094501c66778a77020e2bc403884c3099626fc577407181022bcc06c8ae7020e2bc44008cef14ee0be4038837f024a107c26a8ae88103053c569810715e202e404080d915ce20046778a7705f2092403887570e060de42b48ae3266e4dac45f88490a65053e6778a7701b22b9c0838af105f202043ab870319be15a48eb412599de29dc06c8ae7020e2bc417c808123b902e66778a770986132c3398aee8103079c6778a7701b22b9c124810715e20be41bb90a9117e2124400807101722bbc36d8081083e14cc5758c1f15d102e6a50837719de29dc06c8ae7020e2bc417c8071024a2bcc4028393101e0e2c3a78aef0ad20f8479786db130e50b40ce856b017104963e8819f01b22b9c0838af1100233bc53b82f900e21b6c040841f0d262baa083ccef14ee0364573807108721b6c0928ad305e62b841f8814f15ea129457981ad06ee15a41f081070fa2204c11f8aee820f0e1c1aa8107115e0aac0ce8ac6835b1294579814f15ea036457386db06fe08ac3e8881315de06b411fc0810cd62bacaaa95c8845712940a78cef14ee0364573812505e62b841f8835507c22bcc57a8439115e26520a7ccef14ee0364573812505e62b841f88ad32a8e08ac57788070db610e44d6808115d6061ca2e84e506a9049636d8cef14ee0364573824915a613c45778803047e049442388bd22ca0ffc1dd885b06fe2bca092c07119de29dca1c812515d2038c0a7822b95e60e4c115423f81b22b9c2788aef10061b6c6778a77049201c457a81ad266e538445f95c9109250e40928ae901c64cf20d6c0d90ad1053e57780810d362baa06cc0d915a60e34ab08aef0db60204aee8aea80e3067c03b814f034e01c411f8aea829f01c4575814f035a2bbc11fc6db0102079e579839315a506b60a7819b14d9053e0cf80772826020c0388aeb19de29dc36d808115e61d5ca0f881f0dde1c0c28c851b0aca0acc57a8aed2b961df435f8af115ce15a474340818a8a053a038c07113222bc2038c08115e601dc6778a77035a1ca45718071278e57e41bb81e715d208fc2168cc511e223042ab8ae7071a2b4a11fc08115e606b43f2872915c601c403b95f9278e079c574868919de29dc26485a7030e26a41f3870b0ff2266c3208aed0a2e57fc0348aef0602124c57a95cb08ae1d8cafa893683cf05cc0b58439135a03fa038c7f9030e33bc53b822704b2096c5738aef05f20df42ab88bf117a23bc0388ae909aa540a038c95519de29dc6629393085a01c20d6c18700ee33bc53b944f18222ba42168cc511e223040d681a3034e09641bb855715cd06b6608842d19de29dc0c3944f15d23314473892111e22304222945315da02045798077135a1b540d68af52a8e2bbc4258ae103ce0964573837f0aad079e1f88c11088a061c67793c71386079c03485b4835b33bc53b8b67033f296c5774081830e01dc6778a770102067c38e8de51bd610b457a945315d22bb40d68af1198a239c4908b6715de4f8428b8a7a835b061ca2e874b087226da0cfcde50e3a10e4402936104ce04fc4198ae307d60fb45738ae50f3a0f641828df6829f08fc57181ad15ea33bc53b824b029e2b9c62b894f15e5053e6778a77049606b457a819f125a23041ae8af115ea12940a78af2894b2b4c21c960514e20e4cb4c423f99de29dc0d685b1087208fc57384a515e60e2c38f84a715a60bccaea8ae0894f15a42c844a5847e) (ReplayFast.packedGroup 6 0x1ec11b809f06460a0c1f883eb03d101ee008830f046204d403d8c7103e201a46df407b86460b5c114807a84630aac501961880f70c3c191828307e20fac11d81e919820aac640811300f508a61f683f107d6213a008c7df07da1fa43eb87e507e20fac0088de31b763474ab586c3041710640bf40119bc6082c1f7832307da08a411883f107d60b5c2898b7b16fa0efc1e0807100222e2a289c3ef1c89082e1f7830f0a262d540e3832307da08a411883f107d60b5c5bd8b7d1c8a0efc1e0807104162e2a289c3ef1c8a0c8c1f78de305ae1f7c1f687d707e20facac48b7b0a422df43dd859d0a2514861f7832307da0fc41f582d716fa2dec5c583c11c89106604d813487df0c3c29283ef2b12339c6ae43ef8a4a14840608de30fd21f5c29b8d5d2d5a1b0c11d83ef07e20fac715961b19de106229bcee10a4a552c1998e0a8a4b14946ae8d110a6e3b84b2983311c1514de2928d5d06923442292c5210182378c191828307e20fac0f4895d04771f7c1f687e904761f5c3f283eb223622041ec92cd0d8605fa290cde306460fb41f88c5d19ae382c68e8dbb05ae1b645bd44238f421ea40eb430d80fe5b0c2a842e3a96a2a220efc5452511076e0ed81df03ba3f5a0edc1db259501ee03d832285c304540198839108601e4005842281e72edc0798b8a853f475c53390b30b560cf4b74902683e71a2c17041bda05217e44b19033061a184481c87370dde06f429090230da20a8c3c4832914ba40d40f98f770a76503a0f9c781061a184481c90330e6e40a420a85df19e2109c46288c726e24d8c17a900f0fda0a947b8829f293a0b546d9901905c60b940f9834f07c114861868611207240a45de8521119506f62fc861120721bbc813878f0df20cbc5bb85cf0d9e408c818883309020d4480781bd22363bea290c6ef1e0a178c290890f20661cdc3778313157614a42a545218dde281a186d0330e6e40a43778ff70c2a31b44639363061a403c27287ed1fee0cfc81282a90dde40dc8148ff703ce31b4465890f067e4094819873705b64f94240902b285240c2289c3bf00e113364749397063912deaa5879281a7181c069435d838e0d72094c605025101be3f2806e859f0b3ca95440d90121032259c4df0b1d10c61e98c1c837f10c40df44ab84d61ef224ec1c7135111de1c9881e882f33bc53e440d8ee615fa1dac0690d850dbe991826b100e1edc37f870c862350ec4534007a96a581c44d84ef000d0a5e99585d7052e0c7213fc6810bea25a2137c09f11e5080e382875681c300c40708eea83cf421c83d81e71e12119cb54900c83cf079c84482032075079e83d81e719ce40320f3d08708ce3c2481d907b03ce3e14089821d8bfe08720f3d07b08ce3c2484385ff2076122484181191f85034e05492bb01a619140f38571082d09766d7943b26b9088639f943c8407080c843421d8b7e263a101c1f120f507fe19283fe83eb1f5c3f486c883d705c445941d5845e089c10341cb841a01c20c7c14f167905b6a3f836e829f1ed429b85248167035c01740238166561c2f08c3b01ee07d40fe81eb196202c42f1940f2b1209ac0e3804d02da08e425d802f0276549c13f8023031e144c04783b4816702cca07826b0396035c0a741cb8166035c13581c7009a09fc22840b383fe561c2f185df281e58e4ac4826b038e013443a830b041e02b4059817704c6072c1019295279a35bc0ea8781057a4c7ca3087cf100e0f6437d84ab0946126c9108f33240a1d9c90e41d58eae0f842b492c30e760752101c04d038e0c2c43a80ad04c621fa0ffd40f2c72071c02681ff10ea0c2c10780ad016605dc131887f04d65624ac385e3039617e42ef92950a524f346b782030f020af498f94610f9e201c1ec86fb0956128c24d854b121e242c465894112be4f4c90493392419080e3ab83e10ad21cec0ea92a31eaa00e455341cb8b16379ca508b5d0f9e072a0ffc0d703ea07f40f581ff04d6071c026959304fe08e422841fba2a63cbc02c8f2f23f247ac302821483e300e420641c7818231740f881c707e20fac6428cef094637bc6e2832f1b9907c63f487d71ae1071eac480c10d6d06f69c09620836f1da418881b680c7093c03181a48237093c13580950116065c0f9897681f3093c1358209041a506405781bd008e27ca05cc7570056093c0d280f90236315c29980b88237093c0d2822d043903e608d80f90eae069cb0b8cef18ae0a14514411b81f2069c6238cef049e069404a81811b1a09ac07f80548173362c3d983da8133472481483352419018e13589db023500ae12781710056069413586b0805733bc1c9839100c607040158a4b0772164404c828502e2293a04cc80d0ea21c6c38c95f70cfa09ba031c1c103e21d3c3a68591072650b40158cef049e05c40cb839903820fb41198391072e07441358047015a00bc0a080070e0216b40e383b913ae1f6cb02828500c611f423b84b30895018e4c2822127a64064555902c805705c424e83910726093c0b884cd19de179c1d2806900c6006c5a682850bde00aa031c3930b2233bc1278171099a0c741c8883315fa179c1d2911b00c607ec0348701089205040cb839907aa038c03b837703a213a405c809920620884901409999de080c902852b177e2a6404c8ba2840733bc12e9033203240e4295812f1776))))) (q (q (q (ReplayFast.packedGroup 6 0x5940a08d2b086b5ba42268b8087ef17fc01c842b119e21cc6764005800a134422e83f71d76146468943f788ba001426883f709b6146406843f799460fdc1b8843508fa10da22ec3f708ba1764764445d87ee169c2d285a1099d0fde29a8e7307ee328a21bd377118a10dc46a88df0b4e168c75085c908b910de5de8e9c886b0dc42d385a30b4a1224241853509f210dc2e485c708ba4dbc21a44378b4e168c2d28ea10bde10dc005845e87ef235446f800d86e2122423e85fd1cf1001600688fd11a600146518e72801b0014671816519f6134429a85011bf900162d385a30b4a0fdc27e84fb000a00321fbc5a70b4a23f441388d3119610d421b85c7093d003600685cb147a10da1b8c51107ee169c2d085d0844b08943e883708a23139c1fb4501a66a5ba4226c4d10b4e168c2d285a10a36113226bc4d12dd24cd42d385a30b4a1684226c5192bde4e5c61b84d7184d0fde268858901a2146c2c480d107ee13442d185a50b42544c280852d089a5ab428c850309b631b446288fb09f613f466e86cd02821444a0593352dce3a3c9cb95ef186d14b629683f70b1203442a384d10b4616840f08577123a232c63695890a051626268858909b614542a383f7007e168c2d0852d03ba15dc48e96e48b13151c1fb8ce311fe209c46f891b1196109c28085a30b4237c427c847f1ad614b21b8c7cf06e10fde29a84d50c6e151c30085350c66169c2d185a1185a16241fb463789ce14d2319ccfb09ce169c2d084d5161a07742d385a11cd6168c2c08c2c8c0314d42a386330c0213442248c871ce633b4ac48d388c0321a49bc8df11caa12a473985a70b42139c274847b1862180473c46339c9e14d47398ca311aa237c6f88e5526ee24ec30e847b1d9a39e22a3c633198d133e2a385490b8e133c484463399a216942d08549121e232c49c8cd882cb1b5c0a681648bb3176475840fb81f615222fecd191ca9179e01c804318c5151e2d385a50b421524484890f26ee232c2f344d18bfa134426085350a8e14ba30ac505113918063578dd28bfb169c2d185a109ce1354a108c2c8a8f16942d087370a8e5b2449c45ef8b4e169446e937911a623142f3c49f086d17669ed8ca289a313442d385a109ce174626a8bb08b7f18142df89e28b5b3d0c6738f0e841307041e882088b57537c479401f802a007c35e40f58aae03d4662458f84924cca0b7c26b02de064c187409384d6024c044830e8b17026c2758ace8aff181ca86932e8a77006c3e084a2866726d419981e706620ffa199c333136114de08989888a4b4d5c670452180e209141218a9484ff0d7c3744011802209fa289c0110dcd13c600886e4899b0044278411b8022046a25fc0110bb110a60088428874300441d0431780220c5a20cc011097d0fc6008893c87df004453440c78022031a09bc011026d07e600881f887db004432d43eb802225ca095c01102550f0600888a882d300440b4430780220c1a14dc01105350a660088298851300441444269802209a2131c01104c508e60088238846700441194177802205da0a5c011029504fe008813e8277004409d4371a8a6141491b41e58ae6091c70093dd03c90a7e0088a63004e1d82051c0a307161c7cb4c83ed28f20facb73801905020f0466a904707160dc414f43eb87d60fb61c5875687d70e2c1f589cb020d0fae382843307823354015856907161c7cb4c837114a90f0662b83c10056028c1f043c181460f6a1b8ccef050a4dac251432f8d8e53d2191c32d065e079a189c17111ed0c3e008824f0c990b8e12d865080bb15cc02e42ab80320c4c1b8423b83ae0ad20ded037037a079a118c24f112d08a6152812504f9082ead1939728fd07d683081e9841607a483581f51e0208a4834823120ca1ab411d8f7b05560a9c813811705c508ee11d82ab99ce3ff211dc1f51e020aac114423184763dec0fa8f01045208c4155c2a7281d08ee83481e920d6409c35781f51e0208a411882a700961124831861d20ce181421388c726c618ccb0a82378e6e079a118cffd204e41a40fa8f0103d241ac357875b0892418a114d02703d241ac83486af20261814114901d1d9e24ec9b8934f11d908a683490272026187c0f4906b0d5e181476786c11d1224ec49f8f7b00024d3c9de8d7f2c660b5410bc63f1875082e04d8f0120c207d60f4906b204e07c483441e9a0c2339c7fe861103d210cc78041e9a04e07a4832811920c241a42ff8fc283d341840d79027209a12247bd803f03d23c04089821d20d107a6224906920c6419c30e85d2835f33bc034403d807a181c0d741c787d2174209ac2f701ce2532030c4cd13f1004603081e91b92004465b86b7038e33c41a096d71bdd0046008832300c20c3c09a81f500c2082c6f78217013e528a10bc06103d237241058def2ca637141938cf084170c3c01f806103d2372400885ff064659d451841f5861e00fc00880611c1e34920f4c1e9046201845ab41e980c20c8c008830f026b17fc639807b80b20852030c0610fbe1fa43eb87e507d633bc0bf86c3091207d2030c135046e026c1f8806119d61fa43eb86c307d6128a030c06100f60c8c14183f107d60ddc15781e880c3018409a8da080c301ec191828305ae04d41578237197a34bc042821700c2387209ac7df0fae1f941f5820b0fd21f5c27783b480f7) (ReplayFast.packedGroup 6 0x1c445998b2b29fa083c0dd95d1166908361cb83af078a0832107c2050d4633bc59d871116561f143858a7d040e2cdc9a8892312c224944b5892104961fe40f7820f008e2cf437a83c50f2e0fdc6da83770e8d083e1cb892104960ebc1c183f6841b011c59e4207aa6607ba102c1ef1672205400d95648317061c042898b012a062c3bd41f9a0b2021460941ef99de0a1427482850d8a01a4231808283af281c16d41c7868a2e320cbc03f007201147764181a4561ce4913416da75a111c314816c81ff03fc5d7417f8966364c26f80830cd2025423a82ee82d3027c095c477020d04762a2935081db09640c280ec81e309649d8880b0fa6315caf9800719de03c408e8a65289605a47a5817f02562e047d2839707a20e943698ac5295505fe12c93b11016001c62b811d01e22994a2584112c2e33bc3e981691e96218c12b88f9062a01dc2ea83fd0e7e2dcc5a180e301ce2b7447a4169894a0bc208ec0f104b24ec43e98c572be605a40bf811d074a12943e0417f81e2315c0bf811da85a04720bfc25901e204aa0b4c00719de50b47a585f682570c640c081a4823b2b1419940f1830a4f12071c2592762202caf98c5707a22a140c28171034903465e490171751032628e829916b902c60d18cae80cb3e2c7be83311f8100de01b912e80ab02c4a5e404d8f6624bc3d9804d07a63c9a026c05500ca020c02a87070f661ec4370827106c6068c677876f0c4e013422884b10925019602380550e0e1b8427187b30f561ec43d182712d9e0324b6b804d00ca13bc19781a309da2e8411d82ad27720da4095848c8193015438380c92b0e3dd2064c0550e0e1ecc3d587b10f461b84138806503461dbc31384ed174208ec0b4406586c60dac15640558e061ecc3d8809b009a24bc7938397074a0f4c032805506c6027c5a6868d29550156064809b0f663c9c38383d3125e01dc38186e109c609c40d1862709da006c04f868d2a42551c278869900aa29f459780e326e503263d8809b0f66013449780f1092501963d98f27074a24bc38386e100ca188c1b581a2809b01343d9870706dd013638386e1008e0324369831d041e0f4c1d296d709c61eac3d182710f02047423e80d10cc20c2c1ae804d02fe02b41319521010612ac14b863f16a2065c85a920b006e15fa0cbc03919ce192208ec7070dc2011c369831d041e1ecc3d587a304e2123444c811d13824a4c227411d84e20fb41ab844e81e31eac3d1827103ae0dac0cb40d18e0e1b8402380c90da60c741e983a5018209c423e8661034613b40688e8306be22ca068c3bb167229f459782131661032602386e10da60c7a059cce72189024e5d18ba717562a544d78ba880df4d249a8406584d61b1a023c0d1008e1e8c0324047849e166c0b880d10e06024c9ff85ab00ca011c0e3811b0209011e06880f1049e166c0b8835900ca068c3d5809327fe1c0c064870706de0814059858b04d616544ed824f0b5607bc1198047018201dc135829b034a07e40178377072a0e8403780e30642175434c83fd023a1f9a032c09327fe05c406887030b56093c2cd83590dfe03241359591041a1faca288047061e0fbc0d28065072903c62cd80c901a21c1c1b787030dfe093c049858b04d64ffc3e988590ede13b414f87e102e2093c2d59175161603c44ed81a4840b0344383859b0192024c2c593ff06de0a120e3c22f040a1ecc10340c98b1601a40e3824f01a2183c3d887af0166024c2c593ff02e21bfc38183152b2651443f5944717aa120c1cc83ef008e36e432e84ab057e03245a241c7838e0342059c0932b620342049c0d101261ebc3d880b32b120dc20e3c7af0f6205c410640b39e7602cc0494005800a071a22ec0052aa5113600287f0886b0014b0643f7800a28da1c3c00510590a56002884c851300143e6426f800a24ca0d1c7ab0f4604fa0cbc3ed030505a69dc8492812709bc1fb83870346024c0f780d10b3a5b5c12781690d3e0a54158843509e105a6068826f07ee068c04981ef2dae093c2c5826b0ede0e1c14a82b10112065c0b4426f8346024c06896d707ee03443d582890f4604fc22681fd04dd11361c98387032e061c395862b056110de21b87dd216910de022804120510fde0d1809303fa0fdc04f84fe886b12bc25a43f78346024c13589db03f1024e0b8859d0fd65144049945a834716740b881a286e31844a06820c8347362c12781a3040e08bc0494165961e40ba07dc68d01462cbc1bc8b2a81a305c45cc40b38b1601a2006c26b0165001607d800501a2003476483f71aa900160068c97001a00147428449098103ee0068e6481a30dc4b6b84d0801b034400680430b4a168407d414184b257e2006c535001a16942d08e1311c103460688cfb01a2134428c81410a6a397c00688e1104e059426b8dfc82830dc4243853481a313440a0851901a2139c0028cff1bbe050430a84d501a10506002814101a233fc22481410bce10d46844141886e05042688ebb0a5e146c63688c511f6059426b8e0c886b16942d084350a9110de0a0844d1abd10d62d185a51212243c47d88cb1aea13ea0a0c00502825aa42268d3f0892140a0a0c4d10b46169421b8531192611346348c6d118a23ec27e8165028210d463c444dab12134221bc5ff09a200e421588c511f60fdcac484d10b4616942818d4f09fa)) (q (ReplayFast.packedGroup 6 0x42117c53f0a7908965a382b68437047c1c4420384061d620ffc05314a902fe05f836b03fd085e1d3835b050d083e2f886e1141907de550837b152107be2cb891483d3085ca0941bf89ee06fa0e2c02303e9065e5ba8fb282c30f6c02383d8821f0cf419b81e8819b17fc112405382d6014cb56835b074e128c001817309760334087808f00d24c9a029c00309460584147805282c3006c0b9877b02aa2282029c6792d5a128c001801b02e609ac0b595470ef6014c149829103061b5407e81c48297267c0f78a6f218d040611a897481c3014c25140db800603ec1074093832e35649ac8f1280cb2ea42778a9480bb33bc10d405580060e34029ccef0006014c1c9821a80a733bc02a805304e901566778bb506ee000c032805501260aa4189807100ba02d6261935b0139024e135800300360bb417880b502021b5404f952480ab33bc5da8a951752132c02a40658e5a2ed437a806508e62a6417c8bba80cb2a54125809280ab014c1bb8003013e33bc13a826b0e2e1bd439680710a42017416c8c0901262e541c78ba480a7006c02982ed008e33bc001805519de006c02982ed00d20bc41178a0f0b6a165cb76938f0a1a356c3bd405399de01a40018291003605bc032829f01c2000c1c982a505520a3c1498291008e01c4135801b0e0e060c029952528321f040fb82c705920f642a9802f0bba07d40b085150ea501960708cef0006006c2b182a50552052c14d80db07620ba43578a9f022607c4032429b8006006c148816f8336065413581730daa05ac0b7414b80060aa41478291053e09ac14d8155033630640b985a90976052a14dc01b008e54943e096cf263d0386001828f008e33bc369829f055e2e0400d8d9d06160aa415280e1052601c43c0839310fe0a6c15f95250f820b4431f855303ea0cacb7b8ce721f50afe135898303050a6e00d829b03450abe0238cef00363674185800305520a8643f852680ab03dc02a82b0853f0e34001429b88a211a428f42999e36339c7b042978ffa1fe45d442858fee16f43cd41cb82c615ac0ee81ca8113022410e42778006026a138c59f1291095e00191f684a70fac341423384662a9a025c04b00a2069a0b2c103094d026e22a809b205e480402181652432484c90a85ff133a184c68a91dd044a343c8ab42338a522aea0b2c09b02ca026c81792132402010c22a804b242a1cdc0dc8335118e472c9b18233045211848ab409b88aa267490992151d16477404d94a3054e455c9008ea712764d3c129800109c20d441a993352395094e909899d1d16477404d94a3054e455c90a92011d4e250c466825327ee485a04dc99d1d16485404d921884a75ab44ce409ba3ba48042ff8233205e026c0118faf007e10ac46393631462455c11dc2a7231108ce1a091dc846329d46db41298f3e04a2112cdaf2b7606e210ec4bf0da906160c28c8a842f022c04a85a8841f15a451240879502085c54082af041e3d140438432842f083c7a282a714c1083e946820f251e47840f8926c841f01dc22a807724da12247e5891f043907de65a963b0bea01342ba41ed83da07dc09d420d808a2d22020c043008209da104c57b0449081e0c3957a840b0c5c1f741ff827e0ea418341f986860d140f341ef867e07fa0ddc09f2825063e3df8003031d05be2148b16823f2034a4786950cee13bc135880d076a19a2071c3cd0839031e0b78230811b40940468f79209e031c08f8eff0226087482d40c7a09e4174302808d1ef200fc21588c711924d8c9de905b0d5e39c2046d04f03764174063808d1dfd031e07180c720a906ee071848920a9062e35796330b9a1422071d04f01c6416c35a902481c706ec77f80e320ba40940018ce71ff60a9c0c5905a8377038c046905c81c706ec7bc963901c506ee82d81ef023e06ec82e41ef9dfe045410e41bb83763bfc0f890248377198c04d84c3204a1b14622418ba09e1ab4808861f03161b047bc418ba022187c82786ad204a3b54756893f05aa0b5c9de901b042e58ca094c7a7027d047e82795af01c7339c7fd40d592da0db2063d05b0892414430e904f20ba031c7bc90250d5e3b5449f93bd025211f482940c7a0b6187421388c726c63b54812408da04a07c482d405f84a60822001c1ef18ae081435181ef0036081c6778f4b16762cdc0018545166609640c381f928e6062cafc945b02e605ac3bd8b1709764cfc15080d513361f4406383ab290d000e0f78003165a017c6778a7d040e2cdc12582051676132c4a78b2b0dea02340f783832be6038c1dd8a4100e102360018b2d040a33bc1038b3714fa132c1258b3b03de1f14046823d167a3af40d8837701c601c2046c7c90f8e1f140018b2d040a33bc53e8207166e4d44492896b12421a8c59d81ef1b6a113402fc23d1679000e1028cef14fa081c59b86a30996092c59d89c703de0f940dd820d0f8e1da43b2876d0ed62cf459a8047101601c40d980030cc636d42ac856080072cd49a88927108e2484473892d0996092c4e289c9011a18c4317869710ce2cc441880e92a2a331414a957d00be000c054807d023d08360dd820d07ca08146778a7d040e2cdc9a8892111561a8c265824b16761fe47a5826f0d4e1aa43448741147e2cc4194839f299106ee106820519de29f41038b3726a2248445586a316763d2c00d87c50e1e) (q (ReplayFast.packedGroup 6 0x445dd8027175200ac1bb81a30ad601a45e78393167101a605a8a3a80572f245d48011177600ac5e7854506fe021a015cbc9004e01a45d494f3117e212445d88a5004a33bc54f80111776028c0d38b9100ee0de40d18087011a1d142d98b9b024200ac20f4069804a01a40588ba8816b1bbc29340b185360ef41e5824f17360f545e84069877609640128069287e2f441e783c5021201c2034cbc9077633543128bcf004a33bc54f824b00222eec1bb806917a20f3c37a807105a215ac07c406999de0eec012806900e2166c07c4069878601a45cd402599de05c403880b504b200941dd83cf07862f445cd943f00d3165c0348430804b02d412c817100e2058c5e48011177603445e8857301ba00942a280b0804b33bc54f8573049609ac262892316724f6432890d5004a2f0c5cd877f0db903766778a9f049600445dd837707222f3c2a283b281a300445dd826b01a22f3c2a281111671034607489bb13a902d60b88cef17520a6c05a856b0a36037205acbc902c62ea414d8071004e53cc45f885d21aa2f0c0088bbb04d602d40b280d10a8a161c5e74165898607bc04e40dd9792009c5d494f3117e24a454f824b00222eec0ef81a30dbe2f3a05acbc9004e2ea414d807117a20f842b991f4802333bc54f802700222f2412a80710486551c1048bd1178606d42b881a91752157c3fb828509ba17b2058cc57179d004605a8047016a165c03880dd016a009c0b28bc3036a0044a0d84f501623b5c0b181870d021efc1dd90d510aa4f6448988b9105e53cc5cd83d31751061e0c380110a8202d46778a9f04d63ae4013826b0bd219e430587bf0fde202c1dd85ed175102c60c38541085a506c06e874b016a33bc013826b0e061c1c28c8bcf016206b409481bb0ee2501c5d4837f034506ee05a870704d63ae20d6d44d252502c638186250e0e2a7c12585b104d602c40be868509da2e1c5d9809d01ce365a008c0b5004e09ac3e887d90fc21ca438e872500223a345c88bcf2b221edc022837b03462ea421884251735059613595550a0a1c94b44851d08d6060a06ec0b504d6011c038856f1786555425e8d6f0e4a060a05acbd1016a15ac2b9856d00e2070c5e140b597a216c40c38cef004e09ac06e80b506ee06a45d4855f29c2130c04e81652a0502d60388bd1016a2ea40d4c259167206961c6809f278d0376013817101ba0ddc0d18ba907220e0c5e78b9102f204265cd805f8b32017a06ec24f02e20c5205ac0270ae6068a013c027016a2f2469e8002804f02d45e495470212037401380b517924f845e88ba906ee2e445e786f502f233bc12a825b1736148403883e12c1e22e42e08961263a104c5e1410981ba02d41308bc881bb009c2b58bd106ee02d45e4800319de09541c9838d0a42157c5e78ba90dea1c543b1857c804f2e4405a8bc908222ea41bc80b51792104467784a301ba01c405a8bc908222ea4001801b04d60b8caa38017004e2f4458b82fb05720b1445b83a31735037605a8255179102d605a8cef153d02d62d88109016a128c02a80dd02562f3a06ec0dd175102d608480b50006315c5e78111871a027c82c808706f62e4205ac003016a315c1c68bcf0a8a57745dd40b59752128c05a811106fe2f3a088c5b100aa04aa06ec37f016b16c405a83f301ba01c42b78bc3034a01542b98bd1000609ac2c38111179d06961f9817f99de128a06ec5b1000609ac06e84a300aa07aa088c56b010e06ec459854502e22eec0388207022104ae0b48002816b05fc05a8bbb0a8a2f3c0d1812b0005068e4c384c3050e2ce205ac0b5034504ae04f83930255068e2d88987098633bcad3809c816b000c1cd80b482ff49440bf90f0816b16c41f984a3016a19ac14d83cb008e2f420bfd251008e0a6a0bec26b0ede068a0a4c1a9034a022c10e41238b024d9a074c8110722080a016c5810059036626a809a805b165c59a8071166e091c4e380030ad62cf43fa8763005a2ccc20b80e91146544426587751232244c59c88c11242036471681df165e2cec12c817e81d301c459e8417166e271c22b80e909961dd459c887d01b20592074c457082e2cdc3fa8247000615ac2dc8927108e03a4091954f01ce2cc4afe8b2881d315ac59b82470fea16e449089131e2e249c4aa88e708ae105c0168b33138a000c06080c5018603a427484d516722cc4662939308b2199c0df40e98ad62cdc12387f50b72248c4b084910cc60f3c9aa402d966e15ac01680e92d8229f2074c14901ce03a45948c1f1661052659b81491c024fec3ba81ad167105260da8b37048e27144e480031242249c48988471e2e544427a8457272e2cac1f38387029205f4a138b310eea116caa79439018a193a016c56b09aa000c12387f5098616e449089131e2e13d4493895511ce06d43b1855b138a27245988459273a4e5c2748b2b16720f9c662802d2726313c31087130e22199cb23419599de066c0ca849c85b3027c2c842d7901612b2168c5452b7a518c0ef401f84d6007a0e1c1c3040d0b261a39022858f0c8c51542bf857e49041a383fe857f0cb41c242afa52e1574043402f805e0a443bd42abac7252d214fc20506390a6e1e480708437086c15b41c7838e4cb2107c5e3041d0a1e04f8454839703040e54135899604d2022c04d196900de0228036846b009c15540118cf2) (ReplayFast.packedGroup 6 0x49cc0d491d880ff0ac400140798bf600cc12e40698d5a58b2033d505059e0b3455b405380a6009c357806703e200fcb528f4f08f21152033c2a90005014e029819d00ce0aa48f984271196243c034813d06aa12049f2964d23e247b42118a650e5a50a2034c19d004a343c5154053804e3cbc6db88cf10e633b48598025054a471c9c195b11445009e10d802724c2014c501806880a73d5c0139261035e4b44089805280d33a2c03c92d280a73f5c03492a4804f014c0fa92a5021e0d0487c92d3013a4a9403f81170cc603040138493015247da013d2a500fe014c0fa804327ee233c08b8f571086009c23c92cb0a6e47da08bc05303ea0d0496992a5021e236c87c409dadae3f5a03fc05325a2009c242848903ea076c7eb847b254a38a402981f5254a4ad4021893480a7014c04e807f25a23d5c67780231fae044e8fb81130b7e4a92054cf570226009c302847913fa4ad203fc09d00a63d5c67780231fae47dc01392a508f64ad405485511086233c03f409d84ae014c77b4069838a009a029c09f00920ddc677805325a2086ca5192d300d24b2c3df878d2be609f48fb8c0102a1014e95296b70451009e9528229004e4b4402996391fad014e02992b523ee4ae4952802725a2001c67780c1007e045c054848f0196165c41d882b26f246b48d5849714b60272029d1f7004e4b44308811919de194c241847f1fae4b2c00381cb0d06014c0fa4027a3ee080c331812d004d046667781471fae008c95281192dae4b4a0a3c1471d1611520a3c1af25a2051c9698a031eae4a943028e9f119e0b8495c4147a54a04660fa9399119e182495c80791eae051c1a0926105c2046203cc1f500f2051e1a490f880f3051c03c81f5067a43e203cc1f500f24af495281f5066a49040af86eb06ee1bbc02192c50e7608ca034c069068207d203cc0791eae0d040a3d11b24c10466952821d25720cd4920802522e21d248fb4079828e4a941a0926127322314467883910a600d420d86ef02ce0afc012917104ca016440d80790186087495c811923ed01fe9e986090c1a4b4cac490f880d3086c95282451fae146c8fb802b25a2109c467883900fe3d5c0ce809f00d100ae0d7802a848b33bc011421ba1f2339c95240698e7601a20e2c48925a21814275824525a6086c9df81c4848b5b5c114cce721f108762758fd7004607d4304939911924ef410dc48708fa122496592b52cee4b420e2cc6d2732071487c421789d2080a107c0752699080e00386c4804b0a940124007800e13a42204007835e3cec101867f0006001c0b8820987c215a452a4203835e19f433f86770b0a080c104800304d619a400385f7168a083ca114209800609ac35190b123ca476451391510c5a175c43186e11469003e1e7800e840f121ca8241ff92fa0f2c1fd41e9939a568a0efc6ff074d06862a78ad9039e15bc56f419990020a5c5d54053a7de014a0aec15d2662411a032ccef0136006c03292f5000607a40ff82a71eba0664972861103be128c149963903423f748d980a70619077e62b80658136000c0cc92e5035e4b8c0328cef03be081c55089eb191a33e2103c19925ca026c00181e903fe0a9c7ae8611022650347ee41df83324b940328cef0136000c0f481ff054e3d740d7926909460a3cb1c820680cb026c00181e903fe0a9c7ae81df03324b940d7926900361a8cab486c90556201c7ee811300ca0fd41f0929c840706bc79d41ff83324b940d7809b1e76000a0efc19925ca06bc0f4809b0036077c0ff92f502e2093c10184ef24d2000c15382ab1eba164c103cfdd02262ad2101c19925ca06bc934817120e20cf488141ff83be066497281af24d2026c67781ff253a014c19c907083ff07a40cc92e5008e09b40d7926903fe41c419e834122064b9cb1c8599042d07fe0d792692d5a07f41009103042e07fa0efc04703324b940d792690136000c50494310a860e9c4e883d125ce0d040ef85e483ff0cfc97341e98136000c0cc92e5035e28ba0efd6ad20e10666331809b25c61b140684193948e48f49fd411f81ce0bdc47a40db94ba0d04194902281133e547cb86af1f0d0076ac48cef02e2067413580a319aa4cd428c87030dfa15a404480db043619a408f801d000611242f4829d0af1036e2b4958903fd02260b88cd50e0606646778193093a067413580db01122a320e1c2b312e2358a0dfc249049a2a720ddc249048a29e2020c0411ffd06b678183311e7106a635980268347092c2174187883212da0c2d5052a2e0f62052cb41014903fe04f8312818f1324a1c409782e228e2042c08b012a031a003c1af04b24ec4408881502ca274400388b30056000c2fb400784b24ec4408881502ca27441d3835b0f9e1f442048cef04d626640b883df000e07a40c283b9110e139404b844b013e098c04280ff13a626820c2c08f030a05541b9905909e6027c04a864a82cb202ca3a4007835e001a07fc9930135001e2cb851702e6001c12c816b27621f443e9941b06b609ac24280fe82431f3c20541118d6a18ea084c85d116a2d844459510817305c405c40e98a2652f206ec09f000503463578026816b453467392fa81630abc034c757167500ae02595ac804b08a400a85ea8023296c0158b93179200445dd8069179e15140158025116603b4562808680d3315c015c0251792)))) (q (q (ReplayFast.packedGroup 6 0x489c04a922b18aa463c8ac4095855e489c9058db7118e4d8c01a84612706456201ad227012a482c05890391e6a00d49158349218a03cc8e980252be24562079d039006a0cd49154035943e02549059039292a233c41c8f35006a03cc9ae915881e702c407990c50dde0a9408c40f399ce482a058d21f012a3cd481c8035016245649ae8839119e03ca058c0b12422479c81c920b012a3cd43168073006a489c39f81a9154d02c69139039012a3cd48f38035143e088204ad21f241602cc04a809f241640e4b0a8043244e06e44639363245602c439b83351a2a11848e9812522b10336066922681e7230c90540d580b2287c10a920a817f02dc09d409d88fa081a01dc3e10ad2005200ec95b0c5a11247e784a900e60adc04e87cf09d211f411184790026122c9cb816d032227ec294847b017e184c28c80d503d211bc1cb83b71486101c0228031050e1cb42f9854b003a2a9c4889029232e3eb4421803a817f12a423d8375013a1f3c274847d0446004c245852903d20e5c1db8407050e126c2f9854b1212243c9b888cb27a6465c90595d71f5902767e784e9096212a4245807302da27ec04e80bf19f205fa04ec073095205b431684491f9e13a4258848b0e5204fc16993970dd60fb40b3822308f227ec141847b08ae130c15b861303d202fca1b814f01e5004e05b82a6800305740b591d9000e0274938800724e61abc86e8abd24e2112493380870c3a5924009893b128a250449f808d26ee21cc4a893bd12ae000421d852b24d6145c28c926f24ea1e34b4382a282d705740b595af013b0194101809c82d713a4938800724e603448ec415d82ba3d0a01dc1dd007658da0aec15d000e3d220aec16b1de23cb40ae843f0b9a1b2c7a34075874a0c6c165807504f622c40b0416b8b5a0aac7a380d11e5905763578f46812f1cdc6d896c90a9902062cd8081012d056e02c80cf8c8e029c019807d0c9e20c441a937110ce033c0db85ae820b51cc0ad408582e204140ea8085012d056e0c18d6e827b1c0c4029118826f1f2c01440dd8ff60b42042c0dd010904b635181988257061c1f840f982e203e2031c17100c504a60b881948237001c1a640dd833a046a05cc4d503dd0206299945a80bb01740d794b5000601741c681af0022038412a825b1bb615a41f084e70259017609582170102006c00180b902ca017406e8007013e257414888b3057e29ac0fa873b0b6e057206ec0b902ca011c1ec80810036000c459817302d62c5c162802e81730374af9805d2be6000c0f582bf01710376040801b0006027c4598a6b02e605c43e083e107be0b1413540ab842e05fa040c01b000602ac12c824f000e05fc040826d0ac6027c00181a7056e0f84ac480b98ad21cea055c00301ba29aca0981a7056e0ad4279826902e6177c9a6406f899601bc4a640a3a82605c4210402b899602ac9a84007835e00ac79d8006803b486c5539206800f001c0d78003059a183c09b81df059e04a412984d9010656c432a80b90146315c66f856902b6007409e42cf800e183c00181af13fe294ca8c80fb024d04a6166800713a20b340d78a5302520b3c33c8182859f546400181af0e4e2d1409342cd835e067e3ab8003033d0afe459809f2b12041a126c24d056d0ae604f905880cf256c03342b38f0207441ef429599ce41da106c021122d06961f480e70529010612c81a4806f083401b8040846f40dc11b9032855f02cc905413999de04e20dfccef037d06ee67781ba855333bc88f42a799de2d62135c26b15a9038667780e081d333bc074402f84d600ba0a4c26b02910a8667789e483ef33bc0fb41ef84d607ba129c26b04a509d66778274853b33bc4e9429799de1482143ccef0a750a1613585a884fb33bc1ae408199de02020e4ccef039109b66778ec684cb33bc603426199de12720c1c26b03050976677885684af33bcb33424d99de3b0a07bccef01ed08e66778874820709ac081423384d61dba114ccef2ab1087667794bc843733bc18541f584d61b520f8c26b0471076e1358650839f33bc55141cb99de2a720e2ccef152906866778aa0831733bc549416784d6175a0afccef151d05466778a98822306845b581cf16d1008e013801503ea008c0a890db21da1cfc2ff80430856231c9b190b302225874879844921dd05460fa802302a20cf492e4151ad52009a011c027035e4a9cb5490fa802b3d340a88ef3002a06bc7ac842711924ef4011802703163cba011c72d19ce3c440138f530e6e3d6c3098f2f02a23bcc00a81af1eb2109c463936302be23249de803f004e008c357866f2d4a1e047a784790dd9057e00a81af1eb2339c78880272c7a3cbc790861f1da900560a88ef302be07d40e58f55004600542428f58802b059c00a81511de63d0401f8027084e232c4878f530e7e174c2a58617035314a494a416782be07d47a08ce71e224d3430983411eb5057e0af8f59004e008c79784e901a1057e67381c482a3008c27484891eb2057c0134023804e05447888f4d02ce3d640d4803f140a3bcc01184ef02bd0716b568f1083533d449fb88c9277a1ab439a85cd2c663cba0b3c007004e3d4479786b50021057e0688f2e82a3339c7a641478b9a208208cd0c52b6248aa08bcabf2ae9044e4ad8420821f33bcb6b80230152446c15040a988ce33bc01181a6813b) (q (ReplayFast.packedGroup 6 0x1a741c6840b15821f3c1c680d3047a102411183b7120630ea069c0fd043a0932068c4bd0209002e3ff868b01ce04d42c7806f10921cfc4ac8890800b092c3ff93fb19a6033c74389871242249c494800b077e0df49ef89550009031e17b868b111e25ec141895c80f3199406787ff10ca218441c88e300f2553c0d180e52c9d01e69fd8927108e2484473824b018a31dc6629655018d002e3458921124e24b49ef884712aa23044bd892b03a61ae403c8400800b1ffc34581d314e618c439880050c8619c44a39371269e0344160800b01d613840f940d185be0b74077828a819f18bc3438bb8819b02f40ae408b81da416404581f4817b01dc0008ce700ee00040668467017a112486f90e70c3a033c36540bd88ce438403b8001019a119c85886b3017a439a067c6af2161033603b800108ce001c67390e8819316045e240bf81b6005a05dc02f0021019605d8064817b09442e686ca81770434904802f8d6a00ba05bc2712c6502ce10a91ea8163416400983e0814f006c00940a382b607ca04ac4cb0ffe37444938955108e248445593df125a06d42b7824b0d16039c0d281f3280604d408f89bd299a015c30f85fb019d024e008815f09962e12048c2170375022610b80d08023085c008407f842e0a8203dc21713bd01ce10b822880db085c40c406b842e2f9a033c21717dd015610b8bf280a3085c5ff4043842e2f5a018c21717e9006e09495890a3606bc24a8031033a024c7238d7d035e1c0428c851b003600d458a83dd1642014485e90b5215e06e40a688c50aaa23ec85c80432c490146673932f10d223ec90191c901a658948ff80438a52122a00dc073035e124c254820b003605ba018ce47035e146c24a8449006201fc01fc1af0e02339c798823f22a900c610b8011035e0224018803f06ca0a6201fc6af2216425c21c8f1880633c2c4d3908a804b3eec0cb8fb702c63eb452484150372231446588c7066a25449b18fa7004a3ec42408fb708c23e62012cfb302c61bbc3678737066a0d041518fa71f52001c01880351f0e0bd40128f9880630d2400b402f8d5a00d200ec017068e0eec00e8b77206e0254012900f0c3e292411b8ee52051007600e805d14ce01c40098569071a301200ec02f00ba0072017c217008e00bc1328275280a0154a18402f94ce00d44d18603068a071c7c38599006a074485a95270926109c01f812f11ca5bdc4198481118a426c00585cd06a2422c9a7895b05aa0a3200ec599029d004e2cb851d0086011c76b8013021e09f410d80ad015e098c0834013800e16d42cb8495005e004c00e96b916ba178cac3805d02950076003946118b6010c0178c110a0e055c29c84a92dda110c2248a83020e01440b28149162e028c00e81308027004c02e8030802700bc0218597000e316c24a85b500262d74064880b02c2019c05d96ed0ef1019e00382e68063165c0d782e7005e010c0d7859718b612542da801328c230440d780470a7211140188161159a100c05f82d680635bb401a87811c4e0244142863f00620144b7b89a48027055cb5c849909021bac0a982ed0952066c009829e8087001c98f402f8b0600bc00387be805f001c10b80670a1614343b98583081a15844058161030a073403680e1008600bc03589d680db15844058161039a1dcc2c1818528c2019c285805d008600bc03689d7044e023c1318083031a11b40fa406d8ac2202c0b081cd0ee6160c0c280670a161434021802f13ae023c2798173016e1332035c08f0336081405b81f103ea01b422840678ee6160caf7856502c2088c40593b1035e1582017c0430b0600bc0338a67035e1efa033c7730b06019c2b3818510f6202c2b04067808600bc023858300ce5a3432f80bd286a052c09983d3035e0af40cd8e9503e900be2c180670ee601448c495872d5a5b2c2f089ef0f7e202c09981850aca02f4286802e8087160c29340179346483491485ff002e2ddc04a802522b6446c03d8f36802f02c40598303002e0eec4d1920d245217fc0f38043281e02a488d82a51e6e57c48ad4043a33a191c90680431f7601ac05396f72d4623943b281dd1c862d2ca0e40b3802e46740f383ff064e47a40d780350c8e483491485ff008602cc7dd806b014e5bdc1cb82b311c902ce0f3832723d2268c88d8f37035e00d400b919d241a48a42ff8415103a456c30f949504622314184863480d748349da8fba802f268c0f3807507fe0c9c8f489a3241a48a42ff911b1e6e005c03d915a802f268c88d8f37241a48a42ff81e7054a20744148733004a09e47dd836702020b9400b834f075a04fc3f1809503ce07440ee83e10f5a01aa058c0070069028630f8059062218e204aca2b058e0b241ff4035a41602cc01a80951e6a08ec90f9159012a3cd401a82451f72482c01f8e8b019a479a04ac2af006a025430980b12c7a02848f34095812a00d4157818123ce4e0c058d15901aa489a050c095244e1cfc90f4095806a0abc1228fb9006601449138de92416287c6db88c51196231c9b8895126c627dc77296290c7645642e685cf0c3618649088073016248ac04a91d30c7a03cc050919b0df21fcc7e18115111211743b282c2812b02c491580950652479a079c0b1245600d4157809523ce0144107833b23f102c6157958900690256157920b006a09147dc803300a2) (ReplayFast.packedGroup 6 0xac906833f033a0332015c00919ce055400380350a320134b74851b10a20e5caf79207232e00ac7d681fd013e170c088402b8c0e3adc9fa95d68013339c1398007006a181c21b932f10e2233402b804f10d24d3c0048045013e0044002812500ca0b54224802a801348243708607265e21ac9b1886d277a1cb41c5961d001201a45c0872123fa185c106809a809f339c0274057886e10ac41b405580ee00041929249248a3f04923873f120d013e03b8001067a40a2021c27304cd00ae8fe850f22a9002e1fc96b50121001601580310156004402187812a8e011c0038071009e2cbc4e289c9082e2cdc04a84cb166a09dc26a8773166204f459d800500160784042404f808600ac009804f00360afa027c0130dfe1c1c04f8f752832114411296d7269a006418e804700e2001c05585970926044c10f40438056010c16c804e80a301449a8404f8056010c04f8011006201c414b803b0ad20f8402a805713e207144f6804f14b62e9a02bc0310056004434580ab1c5a22dc9ef80070052199c02b897b00b202ca02bcfc323d5015601583e10ad2010c04f802b015600c4008868b039e2eb44009337116e4f7c588897a80a324a40634043802200c4597841704922cf407d960f0d76296c59b402b806254cc015800300222cdc4e289c9082e092c62b8b3b00a22cf4027804300e215ac0c480d318062a1406b808a80a3105c073824b13922714008823d02ca011c5968377070601c40d98b2b012a0c1459a80d108e22cca015c8950055010e34582f70d42010c669404f85ee15cc02783c700a9013e26587ff05ee039c1f485731c02015408f81a3124206cc06280c3015a1282015cc57002254cc027802b179a034c0388063071a09640e582431796001c45981db02c60bf4505402b809e0e5c020838d00ba00c4028802b03d601c42b98055034215140a840558d16039c350811f19a64fec332803312424f7c0f982df00b217147e6807c80570e5c018805d00aa039c12584cb26a201bc02d802b14e6248432385c500664f7c4428c0b03e5015604f838d20b207dc0434051808201741cb8bbf17a6073c2a280e70496132c58c806f00b629cc2fd86470a4a1712027c0310d16010402e953307d2013c3ff8051173e2efc5088bd31426073c387854501ce092c265811d00de016c0158921057600cc1378057073a05ec1c34051806254cc02787ff0d16010402e83e900a2279c5cb89e903162e742a2811d01ce092c265806f0e1e2484539826f0f0a010a028c031071a01440f5807080a30ae43ff868b00820e341238573078e06cc459816303c6128442a84cb00e6072421a404f813e416417f404381ce1a2c9fd94cd023e24842fd862f27be22ac0519402806300c4a99804e806300c45be8c570085013e0188b7c808701545c2403194b601440188bfb0086013a018c031170a0dfc008815f04be0be4265854501b2001c008805102be155c45f88ef1252013c594809f00ce034402f8af7199a331202fc01102be0be426588010792374402f40678022057c17c8af917d60f24042403180a209540188047009e2ff2018c25500a200c45c2405180a201ac08d800717160f2c033406b8776014400380678b6200441f980ab02be024c042809b09aa2dfa028d3b31709010e021826d17d2057c02884cb000e2ca404f808115f60f24a70856f010a2fdc05c8bf080bf02145f640558086013e0188b8a8087202caa18b288063057c5c4804f00ba00c402f80550996092c59483770dea309402180ff17c1010e37a84cb04961fd41f18d6304be261c0ff806d116e1e14397804280ab2ca40358473013e0c4c02a404f809e00c202fc1eb1651013e027817100be2dec0bc8b78809f05c40764031806201c2021c6a504dd00c6003805d0086013c03580e3098600c4033404f808601749f48be9099628742b980cf27f62484455892312c2013c5ec8a1b04960f3c37a81b1022e02bc333875f00f2064c4128bde809f15cc3fa8765078e07947f882111c861e643798a14808701740218b89049615cc26583cf022e1d7c0d8866709a6013c50b8a1900f2026c0c984d517b5013e594824b0ae6132c1e781170ebe06c433386f51812001c02789e113ba2e0c03c819316fe13542328490808715cc12580510dea2ca4020809f00aa03741bd9059008502be03580e117c5019e26584c700cd0216a798e87042622fc2b580c111de1a4424940319c5a0f3445f8109024600c203fc33f255101b609b81c2805302ac01a400d8d1a003405e8452801b1a340018011025a2cbc12a81bf080222fc4948007049e05c40238029017609dc2cc8591003e021403b80c1001a0c045a781cb027216e2014c25500fe000c12a8b2f037e004434680290d0a1664023825500da05c4001808501f20f6c1ca940f083223e2056c10b070e050c4fa405b85e64d4202bc64f00ae016c9f5400d81be003204ec6f50de21e22031c063038202bc10e8223045a0984a0c4063813a02b403180ad009e02740418c9f01a902b6027809d01060aa4056826301e1027611e804f0006034c0748ab9281e1154243809d04822c52070c4cb1811013e02780db071a095c05780ad04c6091415b40db871a22ca027c04f01a705c402f404f871a013c10d825d015e0352027c38d01a603dc027823901ab04841db40d3871a))) (q (ReplayFast.packedGroup 6 0x26c0028013167900160018005003b119c02c400580061e041c18c5700ba42540eb8a6507ba051402c802d086e00a4224918f000a29fc2a288d88033002459b400d80060044004825918ae0174af981652762020c3e887d300ee119c07881710092049c03883df166e2cf456285730b1a08d408f80548013000c62b954310160024006801917a615140208bbe803300440018cf92a86202c004801702e20f7c038816309961f4c3f783bb071a096402e85731c0212844948219018e23d403b8a6b004200f40ed401781b6000a006c01100060e3402e8087212a00340288467065201340d3885f23990026001954310160e3462b805d179a2f2c37a8015171e0dec093800923d1005615c8002801b017484a80092441002e8f49589024d0026025828080070024001800b2a3200d4ad89189281e007413d8467004606f40128015001a004c29383e123d647cc02980a4802b002c23380092312549400195b1002e09ec0de83350046178c2fc9519006a09e400c940f0716312c414831d008647348e880150131008e0048003001656c48c49519281e03ec046805b16ee07446de85da8017002400183dd00462d44005802d08a200240068003165e0a6c52a83e101f6049c1ca83510462004c01483671cda00c2005c0090006008c5a880fb024e06bc01a83dd0bf61cb41c5800b00562102005c0090022000c07d8127035e0f740178b2f02c604a400d81710536002a011c009000603ec0938b2f033a008c0068071053603a452a8dbd00ad008e004800301f6049c0ce81af006a0f742fd872d071600e2004c00904aa551c1f0856900ba018c8f58467007601c42d88027000e47cc01a809723f65b5cac48fab043e069c02981fa8013027c2c880610046029c0118009000e018404f82a5000a549401f804301ee00cc022843c8067018400482a5000a013c003809f2a4a010c01f8161007a1f4c02285228047002402e800700c2027c15283e10ad207ea004c09f0b220174003806106ee0e4c04f909507ba2d44008802f0136008c094801b1642002401987372c46017a011c06300ba001c01a809f2a4a21043c082b1212a0f745a88005006e17ec01692cf0f1623244d193bd008a060c74d80210cbe008a031c05d041101860b4809f08a601c40d3805d056e562424d81a11796004c0088bab27d22f4a02fc01103422eac07a95be80b72ddc05f8075015208aa004c9a3016a1abc004405987060e3400fc259003e54940a08058807310dc016842b118e4d8c01c934b005100e699f962914fd00aea4e83dd014200a200ac73707d226cc9e981d90f061e1c46788c90b9a186c30c861f0512210c9de866d1e3e3e6444680390029002e01a83dd1642002c84a802d16a2268c45d8427012e1cdc44f88cb130e00ac4a886d10f1101664fc949d0086001616a800480030004a4c403182fa00c202bc0012351015658b8030809f283c018404d916200c2022c2330061010e1788030807f0bac018403d858a00c201bc293006100b600090b4805700041a540298002422a011c001217100863e080308013452c000c001000600846738008802b00540f9400184e6000401082b6801300248e4832523b1008601180210012339c5b140218042008e00d805d00120132010c1af004209cc000803712ae21ac9b18871119a00246db8985121a1abc0a38ed48043339c00480010359005607380eb0195002601180150036002402e827314aa0d0c42040158012008c0d78015004200040b8818f1f3600b2010c27303f20d54013808907ad005600a8009000209cc58e82b1052200ac60c80fd02e618f200ac03d0006008c0d780350c0e002401081550036103c0148014804300f40018023001200041398355007e3b2c0108cca80530d140008ce71ec608fc8c04015800200546738028807b008c000827305621aac22840238002008c0414029847e45a2004c03d0086002401487c302aa05cc25d8176808700240148833266a010c100851c80870024014803d011e1f0c99a81770026040c1f0807b080a04aa01ec00900524cd40008273056e067a014c00902e200a4004801b000202c2014c0290002020a014c009000209cc0218029051e0ab41b0817503d900a60008009008607f46ac8201008e074400382730046006c1c081ab265e21bc4a8802901565b5458a8ce7134602748cb803d1f59010e00480230702029c1f0402384e6000415b4009800209cc00480230086013c0228125000600fa027c00900461b84000838b17021ba4390802113f20f02021c00904e6008c3708001056209fc2408ccb06be29140108159074a010c02285bb2a4a08bc4fc87c0808709cc00082b11996008424086e100c20f02011c001034d0026139805d16b5000600480770002008c00d8007019a339c19b804e80470024011802706860a52011c043000e008c044800719ce41e2011c273001201dc1a1808900464b1a021cce7001240a41a191ea8003339c021819d001201dc00084b900fd013e95391eb0112009a021c0090057339c021400980560674004404d84e62cfa004cce7001201dc0668325005601340039249248a013c14e919f0c8e491c39f86af016d013e0048077019a0c94026800700a9013667391c880570024003802b19ce24340448b62805700241398a508013017403b800919ce) (q (ReplayFast.packedGroup 2 0x1bd400a81f70016005a000c00d000a006c0098003002200140b8807100ba003400491890036058c00c84cb000e00d462b8b3d0022268c3ff80010dea003c06440058006003400e80110006002400683830032132c02e809b000a2cf402380712ae600843d9805701d2007a010c01100ba002400680190996) (ReplayFast.packedGroup 0 0x296c00084170006000462b81a100ba550c1c6880b039e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37237 : (runProg 6 (evenMask 217) (s37237,get4 s37237 0) p37237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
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
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h76 h86 h88 h90 h100 h102 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3273 63),Z7044,(R u1 Z3 1)⟩,⟨Z716,(R (R Z4301 u22 22) u86 86),(R (R Z7524 u88 88) u98 98),Z716⟩,⟨Z1631,Z5596,Z1631,Z1631⟩,⟨(R u49 Z2545 49),Z6416,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3519,Z7156,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4773 u20 20),(R Z7668 u108 108),(R (R Z915 u86 86) u90 90)⟩,⟨(R u102 Z1959 102),Z5986,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2796 102),(R Z6568 u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3703,(R Z7249 u98 98),(R u79 Z343 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5133,Z7807,(R (R Z1208 u20 20) u22 22)⟩,⟨(R Z2108 u42 42),Z6136,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3002,Z6737,Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3879,(R Z7361 u98 98),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1425,(R (R Z5321 u22 22) u86 86),Z1425,Z1425⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6254 u98 98),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3177,Z6895,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3320,Z7076,(R u65 Z25 65)⟩,⟨(R u15 Z741 15),Z4348,(R (R Z7560 u88 88) u108 108),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z6464,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z194,Z3572,Z7193,Z194⟩,⟨Z967,(R (R Z4797 u22 22) u86 86),(R (R Z7692 u98 98) u108 108),Z967⟩,⟨Z1990,Z6026,Z1990,Z1990⟩,⟨Z2855,Z6627,Z2855,Z2855⟩⟩,⟨⟨Z376,Z3758,Z7266,Z376⟩,⟨Z1287,Z5189,Z1287,Z1287⟩,⟨(R (R u106 Z2185 106) u108 108),Z6174,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3056 127),Z6768,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4032,Z7422,(R u76 Z612 76)⟩,⟨Z1470,(R (R Z5365 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6302,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,(R Z6936 u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,Z7098,(R u1 Z43 1)⟩,⟨Z758,Z4634,(R Z7585 u116 116),Z758⟩,⟨(R u100 Z1798 100),Z5859,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2701 49),(R Z6516 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z247,Z3619,(R Z7211 u88 88),Z247⟩,⟨(R Z1048 u22 22),Z4877,Z7722,(R Z1048 u22 22)⟩,⟨Z2029,Z6058,Z2029,Z2029⟩,⟨(R Z2906 u116 116),Z6669,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z406,Z3797,(R (R Z7284 u108 108) u116 116),Z406⟩,⟨(R u26 Z1304 26),(R Z5219 u20 20),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2240 u108 108),Z6200,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,Z6818,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z647 79),Z4184,(R Z7482 u108 108),(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5408 u22 22) u86 86),Z1504,Z1504⟩,⟨(R Z2503 u108 108),Z6344,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3229,(R Z6961 u98 98),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R Z7118 u98 98),(R u1 Z104 1)⟩,⟨(R u79 Z794 79),Z4704,(R Z7640 u116 116),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),Z5958,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,(R Z6548 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R Z294 u86 86),Z3666,Z7231,(R Z294 u86 86)⟩,⟨Z1154,(R (R Z5073 u22 22) u86 86),(R (R Z7749 u98 98) u108 108),Z1154⟩,⟨(R u100 Z2063 100),Z6098,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2947 113),(R Z6706 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,Z3847,Z7331,Z455⟩,⟨Z1370,(R Z5298 u20 20),Z1370,Z1370⟩,⟨Z2342,(R Z6224 u116 116),Z2342,Z2342⟩,⟨(R u63 Z3126 63),(R Z6846 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,(R (R Z4255 u22 22) u86 86),(R (R Z7507 u88 88) u108 108),Z691⟩,⟨(R (R Z1552 u86 86) u90 90),Z5458,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6388 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z6998 u98 98) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3293 127),(R Z7050 u116 116),(R u1 Z7 1)⟩,⟨Z720,(R (R Z4305 u22 22) u86 86),(R (R (R Z7528 u88 88) u98 98) u116 116),Z720⟩,⟨(R Z1653 u88 88),Z5650,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2549 49),Z6436,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3536,Z7172,(R u76 Z175 76)⟩,⟨(R Z940 u20 20),(R Z4781 u20 20),(R Z7673 u108 108),(R Z940 u20 20)⟩,⟨(R u102 Z1966 102),(R Z5992 u98 98),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2814 63),Z6588,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3725,(R Z7253 u98 98),Z353⟩,⟨(R u26 Z1239 26),Z5146,(R Z7825 u108 108),(R u26 Z1239 26)⟩,⟨(R u106 Z2113 106),Z6147,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3013 u90 90),Z6747,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,Z7382,(R u79 Z550 79)⟩,⟨Z1429,(R (R Z5325 u22 22) u86 86),Z1429,Z1429⟩,⟨(R u102 Z2383 102),Z6268,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3191,Z6906,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R (R Z7085 u88 88) u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z745 79),Z4452,(R (R Z7565 u88 88) u116 116),(R u79 Z745 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5824,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2634 113),Z6480,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3579,Z7198,(R u1 Z201 1)⟩,⟨Z1004,Z4809,(R Z7696 u98 98),Z1004⟩,⟨Z2004,Z6032,Z2004,Z2004⟩,⟨Z2866,(R Z6635 u108 108),Z2866,Z2866⟩⟩,⟨⟨Z380,Z3762,Z7270,Z380⟩,⟨(R u26 Z1292 26),(R (R (R Z5193 u20 20) u22 22) u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z6790 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4121 u20 20),(R Z7431 u116 116),(R (R u76 Z616 76) u108 108)⟩,⟨Z1480,(R (R Z5370 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6309 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3215,(R Z6947 u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,Z7105,(R u65 Z63 65)⟩,⟨(R u15 Z766 15),Z4644,(R Z7595 u98 98),(R u15 Z766 15)⟩,⟨(R u100 Z1851 100),Z5868,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2712 49),Z6528,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3635,Z7215,(R Z269 u38 38)⟩,⟨Z1065,Z4892,(R Z7726 u108 108),Z1065⟩,⟨Z2040,(R Z6064 u98 98),Z2040,Z2040⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6679 u108 108) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z421 1),Z3811,(R Z7290 u116 116),(R u1 Z421 1)⟩,⟨(R u26 Z1308 26),(R Z5244 u20 20),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6207,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3096,Z6827,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4191 u20 20) u22 22) u86 86),(R (R Z7491 u88 88) u98 98),(R u79 Z658 79)⟩,⟨(R u26 Z1512 26),(R (R Z5412 u22 22) u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2510 49),(R Z6354 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3240 63),Z6976,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R Z7125 u116 116),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4720,(R Z7645 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),Z5963,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2774 u38 38),(R Z6554 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3682,Z7236,(R u15 Z309 15)⟩,⟨Z1174,(R (R Z5080 u22 22) u86 86),(R Z7758 u98 98),Z1174⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6104,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u113 Z2956 113),Z6712,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3859,(R Z7343 u98 98),(R u76 Z486 76)⟩,⟨Z1381,(R Z5303 u20 20),Z1381,Z1381⟩,⟨Z2347,Z6230,Z2347,Z2347⟩,⟨(R u63 Z3137 63),Z6867,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z697,(R (R Z4267 u22 22) u86 86),(R Z7511 u88 88),Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5462,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6393 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z7020,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3297 127),Z7056,(R u1 Z13 1)⟩,⟨(R u15 Z726 15),(R (R Z4309 u22 22) u86 86),(R Z7537 u88 88),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),Z5685,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2574 113),Z6444,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3543,Z7181,(R u100 Z180 100)⟩,⟨Z949,(R (R Z4786 u22 22) u86 86),(R Z7681 u108 108),Z949⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6003,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u127 Z2837 127),Z6600,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z364,Z3732,Z7257,Z364⟩,⟨Z1254,Z5171,(R Z7833 u108 108),Z1254⟩,⟨Z2125,(R Z6158 u116 116),Z2125,Z2125⟩,⟨(R u63 Z3025 63),Z6753,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3910 u22 22) u86 86),(R Z7395 u116 116),(R u79 Z557 79)⟩,⟨(R u76 Z1439 76),(R (R Z5349 u22 22) u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u102 Z2388 102),(R Z6282 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3196,Z6911,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R Z7089 u88 88),Z35⟩,⟨(R u79 Z749 79),Z4468,Z7569,(R u79 Z749 79)⟩,⟨Z1783,Z5832,Z1783,Z1783⟩,⟨Z2658,Z6492,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z226 65),Z3595,(R Z7203 u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4832,Z7704,(R (R Z1019 u88 88) u116 116)⟩,⟨Z2015,Z6040,Z2015,Z2015⟩,⟨Z2874,(R Z6644 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z394,Z3767,(R Z7275 u116 116),Z394⟩,⟨(R u26 Z1296 26),(R (R (R Z5200 u20 20) u22 22) u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2198,Z6188,Z2198,Z2198⟩,⟨Z3080,(R (R Z6796 u88 88) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z620 15),Z4140,(R Z7445 u98 98),(R u15 Z620 15)⟩,⟨Z1491,(R (R Z5393 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2454,Z6320,Z2454,Z2454⟩,⟨Z3221,(R Z6953 u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,Z7109,(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4680,Z7617,(R u79 Z786 79)⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),Z5882,(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨(R u113 Z2731 113),(R Z6536 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3642,Z7221,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1074 u86 86),Z4901,(R Z7730 u116 116),(R Z1074 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6083 u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z6688 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R Z7308 u88 88),(R u65 Z434 65)⟩,⟨Z1341,(R Z5262 u20 20),Z1341,Z1341⟩,⟨Z2300,Z6212,Z2300,Z2300⟩,⟨(R (R Z3118 u108 108) u116 116),Z6832,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z671,(R Z4232 u20 20),(R (R Z7498 u88 88) u116 116),Z671⟩,⟨Z1529,(R (R Z5416 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2516 49),(R (R Z6362 u88 88) u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3249 127),Z6983,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,(R Z7130 u98 98),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4728,(R (R Z7649 u98 98) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5970,Z1911,Z1911⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6558 u98 98) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3688,Z7240,(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),(R (R Z5085 u22 22) u86 86),(R (R Z7763 u98 98) u116 116),(R Z1180 u88 88)⟩,⟨(R u100 Z2073 100),(R Z6114 u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u26 Z2972 26),Z6719,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3864,(R Z7350 u116 116),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1390,(R Z5309 u20 20),Z1390,Z1390⟩,⟨Z2358,(R Z6238 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z6882 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,(R (R Z4271 u22 22) u86 86),(R Z7516 u88 88),Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5486,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6399 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z7034 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3316,(R Z7068 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z4323,(R Z7551 u88 88),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5705,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6454 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3551,Z7186,(R u76 Z184 76)⟩,⟨Z960,(R (R Z4793 u22 22) u86 86),(R Z7688 u98 98),Z960⟩,⟨Z1978,(R Z6012 u108 108),Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6616,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z372,Z3741,(R Z7262 u116 116),Z372⟩,⟨(R Z1282 u90 90),Z5183,(R Z7852 u116 116),(R Z1282 u90 90)⟩,⟨(R u106 Z2172 106),Z6167,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3045 127),(R Z6761 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z602 76),Z3992,(R (R Z7406 u88 88) u108 108),(R u76 Z602 76)⟩,⟨Z1452,(R (R Z5359 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6290,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3200,(R Z6918 u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R Z7093 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z753 79),Z4508,Z7577,(R u79 Z753 79)⟩,⟨(R Z1788 u36 36),Z5854,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6500,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,(R Z7207 u88 88),(R u65 Z237 65)⟩,⟨Z1023,Z4853,(R Z7715 u116 116),Z1023⟩,⟨Z2024,(R Z6048 u88 88),Z2024,Z2024⟩,⟨Z2883,Z6660,Z2883,Z2883⟩⟩,⟨⟨(R Z402 u88 88),Z3774,(R Z7280 u116 116),(R Z402 u88 88)⟩,⟨(R u26 Z1300 26),(R (R (R Z5205 u20 20) u22 22) u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2230,(R Z6195 u98 98),Z2230,Z2230⟩,⟨Z3086,(R Z6808 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z632 15),Z4176,(R Z7451 u98 98),(R u15 Z632 15)⟩,⟨Z1499,(R (R Z5404 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2478,Z6336,Z2478,Z2478⟩,⟨Z3225,(R Z6957 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R Z7113 u108 108),(R u1 Z91 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4692,(R Z7631 u116 116),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1885,Z5938,Z1885,Z1885⟩,⟨(R u113 Z2739 113),(R Z6542 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z3649,Z7226,Z284⟩,⟨Z1133,(R Z5069 u20 20),(R Z7741 u98 98),Z1133⟩,⟨(R u102 Z2059 102),(R Z6091 u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2935,Z6700,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R Z7318 u88 88),(R u65 Z446 65)⟩,⟨Z1363,(R Z5267 u20 20),Z1363,Z1363⟩,⟨Z2318,Z6218,Z2318,Z2318⟩,⟨(R (R Z3122 u108 108) u116 116),Z6837,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z684,(R Z4248 u20 20),(R (R Z7502 u88 88) u98 98),Z684⟩,⟨(R (R Z1547 u86 86) u90 90),Z5443,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2521 49),(R Z6372 u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3253 127),Z6990,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3501,(R Z7135 u98 98),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z911 u86 86) u90 90),Z4765,(R Z7655 u108 108),(R (R Z911 u86 86) u90 90)⟩,⟨(R u102 Z1952 102),Z5979,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u102 Z2787 102),(R Z6563 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3694,(R Z7245 u116 116),(R u79 Z334 79)⟩,⟨Z1202,Z5096,(R (R Z7767 u98 98) u116 116),Z1202⟩,⟨Z2096,(R Z6130 u98 98),Z2096,Z2096⟩,⟨(R Z2986 u42 42),Z6731,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z524 15),Z3874,(R Z7355 u98 98),(R u15 Z524 15)⟩,⟨(R u26 Z1395 26),(R (R Z5314 u22 22) u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6246,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),Z6889,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,(R (R Z4294 u22 22) u86 86),(R Z7520 u88 88),Z711⟩,⟨Z1627,Z5503,Z1627,Z1627⟩,⟨Z2541,Z6408,Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z7040,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3274 63),Z7046,(R u1 Z4 1)⟩,⟨Z717,(R (R Z4302 u22 22) u86 86),(R (R Z7525 u88 88) u98 98),Z717⟩,⟨Z1644,Z5605,Z1644,Z1644⟩,⟨(R u49 Z2546 49),Z6423,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3521,Z7157,(R u76 Z172 76)⟩,⟨Z917,(R Z4776 u20 20),(R Z7670 u116 116),Z917⟩,⟨(R u102 Z1960 102),Z5988,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2801 u86 86),Z6580,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3716,(R Z7250 u98 98),(R u79 Z344 79)⟩,⟨Z1235,Z5136,(R Z7808 u108 108),Z1235⟩,⟨Z2109,Z6140,Z2109,Z2109⟩,⟨(R u106 Z3003 106),(R Z6738 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3880,Z7375,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1426 76),(R (R Z5322 u22 22) u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2380 106),(R Z6256 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3182,(R Z6898 u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3322,(R Z7082 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z742 79),Z4360,(R Z7562 u88 88),(R u79 Z742 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5748,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2610 49),Z6472,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,Z7195,(R u1 Z195 1)⟩,⟨Z969,(R (R Z4798 u22 22) u86 86),(R Z7693 u98 98),Z969⟩,⟨Z2001,Z6027,Z2001,Z2001⟩,⟨Z2859,Z6628,Z2859,Z2859⟩⟩,⟨⟨Z377,Z3759,(R Z7267 u108 108),Z377⟩,⟨(R u26 Z1289 26),Z5190,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6176,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3057 127),Z6777,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4040,Z7425,(R (R u76 Z613 76) u108 108)⟩,⟨Z1471,(R (R Z5367 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6304,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,(R Z6943 u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,Z7100,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),Z4636,Z7587,(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),Z5864,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2705 49),Z6520,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z249,Z3620,(R (R Z7212 u88 88) u116 116),Z249⟩,⟨Z1049,Z4880,(R Z7723 u108 108),Z1049⟩,⟨Z2030,Z6060,Z2030,Z2030⟩,⟨(R (R Z2907 u88 88) u116 116),Z6671,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R Z7285 u108 108),(R u1 Z408 1)⟩,⟨(R u26 Z1305 26),(R Z5220 u20 20),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨Z3093,(R Z6819 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z648 79),Z4188,(R Z7486 u116 116),(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),(R (R Z5409 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2504,Z6348,Z2504,Z2504⟩,⟨(R u63 Z3233 63),(R Z6968 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7119,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4708,Z7641,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z5959,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,(R (R Z6550 u98 98) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z300,Z3668,Z7232,Z300⟩,⟨Z1167,(R (R Z5075 u22 22) u86 86),(R (R Z7751 u98 98) u116 116),Z1167⟩,⟨Z2065,Z6099,Z2065,Z2065⟩,⟨(R u113 Z2952 113),(R Z6707 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z3848,(R Z7333 u98 98),Z459⟩,⟨Z1371,(R Z5300 u20 20),Z1371,Z1371⟩,⟨Z2343,Z6226,Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R Z6847 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,(R (R Z4256 u22 22) u86 86),(R Z7508 u88 88),Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5459,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z6999 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3294 127),Z7051,(R u1 Z8 1)⟩,⟨Z721,(R (R Z4306 u22 22) u86 86),(R (R Z7529 u88 88) u98 98),Z721⟩,⟨(R Z1654 u88 88),Z5658,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2550 49),(R Z6438 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3538,(R Z7174 u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z941 u20 20),(R Z4782 u20 20),(R Z7678 u108 108),(R Z941 u20 20)⟩,⟨(R u102 Z1970 102),Z5994,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2815 63),(R Z6592 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z354,Z3726,(R (R Z7254 u98 98) u116 116),Z354⟩,⟨(R u26 Z1241 26),Z5147,(R Z7830 u116 116),(R u26 Z1241 26)⟩,⟨(R u106 Z2115 106),Z6148,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,(R Z6750 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R Z7390 u108 108),(R u79 Z551 79)⟩,⟨(R u76 Z1430 76),(R (R Z5326 u22 22) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6272,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3192,(R Z6907 u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R Z7086 u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z746 79),Z4456,(R Z7566 u88 88),(R u79 Z746 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5825,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),(R Z6482 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3589,(R Z7199 u116 116),(R u1 Z213 1)⟩,⟨Z1010,Z4810,Z7697,Z1010⟩,⟨Z2006,Z6034,Z2006,Z2006⟩,⟨Z2870,Z6639,Z2870,Z2870⟩⟩,⟨⟨Z383,Z3763,Z7272,Z383⟩,⟨(R u26 Z1293 26),(R (R (R Z5195 u20 20) u22 22) u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2191,Z6183,Z2191,Z2191⟩,⟨Z3068,Z6791,Z3068,Z3068⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4124 u20 20),Z7440,(R (R u76 Z617 76) u108 108)⟩,⟨Z1481,(R (R Z5371 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6310 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3216,(R Z6948 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z7106,(R u65 Z64 65)⟩,⟨(R u15 Z767 15),Z4648,(R Z7596 u98 98),(R u15 Z767 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),Z5869,(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116)⟩,⟨(R u49 Z2717 49),Z6532,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3637,Z7216,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1070 u86 86),Z4896,(R Z7727 u116 116),(R Z1070 u86 86)⟩,⟨Z2050,Z6068,Z2050,Z2050⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z6680 u108 108) u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3813,(R Z7291 u116 116),(R u1 Z424 1)⟩,⟨(R u26 Z1309 26),(R Z5245 u20 20),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6208,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3097,Z6828,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4192 u20 20) u22 22) u86 86),(R Z7494 u88 88),(R u79 Z659 79)⟩,⟨(R u26 Z1513 26),(R (R Z5413 u22 22) u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2511 49),(R Z6356 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R Z6977 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7126,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4721,(R Z7646 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1905 102),Z5964,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2775 u22 22),(R Z6555 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z314 15),Z3683,Z7237,(R u15 Z314 15)⟩,⟨(R Z1176 u88 88),(R (R Z5082 u22 22) u86 86),(R (R Z7759 u98 98) u108 108),(R Z1176 u88 88)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6106,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u113 Z2958 113),Z6713,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3860,Z7345,(R u106 (R u76 Z489 76) 106)⟩,⟨Z1382,(R Z5306 u20 20),Z1382,Z1382⟩,⟨Z2348,Z6231,Z2348,Z2348⟩,⟨(R u63 Z3139 63),Z6868,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z702,(R (R Z4268 u22 22) u86 86),(R (R Z7512 u88 88) u98 98),Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5482,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6395 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),Z7026,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3298 127),Z7057,(R u1 Z18 1)⟩,⟨(R u15 Z727 15),(R (R Z4311 u22 22) u86 86),(R (R Z7547 u88 88) u108 108),(R u15 Z727 15)⟩,⟨Z1659,Z5700,Z1659,Z1659⟩,⟨(R u113 Z2576 113),Z6447,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3546,(R Z7183 u108 108),(R u76 Z181 76)⟩,⟨Z950,(R (R Z4787 u22 22) u86 86),(R Z7685 u116 116),Z950⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6007,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2840 127),Z6603,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z365,Z3733,Z7259,Z365⟩,⟨Z1273,Z5178,(R (R Z7846 u108 108) u116 116),Z1273⟩,⟨Z2135,(R Z6159 u116 116),Z2135,Z2135⟩,⟨(R u63 Z3031 63),(R Z6754 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z593 76),Z3980,Z7397,(R u76 Z593 76)⟩,⟨(R u76 Z1440 76),(R (R Z5350 u22 22) u86 86),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2389 102),(R Z6284 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3197,(R Z6912 u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R (R Z7090 u88 88) u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),Z4492,Z7572,(R u79 Z750 79)⟩,⟨Z1785,Z5833,Z1785,Z1785⟩,⟨(R Z2668 u36 36),(R Z6494 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,(R Z7204 u88 88),(R u65 Z227 65)⟩,⟨(R Z1020 u116 116),Z4835,Z7706,(R Z1020 u116 116)⟩,⟨Z2016,Z6042,Z2016,Z2016⟩,⟨Z2875,Z6647,Z2875,Z2875⟩⟩,⟨⟨Z397,Z3769,Z7276,Z397⟩,⟨(R u26 Z1297 26),(R (R (R Z5202 u20 20) u22 22) u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2212,Z6190,Z2212,Z2212⟩,⟨Z3082,(R (R Z6801 u88 88) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z621 15),Z4160,(R Z7446 u98 98),(R u15 Z621 15)⟩,⟨Z1495,(R (R Z5394 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2465,Z6324,Z2465,Z2465⟩,⟨Z3222,(R (R Z6954 u88 88) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3420,Z7110,(R Z87 u98 98)⟩,⟨(R u79 Z787 79),Z4684,Z7622,(R u79 Z787 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5886,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u113 Z2732 113),(R Z6538 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z275,Z3644,(R Z7222 u108 108),Z275⟩,⟨Z1075,(R (R (R Z5057 u20 20) u22 22) u86 86),(R Z7731 u116 116),Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6084 u108 108),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),(R Z6691 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3826,(R Z7309 u88 88),(R u65 Z437 65)⟩,⟨Z1343,(R Z5264 u20 20),Z1343,Z1343⟩,⟨Z2312,(R Z6214 u108 108),Z2312,Z2312⟩,⟨(R Z3119 u116 116),(R Z6834 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z676,(R Z4237 u20 20),(R Z7499 u88 88),Z676⟩,⟨Z1530,(R (R Z5417 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2518 49),(R (R Z6363 u88 88) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6984,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R Z7131 u98 98),(R u65 Z130 65)⟩,⟨Z864,Z4731,(R Z7650 u98 98),Z864⟩,⟨Z1912,(R Z5974 u88 88),Z1912,Z1912⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6559 u98 98) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3689,Z7241,(R u15 Z320 15)⟩,⟨Z1190,(R (R Z5086 u22 22) u86 86),(R Z7764 u98 98),Z1190⟩,⟨(R u100 Z2075 100),(R Z6116 u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2976,Z6720,Z2976,Z2976⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3866,Z7351,(R u106 (R u76 Z500 76) 106)⟩,⟨Z1392,(R Z5310 u20 20),Z1392,Z1392⟩,⟨Z2364,(R Z6240 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3153 127),Z6883,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,(R (R Z4272 u22 22) u86 86),(R (R Z7517 u88 88) u108 108),Z707⟩,⟨Z1606,Z5496,Z1606,Z1606⟩,⟨(R u113 Z2535 113),(R Z6400 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z7035 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7070,(R u65 Z22 65)⟩,⟨(R u15 Z734 15),Z4325,(R (R Z7557 u88 88) u108 108),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5739,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6456 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3563,(R Z7188 u88 88),(R u100 (R u76 Z185 76) 100)⟩,⟨Z964,(R (R Z4794 u22 22) u86 86),(R Z7689 u98 98),Z964⟩,⟨Z1980,Z6016,Z1980,Z1980⟩,⟨(R u127 Z2849 127),(R Z6620 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z373,Z3745,Z7263,Z373⟩,⟨(R Z1283 u90 90),Z5185,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2181 106),Z6168,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3049 127),Z6762,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4000,(R Z7409 u88 88),(R u76 Z603 76)⟩,⟨Z1465,(R (R Z5360 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u106 Z2393 106),Z6292,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3201,Z6921,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R Z7094 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),Z4512,(R Z7578 u98 98),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),Z5855,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6504,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3616,(R Z7208 u88 88),(R u65 Z238 65)⟩,⟨Z1037,Z4855,Z7716,Z1037⟩,⟨Z2025,Z6052,Z2025,Z2025⟩,⟨Z2884,(R Z6663 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R Z403 u88 88),Z3793,Z7281,(R Z403 u88 88)⟩,⟨(R u26 Z1301 26),(R (R (R Z5206 u20 20) u22 22) u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2236 u108 108),(R Z6196 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,(R Z6815 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),Z4180,Z7460,(R u15 Z634 15)⟩,⟨Z1500,(R (R Z5405 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2479,(R Z6338 u116 116),Z2479,Z2479⟩,⟨Z3226,(R Z6958 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R Z7115 u116 116),(R u1 Z92 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4694,Z7632,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1886,Z5950,Z1886,Z1886⟩,⟨(R u113 Z2743 113),(R Z6543 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3661,Z7227,(R u102 Z286 102)⟩,⟨Z1136,(R Z5070 u20 20),(R (R Z7743 u98 98) u108 108),Z1136⟩,⟨(R u102 Z2060 102),(R Z6092 u116 116),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2940 113),(R Z6702 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3832,(R Z7319 u88 88),(R u65 Z449 65)⟩,⟨Z1364,(R Z5288 u20 20),Z1364,Z1364⟩,⟨Z2319,Z6220,Z2319,Z2319⟩,⟨(R (R Z3123 u108 108) u116 116),Z6838,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z688,(R Z4252 u20 20),(R Z7504 u88 88),Z688⟩,⟨(R (R Z1548 u86 86) u90 90),Z5446,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2522 49),(R Z6376 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3254 127),(R Z6993 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3505,(R Z7136 u98 98),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z912 u86 86) u90 90),Z4766,Z7659,(R (R Z912 u86 86) u90 90)⟩,⟨(R u102 Z1953 102),Z5980,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2790,(R Z6564 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z335 79),Z3697,Z7246,(R u79 Z335 79)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5100,(R Z7768 u98 98),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2104 u42 42),(R Z6131 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2992,(R Z6734 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),Z3875,(R (R Z7357 u98 98) u108 108),(R u15 Z525 15)⟩,⟨(R u26 Z1398 26),(R (R Z5315 u22 22) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 Z2375 106),Z6248,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3164 127),Z6890,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z713,(R (R Z4296 u22 22) u86 86),(R Z7521 u88 88),Z713⟩,⟨Z1628,Z5504,Z1628,Z1628⟩,⟨(R u49 Z2542 49),(R Z6410 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z7041,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3291 127),Z7047,(R u1 Z5 1)⟩,⟨Z718,(R (R Z4303 u22 22) u86 86),(R (R (R Z7526 u88 88) u98 98) u108 108),Z718⟩,⟨Z1645,Z5607,Z1645,Z1645⟩,⟨(R u49 Z2547 49),Z6424,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z173,Z3524,(R Z7170 u116 116),Z173⟩,⟨Z935,(R Z4778 u20 20),Z7671,Z935⟩,⟨(R u102 Z1964 102),(R Z5990 u98 98),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2806,(R Z6583 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3719,(R Z7251 u98 98),(R u79 Z346 79)⟩,⟨(R u26 Z1236 26),Z5137,(R Z7811 u108 108),(R u26 Z1236 26)⟩,⟨(R u106 Z2110 106),Z6143,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),(R Z6745 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3881,(R Z7378 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1427,(R (R Z5323 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u106 Z2381 106),Z6260,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3185,Z6900,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3323,(R Z7083 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z743 79),Z4364,(R Z7563 u88 88),(R u79 Z743 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5750,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2632 113),(R Z6474 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3575,Z7196,(R u1 Z199 1)⟩,⟨Z998,Z4800,(R (R Z7694 u98 98) u116 116),Z998⟩,⟨Z2002,Z6028,Z2002,Z2002⟩,⟨Z2860,Z6631,Z2860,Z2860⟩⟩,⟨⟨Z378,Z3760,Z7268,Z378⟩,⟨(R u26 Z1290 26),Z5191,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6178 u88 88),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3061 127),Z6778,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4044,Z7428,(R (R u76 Z614 76) u108 108)⟩,⟨Z1478,(R (R Z5368 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6306,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3212,Z6944,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,Z7101,(R u1 Z45 1)⟩,⟨(R u15 Z761 15),Z4637,(R (R Z7592 u98 98) u108 108),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),Z5865,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),(R Z6522 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3632,(R Z7213 u88 88),Z258⟩,⟨Z1063,Z4881,(R (R Z7724 u108 108) u116 116),Z1063⟩,⟨Z2038,(R Z6062 u98 98),Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u116 116),Z6672,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R Z7287 u116 116),(R u1 Z414 1)⟩,⟨(R u26 Z1306 26),(R Z5236 u20 20),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2248,Z6204,Z2248,Z2248⟩,⟨Z3094,(R Z6824 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4189 u20 20) u22 22) u86 86),(R Z7489 u88 88),(R u79 Z656 79)⟩,⟨(R u26 Z1507 26),(R (R Z5410 u22 22) u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2505 u108 108),(R Z6350 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3237 63),Z6970,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7121,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4712,Z7642,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),Z5960,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,(R (R Z6551 u98 98) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z302 15),Z3670,(R Z7233 u108 108),(R u15 Z302 15)⟩,⟨Z1168,(R (R Z5076 u22 22) u86 86),(R Z7752 u98 98),Z1168⟩,⟨Z2066,Z6100,Z2066,Z2066⟩,⟨(R u113 Z2953 113),(R Z6708 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3854,(R Z7338 u108 108),(R u26 Z465 26)⟩,⟨Z1375,(R Z5301 u20 20),Z1375,Z1375⟩,⟨Z2344,Z6227,Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6861,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,(R (R Z4264 u22 22) u86 86),(R (R Z7509 u88 88) u116 116),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5460,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),Z7008,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3295 127),Z7052,(R u1 Z9 1)⟩,⟨Z722,(R (R Z4307 u22 22) u86 86),(R (R Z7530 u88 88) u98 98),Z722⟩,⟨Z1655,Z5661,Z1655,Z1655⟩,⟨(R u49 Z2551 49),(R Z6439 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3540,Z7177,(R u76 Z178 76)⟩,⟨Z943,(R Z4783 u20 20),(R (R Z7679 u108 108) u116 116),Z943⟩,⟨(R u102 (R Z1971 u98 98) 102),Z5996,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R u63 Z2826 63),Z6596,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z356,Z3727,(R Z7255 u98 98),Z356⟩,⟨(R u26 Z1242 26),Z5168,(R Z7831 u116 116),(R u26 Z1242 26)⟩,⟨(R u106 Z2116 106),(R Z6152 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3019 63),Z6751,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,Z7393,(R u79 Z555 79)⟩,⟨(R u76 Z1437 76),(R (R Z5341 u22 22) u86 86),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u106 Z2386 106),(R Z6276 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3194,Z6908,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R Z7087 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),Z4460,Z7567,(R u79 Z747 79)⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6484 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,Z7200,(R u65 Z221 65)⟩,⟨(R Z1017 u88 88),Z4811,Z7699,(R Z1017 u88 88)⟩,⟨Z2009,Z6036,Z2009,Z2009⟩,⟨Z2871,Z6640,Z2871,Z2871⟩⟩,⟨⟨Z390,Z3764,(R Z7273 u108 108),Z390⟩,⟨(R u26 Z1294 26),(R (R (R Z5196 u20 20) u22 22) u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2192,Z6184,Z2192,Z2192⟩,⟨Z3071,(R Z6794 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z618,(R (R Z4126 u22 22) u86 86),(R Z7441 u116 116),Z618⟩,⟨Z1482,(R (R Z5372 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6312 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3219,(R (R Z6949 u88 88) u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,Z7107,(R u65 Z66 65)⟩,⟨(R u15 Z768 15),Z4676,Z7604,(R u15 Z768 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z5871,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u49 Z2719 49),(R Z6534 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3639,Z7218,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1071 u86 86),Z4898,Z7728,(R Z1071 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6072,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,(R Z6683 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z3816,Z7292,(R u1 Z426 1)⟩,⟨(R u26 Z1310 26),(R Z5255 u20 20),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6210,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3101,(R Z6829 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),(R Z4204 u20 20),(R (R Z7496 u88 88) u108 108),(R u79 Z660 79)⟩,⟨Z1516,(R (R Z5414 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z6358 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z6979 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,Z7127,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4723,(R (R Z7647 u98 98) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),Z5966,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6556 u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3684,(R Z7238 u98 98),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R (R Z5083 u22 22) u86 86),(R (R (R Z7760 u98 98) u108 108) u116 116),(R Z1177 u88 88)⟩,⟨(R u102 Z2071 102),Z6108,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2961,Z6714,Z2961,Z2961⟩⟩,⟨⟨(R u106 Z492 106),Z3861,Z7346,(R u106 Z492 106)⟩,⟨Z1388,(R Z5307 u20 20),Z1388,Z1388⟩,⟨Z2351,Z6232,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6880,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,(R (R Z4269 u22 22) u86 86),(R Z7513 u88 88),Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5483,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6396 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3299 127),(R Z7058 u98 98),(R u65 Z19 65)⟩,⟨(R u15 Z728 15),(R (R Z4312 u22 22) u86 86),(R (R Z7549 u88 88) u116 116),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5701,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6448,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3547,Z7184,(R u100 (R u76 Z182 76) 100)⟩,⟨Z951,(R (R Z4788 u22 22) u86 86),(R Z7686 u116 116),Z951⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6008,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R u127 Z2841 127),Z6608,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z366,Z3735,(R Z7260 u108 108),Z366⟩,⟨Z1274,Z5181,(R Z7848 u108 108),Z1274⟩,⟨(R u106 Z2168 106),(R Z6160 u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3036 63),Z6757,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z3986 u22 22) u86 86),(R Z7399 u88 88),(R u76 Z594 76)⟩,⟨(R Z1442 u90 90),(R (R Z5352 u22 22) u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2390,Z6286,Z2390,Z2390⟩,⟨Z3198,(R Z6914 u116 116),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R Z7091 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),Z4505,(R Z7573 u108 108),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),Z5835,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2669 u20 20),(R Z6496 u98 98),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R (R Z7205 u88 88) u98 98),(R u65 Z232 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4836,(R Z7709 u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2019,Z6044,Z2019,Z2019⟩,⟨Z2878,Z6651,Z2878,Z2878⟩⟩,⟨⟨(R Z400 u88 88),Z3771,Z7277,(R Z400 u88 88)⟩,⟨(R u26 Z1298 26),(R (R (R Z5203 u20 20) u22 22) u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2214,Z6192,Z2214,Z2214⟩,⟨Z3083,(R Z6804 u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z622 15),Z4168,(R (R Z7448 u98 98) u108 108),(R u15 Z622 15)⟩,⟨Z1496,(R (R Z5395 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2471,Z6328,Z2471,Z2471⟩,⟨Z3223,(R Z6955 u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7111,Z88⟩,⟨(R u79 Z788 79),Z4685,(R Z7626 u108 108),(R u79 Z788 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),Z5890,(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116)⟩,⟨(R u113 Z2733 113),(R Z6539 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3645,(R Z7224 u116 116),(R u102 Z277 102)⟩,⟨Z1129,(R Z5067 u20 20),Z7732,Z1129⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6088,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u49 Z2929 49),(R Z6692 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R (R Z7310 u88 88) u98 98),(R u65 Z440 65)⟩,⟨Z1349,(R Z5265 u20 20),Z1349,Z1349⟩,⟨Z2313,(R Z6215 u108 108),Z2313,Z2313⟩,⟨(R Z3120 u108 108),Z6835,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z679,(R Z4240 u20 20),(R Z7500 u88 88),Z679⟩,⟨Z1536,Z5432,Z1536,Z1536⟩,⟨(R u49 Z2519 49),(R (R Z6364 u88 88) u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3251 127),Z6986,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R (R Z7132 u98 98) u108 108),Z139⟩,⟨(R (R Z887 u20 20) u22 22),Z4732,(R Z7651 u98 98),(R (R Z887 u20 20) u22 22)⟩,⟨Z1913,(R Z5976 u88 88),Z1913,Z1913⟩,⟨Z2781,(R (R Z6560 u98 98) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z328 79),Z3690,(R Z7243 u108 108),(R u79 Z328 79)⟩,⟨Z1191,(R (R Z5087 u22 22) u86 86),(R Z7765 u98 98),Z1191⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R u26 Z2978 26),(R Z6721 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u106 Z503 106),Z3868,Z7352,(R u106 Z503 106)⟩,⟨Z1393,(R Z5311 u20 20),Z1393,Z1393⟩,⟨(R (R Z2369 u38 38) u42 42),Z6242,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),Z6884,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,(R (R Z4284 u22 22) u86 86),(R Z7518 u88 88),Z708⟩,⟨Z1617,Z5500,Z1617,Z1617⟩,⟨(R u113 Z2537 113),Z6404,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z7036,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z7071,(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z4327,(R (R (R Z7558 u88 88) u108 108) u116 116),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5740,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6458,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3564,Z7191,(R u100 Z186 100)⟩,⟨Z965,(R (R Z4795 u22 22) u86 86),(R Z7690 u98 98),Z965⟩,⟨Z1981,(R Z6018 u116 116),Z1981,Z1981⟩,⟨(R u127 Z2850 127),Z6623,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z374,Z3746,Z7264,Z374⟩,⟨(R Z1285 u90 90),Z5186,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6170,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3050 127),Z6763,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4020,(R Z7410 u88 88),(R u76 Z605 76)⟩,⟨Z1467,(R (R Z5361 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u102 Z2394 102),(R Z6296 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3203,(R Z6922 u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,Z7095,(R u1 Z41 1)⟩,⟨(R u79 Z755 79),Z4539,Z7581,(R u79 Z755 79)⟩,⟨(R u100 Z1796 100),Z5856,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6507,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3617,(R Z7209 u88 88),(R u65 Z239 65)⟩,⟨(R Z1045 u22 22),Z4856,(R Z7720 u116 116),(R Z1045 u22 22)⟩,⟨Z2027,Z6054,Z2027,Z2027⟩,⟨Z2888,(R Z6664 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R Z404 u88 88),Z3794,Z7282,(R Z404 u88 88)⟩,⟨(R u26 Z1302 26),(R (R (R Z5207 u20 20) u22 22) u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2237 u108 108),Z6198,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3088,Z6816,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z645 79),Z4181,Z7472,(R u79 Z645 79)⟩,⟨(R u26 Z1501 26),(R (R Z5406 u22 22) u86 86),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2501 u108 108),(R Z6340 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3227,Z6959,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,Z7116,(R u1 Z101 1)⟩,⟨(R u79 Z792 79),Z4696,(R Z7633 u98 98),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),Z5954,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6544 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3663,(R Z7228 u98 98),(R u102 Z288 102)⟩,⟨Z1151,(R Z5071 u20 20),(R (R Z7745 u98 98) u116 116),Z1151⟩,⟨(R u100 Z2061 100),Z6094,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2943 113),(R Z6703 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3837,Z7320,(R u65 Z450 65)⟩,⟨Z1366,(R Z5289 u20 20),Z1366,Z1366⟩,⟨Z2326,(R Z6222 u116 116),Z2326,Z2326⟩,⟨Z3124,(R Z6841 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z689,(R (R Z4253 u22 22) u86 86),(R Z7505 u88 88),Z689⟩,⟨(R Z1549 u90 90),Z5452,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6380 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R Z6994 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3506,Z7137,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z913 u86 86),(R (R (R Z4768 u20 20) u22 22) u86 86),Z7661,(R Z913 u86 86)⟩,⟨(R u102 Z1954 102),Z5982,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2791 102),(R Z6566 u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3699,Z7247,(R u79 Z340 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5125,Z7775,(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2105 u42 42),(R Z6132 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2994 106),Z6735,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z529 15),Z3876,(R (R Z7359 u98 98) u116 116),(R u15 Z529 15)⟩,⟨Z1401,(R (R Z5316 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u102 Z2376 102),Z6250,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3165 127),(R Z6891 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,(R (R Z4298 u22 22) u86 86),(R (R Z7522 u88 88) u98 98),Z714⟩,⟨Z1629,Z5505,Z1629,Z1629⟩,⟨(R u49 Z2543 49),(R Z6411 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z7042,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3292 127),(R Z7048 u108 108),(R u1 Z6 1)⟩,⟨Z719,(R (R Z4304 u22 22) u86 86),(R (R Z7527 u88 88) u98 98),Z719⟩,⟨Z1648,Z5645,Z1648,Z1648⟩,⟨(R u49 Z2548 49),(R Z6432 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3525,(R Z7171 u116 116),(R u100 Z174 100)⟩,⟨(R Z939 u20 20),(R Z4780 u20 20),Z7672,(R Z939 u20 20)⟩,⟨(R u102 Z1965 102),(R Z5991 u98 98),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2811 63),(R Z6584 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z349,Z3724,(R (R Z7252 u98 98) u108 108),Z349⟩,⟨(R u26 Z1238 26),Z5143,(R (R Z7824 u108 108) u116 116),(R u26 Z1238 26)⟩,⟨(R u106 Z2112 106),Z6144,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3008 106),Z6746,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3882,Z7381,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1428 76),(R (R Z5324 u22 22) u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2382 102),Z6264,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3188,(R Z6903 u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,(R Z7084 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z4448,(R (R Z7564 u88 88) u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5823,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R Z6476 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,(R Z7197 u108 108),(R u1 Z200 1)⟩,⟨Z999,Z4807,(R Z7695 u98 98),Z999⟩,⟨Z2003,Z6030,Z2003,Z2003⟩,⟨Z2863,Z6632,Z2863,Z2863⟩⟩,⟨⟨Z379,Z3761,(R Z7269 u116 116),Z379⟩,⟨(R u26 Z1291 26),Z5192,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6180 u88 88),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z6783 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4048,(R Z7429 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1479,(R (R Z5369 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6308,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,(R Z6946 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R Z7104 u116 116),(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4640,(R (R Z7594 u98 98) u116 116),(R u15 Z762 15)⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6524 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3633,(R Z7214 u88 88),(R Z268 u22 22)⟩,⟨Z1064,Z4891,(R Z7725 u108 108),Z1064⟩,⟨Z2039,(R Z6063 u98 98),Z2039,Z2039⟩,⟨(R Z2909 u88 88),(R Z6676 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3810,Z7288,(R u1 Z415 1)⟩,⟨(R u26 Z1307 26),(R Z5243 u20 20),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6206,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3095,(R Z6826 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4190 u20 20) u22 22) u86 86),(R Z7490 u88 88),(R u79 Z657 79)⟩,⟨Z1510,(R (R Z5411 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R Z6352 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z6973,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R Z7123 u108 108),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4716,(R Z7643 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),Z5962,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,(R (R Z6552 u98 98) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z308 15),Z3680,(R Z7235 u116 116),(R u15 Z308 15)⟩,⟨Z1171,(R (R Z5077 u22 22) u86 86),(R Z7753 u98 98),Z1171⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6102,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u113 Z2955 113),Z6710,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3858,Z7341,(R (R Z481 u12 12) u42 42)⟩,⟨Z1376,(R Z5302 u20 20),Z1376,Z1376⟩,⟨Z2345,Z6228,Z2345,Z2345⟩,⟨(R u63 Z3136 63),(R Z6866 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z696,(R (R Z4265 u22 22) u86 86),(R Z7510 u88 88),Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5461,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z7017 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3296 127),(R Z7054 u88 88),(R u1 Z12 1)⟩,⟨Z723,(R (R Z4308 u22 22) u86 86),(R Z7533 u88 88),Z723⟩,⟨(R Z1656 u88 88),Z5662,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2572 113),(R Z6440 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z179,Z3542,(R Z7178 u98 98),Z179⟩,⟨Z948,(R (R Z4784 u22 22) u86 86),(R Z7680 u108 108),Z948⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6000,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u127 Z2834 127),Z6599,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z363,Z3729,(R Z7256 u98 98),Z363⟩,⟨Z1248,Z5170,Z7832,Z1248⟩,⟨Z2122,Z6156,Z2122,Z2122⟩,⟨(R u63 Z3024 63),Z6752,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,Z7394,(R u79 Z556 79)⟩,⟨Z1438,(R (R Z5348 u22 22) u86 86),Z1438,Z1438⟩,⟨(R u106 Z2387 106),Z6280,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3195,Z6910,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R Z7088 u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),Z4464,(R Z7568 u98 98),(R u79 Z748 79)⟩,⟨Z1782,Z5830,Z1782,Z1782⟩,⟨Z2652,Z6488,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z225 65),Z3593,(R Z7202 u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4827,Z7703,(R (R Z1018 u88 88) u116 116)⟩,⟨Z2013,Z6038,Z2013,Z2013⟩,⟨Z2872,(R Z6643 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z392,Z3765,Z7274,Z392⟩,⟨(R u26 Z1295 26),(R (R (R Z5197 u20 20) u22 22) u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2193,Z6186,Z2193,Z2193⟩,⟨Z3079,(R Z6795 u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4128 u22 22) u86 86),Z7443,(R u15 Z619 15)⟩,⟨Z1483,(R (R Z5391 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6316,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,(R Z6952 u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,(R Z7108 u98 98),(R u65 Z67 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4678,Z7611,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u116 116),Z5872,(R (R u100 (R Z1867 u98 98) 100) u116 116),(R (R u100 (R Z1867 u98 98) 100) u116 116)⟩,⟨(R u113 Z2727 113),(R Z6535 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3641,Z7220,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1072 u86 86),Z4899,Z7729,(R Z1072 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6080,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z6684 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z429,Z3817,(R Z7297 u98 98),Z429⟩,⟨(R u26 Z1311 26),(R Z5256 u20 20),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2295,Z6211,Z2295,Z2295⟩,⟨Z3110,Z6831,Z3110,Z3110⟩⟩,⟨⟨Z669,(R Z4212 u20 20),(R Z7497 u88 88),Z669⟩,⟨(R u26 Z1519 26),(R (R Z5415 u22 22) u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2515 49),(R Z6360 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z6982 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R Z7128 u98 98),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4724,(R Z7648 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1907 102),Z5968,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6557 u98 98) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z317 15),Z3686,Z7239,(R u15 Z317 15)⟩,⟨(R Z1179 u88 88),(R (R Z5084 u22 22) u86 86),(R (R Z7762 u98 98) u108 108),(R Z1179 u88 88)⟩,⟨(R u102 Z2072 102),Z6112,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2965,Z6716,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z496 76),Z3863,Z7349,(R u76 Z496 76)⟩,⟨Z1389,(R Z5308 u20 20),Z1389,Z1389⟩,⟨Z2352,Z6236,Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R Z6881 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,(R (R Z4270 u22 22) u86 86),(R Z7515 u88 88),Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5485,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6398 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R Z7031 u116 116),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3300 127),Z7066,(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z4321,(R Z7550 u88 88),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5704,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6452,Z2594,Z2594⟩⟩,⟨⟨(R u100 Z183 100),Z3550,(R Z7185 u116 116),(R u100 Z183 100)⟩,⟨Z952,(R (R Z4791 u22 22) u86 86),Z7687,Z952⟩,⟨Z1977,(R Z6011 u108 108),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6612 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z369,Z3739,Z7261,Z369⟩,⟨Z1280,Z5182,(R Z7850 u116 116),Z1280⟩,⟨(R u106 Z2169 106),Z6164,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3037 63),Z6760,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z3988 u22 22) u86 86),(R (R Z7401 u88 88) u98 98),(R u76 Z599 76)⟩,⟨Z1447,(R (R Z5357 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6288,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3199,Z6915,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R (R Z7092 u88 88) u116 116),(R u1 Z38 1)⟩,⟨(R u79 Z752 79),Z4507,(R Z7575 u116 116),(R u79 Z752 79)⟩,⟨(R Z1787 u36 36),Z5853,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6497,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R Z7206 u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4847,Z7712,(R (R Z1022 u88 88) u116 116)⟩,⟨Z2022,(R Z6046 u88 88),Z2022,Z2022⟩,⟨Z2880,(R Z6656 u108 108),Z2880,Z2880⟩⟩,⟨⟨Z401,Z3773,(R Z7278 u108 108),Z401⟩,⟨(R u26 Z1299 26),(R (R (R Z5204 u20 20) u22 22) u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2229,(R Z6194 u98 98),Z2229,Z2229⟩,⟨Z3085,(R Z6805 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z630 15),Z4172,(R (R Z7450 u98 98) u116 116),(R u15 Z630 15)⟩,⟨Z1497,(R (R Z5396 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2477,(R Z6332 u108 108),Z2477,Z2477⟩,⟨Z3224,(R (R Z6956 u88 88) u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,Z7112,(R u1 Z90 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4688,(R Z7630 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1871,(R Z5898 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6540 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3647,Z7225,(R u102 Z282 102)⟩,⟨Z1130,(R Z5068 u20 20),(R Z7740 u98 98),Z1130⟩,⟨(R u102 Z2058 102),(R Z6090 u116 116),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2932 49),Z6696,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R Z7313 u88 88),(R u65 Z441 65)⟩,⟨Z1350,(R Z5266 u20 20),Z1350,Z1350⟩,⟨Z2315,(R Z6216 u108 108),Z2315,Z2315⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6836 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z682,(R Z4242 u20 20),(R Z7501 u88 88),Z682⟩,⟨Z1542,Z5440,Z1542,Z1542⟩,⟨(R u49 Z2520 49),(R Z6368 u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3252 127),(R Z6989 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R (R Z7134 u98 98) u116 116),Z141⟩,⟨Z906,(R (R Z4752 u22 22) u86 86),Z7652,Z906⟩,⟨Z1923,Z5978,Z1923,Z1923⟩,⟨(R u102 Z2782 102),(R Z6562 u98 98),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3691,Z7244,(R u79 Z331 79)⟩,⟨Z1192,Z5094,(R (R Z7766 u98 98) u116 116),Z1192⟩,⟨Z2095,Z6128,Z2095,Z2095⟩,⟨(R u26 Z2983 26),Z6729,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z512,Z3873,(R Z7354 u98 98),Z512⟩,⟨Z1394,(R Z5312 u20 20),Z1394,Z1394⟩,⟨(R (R Z2370 u38 38) u42 42),Z6244,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6887 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,(R (R Z4292 u22 22) u86 86),(R (R Z7519 u88 88) u116 116),Z709⟩,⟨Z1624,Z5501,Z1624,Z1624⟩,⟨(R u113 Z2540 113),Z6406,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R Z7039 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7073,(R u65 Z24 65)⟩,⟨(R u15 Z737 15),Z4340,(R (R Z7559 u88 88) u108 108),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5743,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6460,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3566,(R Z7192 u98 98),(R u100 (R u76 Z187 76) 100)⟩,⟨Z966,(R (R Z4796 u22 22) u86 86),(R Z7691 u98 98),Z966⟩,⟨Z1989,(R Z6020 u116 116),Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6624,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z375,Z3756,Z7265,Z375⟩,⟨(R Z1286 u90 90),Z5188,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6172,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3051 127),(R Z6765 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4028,(R Z7413 u98 98),(R u76 Z608 76)⟩,⟨Z1469,(R (R Z5362 u22 22) u86 86),Z1469,Z1469⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨Z3208,Z6930,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,Z7096,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z4628,Z7584,(R u79 Z757 79)⟩,⟨(R u100 Z1797 100),Z5858,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2700,Z6512,Z2700,Z2700⟩⟩,⟨⟨Z244,Z3618,(R (R Z7210 u88 88) u108 108),Z244⟩,⟨(R Z1046 u22 22),Z4857,Z7721,(R Z1046 u22 22)⟩,⟨Z2028,Z6056,Z2028,Z2028⟩,⟨Z2899,Z6668,Z2899,Z2899⟩⟩,⟨⟨(R Z405 u88 88),Z3795,(R Z7283 u108 108),(R Z405 u88 88)⟩,⟨(R u26 Z1303 26),(R Z5211 u20 20),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2238 u108 108),Z6199,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,Z6817,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),Z4183,Z7478,(R u79 Z646 79)⟩,⟨Z1503,(R (R Z5407 u22 22) u86 86),Z1503,Z1503⟩,⟨(R Z2502 u108 108),Z6342,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3228,Z6960,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z7117,(R u1 Z103 1)⟩,⟨(R u79 Z793 79),Z4700,(R Z7638 u108 108),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),Z5956,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6547 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3665,Z7229,(R u102 Z291 102)⟩,⟨Z1153,(R Z5072 u20 20),(R Z7746 u98 98),Z1153⟩,⟨(R u100 Z2062 100),Z6096,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2946 113),(R Z6704 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3843,Z7330,(R u65 Z452 65)⟩,⟨Z1369,(R Z5290 u20 20),Z1369,Z1369⟩,⟨Z2339,(R Z6223 u116 116),Z2339,Z2339⟩,⟨(R u63 Z3125 63),(R (R Z6845 u98 98) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z690,(R (R Z4254 u22 22) u86 86),(R Z7506 u88 88),Z690⟩,⟨(R (R Z1551 u86 86) u90 90),Z5456,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z6383 u88 88) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R Z6996 u98 98) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3517,Z7146,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z914 u90 90),(R Z4769 u20 20),(R Z7662 u108 108),(R Z914 u90 90)⟩,⟨(R u102 Z1958 102),Z5984,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),(R Z6567 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3701,(R Z7248 u98 98),(R u79 Z341 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5127,Z7786,(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2107 u42 42),Z6135,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2997 106),Z6736,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R Z7360 u98 98),(R u15 Z531 15)⟩,⟨(R u26 Z1407 26),(R (R Z5319 u22 22) u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2377,Z6252,Z2377,Z2377⟩,⟨(R u127 Z3166 127),Z6892,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,(R (R Z4300 u22 22) u86 86),(R (R Z7523 u88 88) u98 98),Z715⟩,⟨Z1630,Z5506,Z1630,Z1630⟩,⟨(R u49 Z2544 49),(R Z6412 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R Z7043 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37237 ok37237)

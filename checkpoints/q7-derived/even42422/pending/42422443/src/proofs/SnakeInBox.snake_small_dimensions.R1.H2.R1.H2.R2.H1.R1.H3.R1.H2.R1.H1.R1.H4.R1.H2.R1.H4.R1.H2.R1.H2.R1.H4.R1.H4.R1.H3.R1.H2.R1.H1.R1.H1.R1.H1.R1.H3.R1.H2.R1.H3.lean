import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s22064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805693824106524) (lf 57349) (lf 57349)) (node (lf 1319069) (lf 9002749773083725561864) (lf 1319069) (lf 1319069)) (node (lf 12249124504285601103884) (lf 129754318340146) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 8389615731)) (node (node (lf 40133852274697) (lf 983084) (lf 40133852274697) (lf 40133852274697)) (node (lf 828755251310133384) (lf 8560054939110678544396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12618104422856248672278) (lf 134155183489116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326245)) (node (node (lf 13892722831) (lf 1015904) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 9002902902068126203924) (lf 133603213631667) (lf 133603213631667)) (lf 1876131) (lf 3375457)) (node (node (lf 10330428900450345582600) (lf 11006369828) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 954873085387358340) (lf 120957419880486) (lf 954873085387358340) (lf 954873085387358340)) (lf 15906726059) (lf 13087211596))) (node (node (node (lf 1204363) (lf 900812289283031080) (lf 1204363) (lf 1204363)) (node (lf 92370051022980) (lf 101164197019656) (lf 92370051022980) (lf 92370051022980)) (node (lf 50033618214931) (lf 7453367414664683094076) (lf 50033618214931) (lf 50033618214931)) (lf 1007711)) (node (node (lf 900812293645844612) (lf 8322121772) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8633913991695749628042) (lf 8560117989505461846028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 990912328639266970) (lf 3424567)) (node (node (lf 9731940489) (lf 116554675683404) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 765702099828031524) (lf 1515577) (lf 1515577)) (lf 7315693637) (lf 3309929)) (node (node (lf 1286173) (lf 12617244732) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 9002839863767970807850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906717924) (lf 783705508321542160))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 6272559594774731063308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 8117477227315245695044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3211529)) (node (node (lf 11476885643) (lf 900815590502498350) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416781) (lf 8117477196528920117260) (lf 59926672416781) (lf 59926672416781)) (lf 68725718556749) (lf 3260743)) (node (node (lf 12013756563) (lf 981902372954128470) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 8707709969688055742500) (lf 1548349) (lf 1548349)) (lf 1892455) (lf 3375481)) (node (node (lf 103914654638221) (lf 990907373118521426) (lf 103914654638221) (lf 103914654638221)) (node (lf 128106595131529) (lf 12348489776) (lf 128106595131529) (lf 128106595131529)) (lf 1657386792662138928) (lf 109955994976280))) (node (node (node (lf 9597689991) (lf 92367030419496) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 90169349013516) (lf 57728185999397) (lf 57728185999397)) (node (lf 134704470319301) (lf 129755660517446) (lf 134704470319301) (lf 134704470319301)) (lf 3408153)) (node (node (lf 702640716170477700) (lf 14630469708) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189365801) (lf 9932505108) (lf 26941189365801) (lf 26941189365801)) (lf 1585320401457348640) (lf 3195219)) (node (node (lf 116558702747780) (lf 882782499154460684) (lf 116558702747780) (lf 116558702747780)) (node (lf 1614019) (lf 9003074047650059616292) (lf 1614019) (lf 1614019)) (lf 108807456308923179341512744) (lf 360483)) (node (node (lf 778255) (lf 8117197971152999383048) (lf 778255) (lf 778255)) (node (lf 1053962173398212802) (lf 1062958370958917680) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13724936101522781798484) (lf 756690502258327580)))) (node (node (node (node (lf 90119) (lf 85770229088284) (lf 90119) (lf 90119)) (node (lf 352291) (lf 8560036922513145774088) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 107764488110136) (lf 13893198023) (lf 13893198023)) (lf 8255135803)) (node (node (lf 79791760605869319544422404) (lf 109956263641132) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 882782497342357516) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211594469526) (lf 9003056064037875679324) (lf 118211594469526) (lf 118211594469526)) (lf 3309863)) (node (node (lf 13892968591) (lf 100062001201206) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177395601554) (lf 115458653700116) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1990891) (lf 3490145)) (node (node (lf 3959660571) (lf 11140849702) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 8707908129171172032550) (lf 1630279) (lf 1630279)) (lf 62129722712141) (lf 702640713149677584))) (node (node (node (lf 1597587) (lf 963862685005742120) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 8707709954294892953608) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 8707755018878469062716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3162371)) (node (node (lf 1812045835) (lf 117654187327532) (lf 1812045835) (lf 1812045835)) (node (lf 59926672416811) (lf 7305757406889440149516) (lf 59926672416811) (lf 59926672416811)) (lf 1810525) (lf 3506491)) (node (node (lf 1204243) (lf 117654187327564) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 846766893926055972) (lf 12416639145) (lf 12416639145)) (lf 6778560549) (lf 3244397)) (node (node (lf 51129237020685) (lf 13154115652) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 8707709972986590625834) (lf 40136939708425) (lf 40136939708425)) (lf 1941732) (lf 9664659472))) (node (node (node (lf 13221568645) (lf 113260972589096) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 7305577262904345001996) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045651) (lf 9002956971651933814852) (lf 64327672045651) (lf 64327672045651)) (lf 3178765)) (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 129751768203276) (lf 59927477723149) (lf 59927477723149)) (lf 105180088500219139439820828) (lf 3457353)) (node (node (lf 46730922074131) (lf 119854821277786) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685107357) (lf 8707745998485074772004) (lf 12685107357) (lf 12685107357)) (lf 15638257863) (lf 3187075)) (node (node (lf 121506572181645) (lf 15570108479) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081294923) (lf 12616958000) (lf 50033081294923) (lf 50033081294923)) (lf 8255332435) (lf 8321859608))) (node (node (node (lf 11208351879) (lf 900815587817930796) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 6272640659568023879692) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510330671253) (lf 129755928952906) (lf 121510330671253) (lf 121510330671253)) (lf 3391773)) (node (node (lf 85771370446980) (lf 1015884) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695688721) (lf 1098959680723877908) (lf 62125695688721) (lf 62125695688721)) (lf 876645) (lf 3342675)) (node (node (lf 5838675991) (lf 738671709124853780) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 801731996492890150) (lf 1613893) (lf 1613893)) (lf 128108541542600) (lf 10939367468)) (node (node (lf 1319055) (lf 6567707497755597504520) (lf 1319055) (lf 1319055)) (node (lf 51132458688581) (lf 14764703792) (lf 51132458688581) (lf 51132458688581)) (lf 134706416615636) (lf 10469343260)))) (node (node (node (node (lf 1106053) (lf 963856088607408156) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 801715503818473480) (lf 1400995) (lf 1400995)) (node (lf 13893181585) (lf 111063023042616) (lf 13893181585) (lf 13893181585)) (lf 68727329366077)) (node (node (lf 110510650499207) (lf 109959216431148) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884478223274941366282) (lf 1044912086343614476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1794139) (lf 3391789)) (node (node (lf 26940249612297) (lf 109959216463944) (lf 26940249612297) (lf 26940249612297)) (node (lf 93696104730989123407757334) (lf 127553281785876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990819) (lf 3195235)) (node (node (lf 10537361555) (lf 107758515421232) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 891806189405732906) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 68727060930637) (lf 7379454313390888255504))) (node (node (node (lf 1409359877) (lf 92367030157352) (lf 1409359877) (lf 1409359877)) (node (lf 96218610196615) (lf 108860778528776) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092925651) (lf 127555966140476) (lf 133605092925651) (lf 133605092925651)) (lf 3285391)) (node (node (lf 5033385995) (lf 8322285612) (lf 5033385995) (lf 5033385995)) (node (lf 33538124898317) (lf 8707709956493916209164) (lf 33538124898317) (lf 33538124898317)) (lf 68725718605901) (lf 3195205)) (node (node (lf 5570256915) (lf 8053850188) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 1044925280483147812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638241445) (lf 3457393)) (node (node (lf 86322065875085) (lf 945864779774967878) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512069) (lf 129753781469226) (lf 13490512069) (lf 13490512069)) (lf 7584210991) (lf 79172891181072))) (node (node (node (lf 11074183301) (lf 11275206696) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 9002677717688710758412) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158293) (lf 134153572876356) (lf 64327135158293) (lf 64327135158293)) (lf 3326221)) (node (node (lf 42334217805837) (lf 12483231802) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 9003074034455920082956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14832844956) (lf 3342667)) (node (node (lf 10182981046450943836164) (lf 882780300131205128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516143) (lf 8707773020082839044132) (lf 516143) (lf 516143)) (lf 62129454243913) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 1062970465587028060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033081278475) (lf 909834881834975280) (lf 50033081278475) (lf 50033081278475)) (lf 16309182643) (lf 14227767320))) (node (node (node (lf 13356032135) (lf 13422362668) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 8560036924712169029644) (lf 128104447402149) (lf 128104447402149)) (node (lf 990909030104334484) (lf 120960372670546) (lf 990909030104334484) (lf 990909030104334484)) (lf 3408159)) (node (node (lf 5301739535) (lf 117661971955796) (lf 5301739535) (lf 5301739535)) (node (lf 62125695639569) (lf 8707709960891962720276) (lf 62125695639569) (lf 62125695639569)) (lf 942187) (lf 3391835)) (node (node (lf 14429642887) (lf 882786897200971796) (lf 14429642887) (lf 14429642887)) (node (lf 97926681079912863791333380) (lf 1044926379994775590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108541313192) (lf 983075)) (node (node (lf 87971266216078) (lf 8117233999950018412552) (lf 87971266216078) (lf 87971266216078)) (node (lf 51132458688525) (lf 1062970465587003440) (lf 51132458688525) (lf 51132458688525)) (lf 8121147447) (lf 95667980976156)))) (node (node (node (node (lf 1597573) (lf 85769960816668) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 9127198728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13826064528) (lf 127555697705016) (lf 13826064528) (lf 13826064528)) (lf 14020088513050138345532)) (node (node (lf 110512261177481) (lf 117653516156972) (lf 110512261177481) (lf 110512261177481)) (node (lf 837765199679471754) (lf 6936804511016068513804) (lf 837765199679471754) (lf 837765199679471754)) (lf 121510733439179) (lf 3309873)) (node (node (lf 79724190736521) (lf 981894676372734024) (lf 79724190736521) (lf 79724190736521)) (node (lf 101167352135846) (lf 747687701318516772) (lf 101167352135846) (lf 101167352135846)) (lf 7852597349) (lf 3178857)) (node (node (lf 14698111123) (lf 11946156082) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 1062942977795948586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110016824881924623630630956) (lf 79171280011280))) (node (node (node (lf 2483134469) (lf 783718699239850024) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 127552476479496) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 8707908141265799938108) (lf 133605361377491) (lf 133605361377491)) (lf 3350935)) (node (node (lf 11476770955) (lf 11677728814) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 8117450174931155845132) (lf 26941055082509) (lf 26941055082509)) (lf 53332555767837) (lf 3342661)) (node (node (lf 12013707411) (lf 963883576398102606) (lf 12013707411) (lf 12013707411)) (node (lf 103366643826858) (lf 101166076067876) (lf 103366643826858) (lf 103366643826858)) (lf 16443547845) (lf 3178869)) (node (node (lf 121506572230797) (lf 13556768842) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490512009) (lf 990889780730806320) (lf 13490512009) (lf 13490512009)) (lf 62129722695729) (lf 92361929850904))) (node (node (node (lf 1006706695) (lf 900812289551695912) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 6789140486433576091660) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327135043605) (lf 9003074065242245660740) (lf 64327135043605) (lf 64327135043605)) (lf 3195157)) (node (node (lf 81000834017453136196747268) (lf 13422755912) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745444006) (lf 90169885884436) (lf 11745444006) (lf 11745444006)) (lf 778331) (lf 3408207)) (node (node (lf 954848892909928580) (lf 9127583752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 565315) (lf 129753378816036) (lf 565315) (lf 565315)) (lf 66528037642313) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 7231754255613330292744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291179273090748661770) (lf 1062957271447273520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727597867109) (lf 1015832))) (node (node (node (lf 40133315338247) (lf 14362001452) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168319113) (lf 6936741460621285212172) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653250196) (lf 9003002015344788996178) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195173)) (node (node (lf 5301985295) (lf 14362280022) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 9002893894868871446548) (lf 1466419) (lf 1466419)) (lf 1892581) (lf 3277149)) (node (node (lf 18143619751945) (lf 1062930883168428052) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111478853765) (lf 8707691956389057855526) (lf 117111478853765) (lf 117111478853765)) (lf 7315742795) (lf 109962102308936)) (node (node (lf 2214797329) (lf 738665108900970504) (lf 2214797329) (lf 2214797329)) (node (lf 59928551661581) (lf 1099008059235991600) (lf 59928551661581) (lf 59928551661581)) (lf 1693419988264583272) (lf 10469769244))))) (node (node (node (node (node (lf 90117) (lf 954848888547278876) (lf 90117) (lf 90117)) (node (lf 1319057) (lf 747672308155727880) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 103366441533496) (lf 1695823) (lf 1695823)) (lf 8389615723)) (node (node (lf 40134926016521) (lf 1015852) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962468516) (lf 8707628891700623392780) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12618104422856248573974) (lf 129757942218856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162407)) (node (node (lf 11745222795) (lf 983152) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 111060607123476) (lf 133602945163411) (lf 133602945163411)) (lf 1925351) (lf 3408225)) (node (node (lf 1269787) (lf 11006631972) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 127554489745446) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15772246187) (lf 13087244364))) (node (node (node (lf 1335435) (lf 92364077367336) (lf 1335435) (lf 1335435)) (node (lf 125355601207458) (lf 8560117987306438590472) (lf 125355601207458) (lf 125355601207458)) (node (lf 63228026183699) (lf 8117450201319434911804) (lf 63228026183699) (lf 63228026183699)) (lf 974959)) (node (node (lf 900812294115631238) (lf 113256140750892) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 26941055131685) (lf 8707691942095406694412) (lf 26941055131685) (lf 26941055131685)) (lf 120960977617050) (lf 3506487)) (node (node (lf 10805715085) (lf 116555749425228) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136297) (lf 93469494558756) (lf 66524279136297) (lf 66524279136297)) (lf 7315693605) (lf 3342697)) (node (node (lf 15944730714125) (lf 990895278490615868) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 7231970447087142141994) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906717924) (lf 100065222246416))) (node (node (node (lf 9463472261) (lf 102265856147496) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 666609713886167052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 8707773037675025088580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3260681)) (node (node (lf 13624369291) (lf 95665028431918) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 8707773006888699510796) (lf 33538124849165) (lf 33538124849165)) (lf 51132995575837) (lf 3293511)) (node (node (lf 14161240211) (lf 117655261151318) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 7453367401470543560740) (lf 33539064438813) (lf 33539064438813)) (lf 7047274567) (lf 3424633)) (node (node (lf 121506840682637) (lf 1044950569250971730) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012041) (lf 1044936275599491120) (lf 15638012041) (lf 15638012041)) (lf 1657386792527921200) (lf 5100634136))) (node (node (node (lf 10134560903) (lf 92366493712424) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 8560027917512914272268) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 134153707094086) (lf 117112149942421) (lf 117112149942421)) (lf 3424537)) (node (node (lf 702640716170477700) (lf 786508) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189365777) (lf 990873288056373268) (lf 26941189365777) (lf 26941189365777)) (lf 1585320401457348640) (lf 3227987)) (node (node (lf 1237015) (lf 9396019212) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 765703199339659302) (lf 1630403) (lf 1630403)) (lf 108807751456828358694338600) (lf 1335340)) (node (node (lf 86441664369572614215221262) (lf 8707493781512778776584) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 13556596784) (lf 981897982089117834) (lf 981897982089117834)) (lf 134706416615636) (lf 6420223628153316507676)))) (node (node (node (node (lf 155655) (lf 927827291588378652) (lf 155655) (lf 155655)) (node (lf 417827) (lf 765686706665242632) (lf 417827) (lf 417827)) (node (lf 13893197967) (lf 8707746009480191049784) (lf 13893197967) (lf 13893197967)) (lf 68727732084845)) (node (node (lf 79791760605869320014209030) (lf 954873077803057196) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044936279962452104) (lf 909804095509233676) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430126230) (lf 9003074085033454960744) (lf 14430126230) (lf 14430126230)) (lf 3326247)) (node (node (lf 1187857) (lf 954873077803089992) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 8117513229723985657876) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925315) (lf 3514795)) (node (node (lf 6107144219) (lf 882798991828877354) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 828755793683021866) (lf 56630687948871) (lf 56630687948871)) (lf 68726792478765) (lf 702640714223419408))) (node (node (node (lf 7158066364012550996100) (lf 981877083783659560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 7453367386077380771848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020455122562727954) (lf 8117477222917199183932) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3187075)) (node (node (lf 2885787659) (lf 117656066375724) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 7453331359479384997900) (lf 33538124898341) (lf 33538124898341)) (lf 53332555817037) (lf 3350935)) (node (node (lf 1812111379) (lf 117656066375756) (lf 1812111379) (lf 1812111379)) (node (lf 12416630952) (lf 882795691481890852) (lf 12416630952) (lf 12416630952)) (lf 15906709733) (lf 3260781)) (node (node (lf 85837127663781805736280084) (lf 990899676537126980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 107763548586026) (lf 57729259986953) (lf 57729259986953)) (lf 7584211051) (lf 9664692240))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 7453151215494289850380) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995624981) (lf 120959433146436) (lf 51132995624981) (lf 51132995624981)) (lf 3244301)) (node (node (lf 42333143932939) (lf 12214730806) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421184014633310388236) (lf 134149814779916) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 121510733455517) (lf 3162443)) (node (node (lf 46731190542357) (lf 666607518017028104) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685099164) (lf 9002893903664964468772) (lf 12685099164) (lf 12685099164)) (lf 15638257831) (lf 3219847)) (node (node (lf 121508719730837) (lf 15570108511) (lf 121508719730837) (lf 121508719730837)) (node (lf 43435877294091) (lf 990895278289027120) (lf 43435877294091) (lf 43435877294091)) (lf 7718199347) (lf 11677319192))) (node (node (node (lf 13355835527) (lf 95662612267052) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 6789149493632830849036) (lf 57728185999369) (lf 57728185999369)) (node (lf 134705007206549) (lf 134153975529546) (lf 134705007206549) (lf 134705007206549)) (lf 3490077)) (node (node (lf 85771571798148) (lf 13825212494) (lf 85771571798148) (lf 85771571798148)) (node (lf 26941055115281) (lf 97866467393556) (lf 26941055115281) (lf 26941055115281)) (lf 942181) (lf 3359063)) (node (node (lf 12282159251) (lf 765693306889125908) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 846767993437683750) (lf 46734412161093) (lf 46734412161093)) (lf 128108541542568) (lf 11678277678)) (node (node (lf 1269911) (lf 6936642379230459625480) (lf 1269911) (lf 1269911)) (node (lf 59928551710789) (lf 15570108464) (lf 59928551710789) (lf 59928551710789)) (lf 134706416615636) (lf 981870486713892892)))) (node (node (node (node (lf 1138821) (lf 981870487116922908) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 828737101985349640) (lf 1466531) (lf 1466531)) (node (lf 1687752) (lf 8707773031077955321912) (lf 1687752) (lf 1687752)) (lf 68727329235005)) (node (node (lf 92918464454789) (lf 109959484866604) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 1062926485121531916) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 51133398278219) (lf 3359023)) (node (node (lf 10035244966473436872716) (lf 109959484899400) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 101717107957927) (lf 129752305074196) (lf 101717107957927) (lf 101717107957927)) (lf 8929278100447367282850) (lf 3260771)) (node (node (lf 10537361547) (lf 111057050353712) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 11408900138) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 68727060930605) (lf 756683909751963664))) (node (node (node (lf 2483101701) (lf 95668786282536) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 111059801817096) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211795902611) (lf 129754989428796) (lf 118211795902611) (lf 118211795902611)) (lf 3293443)) (node (node (lf 5033517067) (lf 100067235512366) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 9002857861673805905932) (lf 59927477723179) (lf 59927477723179)) (lf 68725718605853) (lf 3227973)) (node (node (lf 5570453523) (lf 8322285644) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 1062939679261065252) (lf 103916399648939) (lf 103916399648939)) (lf 16443613413) (lf 3482023)) (node (node (lf 103914386186389) (lf 13288333382) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595147973) (lf 134151828045866) (lf 128106595147973) (lf 128106595147973)) (lf 7449731119) (lf 79173159616528))) (node (node (node (lf 13221666949) (lf 11275272232) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 6125057699778824273932) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327672045637) (lf 8707854102468317904964) (lf 64327672045637) (lf 64327672045637)) (lf 3457297)) (node (node (lf 81000833945388945089052676) (lf 13422395464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122137102) (lf 6567779561946705330196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 121510666338460) (lf 3391821)) (node (node (lf 117108525670547) (lf 891787499385962504) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548473) (lf 115459727441956) (lf 1548473) (lf 1548473)) (lf 66527500755017) (lf 3473789)) (node (node (lf 8117414157133615939732) (lf 5460866824533992112136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58829979607051) (lf 13153894448) (lf 58829979607051) (lf 58829979607051)) (lf 134156727763122) (lf 786456))) (node (node (node (lf 7305658333200028598407) (lf 622636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 8707610877302113878028) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098999269653364884) (lf 127557442535506) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3440927)) (node (node (lf 5301723147) (lf 14227865684) (lf 5301723147) (lf 5301723147)) (node (lf 11215841098488869093392) (lf 7748515297854340235284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 942147) (lf 3490139)) (node (node (lf 14429905047) (lf 909808494965243924) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115941660810297348) (lf 1062940778772693030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108407095464) (lf 1335416)) (node (node (lf 2214830105) (lf 8707529810309797806088) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710733) (lf 1098999263142838320) (lf 59928551710733) (lf 59928551710733)) (lf 7986798679) (lf 783712104586002460)))) (node (node (node (node (lf 1138823) (lf 783718697226567720) (lf 1138823) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1044909887320358920) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1638544) (lf 129754720993336) (lf 1638544) (lf 1638544)) (lf 14020088509751603462204)) (node (node (lf 756683911430455428) (lf 6443073580) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 7231952416195958210572) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 121510733439131) (lf 3326257)) (node (node (lf 9731956877) (lf 109959485194312) (lf 9731956877) (lf 9731956877)) (node (lf 101167352135830) (lf 91270471270436) (lf 101167352135830) (lf 101167352135830)) (lf 7047258181) (lf 3211625)) (node (node (lf 12550627467) (lf 882806688410271800) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 1098971775351783466) (lf 118211393167559) (lf 118211393167559)) (lf 110016382146554406048989228) (lf 95667175669776))) (node (node (node (lf 4630618117) (lf 783718700582027304) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298439) (lf 129751499767816) (lf 127005875298439) (lf 127005875298439)) (node (lf 133605361344659) (lf 9003074060844199149628) (lf 133605361344659) (lf 133605361344659)) (lf 3416479)) (node (node (lf 13624254603) (lf 11677859886) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 8707745985290935238668) (lf 59926672416805) (lf 59926672416805)) (lf 68725987057741) (lf 3162439)) (node (node (lf 14161191059) (lf 981897974907617358) (lf 14161191059) (lf 14161191059)) (node (lf 103366643826842) (lf 8560118002699601379364) (lf 103366643826842) (lf 103366643826842)) (lf 16443547813) (lf 3277173)) (node (node (lf 121508719730843) (lf 990902975072010314) (lf 121508719730843) (lf 121508719730843)) (node (lf 128106595147913) (lf 1044932977064558640) (lf 128106595147913) (lf 128106595147913)) (lf 1657386792662171752) (lf 11274616856))) (node (node (node (lf 2617319431) (lf 900812291967615016) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 6936714439023520940044) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330785989) (lf 111063962566726) (lf 121510330785989) (lf 121510330785989)) (lf 3277077)) (node (node (lf 81000834017453136398098436) (lf 13825065036) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745443982) (lf 8707601874500905631764) (lf 11745443982) (lf 11745443982)) (lf 778327) (lf 3457359)) (node (node (lf 116558702747794) (lf 990866691188293640) (lf 116558702747794) (lf 116558702747794)) (node (lf 581699) (lf 134151425392676) (lf 581699) (lf 581699)) (lf 66528037642281) (lf 3539327)) (node (node (lf 778273) (lf 7305541231908302716936) (lf 778273) (lf 778273)) (node (lf 99740291233316286277107722) (lf 1098986069003108400) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 68727597867093) (lf 6443073560))) (node (node (node (lf 40133852209159) (lf 14630469676) (lf 40133852209159) (lf 40133852209159)) (node (lf 128105521160357) (lf 7231889365801174908940) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761367) (lf 9003056058540317540434) (lf 1761367) (lf 1761367)) (lf 3227941)) (node (node (lf 9731956875) (lf 14630715482) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 7453376399873705295892) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925349) (lf 3293533)) (node (node (lf 31337759285257) (lf 765702102982148132) (lf 31337759285257) (lf 31337759285257)) (node (lf 125907571875973) (lf 7231970444888118886438) (lf 125907571875973) (lf 125907571875973)) (lf 7315742763) (lf 116561319460940)) (node (node (lf 6509830169) (lf 6789140484234552836104) (lf 6509830169) (lf 6509830169)) (node (lf 59929625468941) (lf 101167015591986) (lf 59929625468941) (lf 59929625468941)) (lf 1693419988264583224) (lf 10469900316))))) (node (node (node (node (node (lf 155653) (lf 981870486714155036) (lf 155653) (lf 155653)) (node (lf 303139) (lf 6936723444023752441864) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 8707709980683172020280) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8389615707)) (node (node (lf 40134926082057) (lf 900819985864507436) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 828739301008605196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118211661586583) (lf 134155988795496) (lf 118211661586583) (lf 118211661586583)) (lf 3211559)) (node (node (lf 13892706443) (lf 1015920) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 8707773011286746021908) (lf 837769598262853778) (lf 837769598262853778)) (lf 1990887) (lf 3440993)) (node (node (lf 1946378259) (lf 990882084351082532) (lf 1946378259) (lf 1946378259)) (node (lf 8412670170696942895236) (lf 129753513033766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 129758144315562) (lf 9663873040))) (node (node (node (lf 1597579) (lf 927833887449907240) (lf 1597579) (lf 1597579)) (node (lf 1026913085091496068) (lf 7231970428395444469768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102158438020456222141603906) (lf 8560172059089269456956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 909407)) (node (node (lf 900812294115631236) (lf 116554675683372) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 33538393350187) (lf 9002839847275296391180) (lf 33538393350187) (lf 33538393350187)) (lf 120960977551514) (lf 3522871)) (node (node (lf 10805715081) (lf 116556286296140) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136281) (lf 8707628904894762926116) (lf 66524279136281) (lf 66524279136281)) (lf 7852564549) (lf 3178861)) (node (node (lf 18143888187405) (lf 891820484734795844) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 103365502009386) (lf 1646665) (lf 1646665)) (lf 1941738) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 6567707499954620760076) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 115461874925636) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 13624500363) (lf 95665565597742) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 120955675049996) (lf 59927477723173) (lf 59927477723173)) (lf 68725718491165) (lf 3342663)) (node (node (lf 14161436819) (lf 117656066457686) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 107763145932836) (lf 68723570860061) (lf 68723570860061)) (lf 7047274535) (lf 3449251)) (node (node (lf 121508719763613) (lf 1062964968028889170) (lf 121508719763613) (lf 121508719763613)) (node (lf 1044945627757707400) (lf 1062950674377408560) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7852679251) (lf 7516553240))) (node (node (node (lf 11208302727) (lf 92367299149864) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 8707601870102859120652) (lf 31339370061833) (lf 31339370061833)) (node (lf 134704470319253) (lf 120959835799626) (lf 134704470319253) (lf 134704470319253)) (lf 3490073)) (node (node (lf 79174300680324) (lf 917580) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695688749) (lf 1044916484390125588) (lf 62125695688749) (lf 62125695688749)) (lf 193520556818464) (lf 3277139)) (node (node (lf 1677910023) (lf 990868890211549196) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 6936741474914936373286) (lf 1663171) (lf 1663171)) (lf 128108608430249) (lf 548908)) (node (node (lf 1319067) (lf 6051198663690790535176) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 1062960569982206000) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16443654372) (lf 92369446043676)))) (node (node (node (node (lf 155659) (lf 954848889352650780) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 6936741458422261956616) (lf 1351843) (lf 1351843)) (node (lf 13893165199) (lf 108863999754296) (lf 13893165199) (lf 13893165199)) (lf 68727732084829)) (node (node (lf 79791760605869320014209028) (lf 109957605818412) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 9395634188) (lf 1400875) (lf 1400875)) (lf 14430027926) (lf 3162411)) (node (node (lf 26939175854089) (lf 109957605851208) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061901273685835922) (lf 9002956945263654748180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1925283) (lf 3539297)) (node (node (lf 6107127819) (lf 11409285162) (lf 6107127819) (lf 6107127819)) (node (lf 56630151012359) (lf 846770192460939306) (lf 56630151012359) (lf 56630151012359)) (lf 59930564993069) (lf 6420223621556246741008))) (node (node (node (lf 1089541) (lf 92365419544616) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 107761266884616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222074355730) (lf 8707773033276978577468) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3219847)) (node (node (lf 5033271307) (lf 119853210615852) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 103363488743436) (lf 24741897609229) (lf 24741897609229)) (lf 68725987057755) (lf 3547567)) (node (node (lf 3422724115) (lf 119853210615884) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 891802890870849572) (lf 1531963) (lf 1531963)) (lf 16443580645) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 1044942872669577284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 8707746001783609655338) (lf 57729259970569) (lf 57729259970569)) (lf 7584211047) (lf 900799097828081680))) (node (node (node (lf 11074117765) (lf 119858042454056) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 81373255860236) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135158341) (lf 127556503011396) (lf 64327135158341) (lf 64327135158341)) (lf 3260685)) (node (node (lf 42333143965709) (lf 12214796342) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 8707854071681992327180) (lf 1433647) (lf 1433647)) (lf 14832845012) (lf 3244363)) (node (node (lf 83418980732527781374738436) (lf 738665112055087112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516155) (lf 108862657576996) (lf 516155) (lf 516155)) (lf 15503777959) (lf 3375485)) (node (node (lf 121508719730829) (lf 15838576735) (lf 121508719730829) (lf 121508719730829)) (node (lf 50032947060747) (lf 1044938474622779440) (lf 50032947060747) (lf 50032947060747)) (lf 16443662547) (lf 12214255640))) (node (node (node (lf 11208417415) (lf 12214255660) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335525) (lf 6936723446222775697420) (lf 101716168335525) (lf 101716168335525)) (node (lf 134704470204565) (lf 8707854105766852788298) (lf 134704470204565) (lf 134704470204565)) (lf 3522845)) (node (node (lf 1171471) (lf 13825343566) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 101165002326036) (lf 62125695672361) (lf 62125695672361)) (lf 876647) (lf 3424599)) (node (node (lf 14429642899) (lf 81370236190740) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115943860034904130) (lf 891803990382477350) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1049465172316979368) (lf 14227767331)) (node (node (lf 1269903) (lf 7453151213295266594824) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 15838576688) (lf 42336231399437) (lf 42336231399437)) (lf 16443539668) (lf 85768349777948)))) (node (node (node (node (lf 1204357) (lf 981870488995971100) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 846751500763267080) (lf 1351717) (lf 1351717)) (node (lf 13826064528) (lf 115461069619256) (lf 13826064528) (lf 13826064528)) (lf 14020088513050675347548)) (node (node (lf 110510650499205) (lf 113254932774956) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816082649227) (lf 1098955282677366796) (lf 102816082649227) (lf 102816082649227)) (lf 67626206978131) (lf 3211569)) (node (node (lf 10035244966473436872712) (lf 927851480844189768) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 101717107859607) (lf 134150351650836) (lf 101717107859607) (lf 101717107859607)) (lf 1876069) (lf 3309923)) (node (node (lf 12550643867) (lf 115455096930352) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 990885382684278826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129722466349) (lf 9664036880))) (node (node (node (lf 4630585349) (lf 6862972514117985091624) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 8707773004689676255240) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361361107) (lf 134153036005436) (lf 133605361361107) (lf 133605361361107)) (lf 3318163)) (node (node (lf 9597722763) (lf 11677564974) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 7453367388276404027404) (lf 59926403964941) (lf 59926403964941)) (lf 53332555767885) (lf 3260741)) (node (node (lf 10134659219) (lf 8053981260) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 1098968476816900132) (lf 103916399583387) (lf 103916399583387)) (lf 15906676933) (lf 3506545)) (node (node (lf 121506572230805) (lf 1044943972181205062) (lf 121506572230805) (lf 121506572230805)) (node (lf 110514274869385) (lf 8707908131370195288106) (lf 110514274869385) (lf 110514274869385)) (lf 62129856946225) (lf 10469212184))) (node (node (node (lf 13221798021) (lf 11275305000) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 6272631652368769122316) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995510293) (lf 9003002007648207601732) (lf 51132995510293) (lf 51132995510293)) (lf 3522833)) (node (node (lf 81000834017446539126980612) (lf 116561655005256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 7305649324896429572116) (lf 96218744414351) (lf 96218744414351)) (lf 14832795804) (lf 3457357)) (node (node (lf 117108525670533) (lf 909801897895477256) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548449) (lf 120957285662756) (lf 1548449) (lf 1548449)) (lf 66527500754985) (lf 3506557)) (node (node (lf 8117414157133615939724) (lf 6272523563778688778248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385855918146) (lf 990899676335603760) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 2007157) (lf 917528))) (node (node (node (lf 1122313) (lf 13825065004) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 765688905688498188) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098995421161226388) (lf 129756465823826) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522847)) (node (node (lf 3154239495) (lf 14227996756) (lf 3154239495) (lf 3154239495)) (node (lf 91882494582086001678942224) (lf 107762072190996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 942115) (lf 3178845)) (node (node (lf 963870385950048390) (lf 9932890132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943859833552900) (lf 1098969576328527910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925227) (lf 983107)) (node (node (lf 2214830097) (lf 9002677715489687502856) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468997) (lf 1062977062656868400) (lf 59929625468997) (lf 59929625468997)) (lf 7986667575) (lf 10469605404)))) (node (node (node (node (lf 1204359) (lf 11274649640) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1062924286098276360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728595) (lf 134152767569976) (lf 1728595) (lf 1728595)) (lf 1007735)) (node (node (lf 900799099506311300) (lf 7516815404) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053937981793255562) (lf 7453313345080875483148) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 121510733373595) (lf 3162419)) (node (node (lf 9731956873) (lf 981897974504865868) (lf 9731956873) (lf 9731956873)) (node (lf 101167352037526) (lf 8560036937906308562980) (lf 101167352037526) (lf 101167352037526)) (lf 7047258149) (lf 3228009)) (node (node (lf 14698111115) (lf 12348547128) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 6936804527508742930474) (lf 127008023109831) (lf 127008023109831)) (lf 110016824868412175078228012) (lf 783705507516235792))) (node (node (node (lf 2483200005) (lf 783718701655769128) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 134149546344456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8043744303020015894674) (lf 108864805060676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3383707)) (node (node (lf 11476787339) (lf 11677925422) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 108861046964236) (lf 33538393350157) (lf 33538393350157)) (lf 53332555702301) (lf 3211591)) (node (node (lf 12013723795) (lf 116556554829908) (lf 12013723795) (lf 12013723795)) (node (lf 103366643761306) (lf 8707691955289546227748) (lf 103366643761306) (lf 103366643761306)) (lf 15369543845) (lf 3309941)) (node (node (lf 88521223348365) (lf 1062960569982378058) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012101) (lf 1062947375842476080) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510992432) (lf 92364077334552))) (node (node (node (lf 4764803079) (lf 954855485617045544) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 7231862344203410636812) (lf 57727649128485) (lf 57727649128485)) (node (lf 134705007206611) (lf 120959567364166) (lf 134705007206611) (lf 134705007206611)) (lf 3293461)) (node (node (lf 86321394720907) (lf 14227767372) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745411214) (lf 9002749779680795328532) (lf 11745411214) (lf 11745411214)) (lf 778319) (lf 3490127)) (node (node (lf 116558232961156) (lf 1044909887320743944) (lf 116558232961156) (lf 116558232961156)) (node (lf 614467) (lf 8707908128071660404772) (lf 614467) (lf 614467)) (lf 62129453998121) (lf 92369915838504)) (node (node (lf 221199) (lf 7453115184498247565320) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 945864778902454320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 112434676557187077582389332) (lf 8053686296))) (node (node (node (lf 13745036271621) (lf 786476) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 7453250294686092181516) (lf 128104447385737) (lf 128104447385737)) (node (lf 65426781003847) (lf 127558113624156) (lf 65426781003847) (lf 65426781003847)) (lf 3260709)) (node (node (lf 9731956871) (lf 917600) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 108861583835156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990885) (lf 3342685)) (node (node (lf 10330428900450345598996) (lf 882795693293994020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125908377182341) (lf 8707709970787567370278) (lf 125908377182341) (lf 125908377182341)) (lf 7181262891) (lf 119859854393420)) (node (node (lf 6509830161) (lf 90169080578056) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285601153092) (lf 107764085456946) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1693419988264484920) (lf 10469965852))))) (node (node (node (node (node (lf 286725) (lf 85768350040092) (lf 286725) (lf 286725)) (node (lf 319523) (lf 91268592222216) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 7453367412465659838520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8389615675)) (node (node (lf 79791760605864921497911300) (lf 100060658843692) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 846753699786522636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430126278) (lf 134156257230956) (lf 14430126278) (lf 14430126278)) (lf 3227943)) (node (node (lf 11745222791) (lf 1015928) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322978) (lf 9002920916466635718676) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1892547) (lf 3473761)) (node (node (lf 1946378251) (lf 882796792805621798) (lf 1946378251) (lf 1946378251)) (node (lf 1026937276495052932) (lf 134151559610406) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941613) (lf 6420169578360718196752))) (node (node (node (lf 1335443) (lf 954855485616783400) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 8560136001704948105224) (lf 125355399856260) (lf 125355399856260)) (node (lf 102157552558725185994768402) (lf 8707746011679214305340) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 14093861976347205419070)) (node (node (lf 1138699) (lf 116556554731564) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 7231970430594467725324) (lf 26941055131661) (lf 26941055131661)) (lf 120410617757850) (lf 3359035)) (node (node (lf 720655664502898824) (lf 116556554731596) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279021593) (lf 828752495148138532) (lf 66524279021593) (lf 66524279021593)) (lf 7852564517) (lf 3195245)) (node (node (lf 33537050976269) (lf 909834883244310596) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259987013) (lf 8560136020396645777450) (lf 57729259987013) (lf 57729259987013)) (lf 15906717924) (lf 9664593936))) (node (node (node (lf 11074084997) (lf 11274911784) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 6936642381429482881036) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995625029) (lf 8117513256112264724548) (lf 51132995625029) (lf 51132995625029)) (lf 3326217)) (node (node (lf 7453250302387237781643) (lf 95665834033198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 127552744914956) (lf 59926403915789) (lf 59926403915789)) (lf 105181121531399715726983244) (lf 3424585)) (node (node (lf 1220629) (lf 119854284406874) (lf 1220629) (lf 1220629)) (node (lf 68723570745373) (lf 8560172045895129923620) (lf 68723570745373) (lf 68723570745373)) (lf 6912794663) (lf 3506553)) (node (node (lf 103914386137229) (lf 14764728412) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 882808885621522480) (lf 1663051) (lf 1663051)) (lf 7852679219) (lf 8053424152))) (node (node (node (lf 13355786375) (lf 11677319212) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 9002749775282748817420) (lf 57728186064937) (lf 57728186064937)) (node (lf 134705007206597) (lf 127556905664586) (lf 134705007206597) (lf 134705007206597)) (lf 3375389)) (node (node (lf 85771571798154) (lf 983116) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695688745) (lf 1062930883168043028) (lf 62125695688745) (lf 62125695688745)) (lf 843877) (lf 3293523)) (node (node (lf 3691192343) (lf 1062926485121916940) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 8707628905994274553894) (lf 1728707) (lf 1728707)) (lf 128108474212521) (lf 1597484)) (node (node (lf 1319063) (lf 6272559592575707807752) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 14093533232) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16443654356) (lf 756690506821730332)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891231698972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 8707628889501600137224) (lf 1368227) (lf 1368227)) (node (lf 113813011087502) (lf 8707755016679445807160) (lf 113813011087502) (lf 113813011087502)) (lf 68727329366109)) (node (node (lf 92918464454791) (lf 109958679560236) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747504683) (lf 990868890009862156) (lf 32438747504683) (lf 32438747504683)) (lf 118211594469526) (lf 3195179)) (node (node (lf 26939175837705) (lf 109958679593032) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 120956211920916) (lf 1499191) (lf 1499191)) (lf 1990851) (lf 3162467)) (node (node (lf 6107389979) (lf 990885382885965866) (lf 6107389979) (lf 6107389979)) (node (lf 56630687883271) (lf 882798990016774186) (lf 56630687883271) (lf 56630687883271)) (lf 62129722662989) (lf 92368640737296))) (node (node (node (lf 872488965) (lf 92366493286440) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 8707745983091911983112) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 120958896275516) (lf 120410953392339) (lf 120410953392339)) (lf 3252619)) (node (node (lf 5033287691) (lf 119855089664044) (lf 5033287691) (lf 5033287691)) (node (lf 59926403964965) (lf 8560136003903971360780) (lf 59926403964965) (lf 59926403964965)) (lf 53332555816989) (lf 3178821)) (node (node (lf 5570207763) (lf 119855089664076) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 11006246948) (lf 33539064487979) (lf 33539064487979)) (lf 15638241477) (lf 3441009)) (node (node (lf 85837127663781805736230924) (lf 1062957271447494724) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1477237857281687560) (lf 127554758180906) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 7584211023) (lf 981863890047156240))) (node (node (node (lf 13221601413) (lf 11275075624) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 8707529812508821061644) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734814781461) (lf 129755526299716) (lf 46734814781461) (lf 46734814781461)) (lf 3293453)) (node (node (lf 42334217707533) (lf 12482871354) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189349415) (lf 8707908114877520871436) (lf 26941189349415) (lf 26941189349415)) (lf 121510666338460) (lf 3260747)) (node (node (lf 10182981044251920580612) (lf 74773166424072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516151) (lf 111061680865316) (lf 516151) (lf 516151)) (lf 1908841) (lf 3391869)) (node (node (lf 6936696433977169445004) (lf 16375513183) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979639883) (lf 1062952873400696880) (lf 58829979639883) (lf 58829979639883)) (lf 16443662515) (lf 622616))) (node (node (node (lf 13355901063) (lf 12482723884) (lf 13355901063) (lf 13355901063)) (node (lf 92919941079177) (lf 91268860657676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269653364932) (lf 9003056054142271029322) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3359007)) (node (node (lf 3154255887) (lf 13825409102) (lf 3154255887) (lf 3154255887)) (node (lf 62125695672337) (lf 103364025614356) (lf 62125695672337) (lf 62125695672337)) (lf 942183) (lf 3359067)) (node (node (lf 12282159239) (lf 801722103908155412) (lf 12282159239) (lf 12282159239)) (node (lf 97926090784102505085681668) (lf 11140464678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1049465172316979368) (lf 1335408)) (node (node (lf 1237135) (lf 81372987424776) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 16375513136) (lf 59929625469003) (lf 59929625469003)) (lf 8121147479) (lf 85770228826140)))) (node (node (node (node (lf 1335429) (lf 85769423945756) (lf 1335429) (lf 1335429)) (node (lf 10773348923201055662114) (lf 882780298319101960) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1687696) (lf 120958627840056) (lf 1687696) (lf 1687696)) (lf 14020088513050675216444)) (node (node (lf 110512261111941) (lf 116553870311468) (lf 110512261111941) (lf 110512261111941)) (node (lf 129205167055019) (lf 6789203536828359393292) (lf 129205167055019) (lf 129205167055019)) (lf 104576584825608357357895706) (lf 3244337)) (node (node (lf 10035244966473436856328) (lf 963880277863219272) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 100617327796375) (lf 9003001981259928535060) (lf 100617327796375) (lf 100617327796375)) (lf 7315726437) (lf 3342691)) (node (node (lf 14698127515) (lf 778288) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 1044928579018031146) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68726792233005) (lf 900799095143497744))) (node (node (node (lf 1409392645) (lf 7379481348182792060968) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 120955406614536) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410819158163) (lf 8707854098070271393852) (lf 120410819158163) (lf 120410819158163)) (lf 3326211)) (node (node (lf 10403029131) (lf 116559910174766) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 107761535320076) (lf 33538393350181) (lf 33538393350181)) (lf 68725987057749) (lf 3293509)) (node (node (lf 10403094675) (lf 954876378217087054) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 97867541135396) (lf 846779546229620890) (lf 846779546229620890)) (lf 15906676901) (lf 3539313)) (node (node (lf 103914386186381) (lf 945866978798223434) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638012103) (lf 882803388063301680) (lf 15638012103) (lf 15638012103)) (lf 62129856913457) (lf 85768349646872))) (node (node (node (lf 1105927) (lf 837761897184313384) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 738667307924226060) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045589) (lf 8707908145663846449220) (lf 64327672045589) (lf 64327672045589)) (lf 3178773)) (node (node (lf 81000834017453136398098442) (lf 13422690376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96218677297294) (lf 7453223277486374420500) (lf 96218677297294) (lf 96218677297294)) (lf 794719) (lf 3359055)) (node (node (lf 85771907383428) (lf 945830694914506760) (lf 85771907383428) (lf 85771907383428)) (node (lf 12617973920) (lf 127554355527716) (lf 12617973920) (lf 12617973920)) (lf 66528037642341) (lf 3359103)) (node (node (lf 8117414155484147122316) (lf 6936606350433440595976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99739700883462732043010058) (lf 1044942872669356080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 68727597867123) (lf 983064))) (node (node (node (lf 13745036271623) (lf 14227767340) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402121) (lf 6789167508031340363788) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002017000365523092) (lf 134154512400466) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178789)) (node (node (lf 5301723143) (lf 14228095060) (lf 5301723143) (lf 5301723143)) (node (lf 11216124826914660876304) (lf 8117450179329202356244) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 106994141370981130044981282) (lf 3244381)) (node (node (lf 13745439023113) (lf 990873288258060308) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377215173) (lf 101166210285606) (lf 125908377215173) (lf 125908377215173)) (lf 8255283307) (lf 1597560)) (node (node (lf 6509830173) (lf 6125057697579801018376) (lf 6509830173) (lf 6509830173)) (node (lf 51132458639373) (lf 1099005860212703280) (lf 51132458639373) (lf 51132458639373)) (lf 66528306077753) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 819747494782402600) (lf 1597575) (lf 1597575)) (node (lf 125905424130181) (lf 1098953083654111240) (lf 125905424130181) (lf 125905424130181)) (node (lf 63227757764691) (lf 9003074058645175894072) (lf 63227757764691) (lf 63227757764691)) (lf 1007727)) (node (node (lf 7379454313395251101828) (lf 8053686316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578863022218) (lf 101164465455116) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 120960977617098) (lf 3359031)) (node (node (lf 88520417976457) (lf 113256140750924) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617260679318) (lf 8707610890496253411364) (lf 100617260679318) (lf 100617260679318)) (lf 7852630117) (lf 3260777)) (node (node (lf 14698373275) (lf 12348809272) (lf 14698373275) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 101166478721066) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906717924) (lf 783705508053106704))) (node (node (node (lf 4630683653) (lf 783718702461075496) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 6051198665889813790732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 111063828348996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3178761)) (node (node (lf 13624270987) (lf 11677958190) (lf 13624270987) (lf 13624270987)) (node (lf 59927477755949) (lf 111060070252556) (lf 59927477755949) (lf 59927477755949)) (lf 68725987057693) (lf 3227975)) (node (node (lf 14161207443) (lf 116556554960980) (lf 14161207443) (lf 14161207443)) (node (lf 102816283967642) (lf 103365099356196) (lf 102816283967642) (lf 102816283967642)) (lf 9003074085041038983332) (lf 3252619)) (node (node (lf 121506840682645) (lf 14093639762) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490495625) (lf 882806686598234160) (lf 13490495625) (lf 13490495625)) (lf 1657386792662171696) (lf 360472))) (node (node (node (lf 4765048839) (lf 92366493548584) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 7453223273088327909388) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510330785941) (lf 127556637229126) (lf 121510330785941) (lf 121510330785941)) (lf 3326229)) (node (node (lf 86321394720901) (lf 14362001484) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218677297294) (lf 882786895388868628) (lf 96218677297294) (lf 96218677297294)) (lf 193520556818524) (lf 3162451)) (node (node (lf 954848892909928580) (lf 1062924286098661384) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 680003) (lf 9003056033251550101540) (lf 680003) (lf 680003)) (lf 66527500509225) (lf 107213658619944)) (node (node (lf 188431) (lf 76974940848136) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 13288128560) (lf 129207314800843) (lf 129207314800843)) (lf 13724918087124272316500) (lf 8322121752))) (node (node (node (lf 22541666230281) (lf 917548) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160329) (lf 93467883945996) (lf 128105521160329) (lf 128105521160329)) (node (lf 47834326425623) (lf 129757136912476) (lf 47834326425623) (lf 47834326425623)) (lf 3309861)) (node (node (lf 11745239183) (lf 983136) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 8707754996888236507156) (lf 102816619585683) (lf 102816619585683)) (lf 1876163) (lf 3318163)) (node (node (lf 10330428900450345598984) (lf 909817291058266148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1026937276696404162) (lf 107763280150566) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15906726091) (lf 13087146060)) (node (node (lf 10805813393) (lf 8560027915313891016712) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601153036) (lf 127555295051826) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1693419988130267192) (lf 819740900531290140))))))
set_option maxRecDepth 524288 in
private def p22064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14fc27b85430a8a30345bb8071074633cc1208cf982e60c6a679c26f14422f0408782c101a9041628084fd06660c2a041c1051822031405d8b9f153e020c0dfc2b5055a306c29b8b38810704146088cf30d6e18d433f86b30c5e192c05d8a9f037e1454053808301a904160df8515020a1adc31a867f19f23064298852b1672306c1028671043933e60df81050d5e18ac365835909f2029c012801b074e30341cf840307b215f42bc8b9f183602e429b8a9f167233e415c8bc099f315f45cf80b9153e1acc317864b06b214540538cf901a906fe01d8035037d04161ac851509f2029c012801b020a3074299852d0a76306c60c8b390af20e9c3388c0d073e100c1ec86cb0c5619dc3928c9d0aba166a082c3590a2a0dd422284fd004a008431d8453089a2bb460b8c150882041460683a919fa06fe5108667153d041601284fd004211040ce843f09f2006c009839f090a04140f881bf02bd33f62488359014e0e9c1d48c19144233b4298852b02162ce460d86710af2035432483da99e70d6428a84fd004a008405d8a9f00760dd42228cf3181a0e9c60c852d183a114c2268c1719f7305467ac499088133ce27c80250036335a063c0a70a7a14c429b8c091832306c1ac857b018e2a7c05d8c1119ea0dc4357862b0d9633ca67ac3ad0cce2882678c6cb0e921aba063c531183214f460484f9004a006c67883a7181a0e7c204801b002614c460c853d181233c427c8025074e30341cf840d01920d6429d8c1d051a00846088cf506ea18ec063844515da064c0af4cf18a6e306c2bd853d18120d642988c1906e21acc317872919e133e635b86350cfe1abc31586cb0216029c67c8b390a6e306c2bc8cf299f3042c00d8013193a091404f8cf79442043c5e04cf58d5e18ac36580a70afa33ce1ec821988061052041c0bb153e00ec0628b9f041213e4012801b0106086459c85311832337e1d38c0d19af10241cf40838216006c00982450106027c510499d8a7a2ce401c821c8ce30abc1638b9f01722a7a02cc535183614f459c80a7004a004c02c8aed0ce22a7c1f982c7133a0e0265ec4411829267629a8c1b0af20d7429c8c1d0a2a11a42318c17182a183c2498cd7197a0f6a338c53d167201645768535183615e41ae82050a5e306428a80a7004a004c05c8667173e28841c082af0066098c23484630432305c60a867707de124c31586cb07b5016629a8c1b0af20d7429c8c1d0a5e306428a80a7002608141b0899d133e00f466f8a9f01722e7c1c082af088a339433b867b0cfa18ac31786310c521a34394865b0e760a4c67983ef182e116c3388c150312171409785e10c220162679c57919e3166c677c5b91781337e29a8c1b0af2029c0098361058e337c1c04ced8036004c04e4ceb8d961d2433b4ce98076082415685290431199e00d80130cc3048404e463d86b218ec576802100260db41b884530076305c54f81c902b118ee292803f08b20dd20b2c50f09fa0e1a02cc151029e003c0f98165035a199c334863d0c7619bc33081e300b205fa673c451025e0542672c5270439338e0b9848a99c3124424c8c1506be1714097842a8ce30814222845b182a04bc10e81510cfa0696396865a81eb00e41028445133a267c0d481a50346305c233845b183a30541af85c5025e087433b867d0c5618c4314868d0dbe196c39d800f052210ac0a785e102ca03d4302849703c61bc43a8867099bf148c01c820506ba0fcc66f8c1d043a19dc33d862b0c5e1b2c387864b0e520f641ed80d901aa167420184b30216305c22d8415077a0ec460a8c19181a17142a184f699bf0d742308467182a305c24981a907e20f6c06c86498d961d243244cdd809e0e0a3a3c6650e161d1a3a0c1e905b91a7e1a781670be20c442fe869f0eb21d020b0c5310445056e0b0801502b5029605c80e08147029400880a28e4f0d943934cdb8a9609d418a806d04813366667815699af15e41f7859c8e4f160c06283e48e3b16e428b82bf0c220bd434a86970c5a18bc393871d0b3213b42b04ccf826e04d40f84ccb8552332a651cccf0d051a2e1098ca28c7318e434546c38dfe1b0a66ac7490d95334e31586ba99a308341124007800e00042a2822a9987001c0028cc2999f1d2438c46d58e661b5265bc361196d33363a4868c9997001c001857b0521332631886e4998f150c1ca4cc58c5a1c6a65cc52f1971330e19785c705f91af631686bc998314f46594cbf8d9a1cfc3714cbd8d961d243924cbb8d1e08aa342c74b0d0932e61b083bd070532de29c846d070d1a3e342874b0d1d32d63a48682996708341134117822e32c638386538e66194a2d4c16d02e200aa2d2c5a909f616920b5c16f02d600aa657c0fd005610dc251474d80e20902353c6a70eb21d322f6c1390611023e04780930055179e2f684fd0bcd32b66558a75058e2e62655c2bb05720a8c5414ca996b22cbc1608a6094cf2d8459a82c114cd329e16382bb1529329616082a71751328e09c85cf0611304e0f381eb03a9301e6518c1307f2301a651c3f307da302a650c3f91841327e0f481ed03a928c61d383ad1461327610282189937083c2828301048532660ca833a992f01a403681f0992b013c1c34c938096057a648c2c9057e0acc53a4c8f85660afc1628b20991b323456483f718fd32361fc83f51589) (ReplayFast.packedGroup 6 0xf9a697cd290cfe18d435b8d1919762ce402083590e3a103460e85150a0213fc27c802b1a122bb422c8373074a0e9c606809d073e04842048d2d953e34ae1f68c109a1304a433f86350d6e19dc31586df06b2103460e8515027204ec5fd8c150b8e1134214837308f63422694ccbb1672010410285151a19346665d8b3900820d64102840d183a1454694804515da346431d4d2999762ce402082050e3a103460e85150a0213fc0158d0f1a331adc31a867f1a19345e10282ab043932ee38e850109fe011c0158537183614f4604840d183a145427d8d17153e0fe401d8d191976042c68786b10c5a088434a824504de2ddc5e082c105ea0b34167829d173d343e1ac863b06ea2bb4226813b182932ee29e8c09007614dc60d83f902520d64023840d183a14542808cbb15da04e409d8bfb182a171c22683750d5e1ac4315862d0dbe1c6c214847b1a1e342627f84f9074a0e9c1d08c0c997714f4604853718360fe41ac8047081a307428a85010c761ac4316871b1a52342465d4d29808e088268cc53719de306a68bc0471a51343e65d82209a130e9404e4ccb853e2e7a65dc24504de15842a28b76823334840e38ccf0232038238ec50109fe004400e8d0f1986306c38e8c03197614f4604803b007e2a7c57681c701c2023c1104cbb9a1e330c60d871d1806140427d8b3900722a7c65d8b9f1a5a0a7a65dcd0f167201945bb824d1986306c1038067181a150c02b8bc1059e32ec6654cc38a6e14d459c804118111c7602b806516ee019c6068543003a343c38e8b9f19862ce429e8c0900762a7c0088d2899870acc2bd8003040e103460e85150a0213f412682170cee18ac341868d0d3a08b41498cc3061e0cb41868bfa8e3b343c0328b77040e145438e8b39049a010460485351836342416282168e3b343c0328b7700ce303403180610022103460e850109f614f429b8c0918360e9c01d803f153e2bb414e82cd0e3a03840d881bd03e1343e0328b7700ce303403180610022103460e850109f6343c68e8c09074e345c59c8537183634645cf8d2b153e0a7414f82cd1a5a300c69781f1032a029438ec10b1782094c38e4d2f8022047c0724d2d80c601840088d21066a07c2695cd19173e343c0328b771a3a302468b8b390a6e306c0338c0d074e150c1ad8057003a14541fc83710d5e18ac35d8395080634ac1608bc09a5714dc60d83f9040e103460e84ff09f6349c2bc83e51821349e28a83710d5e18ac3878537183613dc69385c70c222fec0828c029a33343c0328b771a3a302468b8b390a6e306c2bd8067181a0e9c1ad8011081a307428a8d1918060acc3088d2707f22a7c694c12101c9349e1b8859d1a4b1acc691c73f0e513466687806516ee34746048d17167214dc60d857b00ce30341d3820706b6145468f8d23153e0fe405583710d5e18ac3468d190521348e0328b7700c6018400e80110a0213fc69081f1036e038404780911782094c4104d218382047c0704d1f85522f0268bc06516ee081c28a8d169a3b081c28a853d1672345e126821a9a1f019c6068057003a345c6048d0f1a3714f459c4d0f80ae019c60686770c561a0c0328b77040e150c126822b1a1e2e7c68cc2cf1781345e33f86350d6e19dc31586bb0a860d6c2068c1d0a2a13fc27e83a7072e0dcc23d8445089a10fc60a4d0f80ce30342a1806516ee19dc315868300ae081c126822b059a140427d829c9a1313ec2808067181a150c0328b770cee18ac3418057040e093411582cd054208b418782150e1e0d6c0318061081a153c28a84ff1a120e9468784f70af230441f3819f03e2049414180a29a2b18442f04d0f803a307428084fd0b8e342e1848bfa9a1319e4316871b00ce30342a18cef0ac1103628a85330a7614e460d8b3918120d640208d0b1a1e342433c867f081a18b431a84ed0e361adc1b885891a0e1582684c53b167214e460480410a2a342429d8b390a66344e60d8d1185762f02687cd0b0a762ce429c8c09008208142998c1b0a2a13fc27c83a5074e0eb46068a2100ce0e7c2048c110af21034686cd070435342e29d8b390a72302402083590a66306c28a8d051a160dc4041c3a50105342e29d8b390a66306c33885391812010428a86b70c6a19fc684cc9d1a0f09745e04d0587d60fe4330cc1101762a7a206c67f0c6a1adc33b862b0d7614ec59c8539181201041ac852d1832145427f84fb0cc22bb4206837107d60fd41fc8c11182e2a7c0e4804b01c604845108d0387ca34062018409181a150c02e8394881b14e4604852d1832140427f84f9074a0e9c1d68c0d1442019c1cf8045081a00ac66781250139198633f86350d6e19dc31586cb0a762ce429c8c0900820d642968c190a2a13fc27c8d0118220fac1b883a5074e0eb46068a2100ce0e7c20183d9015a2a7c02186609a0314e460484ff09f6340c68083e69a0714ec59c8539181201041ac852d1832145427f84f906e60e941d383ad181a28842048067073d3406227845519fd1b96372845708a233fe60b849918291b96372873b19c217843078c1699fb2ce41638039183a081428a821d07f20d6428a84ff09fa19dc33f862b0c6a1b2c35b83750c761114229844d15da305c60a813b0882124424c8c11015a15e41ed4cf3858e087217cc54f0b0e0be410585150a0213fc27c85d50b8e)) (q (ReplayFast.packedGroup 6 0xcc68d8c08818f031c27f84fb037e0d6c150cc0d08120f920dfc0c700b2288428a84ff09f606fc604853d1672098c1f282a105f3081410d42a18cee18ac35d8d0108120eac60641bf881a3074063805914420eb407a86af0c561aec27f84fb1a05046622c8453089a2bb460b8c1502761c7207ac51509fe13ec1b98453089a33fc1f340c780b228842068c1d0a2a008405d8a9f005e031c6048359075a03d415083730cc21c7460b40f580b2288405d8a9f005e03145cf81bf0a2a1adc31a867f01ea306c29b8b39020b098c64e40f58d6618bc32586af0c561c3c35d868d00b228840638c09075a0d6405d8a9f005e03145cf81bf0412029c010840d183a34142bd853f17f6340417c40c780b2288405d8a9f005e03145cf81bf0412008400d840d183a145427f84f90a7a14d459c8c1b04c615ec64e86770cf618ac317870f0e52020c60b80c7182a0d7c2e284f70a8630341d88cd6818f13fc27e845b19e9020e30783fb0b3901660418c090a7a14d459c80591835020e2068c1d018e13cc08c851509e2305c229866101060db435786b70c5618d4346867f01ea2a7c05c8b9f0dca14dc661865a81eb031c279840d183a13c460b84530a2a0464330808306da1abc315868d020a03d460886e5018a2e7a278c40d183a031c2e28c150232008427f84fd09e2304405d871d09322a7c221803b08f6103460e85c5182a126427984ef0a2a13fc27d83e10806102460683a706e60e4427accd30d5d13c62068c1d018e171c5fd84f509e2046405380210026145428084fd020a2a7c05c8b9f0d960fac60d85371986048459c8725133a300c68b86770c561a3431e499d839a03aa392c2ab01d6073460146cb8232041454f80b9173e103460e80c70b8a305427984f1014e008428a84ff09fa020c15086af0d6e18ac31a868d0d9619fc1ed84910882117c576803f0dca14dc32dc65b16711b962068c1d018e171c5fd84f509e2046405380211836347c29fc50109fa18f2082c369081a307406385c717f613d427984f109de046405380210a9e145428084fd07da020c07a82a1183614fc357862b0d1a04145cf82b50c7b0a4c196830a820b00ec69381050592300a063c119018e306c29a8c090dca198460b863d173e02e40628d2c8cc30fdc1f486608c7b14540638c1b198614dc59c8bc10c7a19fc31a86b70a6a30241ac81190042006c2068c1d09fe13e43928c110e3a0dcc1d28cde8e4b14540638c1b198614dc59c8bc10c7a19dc315870f0dca14d46048359040a046400d801307da15f454f84f70242150c60683b901391c7627f84fd088a113467d46e5818e03d460d465b978218f612e82a3193903d628a840d183a046429a8c0901060a8435b86350cfe14dc59c820519863432063c119014e103460e851500b22ce429e8c0906b2341404182a10d5e1acc315862f0e1e03d43258c11018a02ec5cf8a9f041215ec01d82b501aa13dc0858543018e0ee460642a186b20db4222863c81eb15e408c8059167214f46048d0506b2029c010801b081a307428a86cb0e1e0f64201865b181a150c1d384f701ea08241508b9f1806184405c859d05922a7a32dc4ff09f20ee41cf42a18412082c5cf810517f503d61ac80a70042145427f84fd0e4a1ca4315862f0d961acc1ed836d092211142268cbc80b3161c08c840d0a9e085429f80f5077e016207ac119182202ec54f8039018a2e7c2bd854f0b0e103410a853f0ce2081405380130a2a13fc4ce867b0cfa18bc3188bc10e52196c2dc859b07f6305c1df8381088a116c2348c1515da04bc07a81508233103460e85150a0213fc27d871d19762ce41028ce1181214d40248c1b00560464576803d08660a845bb85451a3a19dc33e862b0c621c3c3728ccb86ba15e427b42a1881a307438e850109fe32ec59c8ce11812012401584331a0e0a82372c6e5182110ce2e285c7182a05145fd43b58c1e115c2f042a199762ce408c8aed007a103460e871d040a145410d86770c561c3c346867d0c62140427f8ce1181201240158535183613e41508b9f0af60abc6658c1106ba02cc27b82910a860b346068243076a0e841c0843319c5332e28a84ff09f61b9637283e6854332ec59c811915da00f41028515043619e4316869519c2302402482a1081a307438e8cbb16723384604853518362a7c163811915da00f41028515043619f4318865b0cf218b434a86770c561a7428084ff009200ac5e085b90252140427d829f053a0cb416682fd05ea2fec0a28c1510e6033467342a18a6a306c68885351836140427d80e5053a2f0408582cd0b720bd208cc71d0a0213fc2068c1d19762ce46708c09009200ac09485351836081428a84fb02722fec2e38d29023219dc33c862b0c5a1a7434a82fd065a332c68c8b9f05420b340248bc10b720bd408583bf0139346665d8b39040a103460e871d0a0213fc6708c09009200ac09c8bfb0b8e04a428a8535183634a408c86770c5604ec60a8d190e1e11141af857b09ee150c60683b50701332e28084fb055e332a08cc20519e62a7c10b82c50232300a694ccbb1a0e2ce2679c205007233ca68cc35f0cee19f431586310dbe1cec21585e11a2a12443078c03182e11a40e584d299c334642068c1d09fe13ec69486770c561b7c6978043008a2a7c57683ed07ee11646088c1719c2) (q (ReplayFast.packedGroup 6 0x1a52387c7490e1d18a63a486288dbf1d2436f46278eb6189a389c7570c4d13de38984f68e231c4427b470f8e1e13da33ac71709ed19ce38a84f683c719d40f1466f8ce6078a31bc66f03c5003e31b800e8c6718cc00746298c52003a198c34d0661120626d84808907136c241440789ba101a1ebc35d07ad0f6e1ae83da87ab0d741ea442b86be10aa26fc4d709bd33d61078cf4992b0d8464a4cfd86c233f2413c20d104d34760fe84e297f715f45fd467186ca19c2341c3650d0518d61b2863499e7148c6794161841a0582320c3650c8113c61ad84f082cb013c0b245d786c2175a66ec36119b90886106822084470834111429984220a6214ec21105390a6e108829a870b0d841c2438386c20e0a1c0c36107010e1e1b0838686ff0d841bf43e386ca0f8a1f0c36507c117b610985ec8483083c1204243841e090a14fc211053d0c1610983048613084c184444386ce110a21ec367087908f6107823c87430d8c1d0430d84260c32183c213060d0c2e109830a87470d8c1d1439f86c60e7a1f2c36507c90f9e1b283e688830d9c2204d0586c6341268dc53b0449166610985989973013c65c4cdb841e336a65bc053196d346629685e480d301a411f4d1782fa344e38286638e8a198a688c13b02bd343e01f83729a1b14b42b58d0b8a0a1792684c34711011a863a286a09a0f019403883c49a0b01c42a683a2988f041c081802a86e70d641b94b09961211442268af496132c2422c8c44887f0d9c21f466d88a2311a0cec19d01f607c20d5c1f70e1a06ac356866c89cb135c2724d038a9615ba680c7050e871d143a14cff8a9615aa63cc065008a026a392c53d0e49315658b8c55089e31e221fc5d1028a10fa67ec055070d33ee00e809a99eb019412042fb84160bea677c2bf0592295a670c367027610fa66fc367087d335e39086458dfe1912665c0ef05a5330e0ca81d4997b08041ab4227841a14ec1134a79997a2a0c53c82a915612a0e64882a5150532f653a8a8705662a4a652c2bd194932ee28d856286df0d641b74acd841202ac1494ac1958231341d58c3c95830eb41d48c5e95732a7c0bd8a4c956b2ad45608ab907d62b32560cab515820fa455d4c59875a146c1b94ac3841a09b418d824295830fbc55acac315820fd455a4c5380a2055a60ec3f107da314a5fdc20901660a4a3a6c20d0e992d2e29083748d6f1bfc35b499d8a76179232ec6ff0cb9209e02682208e9b013411347298d72197e355865e8e4b0154668463d8a9a18f2168c5b106a20ba407782d08e3b16c42c985be89c7135c27141198a3e00cc08c471b8cae1a763a4869c844b083402882248e131c24293852318b11c265a4851f16951b9606386b08d9714c466846bb806a0dc2181c02b02d60c0c18d46938a621a360268cd08d0702ec1f14671832e064c1f146698b5200ac0c881f08cc31d6434940eb8ea219a2073c0e7002603aa11fc20f047d190605d83e48c7b083c3a6463b83ba044a31ac0bb07cd18c6295862f8afe168a316c70b0e1118ae0258ccf0055175e02983828b3317440a283088aa703fc0ecc203024d075e0eb81e503b114fe22c812d02a1086e28e821a89e3151c02f83968867092c206cc9d0543021c10cc679018f1d2c32040598a2a016460c85310a5e2ce460482050082031c10e8059183214c459c852b1a25046610282c5043903d60258156818f19fc31a86b701ea031c60140f58cfe18d435b867d0c621cec33d862f0e52016460c852f18120d642988b39008214b460e852b1836145430882c501ea0dd42ce81190af2304207ac059183214b460e852f181214ac60d851509fe13ec1f58d0507ea304460b811907ce345424c85c51829031e02c8c190a5e3024298852d0a56306c67e8a9f01ea0fac1fa8c11182e07346828059183214bc60485310a5a14ac60d8cfd153e031c51081bf8086048407140f580b230642978c090a6214b42958c1b19fa2a7c1ac8b390082307428a863b06ea2bb4222804b038e343c0af40c780b230642978c0906b214c459c80410a5a307427f84fb01ea0ea415040598a2a016451081bf09e22ce4102826304322ddc0638c090c7a18ac341821b075a19e431686410e3614fa063c5351836031c29a8c1b00b2288410c8b7700b615142788b3904c608140df850109f60abc3388b9f1a3a0a7433b82cd0c561a0c11540c780b2288410c8b7700b615142788b3904c6081420681bf018e304460e85150a0213f464e86770c561a0c387822d19960c3c2e384331a150dde0d084d28433016451084f11672098c0df8515043214d460d8d11193a19ec31787290cee18ac38780c7182215e4102854f081a30745e0828b0b7220c42cc85db0bae209c66583770aa6208210cc059144213c459c8263040a06fc28a82190435196e02581c702ad086602c8a2118120eb420681bf018e30441ae8c1d0a2a19fc31a86b706e20dcc1f683e9088a116410c8a9f182e2bb4038804b039234240ac421980b2288460483ad09e22ce41318205037e1454606805d0c7a18ac10c810b010e19043168679043518f610286770435086602c8a21181a01742a783c518120eb40df80c718220d7435d8219198d14fe103854504ae016c11580870ac20ba45e044f3839a03a2278c53718360164510853d181206fc0638c1107d633bc47241bf806a) (ReplayFast.packedGroup 6 0x16ea352c4e506221a943864d518b521232315c0b9042218aa636c0b901d12cf61928c6c86230c940b385f106212a4654882c705822cc2548ca910576298a52ccb3d150a0aec52c4b3d858e0b0459348af95460ae459e47ef96ba2fd415c8ace8fd71fac45784af0fdd1fae25684bf0fd51cd62ad8734995332a46a882c705762a326a8cbed05722b226a7c5930c35123e0b9848e82ff07ec0bf4d4d8bde17ea636c1671975310655a873f18820fe46364143828604fc0f84d4b82d232ea6a4cc6915920fb462748158aba0eba25ec4bb097a12ac40a4d47877e012405047c98f9216443e24d31885e121a689c40f08251f7e2ca87de991b32346254691877e1a42684c3c30ae1203e25d84bd096a203a65dc1fb1a8d32c6008801b01d1326e08580e6988f06540f84907832a0cf2200cc9b080115ce2c0829c8ae315c427c8572920732c408948ff820e08dc16e460983fa182408a48f9885e122a31bc4d702d218dc27248ef80b608b2473c1f70eb116fe17485be91b3011404e48cd880a1b6e36d8706917b05cc246488185ba08c411b832a90a7311c16e47fd82120b723ebc01d02ad1dde19487768e6316c411487308f53012c0524777845e0b740f7831c8ee710bc671475b82120b6a38bc0d50de3194435c46ed998a1ac2375c0750452153c14446d9808a2d2c01546d39696026a350cccb09c51a4602483808c7704e40ae461d8a76088a2fac6ed0e0916ce3b88372830b1bac38084e4822f23fc69888e711fe061408b861d120e12ec101835712061ddc3b984e30e0a1c0c350871711020bb417285b310a622f43fe832901fe0b74466863b04e608c42fa812711f20374334c0df0cd1187647f8d31120623fc30e88e6832706440c9802a8c3b045c30e87fd030a32f448384bb0b22138c38287070d421cb42df85c30c4616bc2d888ef117a040420882dd0fae236230ec4bd09c61c0c38387170e5a241c2c885bf0c3e342430c45b3830a080c483835705da0b941a3859310a622f430c80ff0c3a18ec16e4401862e0c221c6c6f10db10cc60c8815303a506062728d130301045e08b87a9071a240a165c3ed17b10a361e481f58b66101208bc8ff0f520cc448181f50eb622044738417083604241d282db051a2a3405c80e5005a045c25d8906822f165468e81170e061c1c34886d30e5a0b2c20085bf0b86098c29485ad05f21c7465d475b8f521d6c44048fb80a232ca3ebc55d0c76214a38eccc50cf118ee1908229045e23343eb816706210cc60fe88fe83eb22f448187a903ea23fc483863b01920cc42c888e68c77241c100863b1a3a1c1c396871d110118ee0c284a9095a23ec0ea433181de16c439b41f591ce1ff447f87a91206241c25e8d1d0e0e194c38180eb019a0e340fa8d090c7506260c48607066123460fd8d3c8d931b24383438d85de22020c2c90711fe239c0c283410692220446886070719348669085be9a8f1394689817e8eeb013c1c047718d021ae2304ccb109c9125e30483c9092d06be0b5831c830b241c3fe88ff1102240c1a084bf0b2607dc3ba877109c61c0c38380eb0da61c5c39686190c36187c2dd851911ce03442008185007e06ba6a2c4a7094a10bc26a4d43802a0c226a0c04b01c50e366988d3c830b07dc25f84e30e061c5c36980eb0e021b5c06885971a7a10040d681af07fe186c30f86030c0a18040ee8185030e11642ef873919aa1c3c31483dd071a101a69fc065047d34f625d859719c918ee31d81ac9a77152c11f4d398a6e088a69bc197094934d62a683a09a67181424b4d3183f61f5a697c0ff05b534b60238cd09a5306240d64d27808e1b2a690c62d09c91cd62d785c08c5b18b439a46558caa045268fc0ff013d345666486b499df1bb42404ce589c61864665c7170e05331e68e8cb1022932be12b8b3098b301443654c1d8e261c0247dc19711f518de31b87009697018403181f08c6718cc3394ac38a5615aa08bc1171a391cde08985bf0cab195439b4a838036026a3adc0cf11cd1d6625f84e28eaf011c1104751828a1744185474f81f632ba3a5cac3047d10ce01984328e930af454143b58a3e0ed23a2c5271a29020e28f80828d3f0c9434f473f87e6307239dc03518b11cce1628cee8e630d44665470b86b22d2a35dc3590d751bfe1ad8cc68de700f4672421b840a086a356c0431a4114fe01f853e85270824149429184120a421eec35d07b90e461ad8390872f0d6c1cb4311869e0c42116c207045908ae103822a85a70d4416943d986ba0f6210bc205042d0876102821c85fb082c17e437186b20dc21b6c35906d90dd61ac837488530d7c214439386b60e4a1cac35b07290e661ad8398884b0d7c212442d86be10b2213c35f084d125e26c8496880b137420241e38d5a078a352c6ad0d49195635686548cd71c2c33546dd8e161b72355c70b0de519963858664801f1aac007469b8d561a6a340c6ab0d01194635586508c8f1aac32346338dfe18ca37dc6ff0df5193e37f864e8dcf1bfc373472d8e661cc236dc7330db51b2639986c88ddb1d1437646c78e8a1b1a38bc7510e9d1bc63a886f08da71d4436946918ea21a42389c7590e2518de3ac86368ddf1d6437746eb8eb21baa36bc7590dad1c56396873a8df31cb437c46f78e7e1bda366c73f0d991a5e39f86968c971cfc32546958e96)))) (q (q (ReplayFast.packedGroup 6 0xb403d845116b6004c016807b0196114464340cb802600b403d8451190a098c28a82c7193a19dc33f8cd30c9e114427d80cb07ca100c32f8dde819731ac5f7810f010b02b41f980d480f72c444f784fb0a2a293403d808509f6145456c80cb16050c36266819709a9036626684d5032e129a065c3e504c60b1c64e867719a6100c32f840915f9021656d8b0506ee0f9433b840319a6197c2048afe80f72c4c56c83f3015a098c1638c9d0cee19fc66a864f0436105406a407989fa13ec28a84f9005a0054009801106be1074042807b019601e45278a3f14a208142e283770cee19f46668cd30dbe1c543a28a47076a0f6452585790e1e150c52483a108f6036452283db14822fec671832d06190f6e27e80150666338c18643d987ce0f942488403084a197c23d83a114910ed615d8a4286ef098c6c5407980f22c4a06cc2630b8a04cc3738d8a80f313f427d851509f2036456c8263058e327433b8cd306ee01e458383e50812100c32f8b0080f3098c1638c9d0cf6348c33f864f0cee3354102835f015a15e41f9807909a6108c1ed437784c60b1c64e8679198a19ec6918677040a0d7c2e283b509a60ddc1ec44d38af20fcc387859b0aa2242a1ecc41d15f60e846718308876b171413182c7193a19dc36f8cd307ce0f94248840308561094005847b07421bfc57e40d989f6145427c80d90cee0ed41318dae876b2b7456985c502660ed456b83e707ca1024248840315aa371c2a183ab00ba1b8435e8394876b02b42bc83f312160eac56a839f0742100c23d83d9197e10a206cc4fb09f20d7c36f80d915ba2b4c2e2820b0266371c214849108f60f9c1d08ad715aa02b402e862881b3145427d80d886ef150c1d5870f121616242b0421b815a15e46ee40d9858e098c64e867f0c9e081457586df06be04cc6e3807909220f9c58140cb89fa13ec28a89f313ca27d44e982c70b8a33cc33b867f0cfa333436f864f0e2a17843a2860f13d627c406589e91b8e12441f384d313da068405683f301b1032e185832d0666032c4f3407b89f6145427c802d00260044445807b13fa1714097835f040a0ed44f1821b085210ac23d849107420f9c4ed89dd0a8615e424984f713c206941bb8ce6843708143748cc90dbe1a0439c821b0de617842ef85550b1613da1daca3b0b8a04bc67986770cfe19f436f865d0e2a10ac67383b5092206842698a3680f7145403d8ac48cbf150c1d5805d0729032e2bd82b5159901ee27c8515140204bc27d835f169e1ba432f8ce7029e235403d88dd0eda032c0074b4f8b8a04bc214842b08f612441d083e716b22d3c5a683f30756242a500c12f06be08141318a00958b17140978a6104c60be433b867f0cfa1b7c32e87150856339c2f08491034212cc562431386260902477c54511dd2b162698ac49117222c56545638a860eac2b1488b9116321a500cd8505f1222e4458a01058e21da445c12f0a2a00b41af8b5b040a0b1c1318c9d0cee19fc327888b00f302b41f9862901aa01e4485488b91160eac6358ddf9bb2318a6eec3f307b11bfe1d586fe9b0b19fc32e814f11aa237403d8d84810b2c44642812f0a2a00b42e28c8316ae2b1c51c8205058e0214379842b0cfe19f4248865d0e2a339c1da81a109a631f2042c2050dd21b7c32f86810e72053c37982f90bc2165c042890a9bb70fe41b84dd989f613e4204839f00360f926ebc04104390bd611582f50d2e1a1a6eac04b02bf057c6e9c02101d137461238c9c9b9f1a1433c4dcd804203926e5c5270b8e0be417d8dc98d3a19da6e3c1330b9610aa2f5c5330bd516761f585790b39371600682fc9b870ba41154dc18a6635ba6dfc4fb0a12178a31cc6390d7136f631486569b770edc2b44db9996a08aa6dbc01b01c936060218d809b6b00546d9c02101c536c629585689b5f0b1c64e40838af6020a6d6c08719ae15826d5c5430ac136a62e68cde9b4f0be43b883709b4b00d41b986e5010d19ce36186729b47140c2cf4da1839605620bec74702f9367e0d084d49b3b01740444d9b8bee045a6acc03d02f6097c6ac4d998b3e365e28485e49b2b004400e815c9b2716cc17c4d9180ba05ec0444d8f815603526c6c5b90ac11b9e37384289b1700cc10d4d898a060f926c3ccc90d81086610c8c9c882b100c08584149b0b19dc33f86290cba032c0a846e78dce19fa6c1c54d00e2090a6adc17b1ab5175e29783bd0bad360604e8d7f8036038a1c8c543072118d624c86349afb019c1d04d7b815a0362351c5391af51996351866502f935ee2338c949af301241c14d778a6e1d326bac0ab01b135ce010815c8c97192c33d4d718a5a17a2649c1c9192535be2e685ea9adb02e414c43978756150c02e83969ad7172c09984289ad311946b3c13b02b90f0602483c107053596023853b19a116fe2d885be869b0d3430387129ac71dc464e4d618422083c16c46198c0e18626afc53919b935762c0859e83eb03e40fa48cd83fa03c446684e49ab700cc12f85271ab302246abc21905f135560b4866383f605f4331870509c92f0e0cf84a2967703ec07e802a851f07f42724189868e0a3c0c441ad897e06b2240c1690bde120233ac6810ce9288e12f8b309427332c30d49fb93f6284c59d825b1785284e1348263164d27ee5098a2304ba27ea6a9c7050e0e1d0c39685fd0c46) (q (ReplayFast.packedGroup 6 0x3e2655ccab1bed345e0fd81671a2d212e2ed884a99570a8c15d8bb0941309741238a08963b096c5ab45fb84d2094412d8b1c85370a6c16bccab05ad05f60be85fa9b870ccc14d4c07980e045a68bcd1709c51a860b9831e8c3707cc25f86a10c3534a63f4814b10ed06ae0d584e295832b046fa887e9583370c3cdc2e505de1e6a521c05d072e290c043479785c222ea2ddc5590b751e463cb82ed0f211e7e17282ef0f3d13c62788422955707ec5554407880e0e2445e434383ee0d0c69446a583f61a92518cac11461385e2ac8aaa9c2b156408b4e1380ba37746d54e11999e05d22fec5f1064a17f2555caab09c9229e45384bb112d383e51c85b91475301e59e886c953b301c5518a9b07d62a7251ace0f146a0fb44f14e0f87d628ca706c5470731382e1f5870a854300cc08283ab00ba0a82704c17306390be602082f89c0f36e433b4e05803a02726c7c0411b1d380e5da8a0f075a2eb2211c547084536ce6418ac707f231326c7cd6319f9192e01c8d8f0c9632726abcd57010d353e51d8c4f075231823cec79d09490bae175878e8f4f1e3c17587a70f1d332e25f88e71996353a3c7c78f10a11e9e1768db285d721fc17587a68f1f2074177878e8f232084177879095af2b5c1214e0180020dc2462c7a305de232a3d8c8c505c61ec23d1c1170f0a0c943d14aa5954a0b0460f48cb822e232c19287d494ab01b412042d794aa0b5a070c0b701c12d4605d80e494cb2d2453283ed16a137fe0908ca88f2737f4654478d8f260bbc17282ed0f1937f613c87569227164c2ca8912918320dc42d82e1118120de17282ed106d37ee0cf833e9237246c2cb890e93ff01c411f49f793ee094c4ff46e58dca02326fcc04f01d137ae6f589fc9bef2d641548b22964b016c6c942d7964a0a9c532410382060b5a651c54513de328c2b04a5585820aa452a4a31947228c4516479d833e065c1a547939bee1e4c170879c9bef0b8c175883c8f5b216c17587ac9beb1e9c17188ba9be718fc0434df18026006c0504def96ae094c58d4ded83f613926bfc0111afd37ae1288b1a9b670bc43ca40e1836e0382449c3eb0d751b0e0258db28d1f0b9c433422b8d1e08aa278c6890d8613c2444c8930b2222226f4c0b7036e03a23cbc82105e21e5a6f3c9fd168a0ea45a64de580ba3692364c6c909c9378e441859110e537860e5815a85af02e416b4ddf83de049a6eeccd7010d375e2fb8c869b87219c17487949b67071c6d981569b83061443c4daf839a039a6d1c9db09c90216327808481b717c42fe40d781b6000c06b4d93806a364a6d0c3c30145364e0438d918dca1aea6c5cd0109c91cbe05380d48b7717c42dd85fd0e861cba5a1c0ff05ad2aae383872d0b75297e55583eb154d297652f8b4307e6297252fc3f907d6297a558c3ed1561361605c80e4920f07940f6812683370cf4483819b01d1292e01a83ad00b627bc52580869aeb048402180e49a6b07fc0e74d27905e217c2cb88649683019c1cf44d389a60dc252dca5b057e0af45324a5b94b60b045a04add80a20882548c1ff024d19f602d86af0d721ac465a8647198a19f23a7c1ed0e9d06060fd81808c6f07ec31b4881820e2202181c50f0605177628f85dc8923145c248440180da10023f7ca910fdd06b60fb81ac920707f4481490b807236ba2cec03b1215125e28d8adc882b081420a428d8a42167207cc0f90519063e0c7849699fb14a467e423388ba37020b7c16f04650416019810491df095c477473b86b21cea379c2050de533f6020837099e714f43a64cbf93f6096413389fe98d712641f34c2b85ba0a62611c0511b410f0629783c098430a04298828897f702e405a82da969f138c36d84069427164450988e681c7008400a81230386038a583c19709452c160f581e703a12c0613f80a280d701ac0f8423384660c72511c26504d6288a57fc1ff01fa07c257ec27d1a4d2bee08081f095d72bac1fa83eb18552bae61183ef1841240e17480ef12063472078c0f10b5e101a240c0b9053d06160fd818509012b761d38d0e95b7173c2f24ad786660c6a56ac65f15a71b0c33f4acd80623642562c1c71a8129461378d648cb3031c32c4a4f807a053a525ccb50c7d29260208d92948b02e414e4a438c8e1b12520cdb518a5177630785dc85eb0b3c17a4a3f8042055a219c05b0865280601c851d0572097464e49f58a7a33f24f9ccd5043527c60228cfb02b927be2a2805b04ae08aa082c51d020927b628e8c9c8b03160414f49eb80ca02824f4c5291bad279e0238cb293cb35d4378870a93c3017c2a3839493bb07ec27189db9a0217f24e9c4f91b45242e1f6837491ab0efc6bc4083856a020a07bc5cf061503ce07980f70c51222e29d874c8edb01046b18374844f014411347458c5a170238dc2cf04551bfe38a871e8ddb04e462946e78a6e34b233ec5611b86021a2efc53711f5162e2bf83e08b13067c19e4555841e0834141455180e234d2270c4d7096e176c27084f79a0217ea17ec12d0b8e053c38d82fc89a71bb42b0449184d23632211c05f0455105616386f287b7167c2818db087b315241cf43b59b0e10921bec2c304390dee2bf83e481970a74281823e80f7160c1f34079809e012402a8053005a004c29c853506f60df4297807900f6114451e8013005a01ec2288acb0026) (ReplayFast.packedGroup 6 0x19fa401c803124e12fc4904e8d80aa3a324fbc20713ed381e0878e748e2f1c5c35d4535825e11442e2842a89d314d431742919c0e13a4273822b84560a42703cc9d1c0e19dc2768ccd0521381e7038c9c9d5f27fc0848e7c9d1f010c7474ead832e08040e84eab84060d5a754c55913953a9e28983df09493a962e68b06978713545e14ea3833e0cea6bec5491af93a8629c837e9d3f3a5c4e34e9d9352113422989bf0932271a51fc013147d34560cf84a6870b014c1c241598a4a345200bc017004e056274dc4911321000e26e84d900053a661c889529d2f115c4ba4e9580763a2c67883708afb137426c80b30afa0f7237ac3d50dea131a1ebc3911365000e35f8cd30d9a1abc1eb800306e13a2e26e84d91d153a4e22989c6898f136426b84c69a2b11341b98d151d23136426d85c508493a3e05d802a8e17136426d844d0b8a3a3c38544c78c1e131a747cd150849361e6c38e849d1b14f41c1400184ca00021eac4dd09b215e41ea439189ba136c1c84e8b815a0f5a744cd151d093a1e0d484c89d0b136426d812f084d3a0e1eb86f599aa1bd2740c13b0055374602e839285f7172c17d4cc18a5237422fac0551981120e27285f5090534b669684f91a7d01ee062807a9cfb01c473e4dcd802a3732011c0170046039273fcc97048539f62a6839e9bdf28c44224da79bde369a2b7c50309f615ba21dc5db022d027e13a8d02811b0ee404f408b8876129a000c08d0002022a4f2c3f913c939ee50c8beb075a2f4a58ccb190ae1322629e838498f7154416e4c6f8ab2214216fc20f05bd124e6378c89092631ea58cc2810a9615a2571cb1917a52b7e56f8bd517e61164571409f80ce027a73cc053070138be7178cf89cef096c4854e7580ba16e428b82690a860eac6d641dd83ba1012739c5350b3d16ce22c85b2880304f42004e658a52399250dc1c91435363e2c38d8e9217148c48549ff8a9a27fa1edc52b07b539c612782671705369e5978beb049a2dba67ec52b0b451ace37b86b295d314a40208da695bf33f4574845315bd33f622b845517b532b66568cfc9cdf377c18e4e6d81fe049a501cc1904a62dda2fdc5fb140538fe4838ddf1c7d39ae28e83ab00ba31d2734c81f105a1ee459e8830995b32b459182b514c133f65d88ac9055a2d62504caad167e0ab45d249f780be18ca4f4c2cf149517ee2fd8a0913ed16ce4f48529008216ca3b8c9e90ee233f2733c52717f13996290851b16b9315e28e85230a52315a728cbf908b22b9a525c257149532be1258e5096e3171c2f042af97260abc5f64b1997de11645704a1b8096117c6884a039632286c50189f896332dc46578b1896e3098c1258b709cc7286c13089f89ba700546e94a0384c609345014e618b8a178272fca1d1cbb27e41578a0a9cb728645b7824b165d39665ef8bd30752286272bca1917d6095c5b74e55816e03a2729ca19165e098c5f5493594422ce41258b768abb157c2ae89349ca3016c63a4cad855e32b26abc5230a2e2d5a643cad902f62ce263ac0331aad1b9635d80350dc92db66278c87089a31d22e8c05d00b62db20a2c5d10289363e29087089ab72f645f083a91439323e5ef8bd3074e2faa5ccca1917be2fbc5978bc115c201746ad46db97321b6a5c8cb8f055e2caa596cb2d055e2e425cccc8f17320aac5994b8d971a0ad45e74c91856232445cc46db971a2f3c1578b2883eb1b6c0fa417d864a05f2585c4e50ab21d122e0c5590b812bde585844d15ed192e5468beb165e2e4c28e864a9b172a345e98be3165e0fb4621c5291b1d170e26f862d0b8530d65e08beb0bee2fba143c20f041a0a1a2dec72d0b79192e156864a986330d42fb8c3091f323e42684437833210da620cd8b1a992ad61d48ab68e7f2ad4620873f07f60fdc621422d80be08b2727c5e71629182e6da80f4828b051422045f98e26182c2fc4e0d80be3832726c0430139392e02c8568843308640444dab874e36aa364c5330b3d0ebe36483ae9c93164470b4437894e129421b84d49c8f306c2dc8c189c8b150c2484a4d805e00c45264e4380ba1036019840c9c832e141678bb09c7f2bec2094ddf83ce377a181c16f060535467118d50933b04e44ce8b3a9c7b1314259892c9c7714846c9499d8a1e0c222e7c5cf13391eb605b80b503e11e463c887ac95972b2c1538bb28d5303040f846a7836203a2335c7cb05ca1f5230cc47108f217342f243438976138a0c4c4bf0312186435482c10cd60d0a30cc34703121a9c30c48b3864a22ca71cc2a9150138de08382dc8fbf164c3ef4e3585da1eea714c5930b2a23a2652c5591905029602680a494b3329453c48af94b222ba4edc4cb1c51036e19280da8f1f13942f789da85d71e3c17682ea9c67083c10682809a03096c503417d82ce17c40be40db83f6139468080da89c307ec2704e31841e084c18c45ff9a0217fa717c75119c538b62d28c86956330b45588c269c57006401280e89c5310d45834e278b72313a712cc1b18120fe454f4e2386ce0d8c24346eb84260d9c2e8851281b71a9459e86eb01b5388602180a09c3f306412e8b389c3b15642af882e9c370e8c1e24e198422083c5a14def9c3237ba694cd290f7d386612e8247170510c62188486997f32fc13289fa9bef12d425b88a0871b0fec55b418f817a0a7207cc18f071a))) (q (ReplayFast.packedGroup 6 0x160c2cc8d148ce738f43fc4023804619ca353c3fb17b1044e0fe81128ce73ac4532876280d701bc0354655832607422c1c0c50b060a72034c33f03e20b5403442b983fa331a042c2b9021e00cc0428e76844b09ec11246058ce60e52215c12f085502de02580b70d4d138e30284ad0e261c0427145c188be33820fcc1f9010219542e0456d8a9609dc1e1856c80330064429478180321e023aac0191d1d1d3e00c8ea68cd3006433441938032064a0d7c019035d1b6600c8b3a8c570064315461580321b620b5c01902d516a600c874e8a2700642d4408f8032023a015c019005512c600c8512804b12c42d785910c0a00943aa86148f3f1e7c3d84a6794ce0ae415d8ad0951708341078da694eb0834108889286df00ec1b74769841a1da2538c3ed1d2914460208cc086071444181436580820d921bec03906f906661378d2c811706640454a57876237623cbc05519110bb61768796933b084c4ce4a438756290a509c34719951dbe25d8a128ed7098c735475983e61d6236dc2cf17510aae53a82ab14ad143606785950e6d1406280850d0b421d8c3b78109041a084417286da82131dac10782111686042216fc255163504263b5841702120b7a148c05f052129961068211195927de2a5827719e91d9e3ef87d48dbb072405d8d4085eb0aa417a46ab8a8e27da319ca8b17a20fe45f2460382f62862300c52506e50d8601a83608a17180c300871089c317c419284e089ff2bac6168c2707d230da210c4a7061a127a1c5c38b084218ca1e4c327022d0d0e0fd834283bb03fc75b40258dba1aac1e481dd1a65007e5248c4e803313fc012850b003e0a742d3876700320aba531c101081d224e1518b2e855f32ac1578b2e855b32ac36d42a3854629fc15c8b9285470a8c1568a8c8edb098452442f98a520be233accf10435143e292851f189d10b626d84d90859087610285230af219d410e45078a521db2267cd49099e30fc1f98ab6899f0fac1fc8abe803313fc00c8cb2895715e41f5859a89270fb454643678a42224a123cdeb048e34021b2c52919390d8e5e983eb17c50d866c88088845b151c11643139612314458a844f18ed03e625580f88053072c23a401f86c60c4c10183610eee34bc53180ff00520d5c19a801e80530d8407f8a6505b9007e0148203003e29c40f84361805200640ab8a6306ce0d9468a850f09fe179428384ff0a1616841b0836708ea0484267849294e3388c0ba4a63804a142c5314a6584e6141e715855287ff03441ff431386c629943bb81ff01fe007c012850b0a0e0b74697829f06922974189835694cb143c01480250a160c2452e8a63853e34ba1b1c363082d29761a48c9889270d841b283670e7e3acc24948f98b5e34822c0c6d50e0e138a1b1c36306ca160242dc1eb03ce074a41bcc711896113464046c784fa346a2c0c109081d0ebe52e8a6481430ee441b80a105ba03fc05140a181420ee405140a1877220dc42d86c7014239f4033875b1c420e246f880750b0232a441083af105902862a8863d02e6019c7578e210142012442d840b024a311c47c85a50e7e32a4411485b80ce29c2363c3b910b601d4176838910fa0bb43df86c710e1216e1dc807510b6045a47cc8f909a91b1e0fd86c690b70e2447e87d511ae07ec76b48378b4a0ee442d8a6300ce02840238e2100ea0e2441b8ca9075f20bc41887b903f60eba531c3b900ce02840238ed514c5216e1dc80670142011c76a89ff1b4e3b6241bc83710b53b66431883b05ca20b21d7c559075d20de41b8820835707dc25781aa9daf157c1d74ed5877215c2732cd4509a10b9e435882305ce2272538c0470141298e4ff8da694a7294c1238a6294a729c412e8a5282ff059c192817e9ac714a46b14c578ffa315a6cbc4fb1b2d315e39382d8968f315c7328b490a2e2d1a6b1c0411ac53b4e0f482da9ac7358c1b94b5b96ae17dc5ad4dd79bae320a5c4c7fd0e4d2c7e5c4825304ba2c7a5c4cb5d048e2e22768c49909a13b3e26a84d11d9b126423a4437886e1342531c25314c53b2e5fd80e49d9315fc6084ec7820203ec1f24ec596ee0b3c5cf4cd184de33426e2cbfb01d10cbe1978dc5052529262948a489923099c12c8b56973703fc16e4a5b813a011c1414079870201e41bf48158b5e2aaa363c4e50e0a1b1c40a4749868229e43a48c908e670d0439982b714b51cce3998b3305862a4a0a2c49902892a565fc8a95056a2e6a1dac3b5072d3aee22e8eba9d87011c4f54e07805e381a205c4091cf902fe05f840b07c53b0628284fd0ad13afe2348e789bb3376420483830022004c6c4839e9d7b10241cf4ebb8b9a3ae624c84409d6f08bc16e45bb864a16ea150c26305413a060e986a3039d384623c8c6b08e937262338539070d0df6293837c8f0707fc0e94781808a3a023bfc8270aa51df602d86a98a360eb46d240bd853202f4354474585d216c43a2828e8ef7045c19388468ebf237421d88e885f704cc6e482fa8de32b3c2fb8ad08bc738440f840d38de2034a249c4ff0a1e1d7c3c0877b0efe1e0c3be855b0bb6178c2494769842232b43b44c8b8a42146c2928c8a8b3f14ac75a859e95db302460a844f15d924fe2ca8597127d3ad628184fb0ad53ace28384ff0ad53ac628685010b3d248628184fb0ad10b7e10882de81ab043c06a4085810a) (q (ReplayFast.packedGroup 6 0x14dc65980130ae60a9415e8a7e89cf1b6c15b85f5048a01c416687870b421d04273853115fa09c413d8cb311f6275c3fe8a6d1532004401683d900b61e2c1d484230d12191456680870de2291a273c2b70fce218c13784e690c7168436d87e715320a2411785531189215e3fe84128b430adc2d087e7856e09b43fe8b9b00e210623c3c78709ce1e1c36d87e7153208bc75588c48fcf1e1c2d082b68f0f0af415f86db056e17d413d826d04f21e1c55d8acf16ca0eb44f14787856e14dc1368d5d05b11b6e36d8b431d561b6e15b874d09f61f9c52285311aee17d41368279107a1e1c5ce8aad0616292c36d483d854a0afc7018ba48fcf0adc0268bfb01ca0adc6448b9a8f1730a41608aa88e83309c1608aa686171b6c5ce8741075a0c2a338c4090ce11d2e3a082c1155e0eb4553474198720eb461345a186ae16847694071856e01c4392882704461d5c0b0853717b9139e3a0835686170aa45d3418990ae20f43f3886303122192038c4e700e232f2110cc31180501c62738071074a0adc13d82790bea1d2c5ee85371966004c185857304410c2e18582dc8e970adc2fa827904f601c4026874d1aee13ec3c5874b1489231e4838d348e972e6c6c244e780e20adc273853104f63aac1ab81e503ce07a416e831d0e9a32cc00980150e96231453b474b98560a7419d85090611139e03882b709ce231c3a5828906ae011c0f38cb3063a14dc4628a988e970adc2fa8071074a09e45ee85a1044329a43a5822115020a9c5d38a4b17452f7603883a5175b2d944eb8a6d15020b0461c8a4b184d231e15b80990aa63aac10189070652049c2d280fb14b20a6414e833b0fe713ec28487b39a8632ca273c4e701cd1e2e03883a5174a2ab436d8b9d14961e1e5d382a918710b8e3c3878b05c6231c1a387f28f171e2c1a387b289cf0adc026824500e20e9408580991d56080c2088e55065217d43a68d77173613ec52280e91962374c32087ad02ea35142688ba5155a1b6c5ce84ff09cd2e9615282bf16ce2ed4507ca0f14962eb236dca2905522832273c05b09ce38ec36d4b9d97460aa46134b7d94761e8460d49d794520b044eb4a81955e292c5534a69854a0af45348a8113aa292c53d4b65857e0af4539c9e3159e29cc55d8a4b94960b945ee4aad96ca0aa45be4a6d94da0b045be491381720cec14c47a399c22e923a5cb65054e29b2110ca0d054e275a038c2b719821d2c0388c05056e1e8c52c82210446004c02884fb12260a7a3d1c2b71a721d2e03882b704da32f2185c1ed03d2177c0e74071861601c417545a18a6e3572185cc0500e20adc136826f06162a643a5835703ce1e7c2d08aad058228a461c810f0bee1e8c5ce8c3a955b301455645a18f0e16844658b9d8b9e0c6a3a5cc05056e09b41858a9900e208bc46246f18582043c51445a18de2045a185c2b704da14dc6598011002a0d5c6ae85a113a607940f381e90a120cf416d830b0e951bc615f82bd0de12a6654c82bf057a2a8a559cab3155d29de5ce82a5057a29da602c2b7104e0adc1368cbd00e2039a3d0c17b16251e1e17782e50f0e0d1c3d04071856e33040384a9995320b04602407180e2329c65182031926049c2d280fb01fa032c52c4ce1854e2ab2665cab10582297a5ceca99054e2e72663cd0507892bc66c183c480e30adc0388c930aa51b963728af09927324c15b4071824201c2660c27102c1329e15b88271947322415b4c9983e205ac73f4c9384de1d5a038c5f51a5e01c41e24c8984da3aaa643c241032631c60b581f080cb09dc03242b78b4a0ada61bc1ed03d2074a616c1c3037207c2273c03500b6139a59fc0311ce92cee13a8cfe856f0adc59d8b3e8eb71d6c20b4be58756384a273c0871b2618fc2738db894972f741778a4a856f0aec15b85a5186501960328e2097c3103c20b44d38a36134a5eec05b0a8a09a401a851b194615841718ddc97a3016c2a28dac9753010c6c24ab38bee2aca5b8c7ad01c92d0e65e80e696770afc5ac4139827200aa59ac539165b11846b748b3822e22cc3e54b17966a329c5fc4b0d965a2f82584cb851c82108a57cc35b06be2f7257bc02100311b960bd82650dc9239e2308ea083eb07d44734af386520a04610874d1cdd2bae199875092370eb41318a488113017413583ab02f600c404447298a4a343a29fc4590a7e1ca4300474788d6324a2fec5fd0e8e2c342298af28e8f111c2248af88bfb2bdc58b417f8bfa1d1c0bf4913840206541a481ce9113244c444888e9227244c48d4ad1966a2fdc1318a1e8947128c1f14abf83e2064c66c4a8387721232532cc8713f9085e291821694470c845118cbf1cc512f60a5817c895b06c466c439f80d60e7a038c071009a02e41088d8501d2048c08d84110cd234120d1c4bd0959054609581a302a1296e09081c901cd06ae03282771a75062e0c581aa93cb13f42b5492f948a13ec3a645e98a0a17a2402c5b905e9196612986588faf0b1c1fc8c428cfb14cc6ae4659875a19f439d452780221f5a15ac2b513c9055e0228156829b19640a644af8a4e2dc2256c4af101212b440244af895e12fc49746738ce62402429c0111b6d1fe60098a828da7010c36947b193fe22f234eca5b014508962988224865f171c28f86110af6178439c8ccd0d3a0cba2c4c53d11f5067e0cf85890676) (ReplayFast.packedGroup 6 0x2bcc20083c483ef001c1cd81890b4a01c41a48201012e001c6ef890715222bec57f80bd05ae05cc2fa81f7047a0adc11183a509f6066476382c1055216e453e8a7b07d60b820fbc0710312169404b8201000e0d246ef80bd05ae17d44838afb09ce0a2457884128333169404b82d70bea05cc53982a7141e2d9a0c4c0070736001c1768071069616940c48097120e080c6ef8afb024e001c194819905120bfc2aa8235043e0c6c1998301096216141e381f711761fec48288ed03ea23f20fbc5a500e20d2c04b8ddf03120ca418d83330332080c09382ff043e0a2411a8555060212c42c283c702e6001c1a082e50b7222fc14c88b511721fc4509860d03ee16041ff4189800e0e6c04b800700e2139c1a5818905db0bb42c641898406049c483830b0512062473f42e185c2217a23bc8e505ca22d2170c2e1118510067178d0487371e6c6fa42b7800e23042fa822309f20e7c5184189821213e428287b3067d05ce0b98e39159d05ce15382c11769025e003807103120e6c3c683290332013444580e10f3e36140738dcd1b5e039410081c7017633cc3a68d770f5a13f40b984a5088611dc15b809717660aa46eb439b8312001c03882030736083402688270e9a37a457984fb148a100406e85ce880337a4074834b0f5a100419f45cf82d606fa1cdc1890332001c2738cbf0b190bfe718831b06960bfc36c419986520a2a0c4c00700e206241cd878d19e60c2a0c4c39b08360624026839b01ce0394100801b0b9e06641e2424f84ca093c503439b840601c40c4804d000e37a4413874d09f239fc1a98288853322e445a87cb11a222fa0c4c00700e20624185878c831316941cd80070d3a062406e8299055d06260038071068232c411e85fb03120b9441a87e3107620fc41c860703ee34f234ec39b000e01c41a48cb1047a17ec2c6c83305ca2142175c4a30e7d0a56028899c821307a408441bf8246046c0f84109831e140c73f4007800e06fc69782ea80d301c407f8203012a0b743ab80690d3a0d2a034c239059a04241998295066a05ac03441bf80e2001c2c687570b4a06fc10083490d3b32a41668109017206dc24086d31696140c07f863d05b9171e52982c1163d06fe2c680070eae134c2c680b9037d16362c68553000e0baa2c6c00705d6163405c8007059a042403880ff04061dfc16e88ff06a608e465f863d06960ccc2e38cf9063631ec0b5804f1bdd171e1668109000e02e407f82030b1a0b7447f82390c7a03a402785c68c7b037c64345c7882201c42c680ff05ba0d4c11c88ff06960ccc67c8e1a8b1b001c1758b9b000e0bac038800705aa080c2e3877f0c7a0cac65f834b066a07c452a84f90b1a33746f7458d80e2001c16a82030b8e02e46fc858c8b8f0d240db848103e2140c52a458d800e18f41e244d38b4a32a2211cdd301e90a962cc8486840f11542fe41078bfa116462a4007800e34bc3ad409797420aa460f4007812e01c40038349020e011c1378740820f025c00380710692134c3bb85a50aa61e440388097000e0d24269855304da02963fe8416800f1ddc2d28097059a01c42fa84e70f160a2402386f119661d0407f81070a2a14ec19980a50d3a0a2412283a5118a2a94152800705822de4605803b06e61abc65a84230772303a003ca6b152e2a6c5508aa3040e15142e383590b72158438c8721196a1c3c35b80070b1a0dc23c5c09704de1e2c04b80a509ce1ddc2d28791918a1b923c5c553009a37123c3c7a114751e1655c89de8e9701346c24741859a042465984fb15ee0a7a269c4d30e991bc613782dc8ddb050c66f46e5953e0b0460d46db88b2115c625456f973e0a9c54f40978b4a15bc2738283051608c404b8e4d115e1a363bb88c4812f139c2d28097115e1ddc2b788c4812f139c14580970ade3b2a344cba905b10af615e87848b9f373407281750f59168658982bb15b115be1cd85a51bfd14de60d82bb1671139e1a9807089a713ec2404419822e1f4446486a511e50e6e038830b86a60a2a15fc02102e90a8e1518a61054e2c8a15ec2ef0fa90ade15287a505de23d2152c43b120a0bbc3d541998736105a038c2b700e20a9420c84e7033214c4365868d002629642b7829c83330adc152875709ce134c20c82b7054a1c940cc830b0a6e0afa0ccc19909ce134c20c82b7054a1c9441e82bd0a6f291427d868c83330a9427384d3056e27fc0cc82b7054a1c9451844e7856e0a940b08501056e01c415285cf0b42139c20c85368b9f0adc15280711d86139c20c82b7054a14de3928537104e0afa2d0c04700320b7400e8d1e89cf0a9415b875709ce14de1528071056e1e4441387570aa5139e20c82b7054a1c9441382bc89a70a9403888c088330adc1528d3885c709a426942a58db60a9452c84e7056e0b8c2988cb300260a7428180710ad10b8e27386db054a296415b807108320b8c15286db056e17d415e82bf8e96275a15ec2bf057a2aec4f183ad159d0b8e27386db054a296415b807105c610660238279196613ec14e8eab19d90b8e15286db056e14dc13682e313ae139c52c85830bea332c3a08a9900e232f41ab8eab03d21e7c20c840f1b06154467c86ed0b9e322c55982c10de21b92171c4e7197a3aac1714537854a1b6c15b85f517590a9627386db056e14dc65980130ae61e8c36d84e7056e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3423c47d98afe1b223e9cdbf0d910b9e00382e68f9b001c439432386461f323e5cb2f18862f4a3dac5b11c911eae2048d89168107a60f4840e85971eac1658a928f673a8c52e84d08f570fac3d547b199be0c4a3d5c3f315111e8e5e98a8d07f22fb20b6c48d090e05b475d41a797922a340d38ae08f43160c65646e599521b923c2c7ef0f091e7e28289e48f37111c63b479397de2f4c2298be8898b39c426247919922387a3c6c8591222156c487478b924a21742ad89228f0b2f5c3b88b308eff005467d4477888a11da3b7c0a511be05a43e7449397c6124c5e9475b8fd2220c1a2886e8e93299c58b44bd800e2c320f9c1f309790eee7148de283570eec0d5431187560c42084c2d5021114fe01f853e82a300dc0a84741800e29d200ccd6100310ad601d82b485e7001c17942f7800e0bda288c0070a211cce1dd8d7c8e2f126422d84fb07ce008427e84408a1b00d438b42ef85de1432390c57f1c21130e15e85b2897312e4261880c8563001c1588bc88de3010c6db809a8dcb2cbc3b88bd28da7312c628845715e916ce5e98ae1165e16cc5f746ad88ea11e426584428d570c6c718816a8d432c7451c469d894e129422d84d48d1b18a43578372840f112c1038c488d13096450c466d8ebe19ae5d98a3d190a31445c389e917dd170625385c1094906be71881ae8cd314e446a46659672358c60442f580b6151417a44c594062f02261c4c3098a24f2306cd830509176e289848a880310047328478820f3154083866d0bf912e64078803096e12e440441ab835638246be45cf824a04740f845c783f6368c2f8886c8b431efc603887c8187030c1f1423f992e08fa2c6c537178116061a580df81ba037c015456f90fa045c6e087be848f091c72d455589ce229229ec26904ba27f229dc17102e514de510825b1671092612f8249140d123e35089ff091d08761ae821c8a531ec435044e79bee229a069c03b01a60dba23bc43f0625100623c84750376126c26843ff944627ea07cc84710862124427883301f221321f4c007178100a6268802909990cfe19f834a87b731d4595439b999e050c23a43358a060e8a12bc02f04ad0c4628e80330621095e12b8bd08623098c709424b8a52092c59242bf800e0afa185c35b0d550c0651d825f16b10bfe52f83f319410bf651d8c8316b21dac63042ed8e92001c5c68a78857f0afc5ec42e5800e397a170c007161a356c15f83a91cb90b0e29e8cdc85632fb41628b2e8557001c50482ab05860ac459042ab800e0aaa16bcc35022d0b06003873316522a1c1638bce857f001c5c842bd800e224a15dc6d9152103860038a94814b1f3c65d88e280e3148c73340078b4a001a034c1670cca0c42003c007014a05846548007014a1a4c15780071d6a01a403882c10901029615d800701c209d403480a481c30afc0708069115e1a3415d40e1857601a400380e104ee1a22070c2bf00d20aec0388bfb158a038415e42c18692039a15fc2bb00d2001c57e82710eee08d43c842bb80d20e6a11ac28118421d3204bc235050101a600380970b3e01a214fc0c1053d01a60348097000e0584654406989ce01a214dc16b065501a600380971d6a167c10185710d2601c414d80ff1a5e0b745fd829f0a960cd40f88c9714aa18ac03480e11c6a1f5214dc007012e167c75a8a45000e1a4c655409789ce001c15d82a7012e080c03882bf069209bc14d80991bbe1694160429b800e24841ed829a857f080c00382bb054e025c03882bf0aca02646ef81270b4a03f4137834b05ae2b5c14042c1817a0b5a15fc00712420f6c13782d7053a063c0098cd8857701c404b82b7838e108a04bc4e7000e025c15382b701320ef42d282bb0cd615bc3c282c10f0d0aee2c185a5099e11da15bc5a5000e025c1548afd19510aa61018e3e854f154c13b8b9a854714942948d8f16c104fe23a83130fa1025e03883530406001c038809701fe38643bb8d2f17362fec13889f70462169465c82a3036e0d2406f81f1090200ac6cb813f08ea0c4c07087d08547001c04b8777173627dc03885a504e234bc1a583331b8a00b43bb811701c214dc038834b065a232c3da8071068216843e787d30fb21d9c3b78c010bb60bf204bc007012e02644908a4515fa0f6c6554097812e1694070866a853302ec207426f8a6223ea11ac54b1cfd06264ef8ab51579047e1f48c6881c3299415d8b7c812f001c298874c800f025c11a80e1014601c40038097008608d40708e21023e37a45a540078312038411a8097000e37c413782d7053a140c69f85c70b1909be04b80e10ead062607080970dce08d40038df1031105ce06e866881c30a6404b80e10b4a001c03882a304de279c27d853b054e1b9446583191b8605cc6cd8aca854f001c03882e505520c646e181730b722b241538bb08553001c45986e48547038426942998b4a03843c9809681c30a6404b8043046a01c40708ced1c9a1ab45a542998242025a11ac007046a0e6a11ec5331b3108d604b8099000e0bb210fc7ad01d107de2fa83c48333006c15f41898ae60a8a04bc007073606242d280710692080404b80071bbe241c57d8aff017a0b5c0b981f7056e088c1d284f9047e066416082a90b7227541348d2683ef01c40c4834903ee169404b8201000e377c05e82d70652241c57d84130bea) (ReplayFast.packedGroup 6 0x84e159832e821307b40844139842604e21afc35f071518f60ff863c89c71364271460586b6181217ac5b905e912b61078c9883cb079425645ad8a8a1962171c03505c516ae2d585ad0e1d12ce45888ad09661fb2372ccc7051112c62b284b08d2f0edc039434790ee1fdc1a388f68d13064c0ea467591061fa425f887c860f05540a9802a82830c240a0830683e7045c44187bf0fd221dc436843b03e519ce5c485828cd31efc43e8d1710d908b661e822d16fd103e1db840e827b04f4182463988360ec45f0462d84fe012230fc0151c09186e0118db50ea9026604c80488c2b09cc024461380ce393209bc13703ad183608d8d128c1727fc2fd4603920e39fa2fec3290c1917864ff83c48b9f0e6c35645c395b2358c57a413782ba04dc0ea42bb920e0aec69a45bd834619ca2d9cbd31ac62cba2cfc60b026a04dc0df459b8c7223ba15dc15302aa0aea11dc50103ae304c64f8155063e08ec55f4595802635ca2c6c0ab0a19009608b885510a22124423884d109600922afc8370b1a114c2af458d8f3631422c5c1fb11f115ce2ad8d52897312e4401434591d21fd41a288ce8abf1124622415782ae13522aec1bd16e10dc61b8859a81b7045c43e886d01b61efa295c799019a1fb2262cbc5177e2c9c3eb8a848987165c2f0445799ee2a7a171c3ad05c50a6605a8298888717c44ee43c98512007a1b8cd2506e10d8e0268b5086473a34604430186c62fb216fcc0918862ce2155ccb71869099e09e830884bf099c51c4255943209545b742499782180c57042238b1a0b7c2c682650491088644a8ded0c5a1cd20dbc573055506d61f58c6482c329244fc401f803e06ec0da8161003e06ec4fd881c82c3007c0dd82231039007e0038117003e18740b0401f803e097c11083ff0faa06dc67f852b0fbe0c02110c01f07fe097c00f83230faa001c11087ce86470c8c561425f803e0f2412f81b5842a06d212fc01f07fe007c1e4822380b233fc49a42218b2a2f120dac05904462ce200fc1b507d2213c3dd8851074a21542c982210c3a08f42f3878716b21114236801e8443045c12f87e50b26001c1108e2d022e17dc30985c2844307ec08b82210692210c3038ce509761dea110c2210b3e30ca12fc59303f6001c25f8759068e186c67287070bee187c2de42499432097c59741b7849206da1b7cc971a7507166aa88f2836b071400381b482c3058461a42078a72119c1bf41c58376081c0e243238a9624d216fc68913f9081e02c822313f6340c49a41c59062208470e8571183107062d88aaa837720741e487be836b15c40da41b785be27f20b1c0ff031d05060a0833c82af07140dd81f0814711e40518474802f14040e380168143001c43b4049809204840504107838206dc0f840d389f2342a052c1170646045c42083250f75028637880488123083c18a8abe809302841df8091009227ac1e087250149030608385fd08ae081a052cda708850286050832b1a12024403a80a50182011c4f584c501a5030619580c0814b028419580911a1201d408b80d3064602943b784c302ad029608b83230656342404880751506058c052836f09871b9c712436f86561e42050c0911a120dbc1908091014222f4003807510fa21e46a587be89371a5c17944939d9e133a069c0d3022d0c8e19383228887001c40e436f8eae055e00387911039034e42787bb167a2102060c0070f2239a204dc00704ba358a048c09b012237c41e183a50036351c06082d6813702443fc8df10036026c010801302ba055c22281a108220e940858d47014e034c221836f0925110e2d286a686df132c2c587a281a72a340698bd2813702446f883a50036351c04d80c19aca110a04dc0910036351c6f887f9074a1d5c03a809b0642058c05284c3018a124a04dc5cf0182130a048c09106dd0256667815c8123026c1e18091012a0114092811d199e00ac54584038e821d721bdcc6b0a123ae20d9ccad10e5025604a869106de02542f380951a122b8c2018ae30136104404a837b0926237204ac0950cd2342424d8095047a2fac3d181b2893702546b283a5077e110e11e87e6827b050409e81f0812b02541df836f9a1206d65f58117036a21142ad88d6836b157c63741b38f1a157442f855910c10256684809b024a047423a8143036a02543d181b28147126c2214095812a0244051820d005506d604d8125023a11d40a18d090dce1c8405184930367045c46988e50ab22faa051c3a5012a024401582110985026e01180a30efe0efc1b7804518f227c40ab809b0402018c0308615188e06cc0da8cbd06560c7c07b875108dd0dbe05183bf0b661e8c1b74633877621421b7c5b306de359405183bf074a1b922d9c23d06df0dbc6d0832b05ad0dbe1b78d650b66028c6d083bf074a1e8c3c28847022e156c472436f81460efc57185b31b420dbc201cbeb0f461e2a1b7c5b301460ee445e83bf074a1dfc5718417080618cc1658a8d17a62fb45f1867506dd16ce11e86e701460ee445e8da1077e01d457183a50eda23745718a8d0b66033c3d2476d8e42124c57187f117d62f4c5e0876d165d1fc6190876e8d4f1fc454486a717a91fc63f883f507ee2a4a3f8cbf107f22a3a15ac2b517151fbe39382ca8fcf1e8c3724333995a0ccc16046339c2211d428483df08850b2e16586328fc7)) (q (ReplayFast.packedGroup 6 0x39445ec40e1809e3712060c08719ae158a038cd4f0312379c4858507045901be2d2807101c201bc2eb8ddf120e08940a3832104060ca457d81f101f603f406081090eaa1d8c18384c10cd104263b48873060e1d7c3a440c180de0384101832900e2175c13a8225048a042c0ad8e3f074a0edc084854f06420302084c4450546001c0b040e180de01c407089d30bbe080c194821e81c301bc038810902b607fc736813d00a216246598d67152213ec0c78ec701c2036409b40e19bc21cfc19486e70ebe0382084c06f00e20d4c28082030652154c09389071bbe0aec07d8101021201442c48cb3052a314c27d833d02763b1c1768873086e0baa084c3530406140403782bb120e049c2a9832900e2084c16082850a06141411481091d8e17b425183370eb60bfc234869d0b31042608481d8827b0a14114806f1bbe241c1018329041a07c202dc10b0cd6143c02d87a31b66095c3c283f913be0e2c537405b8216239402d8bd314322e4c2c68a8c80b7383c3bf8d930012016c2868a6e80df04f413a8071044a067c280804b048a042c08d8123084632e40f281f1199e03740b5851302ba01bc22282dd0b4a1aa41518199033607aa09ec19f0a0201c402582450216046c091842303ca07c466780dd02d6144c0ae80df00de111402b8c9705ba0a142d286a9027a1624659819b0a2a07041d282f503d6001c25e87210eb907062d28a31037316f44448bec833f0adc03840c1822e21f43df886d0cea110a038c5a5018201c41a988c704f60b0413a82450216080c1948e3f074a159c1de82a305c2124c19c40718b4a03040e08567074a0d4c13a827b048a32e408d8123076e0ca4151810b00e2001c571816080e32e6c15182e1033e06e43548070833f067c6b6807085c3042c30c86e709822e045aa8433146d0706060892106a609d413d854f19fa2e6c52282ad10ce21fc43e87bf07760702038c5a50216219c43f807107763902167c71b059e126c343419985ca0b840cc407197be2cbc50c805d00e210320b0c1610ba21c841ed43458c46368a1a1c3ef187d0bde391869b05ed0ce619c8ae916fe32bc5164339968a2c6c59289fc80df01bc0ba42bf800e0502133c45b070d087e2a982128183169406042138c060a12106c109195a1bc2060c35306520304142822905621bc20f9c0070de1066624e82be82832214448888d0d4a1f02060c3451aee099c1a2804d04da083412280c104060ca45cd85f5196613ec27e8a4502820ce4222810b033207ac003821283d7220c439886d10fe21bc3df886710fa045c1a1834f0be2181c2d884d71839066608d844502161a8400381f3043e03a443981eb0176066473284fe84271d7410987590efa12f219ac0fd02020cd476341f381ba064623c8c2d0a26173a060c267068a09b4122832904062e6c026820d13ea32cc27d84fd148a05041a581f30f0606440cb844101821c2400384b50ead07ce08581f315be0d1c35041f3800e07ca1a5c11b061a13540df80dd0a261bb4336879b0626001c49f8bec84cf0d2c1a28cf308f20d14091811b06961d3427e84fb19e609b419482670f322b8c73d8bd317d212e40d082dd0a7e29141fa866c8f331d3427d8cf3000e2e6c522879a86970d143a684fd009a07341a582030652046c13380e9017237ec26845bd800e28c44448e4110d10d162d285f5068916662de8c2e868b1e6423c8799041a0d4c15d844504da091408584750f561a8419485991d9e1ecc16583448f571e6423a841d041a0d4c15d800709a210bc2b7422b859e017c11547a58822386a3ccc9070f320d4c69a479b821621dc441843b0cd51e662d283531bbe241c10183290aa6049c3cc818f0fe60cf23ccc2ed03e519b6085866c8f1b23d447b859111b915563cf8d70867b0cec05e413d827a17b4284829d0679130626085548c17182c1e2478b9d8235c23c2ca3b170a2db43be4257956e28b45bf877f04ad1d0651a87408ef7148c3bd4213972e2fdc5dd8bd717ea2b9422c8212812f025c14547538876220a384c0c110ed1aa652289130a12099a151c2a30e110e1629c83848bd313e42f444bd8ea6287217ac4bd05ea1e146d286a90a4230e23c2ca05144e2834514854510090bd617a8c268eff389c62646a1942a2dac02d84bd978e28543548bcc85eb30945128b7b05ea2e8a24ecde50979047e1fa811e81871274061419f833e134217fc2ff156114f6729853d0d411dee3bd8b5d0a3e2d7a3bdc51d0a32145c5b0414184ce063c0a0476f800e2faa259c7eb096514fe5ec8bf9177a14fc573476d97b22924599475d97b62e3c5db821317b11d665b48b7316ea084c5b1475797962fcc5f88bb904262e523aac0070fde32b23a9ca0b142a287c1098a108e8328bc51583f313b10a9645e82a48e6b2cbc5748bd28e4317446d2455d9b9a1962251c4a30f85139e5e98a49165d05860b08a168983139c26088b081cf039c025855c8947227c44386a51135128625184a08de3045c3df887d0d4a21b2373c7c311362284443889f09c2225a15ec247057a362a36ac4d709b6137449c46598096057230dc28307860a021c5c51b071516b62de8be8896f1b543a944b5896a23cc48084c111c512d625a88dd096e23a225ac4b5097623da116cdcf04590bd612882f4871700d42d6432f9afe186a159c3b90f55) (q (ReplayFast.packedGroup 6 0x83622287b083f318d424c8509017e11040718142834714c40d14009875a146c004418787f2061a004cd93001214320fac3eb030d06e6020851d000e09744f6871d1b55018e0218b5080c339346c0806100c630b2072c04b01c9040e015806b1aa1039e3a58a41038e209c07382791979039e1138d77148207240de81b104de209c2fa804b01ce039442981f504da040c2ae846f03de0ca42f1848514620f140dc41f59482071c65e41eb8a420d820f2ccff0631061e01a818683bf02ec15941d988da0e120eac2a5087d0706240829f039d06ee1d28099077a11145e08007044619920dbcc17161e05ec51b41b58132007a0d9c11710fa003c43c41af88b21ca20d5c3f91c75068e1388d02833f0e94750419b800e096c206418f84ee01220c5c27b0d9506261de8e8c830f0eb42dc8517000e0b8c276837082ff149c030801103ca06f45a5415384f201ba098c1b518fd04562ff8dec82271acc1ba4101978a2a1415a8bbe81f30a0c02440f38a0214ec609407d848a01241ff400f8f7e07ec3b2876108f617bc0b4887f00fa37b42b784831882352c3c786630e02150c28c84510b8a0eac02e855b006204bc36b86ef015618fc32b8739010e339c73084bf01e6197c30286c50d82003c664818708560f4c69940f3883a135c3b085af119a0d341e3886f1a2a21ec1e883cf06bd02ae09780310a86334c36f85ab0e1e197c21583cf01e6101203ec87f03761efc192886d0eee219c2d88351064205a42f7847b03f6135c6f6856f09061c04383841d0cc21c4c329872d00fa1e54101835711060d34271886f10f60d2468a87e9078e07d443a841110e20eec70b407d8b9216c41a881fb05d216fc077874505a2045408982d30aee18dc28b80ab00fa04c418540bd822e1efc43f887110ce02f43ca40d3888a337c2af40cb8516007a063c1df0c1102f607785b105d207e204ec049003d009e3e188991aaa226a012c05b01a600940248203024e100c36c4025818e012410180d3024e03ec0808907109e02f40a3813b094200941a081a3013a18cc2d2800717e10096024820301a6049c080813b120e03ec05e84a1004e032c01240d3856e031e02d8203018e333c0ae80d319b1031e28080bd00b607b407d80fd01fe040436c81390276128419d80f8817b0d4c19580c700b6062410181530c7605742ca8ccf01fe123c05e4153818e140402d818919c6032c02d820319b228fc07f80bc818f072421140bd828e0c8456e80bd018d03b608d81e5037d034e28080ca818f1ee40638828819701240a9832a818f355441640bd836e0b02038c3b707b1016e0c585a5008a012c48382031bbe2bec093855300a2014c0388cad00b63ad476384cf01a5016e02d8071831616940258203008a049c07689071bbe2bec2a9805100260044190818f017a032c75a85fb00e20ccc18f832a80e301140258553028e1ee4417881b104a16c44168ded0cc63554380816710521b5c203881e80b7031c2d2818b065601c4022804b120e080c6ef8afb0aa601440258cad02b611141958045024e014c71f83a501a605fc22f83c50c16338c682805a82ff0114029804b0026004439f80bf07ca1dcc28187a481a70b9c0bf4071861e056c22280450096241c1018ddf15f6154c028805300260044232846b1a1a034c6cb8ce305d61e9411f829d07460abc2fd80711089062e2d280c7008a012c48382031bbe2bec2a9805100a6004c037815b08ca11ac1758d97053a06ca063c04502aa06042d280c68303179c03740c780a2012c0298155008a00440638247120e080c09385531a7608fc2818ec703021d04165825b075d06062f382e70ebe2b42063c04b008a0144101812701da241c6ef8afb0aa600b40a383210c660d4c101810b03aa0b0406384a90f7220bc40d8825030207ec6aa88150b62290c5a7415382a6055410186d9024e079406e8c708313117c6b3417f913e22743e188230442226a08ec57b0525027641587e1031620b2049c099124233f41e0812101261e8c02480990242248467e827d195221ca049c04904ee026420987fd04fe153c03a80070126227c3e1889d10d6226c0bf8ded06a216c426b88a1110e1c143808aab1c121d0c44c85ef0bf1024e04c80070826248467e83c100ea1684024827f1d56026413b87fd1242024c122810b063206ac0d78dc314c602745bf8bab187a151c02f82ce818b3234062838d189d031e160882c818b0fdc1fa8ac8813b09141b480bb018a006c053811d024a027401d83f918c206246a78a3b021e0174043863f018e32d433c8ce916b209c45844189848a001c13e827716b22e147208290824b15241db8ebc813b031405d811d15920da412280a7157a027413b8189023a09140038021014e004c56489df157a148402e809d04e209d45308d63027a11140ae8ab8813b02742a38a6e823b2ec41fc8a7e813b001c1fc857b045629ba033cb2f17a601040cf819b008a18540248da706ca1f2c33f83a5191e193c033809d0216049408e81210c96333c54682110e5e023a0cfc62d17a62cbc0cf83650a0e1f2c33d8445074a396469185490f161e4c222878b17de11345f3813b1b622fb47608eb917c610ec146419f97a62cbc1228771074a15c20cdc53d1cf61f2a0ccce0f1431058601c8c9c827b00cc10c41379bbe049c07f80bc8213) (ReplayFast.packedGroup 6 0xa5420489b281070e941d48083136501ee4ac80350b4a27344e782c9074a0ea41d689b31396152450d89bf089a01ec4dc86dd0812048c0af42c9939e056450d89be853f00d401f894a82bf030c1cf40838812104a030c0790242020c1d28060816316944e789cd12ea26e401f845900f5020e03c89cf0106113422c89bf143625d2041c5a5139a01e409080230086273c52d8975007e056403d89bf1372057c197407b852633c470540798076258a029cad506ed00ee4e782e700a600ec1fc870b065a273c173807900a600ec28f83f906ea1ad437c82eb138e273c173807900a6147c1fc82d300f61f344c9407b893213644704053866e26a403c82e7053e273c74680b10672014c4b489770c1e0bac37e86f90df61a04395873d06fa020c2578aef12d62bac4b74053939e0b9c03c805313520a7c746833701620ce416589c700f20b9c4e784db0c1e0fec17586fd0df21a043958415010625ec164807a859725fc4dd897305d60b2c20a433988c639e2058c45b01610cde4d4805300f20b9c14f89cf066e26dc74886e90dc61a0437b82eb13763afc7468973082a25fa19bc9a905ce136c26b8a57090e24a426d84d7128a0bd62c889428593249c217892a80a701e44e782e707e60a7c02982dc84bb136426d84d7125210bc496405389ba086c368868100a63afc12e841512e90976746898280a70fcc26e821b0d9e1be42638cc91d22270402985f51309014e26e821b0da21a0432883f300720b1c20a8d7b12ee06840294079853e273c22282f500f23a4c74f8e79135501e6173829f139e01e422282c9016313744d487971d7e02c44c189751372097420a42c9888a11644ba813b05920fe401d8369088a137426c84d7125a3a744dc821b0da219446cf8d7a85930b1c16489831846268203cc079135200ec4df83f90e1501e62228079137d0cce0038990865b1f344ca430b89b6135c494430989ba136c70642f5939e0a7c22984451d2e39e44d442d5815a137426c83f11d060b5214fc5a5053e2732173c5a513990a7e14f83b1077a0efc17342eb87f6131a173c9b305ea272a14fc9a905ce0edc4d983a500760a7c3578cd305ce0f0c14a895885cf272c1d289a900760b9c17542ff87620edc4d642f592b2381c4cb42ed858e0412175c9b3059e0a7a173c2e7074a273c2928a7105d616944e784dd09b23a4c4e689b909320fe4204891c85d7273c2928a710076169426e84d90c021ad44e689b90df20fe42638409138e126448e42e7874a273c01d8159137d0b961d28391052a270c1e1895685c718bc4dc42e1931615f44d342dd8f9a264216ac4d909ae0fc474340d5815a3a2c32480d485a70fb47458cf10b390b461f689b884b309640b042cf89ea0e42165c6810df90b06229845912ed0aee1d38390856b0fac3e642b399923a12152c51704a6363214fc5211bb50a5626e84db00ba0ea41c9429387d60f52126c54309ba136c126805f193a2b4c1cc41b98b7206e208fc11f0686313a098c13118950a461e1841a84f30eec43f88e50b2e24120e9c3a5077a13147128278832b06541a481d282e705cc54842379c4a1f320c2c8b7040603fc0c28095812a01140258126830b0614148829303020cac5cd820301fe049c0c085a5062a08dc11c87ad043e34a4003878d17d90a4e5cd822908321ddc00f42918bce03fc04982dd0c2a21dc00382d6830b21dc0038ae082d3024c0378570815707ec0b485ef09ca120c65d87050e0201743a186d702d217bc0fd8483030a35343c78d55197617142ab8031015637ca12bc45504ad0a365858559068909e6003853705bd09a60d0815b04d21d7c72742698f9e052c46e419383263a02129c2450092395c129826904a22e0a129ca391cae094c50342679b06338c682425d93e619da12bc453162908761d48e42842b2d6c59c41cf87861a5a0e1c5f704d6158a0c8c27b1a1905e61ac805d07521a320bbc04d18d9059602e854704a21c6a0afc1c30176126431a81f9017e14240c841498402073a071c6d30db6115464040c18756017406040d5805e0352059c03117c902c638b845b070e004c00a837a807b319c1f9803d158d02be0e4859f0e8d00f663383eb007a313202bc0b909e500f613c804f007a057c588403d84ba09e43b786a3190a013c10a820518ce0d7401e86f30cee19fc669865d0c8a015c639845b04ce1dd4348816509f20e941d88a3918be017405780b10c5202cc1e58baf13c20e4c5c1847b19be10fc29e801d01c6050c5ff8dcb05aa0c3c12140b19472317c01e8215029214f46ce40af84ba317c02e8c7319a600f44e489cb040a319c1ae80af0c5204a40968cdf17fe22f418440af80ba003405783cb0162293c1c9839502f205dc2f98cef0cdd015e12e8c6704ae11441e685c5025e00f4102835d0de6087433b85410dbe18a4214805708f60e3c62f83b1074109e663383ef18f9097612e827918cd09f6196875084f30fac626426d82420efc030415f88d207240af425d98ce0fcc5638cf316ad00060bd800084b704841df817f11b1095e28f85c508a214d437486df0d021ce426186f2847f1d9c3e4422d8a4212aa115c121175108860498b00843f083c31e42198bfa0a2a0b9c1ff02e5084e280868880d30c94034405380a6118c68841518ace12c207cc09301f104ae0958dbd02a1)))) (q (q (ReplayFast.packedGroup 6 0x204440583f900f21e2420888170f6e20041b5880d0ee61ffc2dd881880f3258c26b8053100e042c067852a80a701e426c84d7010e035c0298ead1259035e043801709b2135c29985a70afe34dc06b4087802e021c299803912c6136426b80d9125a0fb417140d9802e021c26587d2810f135c4718039010e258a06ac03912c6136426b8087125901e600b85e701aa01e400b846b08ca127a06bc0b11259035626c84d700f202b449640b18072258c1f683f7137502b601c82d112c501e6056807900a6137426b891f015a01e4029840901620c2c26b88bd121102c6056807900a6051c26b8931002e17540ed817d0fb502b605680170072258c26c84db09ae02c4494894107f203361ef86c9139902c6056840902da005a056c0170072258c26e84d7123e0fe43ec89cc810f0fe44e640538072258c1fc83f713a100e602989a90072258c00b8539074a0dfc23384451af207644ba8959138e272c16a83ab1372295c4d9408389b2135c4a48ea9128d018606687ae80a700e41d289a9002e14e44738e8d00a613a426d84d70ad215242a5848718ae1e844544053935200e41d2896300a6264c03089bd124239ca030c01703b225cc10389bb0352001c26c84d707f60f044aa810f01ae193432786f90cfe132473b84450f2e25fa029c017074a0764030896d040e014c4bb4061874a005c26e820700c2111423082d513823a1437186cd043615f44e8867d131d01860cf801680a70fc43e64039935200e400b84dd09b2136c26b853900a6018425480870106246448a89170ef23a940cb874f03a20e740f4408389522c1400b83b10105021e0298a5709522c1400b80838a72020c5968488810712a426c84db09ae3ab44a040618072014c00b89c708ce081c1d8806101b20f1c2438039002e175431084db09ae020c4a283410c2e12dc26d84d712520bd41fe4083861a0522030cb35002d014e00b853912c6235402983b1077a018422284610106252c4a989571b0e0102041c9751366018e04186c1056626fa030c96300a6258c03089f513060ec403186c5010626ca031c3bd13961a0417689cd0fa6005a030c9f5077a0ec400b853911aa25744a6895307221b143408a01129d014e00b820700a625d40d489c680a7135c400403992c6018400b803900a6135c199888c80c3005c4b1803900a60184199801700a626ac1dc895112c6021c4d78079134e26441f880d480c3258c030801700a60ee44a882ff08d602b4031897c815b005c17687d3135d018e113801680c3005c029867719aa01844d3840900c5021e1fd82dc80f31f6400b406389ba135c47540538762076201cc017007232dc4d24039802e014c01c852d010e1b14340807900c626ba043c3090106261c0c7895080f3005c029807912a20f0c110899b0d8e25f42918991000e096203cc053002e00bc02e80830d8a191c4c8810f1cee021c4be82451a3500e602989ad0a860e44669871900f226bc01c8e9b12a101e602989ad0722005c299806380c618bc4d34063802e1afc36684dd09b202b41ee85750d9100e64d6839119a61c6436286810a86145c031897d00720b1c1268161130e098430a899a80c726b400b8a51054a2642030c01709ba15f410d898b0cfa26ba029ccb7002d01061c8808312b900fe2e58133085900ee1d382cf092d005e01d8963007e013c65c8017088a010200bc03f1972013c00b80418d220e044fa83b109ba272c4ac898300a626ca00bc03f0b4a273c00b845b016227344e38041137201844ac812100c5018601f8a571366150c2d289cd09ba197c1d58cd30e3212444cb4017807e32e400b89cb007e273c26c84db137e171474883b50dd226cc34083b106ee0b0c4c14017802e11cc01f826d12b1005e01f825b002e111403c8958802f0184091811b199e00fc0278381002e375420880dd0362040c36a40798162018401f85a5139e137426c84db139a265c2dc80ed137e171403c83b5136503b62318339082224da058c03f1972272a030c03f1972272c01f825b00c225644e785c501ce169426e84d909b6146403c89cd130626cc102805d0a860eac1da8605089215e44e386dd137101e601f85a5139e0ec452b8ebf1cf211144dc89c700822732030c03f04b632e40308cd300f20ce41d283b101623a644ae40b1807e0184669807906720ec41d28cb901060f5c4da408389ba136c6e84079807e096c65c85a5139e136c4ab89c513860e5c4d883b114ae3afc73c89b7138211140204061807e19dc073825b0b4a273c4ac89cd1306046436189a080830fbc37a403f935201844e78e93007e01844e3403f8b4a273c020803f01d9010604180790b4a01044c180e712f202c44b640418b4a273c02080ed82262732041c08300c200ec2d289cf09b6057c4b089af135625c4091811b0c1e012c4c88ccf000e336432d80ed01e622aa0afc15905cd044e292811282b3271c4cb80b187ea1f32041c08300c226a405882e707ea271a058c031139e051c16085a5139a273c29283750d6a1be426389c68107051c03085a5139e020c160803f02b204844a780b10f9905664e78525007616944b3896502270fd408984c68163256c1fa895e810700ec4b0812112a1018603089a880f702ec05c82e080c301e44e7806112b200d403d89750162020c0ac81af137e1abc24c8cd30d06) (q (ReplayFast.packedGroup 6 0x2460c81891782161c11b4009805e00242a78075019601fc1d6832280ff2f047238007111d00be04e8c110a9e00bc0048c1b00ea2f04065807f14ae30240c38363153d02760048c1b0a9e01d45e080cb00fe0ec40fa8c0880ff153c03a81f680130274604807f178200246bb8a9e8013001c03a801f048a0164087800907da3b242d1409d80fe016402a8cb280ff153c03a80ca80db305c0fc86dd15d90106017809914420e9408583b70b4a0ef46068c1b181201740208a9f0356091400f4041805e0ef460485a51836148404c8a21076e303402e807f08220e940858bc10f9a0fd41f58c171822030c32087270d0606fc2ba8b9f093201b41048c1516ee3b1412881650a8e13c46d28685083e1c42017c09914420e940858c19036a091414385a5082200bc60d812302362f0414582890f9a013402083c518121b94683854d07ea0fac0b98c17182205dc05d80c305b612b2020c5b900b2010460682f71c89026e6bb8c1a805f2a7c60c80991442169460d802f01363022017c02f1831026e0c38bc0805f0264510802f021616941d88c1b181a39d45e0407b90da045c34f87be80db027413b824519b6026c04f81ef03ce152c03681271782001c7258cb9021616941db82a3144201ec59c406d817a0ef404e80bd04ee091466d809b013e01b40f3854b01b2169406b40d99782001c1ab83a51b5e005c33240d7848a074c725409d99b6027204dc2710135027e04f82710c39027e66d8bc10a5a152c2b483bd0a5a33fc122854b19b601b4003852d0ad20e9433284451ade2bb2036ccdb00da027c2a58241062e01640f2409f817a0ef406b80bd013e09c4122813519b60e940038659088a199206bc0bd04ee09c41228cdb0b4a074a05eccdb0a96392a04fccdb1781004e00983bd01ad004e65c83bd0a5e0e0c2b485050b4a140c04f88570bca05a4009829d1d1a32b405e40d79d1a14bc6bc8b1881ab03740b5810681a307fc32a40cf8aa20a02038c48b090e05c403840cd8dd60c6a064c2010329031e3d38049003e012410180af000e0c840638d2f01fe2e6c2a9832b110202e406483150472087c0f887e90306207443e80070f7e045c2ad8ded022a1c0c2b980eb110618440d640c7800e207405780070d1d02c645e81b2815f001c43f40ad802e061204dcafd003d02561db8570811b056c0ff8094810f111437683128107073426a403b807632a203fc35906b630f203dcc0900f308746064065953a1f3201dc03b0f520aba031c2fb042d0186178807f064e031c65d40038006078a029c0030c4d010e0018712807f32b40e382ac80770ac40e38ca8807304e435540178da6038c12b8b0e8017002c0a581a1088a001c0ad85e70ea62c52005c0070f7d001608f81308007000c002800b002d0016029804300f200e400b89cb130600ec4df806112ea0014223803e800b26fc0308975075a001201dc039002e00ec031897480770eb400b891b088a11544e38087007608cc4e6404380f2014c03d8959000600e40218121011a09cc4c489971306019467585108007000c4d9407b933e256402989cb00f2260c13080650da21a0417c40658072000c4d981df00ca26e2029c017135214e402940798072222c00b4061889e3a2439d4053800600e44d980411351008e090802280830ec466e403b86ce33c414940238772184a005c52d0a9236ea002c51b006a0dcc3588cc50d6a1be435c86810d5e1b7c01c80c9002e189426c81db03c2136c26b8263013604144ca8427084a002c09484ef1b4a196c07a87470ac20684177873709920b144d14003800a26fc00b85cd004600ec03083891462020c03c807b008212a42f5808700062732020c03b01060a7c0118061071228c40208cd30d5e02b428d837300a625d2056c023139501ee01d8083053e008c03083891462010466986af088a0dcc28d89ca80f3005c0318038807700ec01c8043000a005c4df8d6912e900ee0418023000a00e44df89cb057600ec35f844508aa1b3404380658afa08ac4c64063809635a2011c2e7000a26fc03180650126005c1e180230c3e36a2011c3c3012633b404980230072010c1c48d5080cb018c01c83c300ca005c22e8159007201844c383090d7e1b3403d8d7480c7018405689a9088a018c0028521015e0fd403c836d0d5e334c12e82e4815f11140318005002e02bc14f83730d5e334c14a895708ba256a057c01708d611944e040ad8106256403180030a420a5466986af0d760fd400289bf010f00e44e381f91371020e03089a880f3135c486406380c226a41d489588007137426d852107d60a4c0018cd507261abc7004061802e14e40028039192a11844df40058072005c20e80050d4614e44e38cb719ba25d446a83a50896018c4ac4005935200e400b8005089e111c4ba803f815e271a002c0050d5e334c030400589b2136c03c8e85007e109c212800509d60dcc1d283a9007225d44ac89990096199c0bf813880f31b8435e8061852a0c2415d803912b226244e583c300c9014e22a89c68073136426b803900a62464041807880a7136426b80530072204c26e893b12c61044030892c810700e4041863101a901e601c805309b2135c49684d1016100e626b88e312c601e406884dd09ae228c4b1803907f2005c06680ac80f3014c01c89630c4a137426d84d7100e) (ReplayFast.packedGroup 6 0x26604c806e80f703bc17482b880e708fc3e7402b842200ac03d814306250196032810080d30ef41894063818a05142674053804603d201fc00b001200d601f8229077a0f0c1db83a5001614b4660822319fe08f42f28adb0bce173422284e7000e018c4fe8981169a2d645a28b3716a600d402e85211b4a082c0998373022204340bc86af0d72029c36f86471ad6371c566847d08fe06342e18003008611ac1818b55119612542da805280c7001c6b18c4f145a30f45fe8c450a460174206811700c6356409e811100d1017e5f68bd317d20fd439a403f8a5a002c01f8adb063100fe1e1800b077a0edc1d2852d014a08f430d803f0e9a089c035800717be2fb45b78a1904922f4c3d1805f03d501ae06d80a4807f093c12a400b8b4a00fc03583a503220d4c158887f0a5a2cec039862d015a1fa400583b70142346421881b2815b091c5f68b2f0f9628645b7858f0f46326c2194073877a01aa027c4d10b5900fe1a9852d1a1a2b6c52e8201007e179c2358d9704f6169419085d50a9e0704156811710fa04543df403f86a6179c296803f0ad617942e6827504fe080403580ad03ae216c61b8471076601cc02740ad840214b401f856b04ea01ac0aa80231826327c0e78212807f080403585650a9617a4195803f066203dc18f823b0046216a027c501009e064a054c0d30abe04ec00b409f88f202b204ec2690fe9024e58c828a81231ccc067408f801205ec5328a49145900fe10080c9007e330a033c1ff03da03ec07e830703a1012e00288dc808b11140ae820c807716e4057402780de0092011c03f0046009c194803b17f6360c047403b804e0392011c03b036206f45a580270096096c01181c70a020724190808f060e1e042ed85e7012500ee025802716a2039c01f81c9050a169465c803b000a1f340334027807e071c28081c9036206f402581470642037403a81bf024201bc2d281350a2605ac65b868b0056325c14280451c6e244c1568005004d00fe0e385010362012c01f8091053606fa04dc0c717da091c3194093828e359c2af88f1038a1f42048c0e5007f00fc06e80bb016a105c2078570807f024c1d280c701ba039c0de80b9017602d400d804b0b2a11142d2832b012200fc12986390b65024e06e841a8113375c0044019805608c400c40858a32070a02dc0a90255015600980551d1a1f3402d8d790a720b5a02ac7cd077e0ec4049805b13ea01542228085196e3724230824900122f9c5f48beb14322b845268bdf151a04bc04481a9029902161df87cd186a02143e68c35077e016c4fa844507621694231846900122f9c5f48beb14322fbc5f68bdf0a2e070c2e286ff0bb9016e3e6805b0556026a049c3bf0f9a024c65b8c3519e6026e14583ff10c1024e1df87cd0492016c3ee888b1869023e14c841680b71f3414583ff00b5021612487dc80b709243de40458a5a365c2f285e713b60f9a021c05b0086014402280c7011e3aac042408f80b6031c022805100860a2c04783b7000e02c2047c04506aa012c71f804300b6011402880c7010b0a041178ac080b7011402880c700860a0411481f28087010c02d8ac08087031c1948321000e21fc0218117000e21b4003802d10fa17c4003879509ee0a3a021c00711060b3408b80070bb221b443e87650b421d840f987bf069e17c46f685c713de151438085b70d0a142c021407f89c21efa016c0c703ba00b41d28041000e036c063402d818e2e6c118822901fe07746b08007057e02640168173036500b606381dd173608a415f80990aa634bc166810b048a0bcc34a86790d321adc2d280070fd205dc0708dc5005a01fc13a80da80ff031c1228007168e002c64e837304f22d2203dcccf0c56023c093407980de0022036ceab008301040368075904e222c0a9406d808237f4154404180ea010403640759d8234640b4406d80da0c8429e807506520a14114807900f608a415f8e1510fd01e6597806d0a7a0c8403a806f17d60a141148329021628641508bdf0432154c6af8e7b028101d6063882d10421ee4418882f03f60a32036c5a506a60ac2035cec11a3101262cd873a808f09e402380070b4a2fb2023c87d0132012404985a5008e1f143e387c30f8208fc6524047813201d40fd85a110e621c43bb811710fe220c3da886680830104024807506521682020c1211bfa134a004c0590012288446a8059001228840208047167230242b68c190b4a306c5e080070f22391c0dc8365181a19ec1dc840b1a4608b46084047808e3342020c0091442010407c8bc1018e0a4414140418012288402c89e6805f0024510805911aa3892004c079181201fc60d8bc100da002460c8041034600bc33982b5182100be5e0806d0012306402081a3005e013403c8c09000e3b1416c8869075230340428c1101762d4409280e9024619c4035408580fe306c5e08079056a302203fc06d1aee00ba020c06d005e026c5e087cd005e01b4026807918120fac0208b51182101b602c80750012306401782231782001c03c85a500da2c6203cc02f001232e460c406d9812306c1d2866505be11141f583f5008201b4608402f87d200bc59c8a9f0012306403a801f048a2f0422b82810b4a306c291808503a6004c6088c09081601e2017c009183206246048009183200bc60d8a9f178218c469587cc805f))) (q (ReplayFast.packedGroup 6 0x2c2a980050b4a000400684cf07ca0f8c19a8d9700260f24062849904cd004e1018047024e03ec0058ddf120e2bec1f185530b4a000403787e3065614a40318ce2801b080c023800d1c7d004622280090b4a000402381810bce031c3198108801b001400083c48017080c023800d1bbe241c57d800a801b00440068040802300443e787cd056e011c124400b8f9e1f34005401180da00363e787cd0822002e46d88e311ca09e42c54009800a094c12282030002011c004807d104e002c71f400980120014129824500820004023800b8aa61782004c005048a011c413853c800b00140048203008e004448380050aa60dbc2b88eb5024e3b1c6ef800d074a02543cf85a5000222f418e800b0026062c11280150d5a0d4c26787cd034e1fd2009c203008e049c7638001018e058c15e4011800a34340028095001a004445e869302361e7c10185a50002011c1cd801300a6028c0df83150135004e0028047003d00463498571065602940dd400d800a15c420880950f3e3ad42aa800d0236190400888bd00130cac05280088023023410185a50002021c46e80c70601003600285550ae20e9475a82030b4a0004023810b120e049c2a98ec706de133c3e688dd16de2f4c50c8ae3049631645974005808e003400285670a5a004402c8eab040600040238e3f056e004c041801680271694023803b0fa10046023800d000a14b429885671d56080c00080111c7e0adc23c82b7008e003400081cd1da21004048860c8023011c00680050a5a159c7558203000238fc15b8474801b002c0374005806600047558005001a0044009803f0051004e01f846e802300cc00680051d56104410185a50002011c0088ddf120e049c2a9819d094e03f41f28d9708ea09bc04b87a1007221cc02187a2802300043a682b7037600d423a400d800a11140238e331d5600cc1db83a5048a1694000800d1a6210d40a880110932117c2c28aeb00261d3413c81b3000e1db2009c0470b4a377c18d8013000e1f34035802e8027169402380728023080c2d28001008e186415b8907024e154c2e085a90b0601440218cad0d4e1f2a006c0471c663aac1018001001a186415b813b024e1b640338043009d00362228eab04061694000804708be13440d08349039a04dc3a88ddf024e0c6c05f806500d6001c0394005802614242f380471c663aac019856508221694000800d002a008400e83e50606022c01584cd002208d4002813b01a20272006c0130a12179c0238e331d5600cc1db856508220e941228203007a0034579816f003210f40668ddf01be190426a879c803314242d280010ba60c5c008819d07ca1082008c02907c2157c025400d8a12179c7558001008e00442e9830506922f0c0ad84d5001a04fa008c5e7008e38cc1018001087a0114008801b01fa365400c81270e9a08d404b8229061a005c20c4045808e3aac10185a5000205d40ce83e5008a241c26784a50f9a13540e58072808b046c0ab879c807b179c2d28001008e01c4246843903de377c266808d0e9a005c050805e802700cc00985e7008e00cc1db83a5048a000401e88bd15e605bc1388045002a008401c86ab1732075423b8007027e023c2e140459d56000466f804500aa02a46f0806880ab169402387d10f1a2fb40218786808b337c2d28001008e0574022803b027d00f60238e33006605442f38eab076e1594000803d045200ac02e80110036354402a405d848634bc15382970b01015602284188057080c00a8021003a090c16680ff005634ba01ec5e70406011c30d82351bbe049c246803d002a32ca01ec0471c66169400086d919be014409f831300771e343c340338406011c02080930e9a38fa018c0010601004e023803f00f100361248007096606da000c013008e000429e80470026029c2d283b10066000408b800d00622d5c10a809910a216e45974031814e169401980130002011c1d8800d0ef60e9408580311472317c02e819b17d500c605385a50066004c0238117006228f42fb8009013206644284031808e004c05385a5076200cc0008117001a042c3b58c630bee002404c88510b722f7a006c10b05f900060538033015600244fa83b1082216941d28013008e042c02a8085022e0224000846908c6003401e8c7d07f62b1c34180bb016e1282006c5a500760222000c0ad000216e428b85f7147a2c540598c628003001c4fa844514722c4401e8031000205ec393863f0c862ebc66681a5029e0034096812f023a2ffc13e8c72815b099412f4085801211145f68bef17d628645ef8c350a3e09ac04280c10e3e00c438a8ae108d2118c5f48be70b8a1772055c0990e4900ce2f3810b008e004c05385a5076202ac20883a506f2119c23080330e4e02b45f58a1917be145c02e85f5143214f4157840d165d02b608580470026029c2d283b1196e02b405584110f9a0fec0578ac70d0602ec58380e8815f042c0238013014e16941d8803b015717d417e40338216011c00980a70b4a0ec465b8467015a118422280af06420e942fa853d1aae02c45f58b2f14322f7c57c8be3040a00cc18882a107de030452185930ece02ac49940b18f9a00f41f78b0314662cfc62d40af8026011c2fa80ca80e72fb41248072815b28dc5878c7d18fe317459f8be8814f01047468013008e032a015c02b0309) (q (ReplayFast.packedGroup 4 0x45c0078061002e0204000886d0d4a08a400182cd09e21ff407888748007004400387bf002a003408b800110da0c9468b8167000a005c03b8d1d0e1a07f43b087650026219c004800b000500060038011001a00143df811700c220740d980151a3a1c0433087770652382443380010e61005e0038011001a00143df811700c2207400a807b0b421ddc4334015800e003444184bb10e5004e0038013103a00340028011022e01843df4013800e004c433800d0eee045c441807f10d9004e00984450969004e0068011000e137c383872d000a09e42df4011800e21fa006c87d000f1694003827917d9002e01b805a80070d440778002801321f448188668003000456040058f2a0006004800710fe00142d28001008e0662004c04714320006101800d0026046c0028001008e002475583c90196222c0268de903e2325c00582cd1a5e015c04f400b8e9a13e4026820f048624bc06a8317067d00260238001000a01041e2841100161694004802d1a5e1c9c018400984060034009801100ea002400285a50002011c10c832b018e27fc319830f17b22fd40248b7280270adc211802306ad003600480050406000402381270aa638fc07d80fd001a0f140098025004e089c10c40138792032c6c18051007100361018047024e03ec6ef890715f6) (ReplayFast.packedGroup 0 0x22001c0068005002a347438086d70f7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22064 : (runProg 6 (evenMask 217) (s22064,get4 s22064 0) p22064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h86 h88 h90 h96 h102 h104 h108 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s22064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5153 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z6763,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1950 u40 40),(R (R Z7625 u44 44) u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u63 Z3125 63)⟩,⟨⟨Z159,(R (R (R (R Z5338 u26 26) u86 86) u90 90) u124 124),Z159,Z159⟩,⟨(R Z1017 u88 88),Z6943,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z7845 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3496⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,Z7144,Z1274,Z1274⟩,(R u113 Z2529 113),Z3758⟩,⟨⟨(R Z591 u44 44),(R (R Z6213 u44 44) u108 108),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1760 u102 102),(R (R Z7388 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2733 113),(R (R Z4616 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5198 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z6824 u44 44) u108 108),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2096,Z7689,Z2096,Z2096⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z191 u76 76),(R (R (R Z5389 u86 86) u102 102) u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1075,Z6979,Z1075,Z1075⟩,(R Z2343 u111 111),Z3575⟩,⟨⟨(R u104 Z392 104),(R (R Z5798 u102 102) u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1394,(R Z7188 u88 88),Z1394,Z1394⟩,(R u49 Z2547 49),Z3799⟩,⟨⟨Z671,(R (R Z6515 u44 44) u108 108),Z671,Z671⟩,⟨Z1815,Z7433,Z1815,Z1815⟩,(R (R (R Z2801 u86 86) u120 120) u126 126),(R Z4812 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5222 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,Z6886,Z967,Z967⟩,⟨Z2134,Z7744,Z2134,Z2134⟩,Z3352⟩,⟨⟨(R u65 Z237 65),(R Z5470 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1092,Z7012,Z1092,Z1092⟩,Z2365,Z3647⟩,⟨⟨(R u65 Z449 65),(R Z5853 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z7246,Z1500,Z1500⟩,Z2594,Z3858⟩,⟨⟨Z711,Z6659,Z711,Z711⟩,⟨Z1860,(R (R (R Z7507 u44 44) u88 88) u108 108),Z1860,Z1860⟩,(R (R Z2884 u40 40) u64 64),(R (R Z4942 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5283 u102 102) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R (R Z6912 u44 44) u108 108),Z985,Z985⟩,⟨Z2170,(R (R Z7789 u44 44) u108 108),Z2170,Z2170⟩,Z3433⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5554 u26 26) u90 90) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1183,(R (R (R Z7090 u44 44) u88 88) u108 108),Z1183,Z1183⟩,(R (R Z2477 u44 44) u64 64),Z3699⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6063,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7292,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2670,(R (R (R Z4257 u26 26) u86 86) u90 90)⟩,⟨⟨(R u15 Z739 15),Z6727,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1918 u102 102),(R Z7537 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2990 u26 26),(R Z5057 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5164 u102 102) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z6776,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R (R Z7647 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3140 63)⟩,⟨⟨Z165,(R (R Z5373 u86 86) u102 102),Z165,Z165⟩,⟨(R Z1021 u88 88),(R Z6949 u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7850,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3505⟩,⟨⟨(R u79 Z346 79),(R (R Z5621 u102 102) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R (R Z7158 u44 44) u108 108),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2534 113),Z3762⟩,⟨⟨(R u15 Z621 15),(R (R Z6275 u44 44) u108 108),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z7395,Z1765,Z1765⟩,Z2756,(R Z4764 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5202 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z6837,Z917,Z917⟩,⟨Z2107,Z7703,Z2107,Z2107⟩,Z3317⟩,⟨⟨(R u1 Z199 1),(R (R Z5404 u86 86) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1080,Z6983,Z1080,Z1080⟩,Z2348,Z3595⟩,⟨⟨Z406,(R (R Z5803 u102 102) u112 112),Z406,Z406⟩,⟨(R u96 Z1425 96),(R Z7204 u88 88),(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u49 Z2551 49),Z3813⟩,⟨⟨Z689,(R (R Z6551 u44 44) u108 108),Z689,Z689⟩,⟨Z1822,Z7442,Z1822,Z1822⟩,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R (R Z4824 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5227 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z972,Z6892,Z972,Z972⟩,⟨Z2142,Z7758,Z2142,Z2142⟩,Z3372⟩,⟨⟨Z247,(R (R Z5514 u26 26) u90 90),Z247,Z247⟩,⟨Z1096,(R (R Z7029 u44 44) u108 108),Z1096,Z1096⟩,Z2370,Z3656⟩,⟨⟨Z463,(R (R Z5864 u112 112) u124 124),Z463,Z463⟩,⟨(R u96 Z1529 96),Z7255,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u113 Z2623 113),Z3866⟩,⟨⟨Z715,(R (R Z6677 u44 44) u108 108),Z715,Z715⟩,⟨Z1873,(R (R (R Z7517 u44 44) u88 88) u108 108),Z1873,Z1873⟩,(R u49 Z2929 49),(R (R (R Z4951 u76 76) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5317 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z6917,Z989,Z989⟩,⟨Z2180,(R (R Z7810 u44 44) u108 108),Z2180,Z2180⟩,Z3452⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R (R Z5558 u26 26) u90 90) u102 102) u126 126),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1192,(R Z7094 u88 88),Z1192,Z1192⟩,(R u49 Z2510 49),Z3706⟩,⟨⟨(R u15 Z519 15),Z6103,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,(R Z7307 u88 88),Z1712,Z1712⟩,(R (R Z2694 u120 120) u124 124),(R (R Z4278 u86 86) u102 102)⟩,⟨⟨(R u79 Z744 79),Z6735,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1929,(R (R (R Z7557 u44 44) u88 88) u108 108),Z1929,Z1929⟩,(R (R Z3015 u90 90) u124 124),(R (R (R Z5074 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5179 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z6793 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2063 104),(R (R Z7662 u44 44) u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z3195⟩,⟨⟨Z174,(R (R Z5380 u86 86) u124 124),Z174,Z174⟩,⟨Z1046,(R Z6956 u88 88),Z1046,Z1046⟩,Z2295,Z3528⟩,⟨⟨Z370,(R (R Z5759 u102 102) u124 124),Z370,Z370⟩,⟨Z1366,(R (R Z7164 u44 44) u108 108),Z1366,Z1366⟩,(R u113 Z2538 113),Z3767⟩,⟨⟨(R u79 Z645 79),(R Z6363 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,(R Z7402 u88 88),Z1786,Z1786⟩,Z2767,Z4774⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5206 u86 86) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z949,(R (R Z6851 u44 44) u108 108),Z949,Z949⟩,⟨Z2112,(R (R Z7724 u44 44) u108 108),Z2112,Z2112⟩,Z3324⟩,⟨⟨(R u1 Z212 1),(R (R (R Z5414 u86 86) u112 112) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1084,Z6990,Z1084,Z1084⟩,Z2356,Z3633⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,(R Z7212 u88 88),Z1471,Z1471⟩,(R u113 Z2571 113),Z3829⟩,⟨⟨Z702,Z6579,Z702,Z702⟩,⟨(R u104 Z1845 104),(R (R Z7481 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u63 Z2815 63),(R (R Z4901 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,Z6900,Z976,Z976⟩,⟨Z2146,(R (R Z7762 u44 44) u108 108),Z2146,Z2146⟩,Z3380⟩,⟨⟨Z267,(R (R (R Z5530 u26 26) u90 90) u124 124),Z267,Z267⟩,⟨Z1153,Z7036,Z1153,Z1153⟩,(R (R (R Z2398 u102 102) u112 112) u126 126),Z3670⟩,⟨⟨(R Z484 u26 26),Z5991,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7270,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2653,Z3875⟩,⟨⟨Z719,Z6695,Z719,Z719⟩,⟨Z1886,(R Z7523 u88 88),Z1886,Z1886⟩,(R u113 Z2958 113),(R (R (R Z4972 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5330 u26 26) u86 86) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,Z6929,Z1000,Z1000⟩,⟨(R Z2184 u108 108),(R (R Z7833 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3462⟩,⟨⟨(R u15 Z309 15),(R (R Z5566 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1201,Z7126,Z1201,Z1201⟩,(R u49 Z2518 49),Z3735⟩,⟨⟨(R u79 Z556 79),Z6131,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1735,(R Z7317 u88 88),Z1735,Z1735⟩,(R (R Z2698 u120 120) u124 124),(R (R (R Z4413 u26 26) u90 90) u124 124)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z6744,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1933,(R Z7562 u88 88),Z1933,Z1933⟩,(R u63 Z3025 63),(R (R Z5088 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5188 u112 112) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R (R (R Z6801 u44 44) u88 88) u108 108),Z887,Z887⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R Z7679 u44 44) u108 108),(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,(R Z3201 u64 64)⟩,⟨⟨Z186,(R (R Z5384 u86 86) u102 102),Z186,Z186⟩,⟨(R Z1070 u86 86),Z6971,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2326,Z3550⟩,⟨⟨Z380,(R Z5779 u112 112),Z380,Z380⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z7174 u88 88),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u49 Z2543 49),Z3793⟩,⟨⟨(R u79 Z657 79),(R (R Z6431 u44 44) u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1791,(R Z7409 u88 88),Z1791,Z1791⟩,Z2775,(R (R Z4795 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5213 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R (R Z6875 u44 44) u108 108),Z961,Z961⟩,⟨Z2121,Z7730,Z2121,Z2121⟩,Z3328⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1088,Z6997,Z1088,Z1088⟩,Z2361,Z3641⟩,⟨⟨(R u65 Z440 65),(R Z5824 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z7233 u44 44) u108 108),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u113 Z2575 113),Z3842⟩,⟨⟨Z706,(R (R Z6611 u44 44) u108 108),Z706,Z706⟩,⟨(R u104 Z1851 104),(R Z7497 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2872,(R (R Z4921 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5268 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z981,Z6905,Z981,Z981⟩,⟨Z2156,Z7768,Z2156,Z2156⟩,Z3413⟩,⟨⟨Z272,(R (R (R Z5549 u26 26) u90 90) u124 124),Z272,Z272⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z7048 u44 44) u108 108),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R u63 (R u15 Z2417 15) 63),Z3682⟩,⟨⟨(R Z507 u76 76),(R (R Z6011 u44 44) u108 108),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7285 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2664,Z3881⟩,⟨⟨Z723,Z6721,Z723,Z723⟩,⟨Z1894,(R Z7529 u88 88),Z1894,Z1894⟩,Z2976,(R (R (R (R Z4978 u26 26) u76 76) u90 90) u126 126)⟩⟩,⟨⟨⟨Z148,(R (R (R Z5334 u26 26) u86 86) u90 90),Z148,Z148⟩,⟨Z1010,Z6935,Z1010,Z1010⟩,⟨(R Z2188 u108 108),Z7839,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3489⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5575 u26 26) u90 90) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,Z7136,Z1235,Z1235⟩,(R u113 Z2525 113),Z3746⟩,⟨⟨Z576,Z6163,Z576,Z576⟩,⟨Z1753,Z7341,Z1753,Z1753⟩,(R u49 Z2706 49),(R Z4574 u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z6750 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1943,(R Z7566 u88 88),Z1943,Z1943⟩,(R (R Z3092 u44 44) u64 64),(R (R (R Z5111 u26 26) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5158 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z6765 u88 88),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1977,(R (R Z7638 u44 44) u108 108),Z1977,Z1977⟩,(R u63 Z3126 63)⟩,⟨⟨Z160,(R (R (R (R Z5339 u26 26) u86 86) u90 90) u126 126),Z160,Z160⟩,⟨(R Z1018 u88 88),Z6944,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z7846 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3498⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,(R (R Z7147 u44 44) u108 108),Z1277,Z1277⟩,(R u113 Z2530 113),Z3759⟩,⟨⟨Z618,(R (R Z6215 u44 44) u108 108),Z618,Z618⟩,⟨(R Z1761 u102 102),(R (R Z7389 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2745 113),(R (R Z4620 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5199 u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z6826,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2102,Z7693,Z2102,Z2102⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z192 u76 76),(R (R Z5393 u86 86) u112 112),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1077,Z6980,Z1077,Z1077⟩,(R (R Z2344 u111 111) u125 125),Z3578⟩,⟨⟨(R u104 Z394 104),(R (R Z5799 u102 102) u120 120),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1403,(R (R Z7197 u44 44) u108 108),Z1403,Z1403⟩,(R u49 Z2548 49),Z3800⟩,⟨⟨Z676,Z6519,Z676,Z676⟩,⟨Z1817,Z7434,Z1817,Z1817⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5223 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z6887 u88 88),Z969,Z969⟩,⟨Z2135,Z7746,Z2135,Z2135⟩,Z3355⟩,⟨⟨(R u65 Z238 65),(R (R Z5478 u102 102) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1093,Z7014,Z1093,Z1093⟩,Z2366,Z3649⟩,⟨⟨(R u65 Z450 65),(R (R Z5857 u112 112) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1508,Z7249,Z1508,Z1508⟩,(R u49 Z2597 49),Z3860⟩,⟨⟨Z712,Z6663,Z712,Z712⟩,⟨(R u104 Z1863 104),(R Z7509 u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R Z2885 u40 40) u64 64),(R (R (R Z4943 u76 76) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5307 u112 112) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,Z6914,Z986,Z986⟩,⟨Z2171,(R (R Z7790 u44 44) u108 108),Z2171,Z2171⟩,Z3434⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5555 u26 26) u90 90) u102 102) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1185,(R Z7091 u88 88),Z1185,Z1185⟩,(R (R Z2478 u40 40) u64 64),Z3701⟩,⟨⟨Z512,(R (R Z6083 u44 44) u108 108),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7293 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2671,(R (R (R Z4258 u26 26) u86 86) u90 90)⟩,⟨⟨(R u15 Z741 15),Z6729,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3012 u124 124) u126 126),Z5058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5168 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z6779 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2007 104),Z7650,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3182⟩,⟨⟨Z166,(R Z5375 u86 86),Z166,Z166⟩,⟨(R Z1022 u88 88),(R Z6951 u88 88),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z7852,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3506⟩,⟨⟨Z353,(R Z5754 u102 102),Z353,Z353⟩,⟨(R Z1286 u90 90),Z7159,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2535 113),Z3763⟩,⟨⟨(R u15 Z622 15),Z6311,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,(R Z7399 u88 88),Z1782,Z1782⟩,Z2762,(R Z4765 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5203 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z6840,Z940,Z940⟩,⟨Z2108,Z7708,Z2108,Z2108⟩,Z3318⟩,⟨⟨(R u1 Z200 1),(R (R Z5407 u86 86) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1081,Z6984,Z1081,Z1081⟩,Z2350,Z3613⟩,⟨⟨(R u1 Z411 1),(R (R Z5806 u102 102) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z7205 u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u113 Z2568 113),Z3814⟩,⟨⟨Z694,Z6555,Z694,Z694⟩,⟨Z1828,(R (R Z7448 u44 44) u108 108),Z1828,Z1828⟩,(R u63 Z2808 63),(R (R (R Z4825 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5228 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z6893,Z973,Z973⟩,⟨Z2143,(R (R Z7759 u44 44) u108 108),Z2143,Z2143⟩,Z3375⟩,⟨⟨Z256,(R (R (R Z5518 u26 26) u90 90) u120 120),Z256,Z256⟩,⟨Z1099,(R (R Z7030 u44 44) u108 108),Z1099,Z1099⟩,Z2381,Z3661⟩,⟨⟨Z472,Z5959,Z472,Z472⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),Z7256,(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,(R u113 Z2624 113),Z3868⟩,⟨⟨Z716,(R (R Z6679 u44 44) u108 108),Z716,Z716⟩,⟨Z1875,(R Z7518 u88 88),Z1875,Z1875⟩,(R u49 Z2932 49),(R (R (R Z4952 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5318 u86 86) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z6920,Z990,Z990⟩,⟨Z2181,(R (R Z7811 u44 44) u108 108),Z2181,Z2181⟩,Z3456⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z5562 u26 26) u90 90) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1194,(R (R Z7102 u44 44) u108 108),Z1194,Z1194⟩,(R u49 Z2511 49),Z3716⟩,⟨⟨(R u79 Z550 79),Z6111,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1723,(R Z7309 u88 88),Z1723,Z1723⟩,(R (R Z2695 u120 120) u124 124),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R u79 Z747 79),Z6737,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1930,(R (R (R Z7558 u44 44) u88 88) u108 108),Z1930,Z1930⟩,(R (R Z3016 u90 90) u126 126),(R Z5083 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5183 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z6794 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),Z7665,(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,Z3196⟩,⟨⟨Z179,(R (R Z5381 u86 86) u126 126),Z179,Z179⟩,⟨Z1048,(R Z6957 u88 88),Z1048,Z1048⟩,Z2300,Z3536⟩,⟨⟨(R Z377 u40 40),(R (R Z5760 u102 102) u126 126),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1369,(R (R Z7165 u44 44) u108 108),Z1369,Z1369⟩,(R u113 Z2540 113),Z3771⟩,⟨⟨(R u79 Z646 79),(R Z6371 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,(R (R (R Z7406 u44 44) u88 88) u108 108),Z1787,Z1787⟩,Z2768,(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5208 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z951,(R (R Z6858 u44 44) u108 108),Z951,Z951⟩,⟨Z2113,(R (R Z7725 u44 44) u108 108),Z2113,Z2113⟩,Z3325⟩,⟨⟨(R u1 Z213 1),(R (R Z5418 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,Z6991,Z1085,Z1085⟩,Z2358,Z3635⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5813 u102 102) u112 112) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R Z7213 u88 88),Z1478,Z1478⟩,(R u113 Z2572 113),Z3830⟩,⟨⟨Z703,(R (R Z6583 u44 44) u108 108),Z703,Z703⟩,⟨Z1847,(R (R Z7482 u44 44) u108 108),Z1847,Z1847⟩,(R u63 Z2826 63),(R (R Z4902 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5233 u26 26) u90 90) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,Z6901,Z977,Z977⟩,⟨Z2153,Z7764,Z2153,Z2153⟩,Z3395⟩,⟨⟨Z269,(R (R (R Z5542 u26 26) u90 90) u102 102),Z269,Z269⟩,⟨Z1154,Z7040,Z1154,Z1154⟩,(R (R Z2399 u102 102) u126 126),Z3672⟩,⟨⟨Z492,Z5995,Z492,Z492⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z7278 u44 44) u108 108),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,Z2655,Z3877⟩,⟨⟨Z720,Z6713,Z720,Z720⟩,⟨Z1891,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1891,Z1891⟩,(R (R Z2961 u123 123) u125 125),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5331 u26 26) u86 86) u90 90) u102 102),Z139,Z139⟩,⟨Z1004,Z6930,Z1004,Z1004⟩,⟨(R Z2185 u108 108),(R (R Z7834 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3463⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1203 u32 32),Z7131,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u49 Z2521 49),Z3739⟩,⟨⟨(R u79 Z557 79),Z6139,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1736,(R Z7318 u88 88),Z1736,Z1736⟩,(R (R Z2699 u120 120) u124 124),(R (R (R Z4414 u26 26) u90 90) u124 124)⟩,⟨⟨(R u15 Z759 15),Z6746,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1934,(R Z7563 u88 88),Z1934,Z1934⟩,(R u63 Z3035 63),(R Z5099 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5193 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),(R Z6803 u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R Z7680 u44 44) u108 108),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩,(R Z3203 u64 64)⟩,⟨⟨(R Z188 u76 76),(R (R (R Z5386 u86 86) u102 102) u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1071 u86 86),Z6972,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2328,Z3551⟩,⟨⟨(R u104 Z383 104),(R (R Z5787 u120 120) u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z7183 u44 44) u108 108),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u49 Z2544 49),Z3794⟩,⟨⟨(R u79 Z658 79),Z6455,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,(R Z7410 u88 88),Z1796,Z1796⟩,Z2776,(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5218 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z963,(R (R Z6876 u44 44) u108 108),Z963,Z963⟩,⟨Z2128,Z7732,Z2128,Z2128⟩,Z3331⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1089,Z6999,Z1089,Z1089⟩,Z2362,Z3642⟩,⟨⟨(R u65 Z441 65),(R Z5828 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1496 u95 95) u125 125),Z7235,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u113 Z2576 113),Z3847⟩,⟨⟨Z707,Z6615,Z707,Z707⟩,⟨Z1854,(R Z7498 u88 88),Z1854,Z1854⟩,(R (R Z2880 u40 40) u64 64),(R (R (R Z4923 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5274 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,Z6906,Z982,Z982⟩,⟨Z2167,(R (R Z7771 u44 44) u108 108),Z2167,Z2167⟩,Z3417⟩,⟨⟨Z273,(R (R (R Z5551 u26 26) u90 90) u102 102),Z273,Z273⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z7051,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R u63 (R u15 Z2420 15) 63),Z3684⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6015,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7286 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2665,Z3886⟩,⟨⟨(R u15 Z730 15),Z6722,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1896,(R Z7530 u88 88),Z1896,Z1896⟩,Z2977,(R (R (R Z5025 u76 76) u102 102) u112 112)⟩⟩,⟨⟨⟨Z150,(R (R (R Z5335 u26 26) u86 86) u90 90),Z150,Z150⟩,⟨Z1011,Z6936,Z1011,Z1011⟩,⟨Z2189,Z7841,Z2189,Z2189⟩,Z3491⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),Z7137,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2526 113),Z3747⟩,⟨⟨Z579,Z6175,Z579,Z579⟩,⟨Z1754,Z7343,Z1754,Z1754⟩,(R u49 Z2707 49),(R Z4596 u102 102)⟩,⟨⟨(R u15 Z765 15),Z6752,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1944,(R (R Z7573 u44 44) u108 108),Z1944,Z1944⟩,(R (R Z3094 u44 44) u64 64),(R (R (R Z5112 u26 26) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5160 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z6768,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z7641,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3127 63)⟩,⟨⟨Z161,(R Z5342 u86 86),Z161,Z161⟩,⟨(R Z1019 u88 88),(R Z6947 u88 88),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2230,(R (R Z7847 u44 44) u108 108),Z2230,Z2230⟩,Z3500⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z7150,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2531 113),Z3760⟩,⟨⟨(R u15 Z619 15),Z6219,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1762,(R (R Z7390 u44 44) u108 108),Z1762,Z1762⟩,(R (R Z2750 u119 119) u125 125),(R (R (R Z4737 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5200 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z914 u90 90),Z6829,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2104,Z7694,Z2104,Z2104⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z193 u76 76),(R (R Z5399 u86 86) u112 112),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1078,Z6981,Z1078,Z1078⟩,(R (R Z2345 u111 111) u125 125),Z3579⟩,⟨⟨(R u104 Z397 104),(R (R Z5800 u102 102) u124 124),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1404,Z7200,Z1404,Z1404⟩,(R u49 Z2549 49),Z3810⟩,⟨⟨Z682,Z6535,Z682,Z682⟩,⟨Z1818,(R (R Z7439 u44 44) u108 108),Z1818,Z1818⟩,(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5225 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z6888,Z970,Z970⟩,⟨Z2136,(R (R Z7754 u44 44) u108 108),Z2136,Z2136⟩,Z3357⟩,⟨⟨(R u65 Z239 65),(R (R Z5506 u120 120) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1094,(R (R Z7027 u44 44) u108 108),Z1094,Z1094⟩,Z2368,Z3651⟩,⟨⟨(R u65 Z452 65),(R (R Z5859 u112 112) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R (R Z7252 u44 44) u108 108),Z1510,Z1510⟩,(R u49 Z2598 49),Z3861⟩,⟨⟨Z713,Z6667,Z713,Z713⟩,⟨(R Z1868 u108 108),(R Z7510 u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u49 Z2920 49),(R (R (R Z4949 u76 76) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5311 u120 120) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z987,Z6915,Z987,Z987⟩,⟨Z2172,(R (R Z7808 u44 44) u108 108),Z2172,Z2172⟩,Z3437⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1186,(R Z7092 u88 88),Z1186,Z1186⟩,(R (R (R Z2479 u40 40) u44 44) u64 64),Z3703⟩,⟨⟨(R u15 Z517 15),Z6087,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7296,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2683,(R (R (R Z4259 u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z742 79),Z6731,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),(R Z7544 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z5059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5174 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z6782,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2010 104),(R (R Z7655 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3183⟩,⟨⟨Z167,(R (R Z5378 u86 86) u112 112),Z167,Z167⟩,⟨Z1023,(R (R (R Z6954 u44 44) u88 88) u108 108),Z1023,Z1023⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),Z3517⟩,⟨⟨Z359,(R (R Z5757 u102 102) u112 112),Z359,Z359⟩,⟨Z1287,Z7162,Z1287,Z1287⟩,(R u113 Z2536 113),Z3764⟩,⟨⟨(R u15 Z633 15),(R (R Z6331 u44 44) u108 108),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1784,(R Z7400 u88 88),Z1784,Z1784⟩,Z2763,Z4769⟩⟩,⟨⟨⟨Z35,(R (R Z5204 u86 86) u112 112),Z35,Z35⟩,⟨Z941,(R (R Z6843 u44 44) u108 108),Z941,Z941⟩,⟨Z2109,Z7710,Z2109,Z2109⟩,Z3320⟩,⟨⟨(R u1 Z201 1),(R (R Z5408 u86 86) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,(R (R Z6987 u44 44) u108 108),Z1082,Z1082⟩,Z2351,Z3620⟩,⟨⟨(R u1 Z414 1),(R (R Z5807 u102 102) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z7206 u88 88),Z1447,Z1447⟩,(R u113 Z2569 113),Z3823⟩,⟨⟨Z695,Z6559,Z695,Z695⟩,⟨Z1834,Z7451,Z1834,Z1834⟩,(R u63 Z2811 63),(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5230 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R (R Z6896 u44 44) u108 108),Z974,Z974⟩,⟨Z2144,(R (R Z7760 u44 44) u108 108),Z2144,Z2144⟩,Z3376⟩,⟨⟨Z262,(R (R (R Z5519 u26 26) u90 90) u124 124),Z262,Z262⟩,⟨Z1129,Z7032,Z1129,Z1129⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),Z3665⟩,⟨⟨Z481,Z5963,Z481,Z481⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7260 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2636 113),Z3873⟩,⟨⟨Z717,(R (R Z6683 u44 44) u108 108),Z717,Z717⟩,⟨Z1880,(R Z7519 u88 88),Z1880,Z1880⟩,(R u113 Z2946 113),(R (R (R Z4966 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z6921,Z998,Z998⟩,⟨Z2182,Z7813,Z2182,Z2182⟩,Z3458⟩,⟨⟨Z300,(R (R (R Z5563 u26 26) u90 90) u120 120),Z300,Z300⟩,⟨Z1195,(R (R Z7113 u44 44) u108 108),Z1195,Z1195⟩,(R u49 Z2514 49),Z3719⟩,⟨⟨(R u79 Z551 79),(R Z6115 u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1733,(R Z7311 u88 88),Z1733,Z1733⟩,(R Z2696 u120 120),(R (R Z4393 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),Z6740,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,(R (R (R Z7559 u44 44) u88 88) u108 108),Z1931,Z1931⟩,(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R Z5084 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5186 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z6795 u88 88),Z864,Z864⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z7673 u44 44) u108 108),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,(R Z3198 u64 64)⟩,⟨⟨Z180,(R (R Z5382 u86 86) u102 102),Z180,Z180⟩,⟨Z1063,(R Z6958 u88 88),Z1063,Z1063⟩,Z2301,Z3546⟩,⟨⟨(R Z378 u40 40),(R Z5764 u112 112),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1375,(R (R Z7166 u44 44) u108 108),Z1375,Z1375⟩,Z2541,Z3773⟩,⟨⟨(R u79 Z647 79),(R Z6379 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,(R Z7407 u88 88),Z1788,Z1788⟩,Z2769,(R (R (R Z4785 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5210,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z6861,Z952,Z952⟩,⟨Z2115,(R (R Z7726 u44 44) u108 108),Z2115,Z2115⟩,Z3326⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,Z6993,Z1086,Z1086⟩,Z2359,Z3637⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5814 u102 102) u120 120) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1481,(R Z7214 u88 88),Z1481,Z1481⟩,(R u113 Z2573 113),Z3831⟩,⟨⟨Z704,Z6591,Z704,Z704⟩,⟨Z1848,Z7486,Z1848,Z1848⟩,Z2863,(R (R (R Z4907 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5234 u26 26) u90 90) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z978,Z6902,Z978,Z978⟩,⟨Z2154,Z7765,Z2154,Z2154⟩,Z3399⟩,⟨⟨Z270,(R (R Z5544 u26 26) u90 90),Z270,Z270⟩,⟨Z1167,Z7044,Z1167,Z1167⟩,(R (R (R Z2400 u102 102) u112 112) u126 126),Z3675⟩,⟨⟨Z503,Z5999,Z503,Z503⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z7283 u44 44) u108 108),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,Z2656,Z3878⟩,⟨⟨Z721,Z6716,Z721,Z721⟩,⟨Z1892,(R Z7527 u88 88),Z1892,Z1892⟩,Z2965,(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5332 u26 26) u86 86) u90 90),Z141,Z141⟩,⟨Z1005,(R Z6932 u88 88),Z1005,Z1005⟩,⟨(R Z2186 u108 108),(R (R Z7835 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3467⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1205,(R (R Z7132 u44 44) u108 108),Z1205,Z1205⟩,(R u49 Z2522 49),Z3742⟩,⟨⟨(R Z562 u76 76),(R (R Z6151 u44 44) u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1737,(R Z7319 u88 88),Z1737,Z1737⟩,Z2700,(R (R (R Z4415 u26 26) u90 90) u124 124)⟩,⟨⟨(R u15 Z760 15),Z6747,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1941,(R Z7564 u88 88),Z1941,Z1941⟩,(R u63 Z3037 63),(R (R (R Z5106 u26 26) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z889 u26 26),(R Z6804 u88 88),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2083,(R (R Z7681 u44 44) u108 108),Z2083,Z2083⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z189 u76 76),(R (R (R Z5387 u86 86) u102 102) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1072 u86 86),Z6974,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2330,Z3553⟩,⟨⟨(R u104 Z386 104),(R Z5791 u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1392 u95 95) u123 123),Z7185,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u49 Z2545 49),Z3795⟩,⟨⟨(R u79 Z659 79),(R (R Z6473 u44 44) u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,Z7423,Z1808,Z1808⟩,Z2778,(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5219 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,(R (R Z6877 u44 44) u108 108),Z964,Z964⟩,⟨Z2131,(R (R Z7736 u44 44) u108 108),Z2131,Z2131⟩,Z3341⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1090,(R (R Z7004 u44 44) u108 108),Z1090,Z1090⟩,Z2363,Z3644⟩,⟨⟨(R u65 Z446 65),(R (R Z5849 u112 112) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1497 u95 95) u125 125),Z7236,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u113 Z2577 113),Z3848⟩,⟨⟨Z708,Z6623,Z708,Z708⟩,⟨(R u104 Z1856 104),(R Z7499 u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2881 u64 64),(R (R Z4928 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5278 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z983,Z6907,Z983,Z983⟩,⟨Z2168,(R (R Z7787 u44 44) u108 108),Z2168,Z2168⟩,Z3418⟩,⟨⟨Z275,(R (R (R Z5552 u26 26) u90 90) u102 102),Z275,Z275⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z7052,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,(R u63 (R u15 Z2421 15) 63),Z3686⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6019,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7290,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2666,(R Z4190 u86 86)⟩,⟨⟨(R u15 Z732 15),Z6723,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R Z7533 u88 88),Z1897,Z1897⟩,Z2986,(R (R (R Z5027 u76 76) u102 102) u124 124)⟩⟩,⟨⟨⟨Z152,(R (R (R (R Z5336 u26 26) u86 86) u90 90) u112 112),Z152,Z152⟩,⟨Z1012,Z6938,Z1012,Z1012⟩,⟨Z2203,(R (R Z7843 u44 44) u108 108),Z2203,Z2203⟩,Z3493⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R (R Z7140 u44 44) u108 108),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2527 113),Z3749⟩,⟨⟨(R Z588 u44 44),Z6195,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1758,Z7351,Z1758,Z1758⟩,(R u49 Z2719 49),(R Z4604 u102 102)⟩,⟨⟨(R u15 Z767 15),(R (R Z6759 u44 44) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1945 u40 40),(R (R Z7592 u44 44) u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z3096 u44 44) u64 64),(R (R (R Z5113 u26 26) u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5161 u102 102) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z6774 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),Z7644,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3128 63)⟩,⟨⟨Z164,(R (R Z5343 u86 86) u102 102),Z164,Z164⟩,⟨Z1020,(R Z6948 u88 88),Z1020,Z1020⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z7848 u44 44) u108 108),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3501⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),Z7151,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2532 113),Z3761⟩,⟨⟨(R u15 Z620 15),Z6255,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1763 u102 102),(R (R Z7391 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2753,Z4753⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5201 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z6836,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2105,Z7695,Z2105,Z2105⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨Z194,(R (R Z5402 u86 86) u126 126),Z194,Z194⟩,⟨Z1079,Z6982,Z1079,Z1079⟩,(R (R Z2347 u111 111) u125 125),Z3589⟩,⟨⟨(R Z400 u88 88),(R (R Z5801 u102 102) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1414,(R Z7203 u88 88),Z1414,Z1414⟩,(R u49 Z2550 49),Z3811⟩,⟨⟨Z688,Z6539,Z688,Z688⟩,⟨Z1821,Z7441,Z1821,Z1821⟩,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z4823 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z6890,Z971,Z971⟩,⟨Z2141,Z7755,Z2141,Z2141⟩,Z3359⟩,⟨⟨Z244,(R (R Z5507 u120 120) u126 126),Z244,Z244⟩,⟨Z1095,(R (R Z7028 u44 44) u108 108),Z1095,Z1095⟩,Z2369,Z3654⟩,⟨⟨Z459,(R (R Z5863 u112 112) u120 120),Z459,Z459⟩,⟨Z1520,Z7254,Z1520,Z1520⟩,(R u49 Z2610 49),Z3863⟩,⟨⟨Z714,(R (R Z6675 u44 44) u108 108),Z714,Z714⟩,⟨Z1871,(R Z7512 u88 88),Z1871,Z1871⟩,(R u49 Z2921 49),(R (R (R Z4950 u76 76) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z6916,Z988,Z988⟩,⟨Z2179,(R (R Z7809 u44 44) u108 108),Z2179,Z2179⟩,Z3451⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R (R Z5557 u26 26) u90 90) u102 102) u124 124),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1189,(R Z7093 u88 88),Z1189,Z1189⟩,(R u49 Z2509 49),Z3704⟩,⟨⟨(R u15 Z518 15),Z6095,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7305,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2689,(R (R (R Z4260 u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z743 79),Z6733,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R (R Z3014 u90 90) u124 124) u126 126),(R Z5070 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5177 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z6791,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2029 u111 111) u119 119),Z7658,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3194⟩,⟨⟨Z173,(R (R Z5379 u86 86) u120 120),Z173,Z173⟩,⟨Z1025,(R Z6955 u88 88),Z1025,Z1025⟩,(R (R Z2241 u111 111) u123 123),Z3519⟩,⟨⟨Z365,(R (R Z5758 u102 102) u120 120),Z365,Z365⟩,⟨Z1341,(R (R Z7163 u44 44) u108 108),Z1341,Z1341⟩,(R u113 Z2537 113),Z3765⟩,⟨⟨(R u15 Z634 15),Z6335,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1785,(R Z7401 u88 88),Z1785,Z1785⟩,Z2765,(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5205 u86 86) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z948,Z6846,Z948,Z948⟩,⟨Z2110,(R (R Z7723 u44 44) u108 108),Z2110,Z2110⟩,Z3322⟩,⟨⟨(R u1 Z207 1),(R (R Z5411 u86 86) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1083,Z6989,Z1083,Z1083⟩,Z2352,Z3632⟩,⟨⟨(R u1 Z415 1),(R (R Z5810 u102 102) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R (R (R Z7210 u44 44) u88 88) u108 108),Z1452,Z1452⟩,(R u113 Z2570 113),Z3828⟩,⟨⟨Z697,Z6563,Z697,Z697⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z7480 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u63 Z2814 63),(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,Z6899,Z975,Z975⟩,⟨Z2145,(R (R Z7761 u44 44) u108 108),Z2145,Z2145⟩,Z3378⟩,⟨⟨Z263,(R (R (R Z5523 u26 26) u90 90) u102 102),Z263,Z263⟩,⟨Z1130,Z7034,Z1130,Z1130⟩,(R (R Z2397 u112 112) u126 126),Z3666⟩,⟨⟨(R Z483 u26 26),(R Z5975 u88 88),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7267 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2647,Z3874⟩,⟨⟨Z718,(R (R Z6687 u44 44) u108 108),Z718,Z718⟩,⟨Z1885,(R Z7520 u88 88),Z1885,Z1885⟩,(R u113 Z2947 113),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,(R (R Z6927 u44 44) u108 108),Z999,Z999⟩,⟨(R Z2183 u108 108),Z7816,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3460⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1198,(R (R Z7123 u44 44) u108 108),Z1198,Z1198⟩,(R u49 Z2515 49),Z3733⟩,⟨⟨(R u79 Z555 79),Z6119,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1734,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1734,Z1734⟩,(R Z2697 u124 124),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩,⟨⟨(R u79 Z751 79),(R (R Z6743 u44 44) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1932,Z1932⟩,(R u63 Z3024 63),(R (R Z5087 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5187 u112 112) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z886 u26 26),(R Z6796 u88 88),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R Z7678 u44 44) u108 108),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩,(R Z3200 u64 64)⟩,⟨⟨Z183,(R (R Z5383 u86 86) u102 102),Z183,Z183⟩,⟨Z1064,Z6959,Z1064,Z1064⟩,Z2319,Z3547⟩,⟨⟨(R Z379 u40 40),(R Z5775 u112 112),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1381,Z7169,Z1381,Z1381⟩,(R u49 Z2542 49),Z3774⟩,⟨⟨(R u79 Z648 79),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,(R Z7408 u88 88),Z1789,Z1789⟩,Z2773,(R Z4789 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5212,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,(R (R Z6874 u44 44) u108 108),Z960,Z960⟩,⟨Z2116,Z7728,Z2116,Z2116⟩,Z3327⟩,⟨⟨(R u65 Z225 65),(R (R Z5424 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1087,(R (R Z6996 u44 44) u108 108),Z1087,Z1087⟩,Z2360,Z3639⟩,⟨⟨(R u65 Z437 65),(R Z5820 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1494 u95 95),(R (R Z7222 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2574 113),Z3832⟩,⟨⟨Z705,Z6607,Z705,Z705⟩,⟨(R u104 Z1850 104),(R Z7491 u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2866,(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5255 u120 120),Z88,Z88⟩,⟨Z980,(R Z6903 u88 88),Z980,Z980⟩,⟨Z2155,Z7766,Z2155,Z2155⟩,Z3412⟩,⟨⟨Z271,(R (R (R Z5548 u26 26) u90 90) u120 120),Z271,Z271⟩,⟨(R (R Z1176 u88 88) u95 95),Z7045,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u63 (R u15 Z2411 15) 63),Z3680⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6007,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z7284 u44 44) u108 108),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,Z2658,Z3880⟩,⟨⟨Z722,Z6720,Z722,Z722⟩,⟨Z1893,(R Z7528 u88 88),Z1893,Z1893⟩,Z2966,(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5333 u26 26) u86 86) u90 90),Z146,Z146⟩,⟨Z1006,Z6934,Z1006,Z1006⟩,⟨Z2187,(R (R Z7836 u44 44) u108 108),Z2187,Z2187⟩,Z3488⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5571 u26 26) u90 90) u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1208 u32 32),Z7133,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u49 Z2524 49),Z3745⟩,⟨⟨Z567,Z6155,Z567,Z567⟩,⟨Z1752,(R (R Z7338 u44 44) u108 108),Z1752,Z1752⟩,(R u49 Z2705 49),(R (R (R Z4416 u26 26) u90 90) u124 124)⟩,⟨⟨(R u15 Z762 15),Z6748,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1942,(R Z7565 u88 88),Z1942,Z1942⟩,Z3086,(R (R Z5108 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5195 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z6805 u88 88),Z906,Z906⟩,⟨Z2086,Z7687,Z2086,Z2086⟩,(R u63 Z3238 63)⟩,⟨⟨Z190,(R (R (R Z5388 u86 86) u102 102) u124 124),Z190,Z190⟩,⟨(R Z1074 u86 86),(R (R Z6977 u44 44) u108 108),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2342 u111 111) u125 125),Z3572⟩,⟨⟨Z390,(R (R Z5792 u102 102) u112 112),Z390,Z390⟩,⟨(R (R Z1393 u95 95) u123 123),Z7186,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u49 Z2546 49),Z3797⟩,⟨⟨(R u79 Z660 79),(R (R Z6475 u44 44) u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1814,(R (R Z7429 u44 44) u108 108),Z1814,Z1814⟩,(R (R (R Z2800 u102 102) u120 120) u126 126),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5221 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,Z6884,Z966,Z966⟩,⟨Z2133,(R (R Z7743 u44 44) u108 108),Z2133,Z2133⟩,Z3351⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5430 u26 26) u90 90) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1091,(R (R Z7011 u44 44) u108 108),Z1091,Z1091⟩,Z2364,Z3645⟩,⟨⟨(R u65 Z447 65),(R (R Z5851 u120 120) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z7243 u44 44) u108 108),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2593,Z3854⟩,⟨⟨Z710,(R (R Z6655 u44 44) u108 108),Z710,Z710⟩,⟨(R u104 Z1857 104),(R Z7502 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2883 u40 40) u64 64),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5282 u102 102) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,Z6909,Z984,Z984⟩,⟨Z2169,(R (R Z7788 u44 44) u108 108),Z2169,Z2169⟩,Z3420⟩,⟨⟨Z284,(R (R (R Z5553 u26 26) u90 90) u102 102),Z284,Z284⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z7085 u88 88),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R (R (R Z2475 u40 40) u44 44) u64 64),Z3697⟩,⟨⟨(R Z510 u90 90),Z6023,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7291,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2667,(R Z4220 u102 102)⟩,⟨⟨(R u15 Z735 15),(R (R Z6726 u44 44) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,(R (R (R Z7534 u44 44) u88 88) u108 108),Z1911,Z1911⟩,(R Z2989 u26 26),(R (R (R Z5028 u76 76) u102 102) u126 126)⟩⟩,⟨⟨⟨Z158,(R (R (R (R Z5337 u26 26) u86 86) u90 90) u120 120),Z158,Z158⟩,⟨Z1016,(R (R Z6941 u44 44) u108 108),Z1016,Z1016⟩,⟨Z2204,(R (R Z7844 u44 44) u108 108),Z2204,Z2204⟩,Z3495⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,Z7143,Z1273,Z1273⟩,(R u113 Z2528 113),Z3756⟩,⟨⟨(R Z590 u44 44),Z6203,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1759 u102 102),(R (R Z7357 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2732 113),(R (R Z4612 u102 102) u120 120)⟩,⟨⟨(R u79 Z786 79),Z6761,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1948 u40 40),(R (R Z7624 u44 44) u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z3097 u44 44) u64 64),(R Z5123 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22064 ok22064)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23249 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 16912449612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932169) (lf 74774038937608) (lf 16174932169) (lf 16174932169)) (node (lf 1135043461982863540) (lf 1044956067077619804) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7453250302387237781643) (lf 7600869285471334072336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 1135017065582329928) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139091) (lf 1098955282677465100) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672658288700)) (node (node (lf 99516339626131) (lf 1117002666804314136) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 122610043224084) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 1044916484659019796) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 270351) (lf 117659421818926) (lf 270351) (lf 270351)) (node (lf 15302459524) (lf 134155384815676) (lf 15302459524) (lf 15302459524)) (node (lf 62129722712141) (lf 801734199408476202) (lf 62129722712141) (lf 62129722712141)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 4093992973) (lf 138552827412566) (lf 4093992973) (lf 4093992973)) (node (lf 50033618231379) (lf 1044909887589253128) (lf 50033618231379) (lf 50033618231379)) (lf 16577650871)) (node (node (lf 5301739535) (lf 1008885487811264528) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299813) (lf 1135030259721961556) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555816989) (lf 1098997065730392076) (lf 53332555816989) (lf 53332555816989)) (lf 1007727)) (node (node (lf 14429905047) (lf 10469605404) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 118758262431780) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 972875387053162532) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 1564823) (lf 136351522422836) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442438) (lf 115455969452114) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911055) (lf 972878686527619122) (lf 16040911055) (lf 16040911055)) (lf 3408207))) (node (node (node (lf 9597689991) (lf 810727101253746704) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 837768491838160948) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509879316) (lf 7305649320498383061004) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 136905641238713)) (node (node (lf 1224996691971768328) (lf 1134992876326060056) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1098979476296319140) (lf 74774039224328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718491165) (lf 8560027921910960783380) (lf 68725718491165) (lf 68725718491165)) (lf 9445859000902036996286)) (node (node (lf 14698127515) (lf 7084369465202851627036) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 122610043371558) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 972886382169604132) (lf 16577781959) (lf 16577781959)) (lf 3162407)) (node (node (lf 12953329821) (lf 113262180548666) (lf 12953329821) (lf 12953329821)) (node (lf 14564270217) (lf 6051162634893771505672) (lf 14564270217) (lf 14564270217)) (node (lf 1974505) (lf 909828287046959160) (lf 1974505) (lf 1974505)) (lf 3539287))) (node (node (node (lf 9740205143286557491204) (lf 98965710602256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 9298023806540972556346) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 8117333081340843999244) (lf 123709622509769) (lf 123709622509769)) (lf 16980599003)) (node (node (lf 12013707411) (lf 810743593928343576) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1044940126306500620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 118757188403220) (lf 1827035) (lf 1827035)) (lf 17249018097)) (node (node (lf 85837127663781805736230924) (lf 927827290783072284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 1004413779926663224) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 118758262538276) (lf 136905372803301) (lf 136905372803301)) (lf 3359031)) (node (node (lf 98967120789636) (lf 13422395464) (lf 98967120789636) (lf 98967120789636)) (node (lf 59928551710733) (lf 9002677715489687502856) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 1044953874094161990) (lf 68727597867093) (lf 68727597867093)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 7181131819) (lf 136353267253326) (lf 7181131819) (lf 7181131819)) (node (lf 16174932113) (lf 972888579313844232) (lf 16174932113) (lf 16174932113)) (lf 2023543)) (node (node (lf 42333143965709) (lf 7379535378184181071888) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834773) (lf 981897974504865868) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410684874907) (lf 8560181039900245147660) (lf 120410684874907) (lf 120410684874907)) (lf 139105067245789)) (node (node (lf 98966516703378) (lf 123151745450008) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565532897460) (lf 1099000914557960212) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 747687705345048612) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 516111) (lf 138550143057966) (lf 516111) (lf 516111)) (node (lf 47834058006599) (lf 118760544133190) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194637) (lf 118758664798250) (lf 7584194637) (lf 7584194637)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 7315365925) (lf 138553095848026) (lf 7315365925) (lf 7315365925)) (node (lf 102158438020455122562727954) (lf 6789068428839538032652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 66528306077753)) (node (node (lf 9731956871) (lf 10469212184) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593222676) (lf 9298276025712291807322) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725718605901) (lf 1044912086612508684) (lf 68725718605901) (lf 68725718605901)) (lf 2105591)) (node (node (lf 10330320810210796666888) (lf 119857237147676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004372998013082) (lf 1044925280483532836) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638241445) (lf 9002812838871671652388) (lf 15638241445) (lf 15638241445)) (lf 3440925)) (node (node (lf 8191210140627507527822) (lf 109963377180726) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564270279) (lf 127558315868264) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 97863783120946) (lf 1974385) (lf 1974385)) (lf 3539279))) (node (node (node (lf 11208351879) (lf 927820693310210064) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 900818886621462580) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248573974) (lf 8560027917512914272268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445854497302812360920)) (node (node (lf 9731940489) (lf 12482723864) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 1004392886252634124) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 765693307761541140) (lf 139103053766813) (lf 139103053766813)) (lf 8658067553)) (node (node (lf 14698111115) (lf 837755297698627612) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 1099000915765919782) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 9002902910864219226148) (lf 1908841) (lf 1908841)) (lf 3326247)) (node (node (lf 15101075617) (lf 123157785346106) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 7453115184498247565320) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255332403) (lf 990893080339775544) (lf 8255332403) (lf 8255332403)) (lf 3277149))) (node (node (node (lf 109960827576452) (lf 109960827043856) (lf 109960827576452) (lf 109960827576452)) (node (lf 92487031301390908245950482) (lf 9298239979323086733370) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1117015867454570696) (lf 972875385442549772) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16846250203)) (node (node (lf 12013756563) (lf 98961147199512) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 738671709124853780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 1098959680723976212) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17248952513)) (node (node (lf 88521223348365) (lf 1134992876326518812) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 990896933730746424) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1080992019110461640) (lf 9003001990056021557284) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359035)) (node (node (lf 1026919682161262724) (lf 119860189937736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124504285601153036) (lf 7453223270889304653832) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 112434676557187077582389332) (lf 1044943972449714246) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 15033172052) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079569) (lf 8117513223126915891208) (lf 16175079569) (lf 16175079569)) (lf 16712130803)) (node (node (lf 86321394720901) (lf 8265006115321614434320) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412501) (lf 136347495596108) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 972892977628856332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1153060609606975708)) (node (node (lf 1237015) (lf 1080987063388209176) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1004400584444756004) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990887) (lf 7305676355290286866468) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 1319055) (lf 109963242962996) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 122608834936902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 891806191956049962) (lf 7584210991) (lf 7584210991)) (lf 3293515))) (node (node (node (lf 1155205) (lf 13422362659) (lf 1155205) (lf 1155205)) (node (lf 1351139265865924620) (lf 136355548954736) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 133055269986450) (lf 8117234002149041668108) (lf 133055269986450) (lf 133055269986450)) (lf 136905775554793)) (node (node (lf 11745222791) (lf 864776894657298456) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 1004379691844468744) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057749) (lf 6567779561946705330196) (lf 68725987057749) (lf 68725987057749)) (lf 2056439)) (node (node (lf 10330428900450345582600) (lf 138548935098396) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 1098968476817285156) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 9002839860469435924516) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 6509830173) (lf 117659958689846) (lf 6509830173) (lf 6509830173)) (node (lf 13490512009) (lf 134154915668084) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792662171752) (lf 990889781804892210) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3277139))) (node (node (node (lf 13356032135) (lf 1080943082922508304) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 98961684267060) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 747674507984289804) (lf 119311441649815) (lf 119311441649815)) (lf 9445854497302006923448)) (node (node (lf 1319057) (lf 13825064984) (lf 1319057) (lf 1319057)) (node (lf 101717107957927) (lf 891789698409218060) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 8560090972305744085012) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034753)) (node (node (lf 18143888187405) (lf 864776895999770652) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107741) (lf 122607492366386) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642313) (lf 909817291930681380) (lf 66528037642313) (lf 66528037642313)) (lf 3457327)) (node (node (lf 1351843) (lf 109964048269376) (lf 1351843) (lf 1351843)) (node (lf 129206509461643) (lf 8559919828922833928200) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662547) (lf 127557845188668) (lf 16443662547) (lf 16443662547)) (lf 3440993))) (node (node (node (lf 10403029131) (lf 117657408552976) (lf 10403029131) (lf 10403029131)) (node (lf 102816485367955) (lf 1008911876090396736) (lf 102816485367955) (lf 102816485367955)) (node (lf 1117015867454570696) (lf 972878683977482252) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2072701)) (node (node (lf 46730922074131) (lf 1008905279020367896) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136309) (lf 1004403881905946644) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337444088922144) (lf 972888580119150612) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3219847)) (node (node (lf 720662262378037388) (lf 9298239962830412316700) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17248559289) (lf 1099000916973879352) (lf 17248559289) (lf 17248559289)) (node (lf 7315742795) (lf 972878685722312742) (lf 7315742795) (lf 7315742795)) (lf 3506491)) (node (node (lf 100617059360903) (lf 138551887888456) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 9002749773083725561864) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320629) (lf 1098997069891141706) (lf 136905641320629) (lf 136905641320629)) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 119861129461846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406352) (lf 1044953869933412360) (lf 131956429406352) (lf 131956429406352)) (lf 16577880279)) (node (node (lf 85771571798154) (lf 8043681215233716191248) (lf 85771571798154) (lf 85771571798154)) (node (lf 31339638464533) (lf 1135026961187029068) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 9002956940865608237068) (lf 1810525) (lf 1810525)) (lf 1056891)) (node (node (lf 12282159251) (lf 100066027552796) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1004411579561197604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 6789203550022498926628) (lf 7315726437) (lf 7315726437)) (lf 3326229)) (node (node (lf 1269903) (lf 117659824472116) (lf 1269903) (lf 1269903)) (node (lf 1035945575865450695) (lf 1099000918181838922) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175194319) (lf 990885383758381098) (lf 16175194319) (lf 16175194319)) (lf 3457357))) (node (node (node (lf 2617319431) (lf 109956800512035) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 7600959373956556062766) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995624981) (lf 6272631652368769122316) (lf 51132995624981) (lf 51132995624981)) (lf 141303956283625)) (node (node (lf 10035172900632860393480) (lf 963856087935844376) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025317) (lf 1004411577682149384) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057693) (lf 7453223277486374420500) (lf 68725987057693) (lf 68725987057693)) (lf 2023663)) (node (node (lf 6107389979) (lf 7379508363183486566428) (lf 6107389979) (lf 6107389979)) (node (lf 4094124061) (lf 105014501015590) (lf 4094124061) (lf 4094124061)) (node (lf 16040927463) (lf 990882084149493796) (lf 16040927463) (lf 16040927463)) (lf 3195173)) (node (node (lf 4362346513) (lf 138550679928886) (lf 4362346513) (lf 4362346513)) (node (lf 15638143177) (lf 127550597431391) (lf 15638143177) (lf 15638143177)) (node (lf 16175194345) (lf 1098979471933276216) (lf 16175194345) (lf 16175194345)) (lf 3424597))) (node (node (node (lf 40133852209159) (lf 7379400270195359711248) (lf 40133852209159) (lf 40133852209159)) (node (lf 16107552912) (lf 1080962874132299828) (lf 16107552912) (lf 16107552912)) (node (lf 8191327264458147414166) (lf 6789167508031340363788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8389615675)) (node (node (lf 5570256915) (lf 15033171992) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 118760074739724) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 828743702544842772) (lf 778331) (lf 778331)) (lf 17249050873)) (node (node (lf 85837127537679366701088780) (lf 9298059818845317169180) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 1004423675128807474) (lf 516143) (lf 516143)) (node (lf 13282196226605860044872) (lf 8560235096289913225252) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3277107)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 128657491845258) (lf 6567707497755597504520) (lf 128657491845258) (lf 128657491845258)) (node (lf 16846315731) (lf 120953527566396) (lf 16846315731) (lf 16846315731)) (lf 3539297))) (node (node (node (lf 13624270987) (lf 136349106503696) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 1008916274136842312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104575551798932480008470554) (lf 118756651532300) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 68727329235005)) (node (node (lf 46732801187861) (lf 927847081589604376) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 945837291984273428) (lf 35737953542169) (lf 35737953542169)) (node (lf 17248821465) (lf 1044953870738718740) (lf 17248821465) (lf 17248821465)) (lf 3318163)) (node (node (lf 990878240020267148) (lf 109962840309806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 14967046204) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 891803992932794406) (lf 16846250187) (lf 16846250187)) (lf 3440961)) (node (node (lf 819750800901554310) (lf 14630469708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 972878683709046792) (lf 16040714439) (lf 16040714439)) (node (lf 136905641205941) (lf 1098993765584830546) (lf 136905641205941) (lf 136905641205941)) (lf 3506545))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 13825114190) (lf 1400875) (lf 1400875)) (node (lf 13893181585) (lf 1098953083654209544) (lf 13893181585) (lf 13893181585)) (node (lf 1117027414004498612) (lf 1098999263142969436) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1155085) (lf 810727103401459728) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 9150566955237920948296) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139083) (lf 7453376395475658784780) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672121417788)) (node (node (lf 99516339626117) (lf 5637767192) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614297269) (lf 1004423673115541524) (lf 136901614297269) (lf 136901614297269)) (node (lf 942183) (lf 9003056024455457079316) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 221207) (lf 123156980039726) (lf 221207) (lf 221207)) (node (lf 15302459524) (lf 1004413780866187334) (lf 15302459524) (lf 15302459524)) (node (lf 68726792478797) (lf 828755793951522858) (lf 68726792478797) (lf 68726792478797)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 7315365931) (lf 123159932829786) (lf 7315365931) (lf 7315365931)) (node (lf 102158438020456222141603906) (lf 1098953083654602760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 9150697582724241866934)) (node (node (lf 3154239499) (lf 1008885487811330064) (lf 3154239499) (lf 3154239499)) (node (lf 64325524299797) (lf 1135039055815114836) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294605) (lf 8560280119092047478796) (lf 51133398294605) (lf 51133398294605)) (lf 974959)) (node (node (lf 963870385950048390) (lf 113260167282716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 122610043355172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564517) (lf 8117369123332002562084) (lf 7852564517) (lf 7852564517)) (lf 3522841)) (node (node (lf 1826967) (lf 138550545711156) (lf 1826967) (lf 1826967)) (node (lf 1646665) (lf 1099000918718709842) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 118759201669170) (lf 16040911023) (lf 16040911023)) (lf 3440975))) (node (node (node (lf 10134560903) (lf 837748699420622864) (lf 10134560903) (lf 10134560903)) (node (lf 16040452267) (lf 837768492375031860) (lf 16040452267) (lf 16040452267)) (node (lf 1531287651155091476) (lf 7748371178268217606156) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 136905641107641)) (node (node (lf 9731956877) (lf 11677319192) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 666609717040283660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105181121531399715726983244) (lf 738671709997269012) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2105473)) (node (node (lf 12550627475) (lf 819740899725983772) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 1004423674323501094) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 8117459195324550135844) (lf 16577781927) (lf 16577781927)) (lf 3211559)) (node (node (lf 15100813469) (lf 12482936890) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 6272523563778688778248) (lf 1663051) (lf 1663051)) (node (lf 2105585) (lf 1044953873154637880) (lf 2105585) (lf 2105585)) (lf 3359067))) (node (node (node (lf 79174032212100) (lf 100065222246416) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439284441139) (lf 9298059835337991585850) (lf 32439284441139) (lf 32439284441139)) (node (lf 136904298930391) (lf 765688909715030028) (lf 136904298930391) (lf 136904298930391)) (lf 16980598971)) (node (node (lf 14161191059) (lf 900815587817930776) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1044912086343999500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 990873288056471572) (lf 1827031) (lf 1827031)) (lf 17249018081)) (node (node (lf 86322065875085) (lf 981870486714220572) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1004418177973239864) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 1098997067341004836) (lf 136904835899593) (lf 136904835899593)) (lf 3408183)) (node (node (lf 125356406513826) (lf 113263120072776) (lf 125356406513826) (lf 125356406513826)) (node (lf 59929625468941) (lf 6272631650169745866760) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867061) (lf 118760544239686) (lf 68727597867061) (lf 68727597867061)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 138552290541646) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079625) (lf 8560199052099731406856) (lf 16175079625) (lf 16175079625)) (lf 8121147479)) (node (node (lf 5167521805) (lf 7600896307069098344464) (lf 5167521805) (lf 5167521805)) (node (lf 64325524299827) (lf 119852807913548) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855771) (lf 891789699281633292) (lf 138003407855771) (lf 138003407855771)) (lf 141304224719069)) (node (node (lf 98966046916740) (lf 138546787287064) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 860278799299035172) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990885) (lf 9002758795676143108132) (lf 1990885) (lf 1990885)) (lf 3440913)) (node (node (lf 86441664369572614215221262) (lf 100067638165556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687899719) (lf 122610043633734) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389501005) (lf 990885382684377130) (lf 8389501005) (lf 8389501005)) (lf 3342663))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 7315169293) (lf 131956428636256) (lf 7315169293) (lf 7315169293)) (node (lf 133605361344659) (lf 666609714691473420) (lf 133605361344659) (lf 133605361344659)) (lf 13872528070710259515448)) (node (node (lf 11745239183) (lf 783712100156669976) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 9298240000213807661152) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133398229021) (lf 9003056020057410568204) (lf 51133398229021) (lf 51133398229021)) (lf 2105583)) (node (node (lf 10330428900450345598996) (lf 123155772080156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 90167201751076) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 828752495416639524) (lf 2007269) (lf 2007269)) (lf 3473693)) (node (node (lf 2214830105) (lf 12214435894) (lf 2214830105) (lf 2214830105)) (node (lf 13490512009) (lf 14497079404) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946281) (lf 1098976173398392882) (lf 62129856946281) (lf 62129856946281)) (lf 3162451))) (node (node (node (lf 13355835527) (lf 79170474541072) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 8043681235024925491252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 738667311950757900) (lf 119311441748167) (lf 119311441748167)) (lf 9445854497302812360888)) (node (node (lf 10805715085) (lf 12885426200) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 1004393985764278284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218653) (lf 801722101559345172) (lf 139103322218653) (lf 139103322218653)) (lf 8658067521)) (node (node (lf 14698373275) (lf 7600896313666168111132) (lf 14698373275) (lf 14698373275)) (node (lf 4094074909) (lf 122610043404330) (lf 4094074909) (lf 4094074909)) (node (lf 66528037642343) (lf 972888581192892452) (lf 66528037642343) (lf 66528037642343)) (lf 3457325)) (node (node (lf 303139) (lf 131953878499386) (lf 303139) (lf 303139)) (node (lf 50032947060747) (lf 7748263089678137262088) (lf 50032947060747) (lf 50032947060747)) (node (lf 7718199347) (lf 1098979471933669432) (lf 7718199347) (lf 7718199347)) (lf 3318163))) (node (node (node (lf 5033271307) (lf 9664299024) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 9298059838636526469184) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123159866687688) (lf 801717706734059532) (lf 123159866687688) (lf 123159866687688)) (lf 16846250171)) (node (node (lf 14161240211) (lf 927840484519739416) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1004392886789505044) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348640) (lf 972886381095862292) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17248821441)) (node (node (lf 121506840682645) (lf 8265123215508996046876) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 1004423675531460664) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465800) (lf 1044925280752042020) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391803)) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 1495254456089550860) (lf 972867688592605192) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 112434528969722038816768052) (lf 1098987168515063878) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 1053944579064422562) (lf 16107044948) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131956429406408) (lf 945830695786921992) (lf 131956429406408) (lf 131956429406408)) (lf 16712130791)) (node (node (lf 702640716170477700) (lf 9298023783451228373008) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286629) (lf 138546787287116) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 8117513225325939146764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140754468946140)) (node (node (lf 3691192343) (lf 1135030259721961496) (lf 3691192343) (lf 3691192343)) (node (lf 136352328261812) (lf 1004403882979688484) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990891) (lf 972870989006585892) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 1564833) (lf 12080218164) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 1099000917913403462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449731119) (lf 8560235099588448108586) (lf 7449731119) (lf 7449731119)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 13422362691) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 138554572243056) (lf 1433647) (lf 1433647)) (node (lf 133055538421906) (lf 8559955859918876213260) (lf 133055538421906) (lf 133055538421906)) (lf 136905775554777)) (node (node (lf 13892968591) (lf 85767007469592) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573477) (lf 738665112055087112) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332555767837) (lf 6789140490831622602772) (lf 53332555767837) (lf 53332555767837)) (lf 2056431)) (node (node (lf 1269787) (lf 6715425576528734748700) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 1099000915631702052) (lf 4094124085) (lf 4094124085)) (node (lf 7047274567) (lf 891802890870947876) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 2214797329) (lf 123157516910646) (lf 2214797329) (lf 2214797329)) (node (lf 1777865) (lf 134155385634932) (lf 1777865) (lf 1777865)) (node (lf 1657395039200723052) (lf 9003056040948131495986) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817425) (lf 1135006070465986612) (lf 16174817425) (lf 16174817425)) (node (lf 135804250415255) (lf 7305658327697637818380) (lf 135804250415255) (lf 135804250415255)) (lf 9445854496202495295672)) (node (node (lf 1204243) (lf 688152) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1004411577950584844) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944732) (lf 9002812830075578630164) (lf 138553297944732) (lf 138553297944732)) (lf 8657969249)) (node (node (lf 33537050976269) (lf 8043645193033766928412) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 1004411580500721714) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 9002920925262728740900) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506479)) (node (node (lf 1368227) (lf 12885524544) (lf 1368227) (lf 1368227)) (node (lf 128657491869899) (lf 630578721870413832) (lf 128657491869899) (lf 128657491869899)) (node (lf 16443662515) (lf 14496399420) (lf 16443662515) (lf 16443662515)) (lf 3473761))) (node (node (node (lf 11476770955) (lf 119856431841296) (lf 11476770955) (lf 11476770955)) (node (lf 133603213615283) (lf 927851479636213832) (lf 133603213615283) (lf 133603213615283)) (node (lf 136354476007624) (lf 8117396131735627300876) (lf 136354476007624) (lf 136354476007624)) (lf 68727732084845)) (node (node (lf 29139004497941) (lf 1080962874132037656) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 122605479100436) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305049) (lf 972892978165727252) (lf 15101305049) (lf 15101305049)) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 9298275991627431346204) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231119008) (lf 122608834625596) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 118758396362790) (lf 7315742763) (lf 7315742763)) (lf 3350935)) (node (node (lf 127005875364007) (lf 13825065036) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 765686707470549000) (lf 13893198023) (lf 13893198023)) (node (lf 139104664576181) (lf 1044946171472969802) (lf 139104664576181) (lf 139104664576181)) (lf 3441009)))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 4093992997) (lf 123159664394326) (lf 4093992997) (lf 4093992997)) (node (lf 1080987069697294480) (lf 118756383490056) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16577880247)) (node (node (lf 85771370446980) (lf 9150485859658302554128) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864357) (lf 1135030259721961548) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555817045) (lf 990910674673303564) (lf 53332555817045) (lf 53332555817045)) (lf 1056887)) (node (node (lf 14429642899) (lf 102265050841116) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 909817291058266148) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 801730897652367396) (lf 7852597349) (lf 7852597349)) (lf 3375385)) (node (node (lf 1564827) (lf 119858847760436) (lf 1564827) (lf 1564827)) (node (lf 963883583378350214) (lf 118761350226002) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175194287) (lf 1044928579286925354) (lf 16175194287) (lf 16175194287)) (lf 3490125))) (node (node (node (lf 4764803079) (lf 5637767203) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 9150485876150976970798) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158293) (lf 6567779557548658819084) (lf 64327135158293) (lf 64327135158293)) (lf 141303956283609)) (node (node (lf 1224988445433233416) (lf 981870486713761816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 945830694914506760) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718556749) (lf 7748371182666264117268) (lf 68725718556749) (lf 68725718556749)) (lf 2023647)) (node (node (lf 10537361555) (lf 810733699934355484) (lf 10537361555) (lf 10537361555)) (node (lf 8389107771) (lf 122606687060006) (lf 8389107771) (lf 8389107771)) (node (lf 15638257831) (lf 1044925280483246116) (lf 15638257831) (lf 15638257831)) (lf 3260709)) (node (node (lf 6509830161) (lf 105565599039546) (lf 6509830161) (lf 6509830161)) (node (lf 14564270217) (lf 134148204101727) (lf 14564270217) (lf 14564270217)) (node (lf 16175194345) (lf 972886383511781432) (lf 16175194345) (lf 16175194345)) (lf 3539285))) (node (node (node (lf 13745036271621) (lf 702640712344371216) (lf 13745036271621) (lf 13745036271621)) (node (lf 131954281660560) (lf 9298276005921082507318) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 765688906493804556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8255135803)) (node (node (lf 5570453523) (lf 16107044888) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669463) (lf 118756651819020) (lf 135802102669463) (lf 135802102669463)) (node (lf 778327) (lf 9002839851673342902292) (lf 778327) (lf 778327)) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 85767544733724) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 1099000916571226162) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860028488) (lf 945846088949710884) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3309875)) (node (node (lf 3557072901) (lf 131954281152576) (lf 3557072901) (lf 3557072901)) (node (lf 1053962173398212746) (lf 7748299118475156291592) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846315699) (lf 127550597431356) (lf 16846315699) (lf 16846315699)) (lf 3162467))) (node (node (node (lf 11476885643) (lf 138548129792016) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 1080973869248512072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 990868890009960460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68726792364093)) (node (node (lf 83417800140907063963435012) (lf 105558753935384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023605) (lf 1004418175557320724) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272225) (lf 118757188796436) (lf 15101272225) (lf 15101272225)) (lf 3326211)) (node (node (lf 990879889489035404) (lf 11677564974) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369576581) (lf 122610311200828) (lf 15369576581) (lf 15369576581)) (node (lf 16846250155) (lf 945847188461338662) (lf 16846250155) (lf 16846250155)) (lf 3473729)) (node (node (lf 1035927981531652258) (lf 15033172044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714383) (lf 945830694041911304) (lf 16040714383) (lf 16040714383)) (node (lf 139104664461493) (lf 120960775454812) (lf 139104664461493) (lf 139104664461493)) (lf 3539313))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 117661569302606) (lf 3959808043) (lf 3959808043)) (node (lf 16175079631) (lf 8117459179931387346952) (lf 16175079631) (lf 16175079631)) (node (lf 1135041812513980596) (lf 1099005860212736104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 42333143932939) (lf 8043591143241168617488) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638579221) (lf 9298239987019668127816) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733373595) (lf 972886380558991372) (lf 121510733373595) (lf 121510733373595)) (lf 114852565098911132447113276)) (node (node (lf 810733704834072708) (lf 1008919572671741976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 81371108990996) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 1098959680724369428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 221199) (lf 131953073193006) (lf 221199) (lf 221199)) (node (lf 1867908) (lf 945864779774967878) (lf 1867908) (lf 1867908)) (node (lf 68727060930637) (lf 972878685990748202) (lf 68727060930637) (lf 68727060930637)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 7315218445) (lf 131956025983066) (lf 7315218445) (lf 7315218445)) (node (lf 102157552558725185994768402) (lf 6051198665889813790732) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2039929)) (node (node (lf 5301985295) (lf 9298167898639304491024) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 1135043453861691476) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605909) (lf 990868891083964428) (lf 68725718605909) (lf 68725718605909)) (lf 115457138689183988937637950)) (node (node (lf 13745439023113) (lf 10469670940) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078634) (lf 990882084351082532) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443580645) (lf 8560090981101837107236) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 1564815) (lf 102266795671606) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 122610312216668) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040714415) (lf 990889780730888242) (lf 16040714415) (lf 16040714415)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 864770297587499024) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 7379562419573154644020) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 972867688861040652) (lf 1761367) (lf 1761367)) (lf 141303956054201)) (node (node (lf 1187983) (lf 12080021528) (lf 1187983) (lf 1187983)) (node (lf 1098979476296204436) (lf 1004384090159480844) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103322218715) (lf 9002749779680795328532) (lf 139103322218715) (lf 139103322218715)) (lf 8658067577)) (node (node (lf 14698111123) (lf 7084387479601361141788) (lf 14698111123) (lf 14698111123)) (node (lf 4362575901) (lf 105014501408806) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 8560181053094384680996) (lf 15503777959) (lf 15503777959)) (lf 3260711)) (node (node (lf 12953329809) (lf 117660227125306) (lf 12953329809) (lf 12953329809)) (node (lf 50033081294923) (lf 630578718649188360) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 118759604715576) (lf 7852679251) (lf 7852679251)) (lf 3391835))) (node (node (node (lf 109960357789828) (lf 102264245534736) (lf 109960357789828) (lf 109960357789828)) (node (lf 32439150206995) (lf 1135009369000869946) (lf 32439150206995) (lf 32439150206995)) (node (lf 136903762043081) (lf 9002776796880513089548) (lf 136903762043081) (lf 136903762043081)) (lf 16846315739)) (node (node (lf 12013723795) (lf 927837185984806936) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 122604942622732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 1044916484390223892) (lf 1827023) (lf 1827023)) (lf 17249018049)) (node (node (lf 121506572230805) (lf 1008892084881096732) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 118760075100216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803273) (lf 8560280132286187012132) (lf 136905372803273) (lf 136905372803273)) (lf 3424567)) (node (node (lf 125355399856260) (lf 13422461000) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254456089550922) (lf 6567779555349635563528) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 66528305913909) (lf 1098997069622706246) (lf 66528305913909) (lf 66528305913909)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 14362001492) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101141137) (lf 909801898767892488) (lf 15101141137) (lf 15101141137)) (lf 8121147447)) (node (node (lf 5167620109) (lf 9297996761853464100880) (lf 5167620109) (lf 5167620109)) (node (lf 29140480991253) (lf 123151745450060) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407790235) (lf 9002902897670079692812) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609606975708)) (node (node (lf 810733704834072708) (lf 1008926169741606936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 1004393987374891044) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876131) (lf 6789167521225479897124) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 1319067) (lf 102266661453876) (lf 1319067) (lf 1319067)) (node (lf 47833655336967) (lf 1004423676470984774) (lf 47833655336967) (lf 47833655336967)) (node (lf 1957999) (lf 93465736609834) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 10000375941) (lf 1335320) (lf 10000375941) (lf 10000375941)) (node (lf 7315365901) (lf 136354475212896) (lf 7315365901) (lf 7315365901)) (node (lf 133055538446547) (lf 7748299120674179547148) (lf 133055538446547) (lf 133055538446547)) (lf 13872528070710259417144)) (node (node (lf 13892722831) (lf 810733698323546136) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 9298276029010826690656) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605853) (lf 1098955282677858316) (lf 68725718605853) (lf 68725718605853)) (lf 2105567)) (node (node (lf 10330428896601853558792) (lf 131951865233436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575931) (lf 90167202013220) (lf 4362575931) (lf 4362575931)) (node (lf 16443547813) (lf 972878685588095012) (lf 16443547813) (lf 16443547813)) (lf 3490077)) (node (node (lf 2214830097) (lf 113261912113206) (lf 2214830097) (lf 2214830097)) (node (lf 14564270279) (lf 14496399455) (lf 14564270279) (lf 14564270279)) (node (lf 70926084186217) (lf 9002902918560800620594) (lf 70926084186217) (lf 70926084186217)) (lf 3195219))) (node (node (node (lf 11208417415) (lf 981863889643962384) (lf 11208417415) (lf 11208417415)) (node (lf 12953444497) (lf 8265042163909842763828) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415315) (lf 9002749775282748817420) (lf 135804250415315) (lf 135804250415315)) (lf 9445854497302812229816)) (node (node (lf 1187981) (lf 13422362648) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 1004403881369075724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 7305712375291212873748) (lf 138553499295962) (lf 138553499295962)) (lf 8658034801)) (node (node (lf 1286173) (lf 837755298235498524) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 1004423674591936554) (lf 8389107765) (lf 8389107765)) (node (lf 66527500755017) (lf 8117477209723059650596) (lf 66527500755017) (lf 66527500755017)) (lf 3522861)) (node (node (lf 319523) (lf 136351925076026) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 972854494452875272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 990900775847247932) (lf 16577896691) (lf 16577896691)) (lf 3375457))) (node (node (node (lf 2885804043) (lf 113259361976336) (lf 2885804043) (lf 2885804043)) (node (lf 102816619602099) (lf 927847081992372288) (lf 102816619602099) (lf 102816619602099)) (node (lf 136354476007638) (lf 828739301277106188) (lf 136354476007638) (lf 136354476007638)) (lf 16846119099)) (node (node (lf 14161436819) (lf 98961684070424) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 1004396185324437524) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695200) (lf 8117459186528457113620) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162371)) (node (node (lf 121506840682637) (lf 9298140883638609985564) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 1044940129259290680) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621449416) (lf 9003056033251550101540) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3440955)) (node (node (lf 10847144907794593103878) (lf 131954818023496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 8560027915313891016712) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 8117513259410799607882) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3285391)))) (node (node (node (node (lf 729663413244969092) (lf 3187075) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1053937981793255562) (lf 16643981396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123159128375440) (lf 9002956938666584981512) (lf 123159128375440) (lf 123159128375440)) (lf 16712130775)) (node (node (lf 702640716170477700) (lf 900799095412162576) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286613) (lf 981902372551442508) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 8560235083095773691916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105000128732)) (node (node (lf 5838675991) (lf 95667980976156) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 122606552842276) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016482) (lf 8117333094534983532580) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3277077)) (node (node (lf 1826977) (lf 113261777895476) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 122610043666506) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194347) (lf 945849387484594218) (lf 16175194347) (lf 16175194347)) (lf 3375437))) (node (node (node (lf 1220741) (lf 14362001443) (lf 1220741) (lf 1220741)) (node (lf 11142112669538808283150) (lf 138555109113976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113170) (lf 666609717912698892) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 136905775554745)) (node (node (lf 7600842263877932630150) (lf 927827290380009496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 1004393985495842824) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057741) (lf 738671706776043540) (lf 68725987057741) (lf 68725987057741)) (lf 2056415)) (node (node (lf 3959660571) (lf 6862999529118679597084) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 1004400584578973734) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 945846087204700196) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 4362346521) (lf 131953610063926) (lf 4362346521) (lf 4362346521)) (node (lf 1908937) (lf 122610311331932) (lf 1908937) (lf 1908937)) (node (lf 1657395039200723048) (lf 118759604322360) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342675))) (node (node (node (lf 1122313) (lf 6641530507245635469328) (lf 1122313) (lf 1122313)) (node (lf 12886327440) (lf 981883680853753908) (lf 12886327440) (lf 12886327440)) (node (lf 135804116066455) (lf 8117315066942334484492) (lf 135804116066455) (lf 135804116066455)) (lf 2056315)) (node (node (lf 3422724115) (lf 14362001432) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669491) (lf 1004413776973873164) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553499295900) (lf 828743699323617300) (lf 138553499295900) (lf 138553499295900)) (lf 8657969217)) (node (node (lf 51129237020685) (lf 900805692481929244) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 118760075051058) (lf 516155) (lf 516155)) (node (lf 13282160193960349040712) (lf 972892979239469092) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162419)) (node (node (lf 1400995) (lf 12885590080) (lf 1400995) (lf 1400995)) (node (lf 119860593516682) (lf 9002641686692668473352) (lf 119860593516682) (lf 119860593516682)) (node (lf 16577880275) (lf 134154915053628) (lf 16577880275) (lf 16577880275)) (lf 3490145))) (node (node (node (lf 13624254603) (lf 123154966773776) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 109956800544840) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 828739304498331660) (lf 1794139) (lf 1794139)) (lf 68727329366109)) (node (node (lf 46731190542357) (lf 100061195714584) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 1004411578487455764) (lf 66524816023607) (lf 66524816023607)) (node (lf 141302345474265) (lf 945837292856688660) (lf 141302345474265) (lf 141302345474265)) (lf 3285391)) (node (node (lf 990879889489084564) (lf 98967723868206) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 14497079356) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 990883183661121574) (lf 16040943819) (lf 16040943819)) (lf 3375425)) (node (node (lf 127005338427527) (lf 688204) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040714443) (lf 765686710691774472) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 990907373990936658) (lf 139104933028069) (lf 139104933028069)) (lf 3457393)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 2885984269) (lf 131955757547606) (lf 2885984269) (lf 2885984269)) (node (lf 131956429357200) (lf 990866692060708872) (lf 131956429357200) (lf 131956429357200)) (lf 16577781975)) (node (node (lf 85771571798148) (lf 9298059812248247402512) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325255864341) (lf 1135043453861691468) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555817037) (lf 1044953870201847820) (lf 53332555817037) (lf 53332555817037)) (lf 1056879)) (node (node (lf 12282159239) (lf 105563585773596) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 945846088077295652) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 7305712384087305895972) (lf 7047258149) (lf 7047258149)) (lf 3408153)) (node (node (lf 1826971) (lf 123157382692916) (lf 1826971) (lf 1826971)) (node (lf 1035941177416278150) (lf 122610043732050) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943823) (lf 1098971775352274986) (lf 16040943823) (lf 16040943823)) (lf 3539277))) (node (node (node (lf 2617368583) (lf 702640708586242064) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943849737030778894) (lf 819754093865517108) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045589) (lf 6789140486433576091660) (lf 64327672045589) (lf 64327672045589)) (lf 141303956283577)) (node (node (lf 1224996691971784716) (lf 1008892084880637976) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702322458773) (lf 118756383383560) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995575837) (lf 972867689397911572) (lf 51132995575837) (lf 51132995575837)) (lf 2023615)) (node (node (lf 10537361547) (lf 810733700471226396) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 1004411579695415334) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 90167201726500) (lf 16040911047) (lf 16040911047)) (lf 3309861)) (node (node (lf 6510092321) (lf 109963645616186) (lf 6510092321) (lf 6510092321)) (node (lf 15638012041) (lf 134155384815724) (lf 15638012041) (lf 15638012041)) (node (lf 1974511) (lf 8117459206319666413624) (lf 1974511) (lf 1974511)) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 8264843985735028801552) (lf 40133852274697) (lf 40133852274697)) (node (lf 131954281660560) (lf 7379562422871689527354) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061472918) (lf 7305676342096147333132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980599027)) (node (node (lf 10134659219) (lf 16643981336) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 122610043158540) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 909808493555843092) (lf 778319) (lf 778319)) (lf 17249050849)) (node (node (lf 85837127663781805736280076) (lf 981870486714155036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 122607895019576) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 9002956954059747770404) (lf 136905372803303) (lf 136905372803303)) (lf 3424565)) (node (node (lf 6778429477) (lf 136352327729216) (lf 6778429477) (lf 6778429477)) (node (lf 59929625469003) (lf 8117233999950018412552) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 134148204101692) (lf 16309182643) (lf 16309182643)) (lf 3195235))) (node (node (node (lf 13624369291) (lf 7379508356586416799760) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1117002666804346952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 1044912086343712780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658419804)) (node (node (lf 83418980840614172431630340) (lf 981890277923356696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 118760074805268) (lf 66524279119897) (lf 66524279119897)) (node (lf 141302345441441) (lf 1098997066267262996) (lf 141302345441441) (lf 141302345441441)) (lf 3350935)) (node (node (lf 270363) (lf 113261375242286) (lf 270363) (lf 270363)) (node (lf 1867976) (lf 14966161468) (lf 1867976) (lf 1867976)) (node (lf 15772246187) (lf 118758396756006) (lf 15772246187) (lf 15772246187)) (lf 3506497)) (node (node (lf 1035923583015338118) (lf 16107044940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 118756383096840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 127557845221480) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3178869))))) (node (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 3959775243) (lf 131955220676686) (lf 3959775243) (lf 3959775243)) (node (lf 15101190289) (lf 891787500258377736) (lf 15101190289) (lf 15101190289)) (lf 1135043461982748852)) (node (node (lf 1946296333) (lf 7084387473004291375120) (lf 1946296333) (lf 1946296333)) (node (lf 33538661834789) (lf 9298276015816687157320) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855819) (lf 8117459182130410602508) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792886373586534460)) (node (node (lf 85771907383428) (lf 1080977167783411736) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184565) (lf 122605479493652) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892581) (lf 747687702123823140) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 188431) (lf 136351119769646) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 1004418178912763974) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 828755797172748330) (lf 8389533805) (lf 8389533805)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 4093943821) (lf 136354072559706) (lf 4093943821) (lf 4093943821)) (node (lf 102158438002440724053245970) (lf 6567707499954620760076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 66528440393833)) (node (node (lf 9731956875) (lf 9298239956233342550032) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 9298167939321234718810) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398294557) (lf 9003001976861882023948) (lf 51133398294557) (lf 51133398294557)) (lf 2105595)) (node (node (lf 31337759285257) (lf 117658213859356) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 1044940127917113380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908965) (lf 801730900873592868) (lf 1908965) (lf 1908965)) (lf 3391773)) (node (node (lf 1826959) (lf 105565330604086) (lf 1826959) (lf 1826959)) (node (lf 1646791) (lf 127557845188703) (lf 1646791) (lf 1646791)) (node (lf 8855513644349823500462) (lf 1044932977064640562) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 900799095143333904) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 864790090139303988) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 8117306059743079727116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 136904835801273)) (node (node (lf 9731940489) (lf 12214255640) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 738667311078342668) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 972868788909555732) (lf 123709890977949) (lf 123709890977949)) (lf 8658067569)) (node (node (lf 12550627467) (lf 7379535384781250838556) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 122606687453222) (lf 8389140541) (lf 8389140541)) (node (lf 9076870068535266164902) (lf 891802893421166628) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863)) (node (node (lf 15100813457) (lf 119859250413626) (lf 15100813457) (lf 15100813457)) (node (lf 43435877294091) (lf 7305541231908302716936) (lf 43435877294091) (lf 43435877294091)) (node (lf 7852679219) (lf 1098997068683182136) (lf 7852679219) (lf 7852679219)) (lf 3490139))) (node (node (node (lf 109960827576454) (lf 105562780467216) (lf 109960827576454) (lf 109960827576454)) (node (lf 63225878454323) (lf 8855446063959214129210) (lf 63225878454323) (lf 63225878454323)) (node (lf 136904298930377) (lf 801717703512834060) (lf 136904298930377) (lf 136904298930377)) (lf 16846315707)) (node (node (lf 14161207443) (lf 864790088797028376) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1099000914021089292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 81371108704276) (lf 1843297) (lf 1843297)) (lf 17248952545)) (node (node (lf 121506572230797) (lf 1080949679992766492) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 122610043519032) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117024664621465828) (lf 990882085223497764) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506487)) (node (node (lf 1026919682161262724) (lf 117661166649416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495245658989871116) (lf 738665109706276872) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 68727329169461) (lf 990900776921169990) (lf 68727329169461) (lf 68727329169461)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 129204361715851) (lf 14630469716) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174882961) (lf 972892977360420872) (lf 16174882961) (lf 16174882961)) (lf 7986667575)) (node (node (lf 86321394720907) (lf 864770298930003984) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412517) (lf 131948912214092) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675210) (lf 8560199054298754662412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140754468946164)) (node (node (lf 98966516703364) (lf 1135026961187029016) (lf 98966516703364) (lf 98966516703364)) (node (lf 136351858475188) (lf 765702102982148132) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 765702100633337892) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 1319063) (lf 105565196386356) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 108858899685446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 1098971775351881770) (lf 7584211023) (lf 7584211023)) (lf 3260747))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (node (lf 1351112876378849292) (lf 138553498501216) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 119861130453138) (lf 972858892767887372) (lf 119861130453138) (lf 119861130453138)) (lf 13872528070710125199416)) (node (node (lf 11745222795) (lf 837755296490422296) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 630578720997998600) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555767885) (lf 6272631656766815633428) (lf 53332555767885) (lf 53332555767885)) (lf 2105535)) (node (node (lf 10330428900450345598984) (lf 136349911810076) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 122606553235492) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876133) (lf 828752498637864996) (lf 1876133) (lf 1876133)) (lf 3522845)) (node (node (lf 4362346525) (lf 12214501430) (lf 4362346525) (lf 4362346525)) (node (lf 15638012103) (lf 14967046252) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 118759202062386) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227987))) (node (node (node (lf 13355901063) (lf 1008885487810838544) (lf 13355901063) (lf 13355901063)) (node (lf 16174817455) (lf 9298059832039456702516) (lf 16174817455) (lf 16174817455)) (node (lf 119311441748119) (lf 6272640659568023879692) (lf 119311441748119) (lf 119311441748119)) (lf 9187586568371679461560)) (node (node (lf 1187977) (lf 622616) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407757334) (lf 122604942229516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 972875385979420692) (lf 123160135155868) (lf 123160135155868)) (lf 8658034785)) (node (node (lf 15944730714125) (lf 7379562406379015110684) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 1044940128319766570) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642341) (lf 8560199067492894195748) (lf 66528037642341) (lf 66528037642341)) (lf 3359023)) (node (node (lf 417827) (lf 138550948364346) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 8117197971152999383048) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 118761349333052) (lf 16846332147) (lf 16846332147)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 9664364560) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 981890277923520576) (lf 100617462112403) (lf 100617462112403)) (node (lf 136354006221000) (lf 7453313345080875483148) (lf 136354006221000) (lf 136354006221000)) (lf 9298289549712696230074)) (node (node (lf 1220629) (lf 981883680853491736) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 860288693830090772) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695200) (lf 9002902902068126203924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3187075)) (node (node (lf 121506572181645) (lf 9298167905236374257692) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526433) (lf 1098983324787834936) (lf 12953526433) (lf 12953526433)) (node (lf 1925227) (lf 1098968476817391652) (lf 1925227) (lf 1925227)) (lf 3473723)) (node (node (lf 10847144912192639614982) (lf 136352864600136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339945998) (lf 738665112927502344) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 1044953874362597450) (lf 139104933028083) (lf 139104933028083)) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1053944578863022218) (lf 16912449620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131955221397648) (lf 990910674404868104) (lf 131955221397648) (lf 131955221397648)) (lf 16712130743)) (node (node (lf 79174300680324) (lf 900799095949033488) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524332597) (lf 1008926169741606988) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 945832894810177548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140754468896988)) (node (node (lf 5838921751) (lf 98966515908636) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 891802892548751396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 765702103854563364) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 1269911) (lf 12080283700) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 122609103372362) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194343) (lf 118758665191466) (lf 16175194343) (lf 16175194343)) (lf 3391821))) (node (node (node (lf 1351813) (lf 14362001475) (lf 1351813) (lf 1351813)) (node (lf 11142328850567594852390) (lf 7379508373079091216430) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045651) (lf 6125057699778824273932) (lf 64327672045651) (lf 64327672045651)) (lf 136905775325369)) (node (node (lf 1187857) (lf 85767544340504) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 860288693024784392) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555702301) (lf 7305649324896429572116) (lf 53332555702301) (lf 53332555702301)) (lf 2056383)) (node (node (lf 6107144219) (lf 7084360458003596869660) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 1004403883113906214) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 118758262145060) (lf 6912794663) (lf 6912794663)) (lf 3178789)) (node (node (lf 6509830169) (lf 136351656640566) (lf 6509830169) (lf 6509830169)) (node (lf 1646729) (lf 1099000919389798492) (lf 1646729) (lf 1646729)) (node (lf 1657395039200706664) (lf 101162318004280) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3391829))) (node (node (node (lf 13745036271623) (lf 7084252365015470014480) (lf 13745036271623) (lf 13745036271623)) (node (lf 16107700398) (lf 1008905279020630068) (lf 16107700398) (lf 16107700398)) (node (lf 9076798002144061571270) (lf 747674511205515276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389615707)) (node (node (lf 5570207763) (lf 14630469656) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 945832893937762316) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 972878684514353172) (lf 794719) (lf 794719)) (lf 8657838145)) (node (node (lf 51131384569877) (lf 9150485866255372320796) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 122610043469874) (lf 516151) (lf 516151)) (node (lf 13282196222757368004680) (lf 8117513238520078680100) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195187)) (node (node (lf 1466531) (lf 117660629778496) (lf 1466531) (lf 1466531)) (node (lf 128656686538890) (lf 6051198663690790535176) (lf 128656686538890) (lf 128656686538890)) (node (lf 16577880243) (lf 1044956066809086012) (lf 16577880243) (lf 16577880243)) (lf 3514795))) (node (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 981894675969966152) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 945832893065166860) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366077)) (node (node (lf 46732801155093) (lf 102260219002904) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136281) (lf 1004413777510744084) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821469) (lf 990910675210174484) (lf 17248821469) (lf 17248821469)) (lf 3293443)) (node (node (lf 990879889489084556) (lf 102266258800686) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 614467) (lf 14496292924) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 91266713354278) (lf 16040943787) (lf 16040943787)) (lf 3408193)) (node (node (lf 127005875298439) (lf 14362001484) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893197967) (lf 9002812823478508863496) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028021) (lf 1044950569519480914) (lf 139104933028021) (lf 139104933028021)) (lf 3482023)))) (node (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 7315218469) (lf 136353804124246) (lf 7315218469) (lf 7315218469)) (node (lf 1728595) (lf 9003001974662858768392) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 3154255887) (lf 79170474967056) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 1135026961187029076) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057755) (lf 118756651925516) (lf 68725987057755) (lf 68725987057755)) (lf 1007735)) (node (node (lf 14429642887) (lf 109961632350236) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 118760074936356) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 7453286336677250744356) (lf 7852630117) (lf 7852630117)) (lf 3424537)) (node (node (lf 1237135) (lf 131953475846196) (lf 1237135) (lf 1237135)) (node (lf 1035945575462789254) (lf 1044950569250971730) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943791) (lf 828760191998033970) (lf 16040943791) (lf 16040943791)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 9663873040) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 7379535397975390371892) (lf 11745452199) (lf 11745452199)) (node (lf 1531274456545771540) (lf 738667308729532428) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 136905641238745)) (node (node (lf 1224996691971784712) (lf 1080949679992307736) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 828761849185206420) (lf 122610043125768) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718556701) (lf 8117306064141126238228) (lf 68725718556701) (lf 68725718556701)) (lf 1958111)) (node (node (lf 12550643867) (lf 8855247889082935050268) (lf 12550643867) (lf 12550643867)) (node (lf 4362575925) (lf 1004418176765280294) (lf 4362575925) (lf 4362575925)) (node (lf 16040911015) (lf 1098968476816998436) (lf 16040911015) (lf 16040911015)) (lf 3326245)) (node (node (lf 10805813393) (lf 12482871354) (lf 10805813393) (lf 10805813393)) (node (lf 15638143177) (lf 5460866824533992112136) (lf 15638143177) (lf 15638143177)) (node (lf 17248952553) (lf 8117477220718175928376) (lf 17248952553) (lf 17248952553)) (lf 3424599))) (node (node (node (lf 9740205138888510980100) (lf 9297861653864642740240) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16107700368) (lf 864793388674187322) (lf 16107700368) (lf 16107700368)) (node (lf 9076798001593970114710) (lf 972870987395973132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599019)) (node (node (lf 10403094675) (lf 16912449560) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 1004423672578670604) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 945837291111677972) (lf 1843423) (lf 1843423)) (lf 17249050817)) (node (node (lf 85837127663780156267462668) (lf 1134992876326453276) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 1004411580903374904) (lf 1564855) (lf 1564855)) (node (lf 136904835915977) (lf 1044953871812460580) (lf 136904835915977) (lf 136904835915977)) (lf 3522869)) (node (node (lf 10773348927598900822020) (lf 138551351017536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688525) (lf 666607518889443336) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 972892981521170502) (lf 2007157) (lf 2007157)) (lf 3260771))) (node (node (node (lf 13624500363) (lf 810727102864588816) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 1135017065582264392) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 76973062193164) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658419772)) (node (node (lf 83418980840616371454885892) (lf 1008911876090232856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023577) (lf 118757188689940) (lf 66524816023577) (lf 66524816023577)) (node (lf 9445746397716005191840) (lf 990873289130475540) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178761)) (node (node (lf 270359) (lf 11677630510) (lf 270359) (lf 270359)) (node (lf 1638532) (lf 134148203995196) (lf 1638532) (lf 1638532)) (node (lf 1126030764498567338) (lf 801734196187250730) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3522881)) (node (node (lf 1035927981061849222) (lf 16643981388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101190345) (lf 990866690986704904) (lf 15101190345) (lf 15101190345)) (node (lf 9298276040563618513076) (lf 134154915053676) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p23249 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f223c6c8050f191f6e40a87da8ddb205437647ab902a1eaa352c82b0d491f7e41386a48a0b1f7c28247dd8fba14123edc7db0a091cd63f185048e671f84282418b8e66062a398c73503151bee398818a80071bec00146f78dee000a379c6f300051bb637680029dfb00d41c2431786aa0c5a18cc355063111ee26c847a888f136c223444989b611221f8c4dd07e110a61bc84289df7135c27644e989ae13a2275c4d709d53bb60ea8eec9dcf06f47734edb86ba3b6a1b9c35b06e53ade1ae8eb683c307440f04ef9837613ba738c6d71ce13a462ee8e909cdf0d54737410f83a2043a732c3751cc9391e0188e469c271324709475780661d5a3d8c0350f61092e1b0824a83c707440f143fd89ca0ff2108c1d5042108560ea821484270754109448f89c2123a303c1d70c0d0b8e1af82e285cf0d7c17342e986be0ba2192c35d06490c8e1ae832283ff074c0ff41fb83a607ea100c1d30401085e0ea821684eb075c13a427983ae09e20fcc1d303f1117e271845e88bb138c22e42e186be0b82172c35f05c909f60eb827c84ef075c13b427b83ae09ea10cc1d50431115e271845688b3138c22c44ff89be13fa24bc4e1092d124e270849289231384248449589c21252757c1d51d5d3a4e2968e9283cf07440f3445b89c6116a734c1d71cd139361af8e4c9c4b00c47124e3783a638da77bc0350f213bd60958ef38fa21c7e406871e9de312c476e4765901a1d92777c13f02e13bb6120807704293bae2df88009dd3150c29d864a874301442a283a0816302c405780149dcf135c36b84ec9dcb198426486909dc70d142598edc9dc306bc197813502b53b7e36784b31d9e06c43ec815b0e5f1e043974edd837a3b1a76dc66306493b66106832489e3135c2784ed780560e0a76ac4e309be11a2769c5970b2a1452768c7d1101720344054ecf89ae06c425984ec9d9b3b3446582f5118d3b3617f82f7134d307e2978c1e9d9317747644ec59d8a2372765c6db0d1d3b2607684309d8f135c36b84ed1cee0daa193c35d064d3b164ee82f3136d3b0e07184329d83003c0314ebf89c6137c2364ebd89c2138c2164ebb8a8614fc3604269839e09a275cc0e308613ade3318326982f305c21c8c0e9cdb1b6c73643738dbe0dca75ac5330076155c03087e90e071f2c381478383a614ec0fd474f8f061d3a194c35d06513ace1ae866306513ac609f81769d5f15f403f82169d5b132c20e4eab8d8a178c34045a38b46167c28a4955912a021c4aa4ea998e2049c61747178d621a9c32841e78a5e00dc0f345bf8f961c5a2ddc5bf0b761b020f0c02f03c11c663b98718983f00dc0f24c15983e10f421c8c14983f304421d8c1e9c2315147084ea786b61bac0e483729d4b1b7c3494ea38b220d6404f82389d4316442c385b29d3f1b2c1b444ef89ae1b4c2774e9383a20af47494e9d813a1b643604e9b89ca138c1d04e99849601e405983d68eab20543aa4e978b0e162454d4e9583a20adc749c03303cd3a460768434859b0d5c1664e7186a639c2747c07507a93a363ba8e8b90521d3a744c4d709de0564743c7cf0e4f2074393409d8cbe197428a40998132001c04e41fd83a607f2708c1d31c213a161ad83729d07149432085669d03061405e4e7f8cc213243494e7d826e11f273dc07507b139e626b81bd1ce213bc73bc77d0fab1f5c3ea4e758a5239ce01781e49ce306f41b64e6f8cb604e418b4e6d8b2a1b02735c4e106ba19b43604381806a0e02734c5dd01da09e20bdc5cd0a2a184c301417982f206340bd4e678a3a077a732c537007e0e4240bc05f0e031ce440b87009c9f34b47278dc68ca7198c360464f8ca61aa43274e6393c2102c4fd4e618f7a20a438d4e5f8cea10f42f640c9804a032272ec09302c605a40d440c98192025a72dc5a904b139662978e509caf19dc2f64e5599ae394e14f8db49ca334b46e282291b69393e1508db49c9b188409082e49c9711fc2194e49800e0dfa723c50b0709391621d80d701fd116e310812108b5390e0d8818b09da1cc441487cc9c831cec38ac7ed0e2938fe31886390d8138f601883809c7718b471cc7210fae2042087c52903c504260878009021101a6039809280cf01a400280669c6f14ec16b804d03fd04163f381049c6b15f403f83d69c670ecc1c04e3180e608fc10a47e781be03740d447418fce1d02707c4e50b4a0ff234bc2231a291a5634a86a70d2d1d260eb82b51c1d1bf637e87489c5f1d1c3c4c7cb0f111e0e41487ee8ddf1bbc3c14e2d81c2042a3f3c8150fc91e663fb87988f630ecc1bf46f58dea1ec2378c6f10fcd38ae07181069c53004408347598dea1d623c2c6f10f091d5e0e882b703c11d0e3a188170ead389e40b87429c4b149c1da83808f2314ac1c246f98df21e42711c6cd0c5507960e881e49c4314bc2938c489c3f20543a041e983a207a270ec5e50885386e0e8852f03d138660608e178fa61c363fb870c823f046c08f80149c2b047408c80149c2719840a084929c2301440ff41898312061432c83190d061da4414881886d70d4c1b54607855a038413c46018c0e142c3004e0f81c2174c13c4e0d831e065c0bb4e0b832206640bb4e098d5e1a9c09f8326821b00c41c24021805a043200fc01f0042006400e8c248043007c5eb8021177d007e00d801f00462f02703c1bd06d1) (q (ReplayFast.packedGroup 6 0xd741af80ed0bba09f25a2c4f308e52c2e60f8b0b04522d120f2c52d03c9401e1ae8361200d402e0668254a013174c13b402182de0082803c0730421401607e8e4107210dd61d2853300760dd21dec3bd0a4e3b5a761c5d11d85400e46282f3131d40061af835b06113ffe1a187ca9ffb1d843ba4ffb8daa3ca60dc8f288baf176c2eb4ff98cb21a0a7fbc089035a05727fac52b1c793d860528f608e030074291829b00c3018438081de9fe706dc095871f0fa213c27f8c14b0cda124a7d1c6c91f45029e05380a900293fbe3718fe89e1f3c3c1b64fed8cb20c5a7f5c61f05d13fa60e184fe9fcf06ec7c24fe5837613c27f1c60f022e0b3a7f0c1150c16111a7efc7650ed93f7613085df05853f6e46f858711b53f6673686869faf163c2d94f7183623dc27eac2f7022618341674fd38aa228d27e8c5870d0d3f3e090845e9f9b127c4604fcb8cae39f2097c1b7025d3f26305862a81d704ec0b840e781d6039c0d44f4b939628cc7a5892c827b05dc758813d042d3f1e1db8e9e9f8b12d425b84af12d13cee36781b71e753f0e0da83430d960be41b44fc186ba04fc0d44fbf827e0ca27bec05d1ef93cfe08b8f3e9eb30ac47ac4fbd806a042a782c1bd040a0cb432d81391e0a0c643b587769d1b3a3411c4fbb837a3c127dcc13f1d6d3ede2e986029f3f1dd41b64f71826a196c25083191f3e05722b6c7df1ee115ae2b585070ad9390e0d6870f0e5a390a413c8271f6b385c05e4fb3807207ba7d8c05d025d3ebe07981ab02b53eb60d888269f57195c3414f279e4e05823d2c7a50fa53ea61318e6e9f4f098c18b4825896206dc7d1475f8ebe20927d2c12108b93e8e77d8e6d0d01206610288189cfb1b2473e4fa1827e05d279fc60f05991ea679f87a28e631cc43d44f9f8e5a1dc2762c5871d893e76016809280c71bc43ee40418082018a7cdce6d1df53e6638f877906d93e5e2a0839e9f2b142428986029f2714b40f14f919c36078c003850904293e3e32f82169f1b14943014f8b81ea05627c4ce171e9d3e1e1b5815d0e5a1df27c2c0a101793d2609a8f489f0704ec09e80149f0316447bfc5890b653d2619e8f489efb044c0974f7b828205da7bcc7110f393dde77281751d73174475c4f7583520b741254f738f8a1e827b8c7ef0b653d6e09f8eb29d47164404f87cd0fa63a2c38687ed1d463d6c05e4f6f8d521ac43494f6d8d960d1c7a04f6b8dba3da633186929ecf038c0854f658f3e0fba30cc6190d813d8e1e28f618b260fba2ebc5d70d813d7e2c982389ebb07047584f5b844a16ca7acc03303d13d5e2ab8f558de21ce27a9c661098a1a4a7a8c135065e057278fc3491e3d3d3e04f80bc9e9b1b2477d4f4b826a3d2632c83189e8f1b2c7a2c36b0d063d0e3f187769e8306e40458f289e7f1efc2244f3d80ba02fa76cced90b653cee2788ef3025d3ce6018837e9e6f196c1e2847c9e6b02941f84f3389723c0a798c66d092d3cbe07a812a9e0706c40438ef91e061f4c0c2870d01793cb6307811708913c062c78f009e57142c13c4f2986d63c3c05e4f278e521c7c095472f8e5e2092792cc5f0456365a791c15d1d033a0405e4f21822a04ba78fc6cb06d53c760a084949e37163c1f74f19826e12b478ac65708f93c0e0d88f029d8b1b1c78a8ef88fff19643ff8591040a1fbc74587691d8a08e240cc6590d06062440c8e8b047116de0a5866d092916c62db869d0b613c5e0d78f129e2b1f3c3e987e30fda3c42789c6d506d53c4634186a10b653c3e387877c9e1b06f4785c6d706d63c263be8f078faa13c2782c6d706d53c0e77c8e8702b93c0605083ee9dff04d40ae47fb8efe1fea76cceb509e13b36390877c9d8b061418c4eb58faa1fe2750c79f0e0d3a7e06780669d13164c11d4e818e1a1caa73ecefb1cf31a0c736c7e30f9d399e77c8e17017d397e019852903d1010e08a812a8083010402181a89cbb1bdc399474d8e9a2092721ce8102b9386670c8ef89c6302f42d987110ff5381e0128093105700340314829814202fa413c6c909723bea40ec0ed0bba09ea40dc02d1cb9205626b8e42901b0e9475a480583623a22276c6cf09d91ffe3638ea08a3f147c72f435386a639e23fbc3611db11fd632f8e6c8faf3b3476247cb86a63a7a3e3c4d91cf90e460e58e6683ab0754718436d86a60db211cc35904710dd61ba8390859f0d5c16741ef839a07ba0f6c1cd03d908ee1ac823a846b0d6411a43cd86ee0f32165c357059508f61ac823c846f0d6411b41df8396077a135c1cf04d51e061a98e0686d30d4c1b4436786a60d9a1b2c35306c9109e1bc8426871f0dd41c7439386ea0e4a211c379084510961bc842488f3136423c447d89b211f21f7c4dd07dd1cc63c087308eff1e043bf475f8f021d7a3a6c7810e991c8e3c087228e231e04388418b8fae062a396c7d70e591e6e3eb879a8f4f1f5c3d347738fae1f1a387c7d70e1d1c863eb872080071dcc001473f8ee61cfa382c7730e091bde3e586f68f671f2c3d947ed8fee1fd23d2c7f70f491d463fb87508e971fdc3a547b9901a1ee23aec80d0eb91efe40687be8fc7207440d47c5903a1f123dbc81d0f6d1e5e40e87968ed720743b547df90521f7a37dc8290df51f0e41487c28f7b20a43de479f90521e7a3b4c8290ed11d8641487608fc31fb43ff47c98fda) (ReplayFast.packedGroup 6 0x145c2838157079600f415281df0e6e1cf439d87ab0b7e1f8421384291c8a17b42f5844508ea05340aa86710c4a11bc269822b1bf500f62e280d70a12145c2838379007a03f40e78291014616fc3d98e45029a055461d83a5007629d404286f681fb142428380fd0f5a1ebc3c2878d024a0f8468f83d707e60fb468e814f8a660e9401d838e824b141c53a83a51a3a0e7483283ed1a3e01ac2b883cc81fb109c214844508ea0e7c1ec8d1d09ea347a051c8010b8a17ac31280a30e261eac61b40a3900217142f586270c52189401e85ed0ce619c428f858101ae0de472280fd029a053c09281510dea028c69190191a41028e3ad81cf04d2028c1354151884e10a461d844508ea0e1c40140a3862a0d5c362874702a214d401c81ed0a0a1bcc11980a30ae6160c10c88151a2a344c0c4c4f31519054616787630ed6089418c403d8b8a035c1bc8b2d1656349c14886fd04d209ac39a88010bda17ac36286590c4a189c61b87b50e32391407e815302a2053c0aa81250d06207c41187650316062401e8629059d1cd62e280d70b7e1ecc72284271ac20554222901d1acd1bf62e2875b0eaa1ecc3fe85eb0c4a30da2c0c2a31cae054c40085bf1c890f2e28385170796171406b850b0a120de45a2827f05460a7413c86fd0f161ed43f584270852111423a839f07b234cc29983a500760e3c2aa883914ea0f1439a85811aa11bf616386fd18d2341c1688d2a9877109c214844508ea0e7c6a090131a852d1628385170796171406b8b450ffa20043d585bf084e3914222815313ca0e7c1d28d32968b141c28b83cb0b8a14242f58625186e1ed438c8e4502a6055469b8b451a7130de2e280d7084e10a42228475073e200e1ec846f1ac2352c6a084f587c20e9453a43cb81ae0de40e582a50795055e2e280d7187631340ab81df0e6e1cf439d87ab0b7e1f8421384291c8a17b42f5844508ea053433884ad0c4a134c2378c9a82af313462581571006395c61f41579896171462680d70e321bf472280fd188a05340938c3d186e09f461f8e5702ae1ff462387ab084e10a4222847508d6134c27a8c838cc61a3a61bc2c705a230dc634c5351f65313615282a3187d30ee6268291054a30ea626c5c5189a327c6228c6920a6077c82f873d0e7611d42df87e11c8a17b428f814d0ce2134c64d4c4d8b8a035c4f283a5189a109c214844508ea0e7c23583d909e6320c23b8c86989b1ed43d5873f0ffa0e442f685eb189619d43128b45188d000e0018793995a31341148c808007035c28b801706f2000c6b78793053e37723c9cd6f0396308c1e5c3cb03bd10962798e028007000c02cc22b17e1000e001822b1ac5000e06b850b0a12141c00b8009000e0014115800307c20f8c6a98d6907b20f5c83284f308ea0fb46a48533074a00ec1c787870dea1094222846a8007035c1bc8a7510760e946a4839d073e0fcc1f684451aa601ac2b883cd0f261e3c38c80030dea00e402c84271a1603f42e58d2904fe09e41688d31052a34fa5f6c3e107990f2e39e85bf01fa0f2c02c89e4879740b44fa438ba0d60e2c7028d6d045632aa1c5c38b1bfa357c1158c9c8717142428b8507002e001c002838b1ad6308465482a51a8a171406b8017000e00142138429088a11d41cf83d91bd237cc01d806b0dd90e2e2e280d70a12145c283837917da38845e881cb054a35943769053084e10a42228475073e0f646448c8f08ee0f2c6518a75071613cc23486250ae240ec2825053854a35126b2c0d7007632241cf8445084e351682987b48ddb0a940e585c501ae0de437680030ffa1ed48374bed84562fb41518d3a97db08ac5f685c501ae351421387b50f561c643fe8e450bda147c0a68671203235926a2c22b0b8a035c1bc8445073e351401d907114ea20ec1c5906d085211d41ec8d4f00d615c472e506d8f561ff483685eaa0e30f8c80e8d64a0df109c2f5844520db1894237506b9a0233041158c32a0d31ac435490678bf61a3a7e7c6211f9d4196284850707e60e7400683d69f6f0ad47db4e279c4e1ce2409c8130c55418e00880969f0f06bc7c35061819a026282fc0db0b9610a282ec6430c01204e3bf8812839b1b4431588130efe0db2036c6d106d900f60e6806d007a000a2fec5090a2617f282dc14d1c8941660068096a0af002400880949caf10ec2e28e56a0ab200c829c73f03bd41462c28e30a09f002400880cd012941362998554a0970d7c1ad8310a093174421850478a260862822c29b03bd410e29682bd03d141062798418a07f0d741af80e104f940f608a8fc91c7338e4095503b8fc217aa801d00313150186011812700c140e628985fea06f0014007810a8aa73d542a9502b86ba0d7c1b081f9001e09f428881fa96172c2c1af83612056141c0fd406380c6155a81acf550aa940ce0028382a0630d7c1ad87d69e0f143c1eb47679e0e1d9a7cfc7611f3d40ae8158b0a9eaf14747ab839086a71b5c24e8352a05f1374052818aa05b1cdc39e86ed0b7e021407f502b86be0d841c2800503f140160118299024e4012814c62508e5409e2e08412a04b17dc239502387e638d2810c3b306f9407e279846ca03b13cc235501b8a563b5e1db8ed6a03313cc26a50178a56043259cc7670e4204aa585cb0b167140561da837ca02713cc26750118772403e293837ca01b))) (q (ReplayFast.packedGroup 6 0x265a032d0170ec5011e0a787890e7901160228c1f09c6139453b40458a92011c487804501c62ae2022c549008e062c2828045156a007428e81cb15a60de41dd88390b8a01940ea87db0e6e160a0eac56f03aa2b7a032c4e309ca0e840324583958a077a1ddc0470a923bdc4874065968e08a4556404789c61394032804707762ae421d84391072160c1d4852b1225160e3d68b8c8777138c270842f1d7a003c2888e9b1c8e14141158b90808f011c0328045156a007428e8af503be1cec3f0900515521e2c41c8aed0b0617aa023c0d701aa011c55c85dd07752bd614f8aac81a740d40ef404789c6138406980d7086a2ae2022c04700892bb627184e10b8a171c55c8e910775145e011851695bf2e0c2b88b90808b2cf40228064958b0a8455643bb89c613945624045877600ac0224ad38a6614d43c28064959b05bc0844ac596a60e8459a4ab989c6139459f83a1170d2ad627184e515720e8455a4aad96e6138c27283a116752aa627184e516be0e8459b450589c613942824aa581c200b40854a8980e608523c5c6431d7d1c16382878a94b70b4413b490f83162b143c68b0083ab1384272807507b501a60ea90170ec601a2401c0cd08311ece03481d502de200a0eac06903162b143b1890f0d5a1aec749864b03a919ee0dd8e1883ab3afc56e40698d6a1ab4349806903aa00cc82187b3177a19ec5db47b38f6619d433c8b7c8f672ed433b8b7a83ab01a4019818b0f5e1ab435d90430eae192c3d98adf176a2edc5b5862914b639cc28481d5169a088c5bd4a5b96d6068c35d82e71686296c1648b5901c20ac47958f588f671ab435d803320861d5c32587af09be2aa456680e315a61ecc5448aad09362a923d9c4770f5e2bb43d98b9895db18a421b8aa495a72d8c3d9847716c12b362708a289553137c0ca819d09c22b9c56681770c522ab455484a112e52b2e17c812b1d9a0da2034c18b158a00bc583818b158a06540ce817515e6088c57680cd00d12a5601781e4921f14b474a467b8cf62e023adc0191019062e399818a804f009c760810a8317243c35686bb03162df41138b2f0066410c3ab864b1d7e2eba0c5c22d0456243c0c58b150d6a1ab426f84e10066410c3ad4a89974618a45b1481585422052540c0cf082929de58683a1163129d60de86d706da39dc7734913a0660e6a487c90f031515ce26f8195033a13842b9490f832a067404181711007137c27084ce8317062c5818af716020f7c27184e109ca200c57d84770766243c57a8a9515120e2453b490f89c613942e4480389c6138475e842f0a16002471947eb89be138c235418b90061fac48780e30f0a2ecc35a8b9d086e062a487c785172924361e08e9e8e631cc41f7483b847e07e2032c4e309ca2d041d08b8a808b0114032483989c613945a483a1172520561478b5090071ec45d247eb9dee1faa400c6d309d61ff675a85b28fd71e1458047dd8ba6038415a827a8f6b14b401481e88f6713842728e8e8f5f1e145d447ada02e137c0ca819d09c23bdc2b9438f807e14dc1c747158b8a1c54722478d89be13941d980cd08291e1626f84e30ed70ecc23547638d6a1ab426f84e10eb71a3c26643ab8a5600d4719404789c6139402383ab07351cfe27084e500fe15f41ed47358ba609ea399c4e109ca0f541e980070e3314241c247159dd617b21c6c38d0e2a243425c890e8e2b128425689128e27174c30246fd814a3d7a37cc6b50d5a3bdc34746f38362189c77d46ed814a164c74646538da63be4313ceb50b6917a61d28b8b0b930e6c1cc80050a0e0e0a071c4e309c2038a2c1c6251d7d16062e88ebc8ae705c426740e381c610ba2a6c64308d9145e15281de8a0b2b4c1d08aca89eb1b2434344758dba132c7f4446992d2127c4b144278cda052c19443cd8d96195c7a243cb8b92196413543c989ae12c42f084ed1da218aa1c6c8bb1f9a22f21c5c6e10ca10dee36d8652862b00fc0f642cf843a2fd2134c269051e0a445eb426997b20a945f2418b883e1264247847707be2a2a051c23f042a143c0fe40178afa0f62001c031005600dc01a852b06f6149c001801708761e4c00b843b014635bc1168d3e82af13cc20940a3802e10ec11582271bb9005e00b80a282a313340a084d4824b133426a8141092d02162e186c100d711cc30a846a802f0214115822d1969000e00380050716000c00b806b014730d40518c2481fb14d401c81ec814708a4615406b80d60216661822719cd01ae28485170a0e0de41158cc50b8a01ac65b839d073e41941f68445197215c41f0803d14ea20ec3c786f90fc21bd43998cbd0846153423a84770bd22a4465f867108c61332035c5c506f214cc1d2883914ea0f841f18cb9197e0f641eb847507da053c3c387850fc21bd43ee84230b0611142f48a81197a18942628468807b01ac2b88bec802f2f7c5eb822b177d000e28485170a0e005c0048007000a000c01e808517de2f042c08be6810b171406b837903960a940428bd30146109c214844508ea0e7c1ec8bc7179214cc2b884770a0a2f3c3f087150bda3914338814d09a5028e15280a2810b0a9404280a38f6a1cfc1c8408584560a940e585c501ae0de42138429088a11d41cf83d9180e3034299806b08ee306c3768c1d071a29d41e4850509e61c5482d84ce807b171406b850b0a12) (q (ReplayFast.packedGroup 6 0x1b441b450538ba609e229ec53d0731410e28385090b4d2a5e26084ad152d40ee038806f035140ce00280070169326e305838919361122817c577042940b625b89f4a03301ec0d4501384da3adc802c19705c9026e002800d01353ffe0168e2901353f2e17b8fca9ffb12d477d4f1d81ea12fc3648f1c904b196419d88249fb30bfc7be4fd5801a0e722c1c5e30d9e160a7e8c577042530de1a280f5097a30da7e6c1150c16179617e85e49f971b147e5494381e603dc4a14fcb835603d47d9c5e11b593e9607a89969dbf3af40c180f51dbd3e6e07080209d57144428985a6902706d43688fff09760d0c40987770d3e1f8c75546a589ba2cec32d86a4986f06ac61b83689efb03d40da8349097e1f2c61bc7790efa1c7c3968c369b5b044c3068dac9ec70be44d04f5f826a2cfa7acc32516932d241934f51828e0852409c2ff1f86178c4094f45875a117a77fc6c503623bfa79bc1b707913cce09f8f2b84da0c9a793c1d303ae0b8a78fc57715113bfe1a78efe9e3b06ac77d87d10f9e1c7c3938c37986e04aa77fc4b90bc6160e2c18efa95531acc355868e8d4b1f1435245a18b422aa277ac6c50bc218aa775c1211dd63f3a2f2c0f70bca36b2775c5dd05d13b4615c868e9d9b00b408347438e8609aa763c16701353b061518d629d7b06dc07a8ef51d9d3a663648e989d3702d40d44e99896a13a2748c5e50bc6285a2c1c7d10f9e202c3f1862b0d3e3aaa22ec58309d5046e22e811b08ad3a3e03b82149d1b1e7c59e4e818862125a54eca9d0bca294a73bcb3b1ee62cf2732c0f7124935960db81131ac917ae09a87270bd51ea605281170f51395e397815a9c8f179c4d04e458bc617844cb4c3b811a30ea6a9c5e31aa51ea61c4860f0f51388625d80f70bce38840954e3b896a06dc27a4e3989760faa719c4f30c91388622187b70e39386607a815e9c27132478e4db3993e13cc6524dad9c7218aa6b6c6cf09e1003e008800f0169359677a84ea95eb09b47264aed82420ba227acf9b09e905865768af5074a05826a8c117088d296625c8fad069e3f6249fca591aa224fa52cc0f301ea29626a8c0f712cd2fc60db81b310e92ede3678a30926724cc07a8a3c95db2bb45f88d511ad9160e74385828e0b1c1402f416182c22eda6a9c67f0d3e18aa2d7c5510b5d354614882a51a49352e3c482689a931b242588efa8f531ea41f84d458842111a6a1c1bf158934ce09982611d6d1f7e0db87de8237046c2194d2784da3ada691c1130599348607a8ab89a3f06c419c8efe892b125424781450861347625e83ea9a170cfc3c047678d9e1d9a681c7e310111d9e0db876699df1b4c2784ccd822604aa65bc6d309d12fc65768cc095eb2bd45f84c9b830e0fc23b3c7671fa931363e58f431f5530ee079815e981714cc7ab4b618fce048a316c60d05ee18b23efc6d316c213c2339c6730fbd2fde6108c0b07c22f425f0c14b028610ca317c12105cd0c562f0862e84d314dc18a41d9835e0d243e5417f8f8a1dda0bec0e7086505860ec826917c20a345fb415f82be05f40b041318d661aac833412d826205fc0964c378306056a5a2c4b91f5a39b45a24c1d809a07fa606c8db13b60bcc4da4bf19a9232dc1488d1c97db20741744a8f951e161c5494be58b0e162453f4bd980a207f25ebc64306252f262c3858914012efe3068e3b16852ef629a80fd0e831d042aa4bb784d22fc25c9c6d1036a2e4a5dac60d07912ea607b85e505512e8e36285e30c552e7636781b709e11e263a387891cc92e661f083ee8f0306f43c04b939faa3ff41b445af8d9a16ba5c8c38908912e3607b812a970f038413c47818dae3c243c04b838c5237fa5bec1ab1e4d2dee321847296e718343164b6b9da213c25b1c13f064d16be30685af0c5a202c3f94b618fa61fb42d74b5f80e6025a5acc0e504f12d4e0df8170969b27f42c58a329697003410a4b4980f6085238ac43b0e290f2636283c8968f127c7e54061853201825a2c6c71fa120963648824968706cc7be47ff86761ffa5a0c3611d312b7e0748ade94ef06ec53b437b86ba0dea59fc359205d2cf60528f62967704e479b4b3786a23cca59ac1bb1d8d13b626b84ec965f0d1478b47f7835e3c7a335c66b0fed1e0636b87808f6703bc3d94b2b89c2384a58cc47f07b12c363108fa4960f174c1578602859b183416647a59df61e941f84b038282124a57dc04f0735012e02581a895ef2bdc667828719792bde14f82891a4102a60df80a903512bd657a828f051a33ba57acccd054a36b2576caed1b660a946684aed851e0a346814adf833a066c2eb827a958b139405681a8957306d4095493783a6151404e48fb835e06e40da883c91cf24dc4738a4701e623ea473c0f901ea239a49bc8b1126e03dc4a84ab584c60a9a556c57d00fe13241ec4aa98b3a145253bc09f1f6a3be24aec5870d8e16ca489c0a10b1e0fc241cc1c90dd613fa20dc5a908351f6e03e848507b11d8e03982168e7f1b64324473d83823a122f5c1b102b5160e0d8815c8b0306bc04380a11d023d422b7c6cf1f9114160ca819d09c215243c28581202e2b745ce818b01de1eb40b98ba502aa14145ca873f169608945d7450588ee0f7c4ae446985262de21ddc2af04f10e862e985fe86f311a44b241d58a5a0ae40f141cb9f921ef440340e38bee) (ReplayFast.packedGroup 6 0x2a967dc813f1d622a940ba510d8c2a115a87ec3071d093ede7db8e4c8293052487e510b8d023d0c1b45109875243fa883c3050e7944161758ea696070c0475345cf8b9e1744581510182963cc47649100a207052c880c66d064d43fe295837ca1fb051400a4bbf85ee2efa87dc55d0d813cc60a58f30a1f3199433485149c53001c71450f7887a2bfa716c2b11c5943d637090f38c2a1922878c2a52145130e26c84d70985108e26c84db0b8a108a261c67509851bce2c784b30de5326e0528c9aa1df17bc2fa85a08a8b0d7c30b86c0802f01fc00b405180a21512876c6150c95418e0049062a1d71ec40b940b9830e02e2874c86100ba23122a2c5450739391e2eb82768bb3178472345d58bb217543604a91952629442f18a90a1cf14ec0ff45cd8b9e1734360415d835a0d44043815ca1cb195c252867ca1c70d1c1b54e898202040c0584e6183720cb41b54b67814a3a225b2cb6716ca06a22b0c6d70ac1111e07a812b1cc2111a870c7270eee0d9286fc6d50ac1437630986110a29436e1b681870ef21c7c7d850d98dca0c1c39e4f0f83723c3a86bc56507153c3e78780be8f7f045430586d106da1de438f87bf10162ae47f0843b0c553ec60d98fb0a1a3157c86850d58cc2197435884650e7e17d408d83970139434e0198e1a9fcb1b4c7f250d18ac60272867c6d90d1943362578a74a19317bc39f442b8856125a861d0c313c914f61cc853d0a821b02748ce912191432e2978382a193268450a85e7146942de2a8899e8e9f3abc125423b8b2216cc3a7823aa10b1b348424e41840a42e264dc5931ec242dc11d45b58b1e1b342a885b50fe61fe43df8c9a83bf3c3c05e40fb8046077c72080fa99371e9c64d50c7a18e29141a38a4ea18f0cfc1a68a6aa18b163c85650c3942a154450950c1806a0dfa85fc57907a52fb60908b0d08b62f645f650bd8626393285dc5f70d293c263688561837a3c222aec5610aba027285cc6fd1ec242de3d387528ddb1bb47dd45058a0a1eba379c6d30de542d60c283eea1670cc448d50b182a22d4c26a50a7937a247c19789d0a14b24744ef833d1375254e259849b12a541ce0d990729a470bdc6914eeb8c423baa79ac5931e69428e00e83909c271984709462f8c4218ba5ecc54517b11cc626e87309eeb0d847ba50a18b4a166412b508fa11e33ba84fc49914e931fe1158d0c98b730e463f45398a72149c2b44c399872316a84ec57507a5343e6b590a3195130e61168223045230e262dcd0f187e087c62d4d0f8456343a84dc395161942565388951094229ba00cc0cf0b7a0062792cf25216532de17a89ae8ffb1b4c3fe8cb6a12714fc0fd507b934a0cbc48c4fa393a227bc17f88cc8ff71fec8414ed184da3b6a684d0a713b5313e4e88a7513d504c62fb868e80330064098837c8dff14741d2803b102d006600c8c4f1aae103437f8d092102162483f4d098d661aac84f83af89321a4a00cc01903a2313c6ab8fa304ad00666278d57075e006237fd07b077e42721d7c24304ad00666278d57019a095c119909b074602dc1678ed11896342400c803900be1bfc70f90b104d20ebc6a34ed184fe0ed41d183a721293a0e6978c75043a361a627ce83081a0e8c848849905d6313c849824d213d313e76880cd17860334768909b016e09fc6278d0f187e088c61c509fa16e16244ed8a751455313e1158c4e9d071acc355909f0a723a0c347509f9da2426c1d983a304fe02dc84f5095a12a42948504ed18d661aac76850938d661aac8494d0f844a08b468750938aee3f448498e56978742d45e14f259e4a344c1128c44a16f274c53a89faa16b08941158be2a167365c64f821d1ac142c66b580fd1a1142be4e88345123d42b63fd8f12a10328c44ed82ff11b535a60d881b711511fee3fd90809aaf07141b94cbf9aae32fc21d8d68a13714fc84d8247038a095a855d0ab062141fe46789ff05fe274a160c2c520fe0b02855c2d1058542a629f824703f9425684a8816a14f272c197892ca137091c12b81fb06020dca5e1cbc3043e2f02627d09b043e313a852c51d214708746cd50a19896147465442cf97a60b3c5f74f25843e3c9284dc0392135427e6fe8d7d1ac2306c01c851d102d148629085191abd427635586b91ea1426e2908816a13332f40938d2c902f007440b81dea12f086c6e95095807600e46bc5093855e1a3a836c5dd20d9424635986ab0d25423e369862688bb06c422e508d8f9a3a2c37e508b81ea06ac6d6c2f71b59422636990889db31b4c0db8ed89b1b31f41158d3a98ff31fc6c6821d1a7942262c48ed8a10f081437e50858aa216d2841c6d506d9420636a85b29d6b32dc75a85b09e133c24738507f81c2041a83ec6d31db13e2e0d58f8aa0f71aac35c90798bee192a7a8c5f70c99395e76d8f511d6d1a0e32c81351cae1a0a83bc27d05853e8e35986ab0d1e04c42f985a296d71d7455a456f8d9e2dac2b74df18aea0fd41e94ca18bc212c47d1481d99420f846f841ef903a3f3a01fc03f03dd41d62c28ff8953f130425584bd153d10962128dfea0e706d40d588569b3f33546cf828d1a5541c60de84f0a0df1f8c33e444181ee179c220506d81da10ca802c26d200a0c9a835cc85074a3272499c9431265419e0808170847b029411e445d826a117282fc33514b9416e2398e5886d3)))) (q (q (ReplayFast.packedGroup 6 0x137c88d41198232445a0a2c1450855432630890c895b30e9c56c511381c2444a058c00b0161354e3628d528d070cf43414e3b8d9238ea76fc6cf1dbd204e17e881294b31b2452c47df8b1e1f7a5d4c2fd17510c563628314968b0d445a250678276419a5c9c2f3172546760bc919b9dee1a528cccb9d232f0bdc7ee87d0a32b0efc23a4f538dba3d4a8c9c1b109dd46463be83649ef707047bd518f81423c3a343c0a10d0d420e0dc9082a31b2bb423750c5833e092a286c1b92189002e286800b07093dce1e28f72a3171984348518985c60b843548bc2a30f1b1c2c3867e8acf17042b34ff98d8e3fe22cfc59f04951a1e3688f0e8d0b1a1c34c8684a2c30c0439e4b918d621aa48b0832687e30e243cf87bd07e21a8c5c84b738d9e2dca7eec60d02261c7c3b2880b0256348c31580ef1fb9461609c865b063208c43a5876ea3070c9c191857b151118ee319863b0d81155e29a851d0aad460635c86ab0c9137b66fa8c9307c237b28bfc4a7097e12cc553517d91f60d926c2cdc5043e36128bdc6d31fe545e60de8f0b868e3c2a83cc6d920f12f0e0c78e84859f2f0c16751778c2e0b9a8bac4a114e91a9630686a49f0f1b6c6414cdf99be05d279bc13709560d147c346a585ee3cda1aac3550d9a1a927d5c32f06d52efe3668551177d1a962c786a49f1306ec665808b1f1139b636483471dce39b47d5512781163d3a779cef309d930ee1a58c3aa16b06ec8934f158dd21cf23b9c7a70ee60f1485a8f14a2e70c8c192818d0d4e3a12837d06f0f9d45c637184fea26f0d2489b516f815a0ff28b6c6cb1e1d056e0d7813702b51a0632b86cb0d0145ae0ce86c0a2d308ac69b5167845631c28b2c13f0645458e150829f19f944ee13682e305c21ac489d4f518d621a9c32645378db23d4201fc537007d4226358868e9f6b164484443e9967a0f143d0879707d120660dd8fb51df51ff619d88188cef16443fe445f88d601ac22f45c58cee17128aed15d02e10b6616c81fe9ff3161c7fc5161831a3a128afc4671071457609f827ca2b707041b95159860e3a9a8abc58f20f93dce78d8f730f8d45563e9870d1fcd454e1168fe69c1f0cf47fc4dd9832e063c0ba46978d2e37646c5821f1a711a5e70786971acd383e10d82291b31337e75b8663056a1a4266ec0b31c1d11de66e8ce308ee337a854c3050c2e0d7c17282e30346047485486c0a2a304ec0808174a29f159423290f4a29b3ce486081729a5334a415085c49a5334a4662828b196134a614482a31a51452e2fc864ea2931b642358650a28f12d42578a16a28b0be417789a6825f044c17b812ea25312c45004e9ba0763a6a87dc2fd131d41962f39064a17f0a6c1498dd490bf0d1442f507b93ba27341988a34a0cb12c421450558db2194281fcf0711b540e62849038a02b1ae43558650a01b17bc2fa851497072e0c6fe4fdf8dca44a2783ca3105fa267a74ac6150c420c3a748c6df190536ae10a82111a4b15ec1934cc199820a246924d6d8db21a3c358873e80070dfc001837c99a7162425b8800999706ec6b64aed8c422bb25d8c47f20d92eae19b82631f523f7c79f45298a523a525cdc14f1c5e03f2241c57909060f625bac5d5086501e603c83f707a92d5624190be963f12140b284ce95fb17042b54ad9a0ca0fcc1c18005000e3c1c1ce49418dde053a33bc28f05420a9466545c58b8a0a3414f8daa8b8b33a41438cd28b5f09fc74842bd85ee16ba0f7c1ef1c99069636c85b921f5068628485130c09054e0a98b748327149c80a415382a6451c0f38b1e80c714d4031415396ea25045d8815316aa40345cd827f03420694357819303360d7c35e835b175619dc56c8afd207e171421d82bca07f451458f4ad9a07e142c77e494182a62d541ae835f0ba609f435bc0090f210af6291802320aa17b20a9cb0b03421adc0d286af0326066c1af8b7522922c7c0a982bd056e2ec45b282c917561a3c33b89b882a7402c57e8b750326066c56c817102a625045d88b750d6e1abc5d5868f0cee24c24a0cafd16ea2b640a98193033605c48a48b1f161606841ae81a506be0d6c15c8b65059241ec4a0514996ea451e1148baaa28b0aac5b2864d0fad402e1b0835b201518662718618a287175c13e50518d8e41427c3c08d1f0d45063b282caa27f09140fe513d9f720c9c3338604818306fc0ba40bb81760604060513b832e0c9a89ccefb0f6f110c3db87cea26f1b2c09b84ad1f0d3fee0508ffaa26b198c75250758d8e41d2899c6e5038a3a1287ec6e521f944c628385110c092d2e0fd81f90a1e2d2a897c34d1d8944b6372873c9b1f37741128d8ea20f1b94883417d816617540be5019842201dc80c512b860218ba894c3050c2e1942313c5910da6189c7f251278da63a8c7f24e45940217844ff4a9d9c8a268a548c99305fa27fa2ecca910bb22a72892d06d1f9d3e6609681b51f31448e3148c8c8f7f06d43df4b6196c206a2631cc4b0436318a890c22d1879447e4ff855113f92a8e2c4858b154544765868bd90c5d446e1b086e70b361b0288cc61705c9445e13782e0a22b3e0c0b8511386ba0d7c1568274a22306d40dc884e95bf0c7c56f47a98b261ea2865c95b152612e45464ba5806e432a27ac785174910a636484f481af035c21d85c508512dae5b5876ca21f05040e184c702e9) (q (ReplayFast.packedGroup 6 0xd8609b83c507ce1e543cf87c307de1a8423e42698c1e3cfc23d84490b961d0c134417d8b4a13941b0817c88f7183c6a8447786022e4480282e50d4e2f0a21ac6e5178644621d5c3071aad0d56003882a8083009402043538bf217c428a431997b22c3217ac0e1056a042a165c14b0cda109c193813904e739a47984267810e209a132c6150c9908f608a8aca8413027c73342078b0a1fea0fac113022a15620aec72702b9076e29286048097013c02541bd8112390a0c0c14b0cda3caa09dc14b0cda3fc47648326827301fc2be8214818302840dc808b1e820f14051c0bd0d3a3d94383401b8276028c09c801b13ae104420389f7143a281436a85890b1e16cc3fc87a70182271419681dd030207d478d413b814604e400d89d714361b5c0de813b1432076c502820710e227dc24e8efb0f9a1f0c59d89c5018304fc06042078276286400d89d71436081c4e2832d05ea3b72103c1db140a028450d801b13ae1b5c05181390cc605e40418fe71e522354386833f0ef626647388f33040d076e4fb84e50276286450d80a30272006c4eb849d03b621c40df80ad1dba0cb46ec8fc11389076e00d89d7047a235209dc01b13ae04ec36c8e7e827723540ed8a1a82630f642bc86928147006c4eb84cb143606f424c80a3143a13bc3ec877f02723eec19689c5027e097c0668b528147006c4eb84cb143606f436b89f70992286424c80a310e210245028efb0f9a1e7c59e82511301028e36d813b0036275c2658a1b037a1b5c24c8efb0fb21dfc7308fbb138a0cfc3318999014604c450f413b803604ec4eb41398036275c09c82090996286c84f88d505d60be417f82f31332287c4d886d90c2e14dc117c64b077e11aa104c1390d29081e17989b083eb0f0c1e28e13143107762c785892159076e50f818785fe3c2209dc4cb213e286a09cc13914360eac23a41399d722cac50c801b13ae04e42fb8999141a126c1654139943e006c4eb8eb91656286446a82ff06a627da00dc2731432061c09c898122b60bac00d827314320c642ef813b01de11dc4e2843508f626c48838475141a11bc1ff835513ed04e68ad82eb003609cc50c83190bbe04ec0778477138a10d423d89b1220e287c3ee8e93027221c4117827f106a20dc1278a1d13ee07d42c4808b1436461423a820704122834013846f094646541d68da51a72375c6e68bff04ce09940ee81db0a9600ec72e447b96d63ea223bc22f226910d6199801a827708bc00d81c102ea04fc4e2833302750d5650284a31ced04ee0e0822f02ea1b7c349865f003609cc09d865d086a05e450c8e7b08ee283407b88d4863308bc34a42b99a7e0a4468d4139845e04e434a422f84e628642658187943607d44fb413984a6287412689810b2209cc50c801b04fe456c0e0835b226a271409c865b0666081418c876d0ede1c7c3a5875104721bf40c08187140a139415c80ef02ea05e46ec813b0106406439a822f051a35fa15cc2eb02562352139c1c10dbe050459584c91eed07d60fa81b711a907d624e82730e161f442778a1d04a607d443842738036456c175871f04e61b3c50f830511aa26c45068113171909ce24e8efb0f9e1f4c3cb870d0fda09cc43881f5143a022c2c483ea84e7094c1268a1d1f02260200dd15b05d6070436f8671029a26648b090fd11aa26c450f81130c1a27dc1aa8a1b036e1b3c29f8a1d19de3cec7f991990fa21f3400d82ab0572202c3e18fb91dca09cc5b9862b138a28642a781390cb61c5423d453f838243f41aa8a1b13ee287c129824f10e23e244c0435593ee23540e090fd0dbe11d41b488711cfe0d540d98a19143a07d412784050e0e26047468a0486d310342374355899627dc36f91611362070487e8a1f0c1a2354089835710e239fc0d98bbf1432279c1ff8a0d140a128c05083c50b1e0d5439889c50266337a17ac49b14190b2e77387d90efe39c417c88d484e7126424e86910cc2286211ed0710fb21dfc36b8e611dba29d44e2833f05e63ee44cc826d136108d61a28edc83eb093c893898081470bac17a89b1014644ea0a3c1bb1941028e33181f50146275c36f823d03f207fc29f8543033608fc75940a38cc6028c4938f33046a3efa051c0a31a4e08d475940a3868a06bc0fa866303d62c2c0ce80a31da23b6c0ff89b104c23aec36186d906d6287c3bc82f50c1a4502051c14703ea028a11ac83b03eb198c0f581f513ae09cc50f86d1046a249c7998fb91362098417a860d11aa0b2c0da8f9e846b07ac1a282351da226c45c988d4846b0d140d781eb0406235417f8b9306d226c43ba81f11d1608d44c042738cc608da0fac1f5047b349c180818d06e507d636f800d0cc607d40fd90930a1e150c10a819b1d6507d611f81f1136207d433181eb16163d6c7598edb124e06340ce827311aa08f44eb86df21fa188c12386c0847b07ac1a28b93143e08de36c8130846b08f411a8237140a027c2c8887108122872626c6cb0b160d1c6264f678ba22f8475b4e678376399a7a1c6610d1d08f62c9823c8ee712a42c7877299a706c466947898d721aac325455b806a3d9a2acc789007d14062ad85010ab138be717826883b30d240ec8f430d09445e254858f0b0a1b1c32b8773104619f20cdc19b22d53fe619d8ff8a1531b9485450458a3a4112838c6d720e144460de91108857) (ReplayFast.packedGroup 6 0x264a525c6d9083528de0ca81fe86c312ac1b046198c32187428a4a19893e39b2502c513042d1a7e23990ed08d50e5e1cb8546879306dc83241478376051c34f83c893cf41ac5e649d7836e21124e2d00d0f11188e2878622902b205460d49819d522f321eecc7518de0f74639490f89c223560738430910f187c30d851490e315e4032485f8f22193a311c5130c45215e31a863d00c9212e0088122907703dc096483788a60192303c3b90c0d20d631b864500c920ae005809d046d11560278454904f023404588589037221c19d8892902f08dc35890788f1b01cc8c18210812701c404942d98a860b623c5c78d0f151cc63988c7c902b049c67d480397fa049c67047f580e23b1a1c6c12707191fae36c868e8fcf372c6e4843d19b11ece0a180448f5f07fc7c18e1500891eb635886a70c951cd63d68735129d1eb61a3834512b11e560b6816700891e361a3885e8f17215c1a888928f0b42ac189476f80622d7a3b6cdb9054a33523a8c3fd08311d2e01880968e87137c28a473586a229aa1cdc45107350a7614e8d3e8e6318a464046ff89c6025a37cc0cb01860112360c6c10df2210407c883c8df303d407b88548d83212c44180f310b5148e07281228a2f148c28b46bb854a3752356c3b904f117c62f886ad191608746c846ad843e08ac62e43db8af20f6a348c48b0335196e1148647844e327a31dc28d053236822f8cc411a8e089468845e99a2a311c1128d668baf29145258a37147e3c14526445588aa3e5a054c0a9013517161968f0c8573171415c8cb488ef09b423b45d58dba131427f45cd8bc212fc34245bb8162092a2bfc23f0271013602680490089079618d8044805300a40f245738022042a2b7c07b0089159e0e08eee8a9b2f9453d858b1509124e1eb83d50af2124a025d09917d50006000804a8083000402041a5800206922a2c0010c7514fe0008e468a7b000474d452980022dd2282c00116c113d6000901889cb00048a144e3800240ea270c0010ba9137e00085cc88d3000429e441b80021512054c00101510f9e00085ba86f700041bd4085800202121dcc0010bad08be0008fc081cf000407341a980023dd20d1c0011035067600087f4832b000475d418b80023a72082c0011c7d03ee000810480d300043f3406580021b02022c00103510086371846321e5000600084df09ca0edc540400180022afc75f80210c7e1412010c7eb008a0bac35686bb0771000602284df000201a417586ad09c61aec1178ebe80030114175806900ca00841f384f509be138426684cf1766068c0a685230df21a445808701000203ea032cc1f0f0a2c8a022cc1f033a0654022846900ca2b24294818a833b106c00e8045032a008423487af15a63afc0ce87ea8837019420d852981de14a220dc065156201140ca8469031501961f3806509e906761d186251ead011602281a3157e307c591819d0042137c272853f076a1ebc20c90a30a3a16a439c86f1209906760228abf183e2c8c01080b70a7e0ed437f87ae808b068c55f8c1f1646137c272819d0042137c2728ad3008a428c28e88170e7202dc378841b0aa9068e55f84e309ca0e8c0d185e90f5d068e1d181a2834f00747ab41a389be1394813419da04e1eba0cac1950346069c0ce854d0fd62d922a6c1950346069c0ce83b316c90ee61dc864a8a530f9c2b984f48a4b1444301446989be138c2b7406987ce1eb427a40218a4a0084034852904fe0f9c27a84690a9a062c487878b16ae3e6c56e454d804201a426f84e3053e15345bc4469804211a403484df09c6153459145258042149403486410a522c1c3c58b56804311a42b38b3317020a7c5d9852916b62c24070806904fe0f9c27a80211d7e2b9c323818a8acf01a426f84e30ace15fc2b78b788aff14a45a88469162a0a9457980e104fe0f9c27a818b00422b3a2b3c4690a5209fc1f384f505420a8c5888aeb01c2159c0c580211591159e23482a100d2137c271856f164511a613f81e680d311a413f856716e22d7415082a316262bc472f80688ad3004410b45678a0a11a40d381a3032a06742f88b648a5311a413f856705160a2414385290ad2196c578452996122ccc29487b28ad315a4320857f0ad2043c591456987ce13d4034890f03162b34564456788d2159c1488b5d17021e2c5bc456784c2159a294cb710a522cca2b3c46916ba2bcc2b38569162a14a4034456784fe159c57983e709ea062c5668ace8acf11a45ae827f0c8214947c685110acd11a613f8469021e1cc2399c00503f91cc62348069053a0a542828b808e2b09e400481e888d31c5428285f108d22c8a38ac71516660a5c58a471585360a4c5c046bf919a0be44e84691834e068c0ca819d0d2115a640a8b81050e2d6a29dc53b0ad11ad62a8892e8d232d9455f81271601196e7498b128c1f1b4c2d945f98142163c2c38e308be318fc2bfc3bf1da915be323846c847b06d411e43e789be0f9c4fd84e107ce27d424d89f88a9706dc17e856e88fb128425c8a9887cf1ccc23e84df09ca200c1f3447d89c2139423e83d30a960f9c3c68b94808b00e401d80448a970f7427284e108fa0f4c1f3878d175d14fe1d38b8a8a6f001482c447d8d7e1ad4399857f07ce00c42848e3d081e2d7a1f3c3e715ca0f7c5cb43e787c60f7456a439d86fe0df400285070739))) (q (ReplayFast.packedGroup 6 0x23321e9c57507a5360e4c7856113392c6658c85131c951a4634885289ab3414c2e98ad381d2039456982769aa7268485b89909aa3447c4f04d478aea0f6268bc2ef136d2d8636c864a90e31b7c5b045758aea21c268ac5750af220d2688c80b0fc6354a17dc2fb1a220bfc7b14d11a1f62772687ca4b061128de20d8a3699cb15ec2bb885698df31bc4ed4cdf8aa2273266dc6a11e8d33563718e3295030d7c5404cd1a206005a65bc31b208e09f25d8c46d1c9a2ec47e74ca18d621a9c32446238c46019263fc5911db131ee35a892c98df15444ee4683835603d425f8682850f31bc14f828719a131be6d3828d19c931a6365918e98c7063c0b84c4d895231325c6c1b7171931763628c5c98c3002c88a44478356111a49ac33f126920ee17e883a88fb12dc23e4b4fa1a243521ddc5d3077510d618284348ccb176c5a741458cca051223fc47f0a120f64008850b086506560f5819498bb0bdc7d94bed827e44f2223c115088d2e4e3108bec95432e4c550896498b30a7c1508cda989704d47d74c4593b2267417c88d8910f221c0e982e09883143c00681fc987b28544ea82ff11a52ffe4ec8a2d05fe236235fc6bf1321207640e8dfe97eb1b148854bf3942a32dc4ea4be581d201125f1c00b014d2f0e370864a977f0f846df4bb3976642941a4832f139d2ece49890b312392a8625e84c1154109c6138832295ef2bdc6708d37051a368a5d7c6951e86133a5c5c4b517152e5e2ae8eca972b01ec10c4b9389ce2e467e28b90949f24e45228349149d14a607385289723432c25884b312bd2e2e3648e791d312e06364906f1df52de6239815296eb005470646198c320192208c6db0cc63b2c34982af08223ada5b9c6db0d252dc603e83d496d717441614015811e024400a4b65890213325b0c66100c92d760d58f2e96b70404081801486cf1b441b34b0b83d607ec0cacb0b03290c6618c8aec96af089c10d8c6092a7254c84a4add896a2b725a7c31f01d209f249ac32d068a24d25a4c32902861ab41924b3b9b1631ec10e8d38967319b47404b3390960112593d15d05852c462a9839095bf2b8456f89fa95c32b8449084af12492b86259902c95bf288c255892a8f7f0bfc3df4add898224aa1cbc61d072d2b4e1ae8044959f002c806868e8baf175c5f74a5d893625b23a0c5350e8231a22ebc5d717e926666c18d2b043e36da3d9c7b317c6088c5f347b3843e08a45f947a98e6a04fc531473398b6318c11082271a2d196e622865b18f11bb60f18e1b0a0e1cca323cc59044631b22ebc21b180110460a584ce881f425c6cb44099b0e086c6db43838af6084a190c57b00c9094e6e986471ac109461138c7483cb08a41158c6c800303341c182510b8207941908411081e102406780c504a616f40688c1f00010e6e4e8856113d50006370841b0736000462d90c70cc619842eb8333067e2972000c6e108360e6c167861706be30e468783a51e4a17c40288001032e2b7c174439b860643fc3d6438383ca0c84370840f04a216f420d857b1c920852190c0cd183e0794207840907060c8412880cf018a094c068839b0dda0c2459c46ed9322274417689a8873716f42e086e106123c943d890ff0c9643b435e86110c260e641cd8279159e1ecc13b4321870610442078409040609441298321132227444f589e312f20cfc37643218706033c2e080d10b7a094c062825103ca1b84207840906122b742458b3306421ec487f839ba1da05841cd448b86ba0c6c569439b9332262c4ba87a913290e0e208840f08120e0c1288253073511a661c8d0e873727444f5839b1e1a086c110822318950e6e4e889eb13c625e4846907087070794208840f08120e0c06780c50b8216f406882cf1e4a1ec487f82c508d20e941cd446988d22b84593821d169d11a641a846b06fa0dfc001850b001211a4227843309160112234cc951ab208746c9439b873a17c21c1c1e5081e094406285c10b7a03441c18add0f6243fc1ae82c505860c7441a432196220d74000832108d2151441a90ec800300041cd804487071b845998add21fe0d7432490f50d622cec161831b008a148c4258005042a14241c14b3b95ba0e04156850916912cce87f864e83cb307c0f24b23964608b41108d86964736dc1128d829597133c7a184d483cb03442e185bd04a603140678251019a10442078b2303ca11cc79241e583ca2b2c189826d0626430487f82c295970d7c10984f50af62b2a0f2cadd167607942388b3283cb0d7c0f24b339666430417d881516b62d5a17dc2fb11892d6e754822b00950bee46582fb11b92d5e5f5822b17992d464d188df05fa28d259dc26d21820afa0f2c12103ca393259cce831672089463f4b39987a087c62c4b339b8a459c6964b2384a60c44207841104a61f5c58ad05b06f92b7610982110a122b72589c0531f052c4610982110a1e3f52531ca6314d60cec52e4a63868e0cb45314b0989be0ee41614b018c2a048a42ec1b310b9221e44382e495e7214c02e891e95e321e402e89ee95d7221c1744ae780f6085a572c9c90cb228ba56ec0070705193635c86ab0c992b56774864b0c2e0802569c045159f03943564acd90c60bbc41f484b801a212a565c2db00c92b262708430957f06dc2c14ab182262ce2542c04d03f12a06443806494f7233c4908a4d81e6) (q (ReplayFast.packedGroup 6 0xd9c21487791c9e1d7440585df08ae08f41538a1d04c2393200dc28f00be006c68588ca80370074147825f00be0e843698e5903c60bc42148e4f0bbe115c66b8fb70035115e72c81e31ca634b200dc1b70da6335c81e801b021110a60db8d2d1c9e177c7298dad030e269a1d0cd0b13b90bc672c81e30c02393a02fc05f13b108f611e82a51f910a3e00e82f1051e231473c915b122e265c07a8428851f0a3c1d0915b11520d2c6da43a191b639b446f428f851e28c41d0915b125a0d2c76f8a12874328c40db8e5914660d3477f85e30b0624b46e38499093e17fc2e78a24851f0a3c72c81e302a60e8436f84570c4244743178b0d048e24dc0324457a2b6115c28085df085203cc2a589268a03456c6968dc7054a10a222bc6d3143e24bc08a8500874339640f18d2d1c9e1b4c72c90390742221c31d81111fe50a3e1478a310d9e26d430681b702261794509428f9cb2078c696828f22b6393c22b87491ca9115e31d8428851f1b4c0db8e5903c634b42a184570bc60a3c15289b91562348a2a1ce6d1469140675e8a1488af371c1d08dc50c7636b46ec42f1933a2364178915b125603cc214c10919ad0bc65158e6d145d0a0e8ad892e834728b417e88d88197032c46e82f1118d032e17e8d16803b068c3278f930c4a36fc1d1801d0b52000486b86170196264c4ce88c510c2022c21490030506268c8ad810901322602141c58b05060d4478a89168853370c5fc8d2d0a023d5485140cb9b7e068c80a801d21ae185c000864f1f26177c38b80cb0d7a2b341b184570852157c8ad88d3119e042404c88a9011603e4617442980022b340dd86bd08520d2c1a68f15126110a62a188df119e162c25a84288a870bbc4dc89ab0b1638ea065d0d70c2216a43278f930746370c5fc8d2d0a3a032c12a8233177a35c411f8d84819734b432785431cb2181200ec1a30c9e3e4c38b90151b7e032c4ce899f003a155c462864f0ac6268c8ad8997122e042407a804b19c208a440a45638b0e0a0c1a8912d122d0a0e0db85df085212c44cb401d8c9e3e4c31283a31b862fe469681a7003a14cc6b88dbb1cc23842065c1a30c9e3e4c38b901501960a0c52586bd22b604242af88d311520d2c07c8ce08abf292c35e915b02120bbc025894305263382141c0cb050631142af88cb067e3c322afc2f913b6277c2c3834d0c710a0e06581a30c9e177c1b18fdf1c26115c14188db11be0d345a28acd1fca06ec72442839f260a0a22bc8d905de38f2065c1a30c9e3e4c69684570a86097c6da8227067e0d2c199829f18e224744dd8cd7019605bc5524543a2b6042472a445794d63712164c20d04a9068e6df85490ac615942af81531ca2115c4ce882f118a267c0db85430c62068c0c5858d211d068e2a485630aca150c4cf88c5105e054c2af89a30b0e1f7c4ca81a3131e428450c810521f2266a0d1c8c50aca267c4d18587102a20bc2af81a30fca1fa20d1c153021e262c3a48daf059235f48738783183a08fc122800d049a068c79245439ea219342a18557a006263c52591791345150e7a886e50d1e267c46289a30b0e2054896810888af39440a98dbf0abe15942b185570d7a185c79385431cbe115c2ef82f91d02276c4ef834d0b0e38ec4e946bda28a1af222bc8d91196237c22b84b111a518e61e489d48aaf39440a98dbf0abe15942b1810f0a9234ac318855722b6042431c882d11b2236c45488d303161bcc87788d08c73012c149829919c1155e6df8e511a56177c37285650aae054c31885630aca157c08782831e4e18e43f2c6311e4e158c2b287e48fd3054c3f442839c26358440a82830e9236ba740ca2b145e39f61a685871ba534ae0878d2a9ca3043c7284e79933e268c736c5871b89399e0398a59848640ba2abc8d911b6237c2c38a590aad39863278f931fbe185c12a90d7047e097c0668f249a27344c1118d369cbf17bc381818a8fd3157c2b186388fcb1acc85485d30b4644cc12c47038b46095231cc6390c62397a2abc73d1151150e0878d2b03d9116604c825288af0cfc76e41ed9cb2078c728405f867e36d201cc45b1c22115c22c85431839007600e8557007214d43f287e91c3e1c0c0f690b500bd397e0c584df03b536fe87f8dbe9c8f0d34723895c9cbb161c2d84e4b8b12264a5a2c00111b60d345a28f0d115244b44654e3d9c7a2762724c7cf20fa1f8c723c6a1230d38fe06682529c7b3f7c4d94e339b0e27ba709cdd905de3f6a6ecc9b50b0e26e2695d0bf1a6e0a5c6b1476d8eda34aa6dfca5d03c239446df8a5d05f636e404c873d0dd210726ebc0e504f5372e899912d013136fe32785c114ba36e404c912d04bd36e60668a5c969b31b4695822b1b6d29ae5e48b4c94bb307c1294959a2fe12c452e425792b229ac1a7894e84ab095400082569a5318f426f8d289a77089c6544be19b1a376a4acc3430682256232dcbe10089094e1298d3b0cb5369e2b089fa9b470cec73e40d38a3a14d40694d559aaa32f421d8d629a7708b48b4473398721cca459c0f901ee22ca694c66f10ad0ae669482b898c70a1c69d4355832e318a0a4c149092d00960128355012d36864ea856114212f964d0898b05ee2312072c0e517c90e5e1cb809c9b2701a40854d9186260c243718d8b8c2e192235ec8c705da232a357c6bd0d5e192a6c3c99105fa) (ReplayFast.packedGroup 6 0x45c13441d383a61eba4acc2f71fb924760d68f22826301d4098476d8db22b3a0a5c14b16710de61bc8959123917a63b685e89333065c0cf8998928b30c4653843b19251cc63988c6c926b0d2c49a83331289176e19f8333069a2982070c0e1170e176c13a4aa7945a2a964d982f711b115a62b48064954342f418645cf875a337213bc1b70b9d03a613c827701d23aca54ec6dd098a462a42ac08b10a909261248e8e953700b4831810a8edb2d5c59d429d9c1638345898176852f1db414d8297053a32d214bc297052a33123b6c76d18b234c41518cb285370a64149829b19d12a5e07282748d771aec8b18ec11979294654b8a50953306b40448e309523002401a90768d77338435d8d368ea31d4420e41f99c2233740fc444992920ff20e5c60b022a072c2244a85894e2a623a8c3a70ea111368c6830c803b113c226801c93f328044fc89f7135626fc5d5899295030d7413a4a65838605c250fca1f02f1294654d84ab154d09ce1398276949f040c08f89a690031a844004a19836e466219bca19066d0e5e1cb861894971b342d94a458d9e18aa520c92f011221e251fc2ad2205287e08580df02ed24e651f8a45065e24e24afca4714be0cd44a84949833206440b8431f85a60b5418f819b008907e65ec81f9212601241fe433792be0cdc4a44a19869e0cd453249c5a0ce2c9a4a3c32b128d26ee07284e4839b18340e6497d8b22163c4be4145828a09d24d3c16b02ca01122b9c0070ae52666040811e92cf0ab48c683108bb7176c7df431f808a0c7c6eb450d92ce254442d850d12c125be49e8a51095629521cbc6b3072d25b650b8925069e265a1fdc2750a7e09dc07283fb1d5525ae7e98a3292b7256c25f84bd1401256e49884bb1241255625d84bd094625b249dc109057124de0a08490923b25bc252896a83f740ac0fd48cb9542432a332c6630a7d07ee0fd8a850cca0652463c79707d5227e04480ba9127163c828433d94a624ec19e8a40910f3aac584482f95a609e20aacd39196a055461f482da0da2dac2194827a3021ab415c453d82da059c29e481b931a245c197898e8ad315ec18e856909c920562d78a9d1341191e32389928fd327ec89489f48fcb12fc49542678376099a267c2550b7a092a1e7c3cf099d15be03b856e8fbf209c4aa47b390d6233c02e89e08f0726cc4ce82ef11b11d3e1bd800b0b2a165c4e246f393e227ac12889bc8d7b0d1c7784543863a150a348d1030999115e22b8921010e21aa2ebc7b30bad19362ba8e7a871f38bc1c7425784ae293a190d00706421d8a323c9a1133a21847c489748bff17fc4ef833f134518ee56e8ca48c733acc2138b708c0b206c1a38604806700cc71641e98a1607a2302c893065a22322ffc34d068e263a2f2c1ad109d173e0dd81b11079160e1a8833b123509462c58659171507960f282511331014e0cc80528ac727ec4e9892122ea27e204ac4e30129032e0658be48abf00141cf45578d7a400a2a5c54b011a022c42d454b92b6021c44f45438af619ba00dc01b14b90e6602883988037033400d454181ca09e200dca5d00363a9c12f850188163ce2278c9af13aa0bb44cb445588aa0ff224fc1f104a9083e107824a8233169466e80b30e9d007634880448037307c12981190036372c00e43998c5e0e6457d854105cd115e046808b10a50d9e8ad90608037307c1298457019a006c1b3811904b208cc12f801b04fe127c6fe8c1b1afa35848518e2701f9127e04c915b14d5115e08c83b50ad510262d284088233307c12985c10232006c8a5810c88530a3c20742f185e2233208ccc1f0231103e20784291b2e08846e94429845a08946c4440f98be327c1118c788233046400d8367851e087e1b3840f0452087c6c443679a26358208cc253023200041b382550b361dbc20a84098166092a1d0c83f10f20bfc43342f193520bdc4f7411984a6006c13f82f1000200c41b382550fae166c08c80b10ede092a1b3c0010dd21cf404c42f1874616a45fc8d2d1ae217046e1851d214614d481a428f847e0a0c12a8477042631041084283847e2d2a128c2230452343211ec0cd0edd07b6591864718e903767668e2901be037437c8f9c83cb1024697405f80be2d341288d2e8347039413e410f84be0954062824a80bf2d340f29120803b033412f401b80be006c00e8dbf11ba23643678001107e06ec20084f1119e043c468405f8036000400e8dbf03da2fc42008a9100be0bf44ce8861132a2e74087c08b22a9017e17d8a2d10f228240458fe70e1a1f4c2758e99096e0a0c5a8401b803a006c17d903f00be26744178be5021e1b7c8ad8917047a068c19c8e85131a06340e286631d660964121820d0a562a0211ec2fb22b6245c0d183391d2226320d1c2fb22b6245c4628997021203d4670410fa07e2d4430085871ba637fc4d086290cf23ad202fc01d00360bec02f82f122b622a41a5810f1f260a3c14c8d36821f0bec8ad88a911ba043c07c88d2821f08f40878cfd21a6358a087c6290346386c087803319f108f614d823c85e339f45a8405f803a006c17d82fd00be456c497834b01e60a3e0848ce0847b042467e41a38536042465e405f83460bf45a8834d0b0e0f2450a401b803a0a3c00d89a1133a23140c3898e80370a3c72c81e31a5a007402f801b1462236c4ed86cf067e))))) (q (q (q (ReplayFast.packedGroup 6 0x402c0b18e89008a0ac415b8e930202092c7398507183a393416f842b04be4364753846c88572f0c215846c820301cc00581e11d12040415b802d048e133a322c8df13720bdc51a45e98c8a0102267c4cf0e7a3c5435585e8899f133c12f4ab19b6241046d74aa393c227b42c489f1098232923d7c76315ce05c22edc5db0f5d228e4518edd111d1a0624c86811449038609f80e106452a5e03d8732877318543c88648863f0ee418f49a9935208ac1148c50935335dc1138c56933326647328916933303cc7d2493983563d7a443c4bb20e902be28a85a3015d20de000808b10c1184e309861f061d20be2fb8527102d20b600585f7172d1fee36c8bae8fcb1c5c80a8a3687d312ac1f4453d8a6e14f404c4051875a01423a6c3a520991d0e30b8b6082f701942a28f9502f51aa61d6874c83df18bc5ec81ee8d1b456c17d41f183e209f2322c90d02a5157e888836c8a771aa4844452780161f92292c37d06fe141c2af44cb8a4a14b43a142879aa20a1a240c5270a7511d623a83b30902132c0bc8ff50d2917a62dd825884b7168c12d429d80160a72294c7ad0d1912461cc8fce89031ec423a4455833e115207dc35b006a03ea209c0cf0035100e0408178863f0c7c41743f1836617e2014c02900350da620d8b00867b43fc0c98020855b12042944207867a104a092c3c51e01047e08982ef1719042e2c78206820f06cc02e86d105fe436c78740df814220a41f8870681bb1fec3be870f0f4e2e6405e40a7806a07141ad80a71b250206040810a814f382c0844081814e0adc1268307060220b40008081119a27b44bc891f135227bc2c881ab0d9a25643f9800113da3dfc4f04081814e0d6c20680dd060e0da405382b7055a020401a81251c56002c12681c506b638a4083811f00d2037c0568645092217a21b4c1c506b600d4053810700d2030c44340a7856e020406680a6824b0da423640a7849a07141ad8f5d1c1a13d4399408182160adc41b816f04a620dc1ad80350216040449c8307056e05bc00580a7152e11b4227811f08e6059412682bb055a020436f8fb90d1e100c1c18b55133102061268691154602041c18124954701fc3994a9789e6094a547ca8f0da62eda547ca2b0d9a28b250cc1b71de604aa465c00111b628c451589b5036e465c2764837806a07141ad8837020d042e1ad8035038a042a443c75704a5042e0858837818a01a2416c3a321811f9686887ea8c471f9446544f780ce006a228c4c71fd1105644d808712ad055e2798157067b000420a428f847e0a3c7c842c388a2013a155c9eb119a27bc4d486cf143105460d6808902b1006615581bf019a2d4c0758355028200640a88c1f058620b416a86f304a50546180825516a605040bc84cb09ee307c161873305aa090c19e4019855603345a9814106aa25240df8311049a0dc446a862302a2006434785290d62103c379c4731e8a11b236ec6f3137a0cec4f8415196a605440bc4623855603340df8311049a0dc40008407183e1b72155c623019a19cc15582530f970ecc2394673983e0b0a311c673060210345d2824d0dd60b0c0008407110e03140e380e504fa0314066840d080e071c00087330aee0c74311883704a519ce20680cd0ce61a542798ba504a519ce2068ba5019a0c44206840705d60004161826d0ce600045d98be10f96080c3994a89979e328c1d28c86940b0854108857b16c527de2bd82148f1b383475884f48ccf12a454f89628ccb1b6455486650fd50ca654b882f027e199c3c68328809f013c09149c595462a3a4a7c1b71f6923561aa84f506aa08ba03dc2d300f5212e576812100f701ec0224837906e410c1be4623909629643118214906f13e441b4543889e235219ec3b90a86019219bc3370679251e2798aca8d233ee4348493997c6269a36ec887138919167478d2509e916d633186dd0d1d076e0ed86890209150649c85410682251a246c5b513c1066e2b5835f06b6430c5f98b6c80fb01f4246819a8b6b27fc4fe89f70b6a27ca24ac6450c6e0ff441a807d09291d368928e4c8d0b0ecc79c4673923e278c4f689d1215e19cc4f041e9801207a2118c6850e9a08c23c6ca890f1a144c4174935845a2f9a246c48d07b114962838524892b12346a3431b8cc2125203dc07b063628146eb449381ca124a2a0d05f129d124e2a08eab092522464f08979123e27b444889ea850f0a1c6608c62890b12145b8481b926a206a540c469059e0e942f846698a3a146c28c8d6e891f3fc475782170cd2123a47fc22d189122462c88cd28aef011407285768f9731bc63d896b035e1f2c3ba87691e963d2466f4673835e07722d5c5ab0ce51ab688886ac8bcb444447f81b31121125e74b8a2a829306ac2f24053892e014c0a449d79cd60b5488148ffa2221ab447f450f8a1e07cc7f5821721891ab60dd89d689272a043564491892612422f4cadf0bd1298603780b494a3415c76648fb8cb2368a458c8fb11611f965c887e5145d11f6362867c86f311f41bc421984322e5403b8b3292e737546e7843b19c121c636686c712e5194637184670ca11ebe4c689a30662263a146cce31a720a346d242c1806a0b02054c0a90a6d17e636385f885fb0bf455f447d88fa294231cce350c7115de03d8cb684d30d6c438420f8d96438a057c0af041d09262bb8248822f) (q (ReplayFast.packedGroup 6 0x3141828493019a05cc4628995183e1ccc4c5811312ea080c46a86fd122e1d4c0d58939167e263409b82cb133505ce60f82b881f7075405286431c7d030e07d80a5849a029c0db897d0476029406186eb019a094436690850fe61fe43f787f110161e9c74587e304e209d419486fd02e60814490827b137d0ca6375892308ea09ec50587ff138105ce0668f610dfa2cf41e18203040a0ca448d88c9138e18b40b989a486531bac066827b084e24a213ac6eb049a24544bd847504f626244bb833b110e25fa138c0a5036e0934053897d018608ec12890850ff21e6c138897b0b12023468e897e84e302940db824d014e25f4061823b04a242143f78e8b0ff21e9c3f9880b0d9a03140e2800106b609c446789f3091a18b479a86fd16ce26ac1c3820503d604847e789bf1dd6196a138c1b70476033457e858904e10946066824d130e27fc1288589125e16c404687f90f36347450a423b814a06dc06180cd014e09340008d510aa21624504898704a208ec35a42518dd611d413d8a350ffe273211dcd51011a0fa4513823b0dfa1d4c3cd8d1d218508ee1018205084e2732052c1b7014e0934000825104ea35444f185890b1e0ca44bc88cd13de02943668a4b04761fcc3fc871f0f4e3cd40fa8b5d13c90ca6128800104ea033406780c31aa20234175801b1aae13cc5514275836e09d42c489e084eb09440668afd13c209c60468ca884a32784061825108ea247a128c91f036e150c00080cd0186153437580a7049a07144f1858f0b661fe43d38979167a27a42638451028243aa0dbc001036e27b20b9c6eb038a131c0a0893722c2156c0b941b7800228c412680cd15fa030c0db86eb014e000450389fd0b260944138827518f609ec23a89cb12d629ac86186c509761ff213ac001019a029c57e80c3019e09c412681b7140e02944fe827512d629ac2608db284eb00044fe8a07038a430c25e8361144a13142ea839d151109c64fe8c9d09e6328c1388475125a12f4509427194d632a2128c593019a00044fe86eb011a24b413d8475139628cc5358e410d8a0f7c3fe41b780022612061c207014f101c6dc84730dca093420381b70002030c05380cd112209ec36e40c3880e033412681c506b61b7c061825104e2103a061c35b038a093436f837304ea190c34a8305060e06dc2038acb0102079c061899084eb101c2394251838a0dcc74881d516f638fa0dbc275014e03341268001036e0ca41288499096a0eac4c48a33129e237a1d5c40322b50ca620381b70652033412681c500020d6c53586df04e2307c61c4251880e06dc1948275014e033412681c506b60fe44bb8251075626221fcc2750cee101c0db832904ea029c066824d038a00041ad89cb04a228cc1d5c6df04e20a1a194c0cd019e09ec1b886e508e6006a0dbc275014e101c1268001036e35a47da892d11b6023425b84eb0f9e1c9c3cb8c3b1a3e267c4e5832914d60faa194c47700020eac6ab8e91151e075446541b78002230c48a8985036e023425b858909d60af646387ce84eb09d40668287983e1cca13ac35b038a093406680c5080e029c0008a2b04ea1b942c4827104f624ac04690ff1d2228bc26a863a84e304e427a83831fa209c4032427b8e7a02042b34275930616442c488d915fa28b42a882bd195237f44d9808d08e20484495822f139213d41028d9a81f70c1c89940eba1fe1a7a053cc1f049a101c0e2800113f625ec46789fd0b2206dc0758bc9211e0dcc6a88307014e264a075c00113f625ec4678c7f13f9029e175824d080e03340e2800106b61ccc05386b31fa240bc2ce8f590ade02044fd88cf13fa03ac0888a7b22f5029e126813906e2031406681c506b60c7c8b7827501f6029c2b981651b5509d61b880c5038a00041ad83f903ce0c7c15c82750c862bda13acafd050d03ae0e28eef01d609ec28581e3038a03ac777827512920d6c54b40c384fe000415c80c31dde0fea061c0c3065111fe04e869287270e4c3e1438588fe0e14003800916310e4e528852f15b232247e38bd1007632741d990ff00060dfc1be8cab192a001c00485090a1611fc15283d70862328c1f684450a2e1cdc39d86ef0fc20e4c281851e8a5f181c1f0852f128a08a463e4a5198661ec464e49458a5e1a141148dd0904f033402047c7899241b2297c60707c21f0c3e3852f0d0a357a3e3c3e1021a1f0e60f8c488c0f307c3038c8f0456353a356c5bd083919be0668b5e8c0f1a146f740afa226181a009c013015d0e761d4839c88ab12c4337402983aa00a2024c049227d09c635c84548287050c13845e58bca139c356414983620522355c27f104d045e08b8fe2806f00dc54846a186ba2d22128c33b04a119be0db8f4c87df028409b83c502a21c943cf87c307de1a843e345438d9a1b1c54344cf835606b40d7884488572514215816308723262215c437087a30b215bc43717b509ce65f8273198a10e46ae4273886e10f465d4169840a0ce47b84163983e3314682822919d1051673482731e62051203ac5990109010652881e1056e402c0b1816900ea010400d40759cea078415b807508563c5412c442b80ea095216fc11d05c104063708ad480eb00b404b800b03c205a480581631d1201140b782b11d2601cc03a9165020239cc284850b0d2a19bc2a18936820301cc00581e102d2) (ReplayFast.packedGroup 6 0x6260c5818904b73f1c00d41db8c620f9c12d81da8313062c36c85f70bea17bc8ad81891dee05e4344800b0e0605ea1cec5f51df9062e0c485f5001617bc0c5825509863b4c1ce44c38c6a1b6403286892339062e31a800b0bde17d42fb86d90b4601940c5868902f21f742b9850f059600d450f43219ed20c8201ec03d0b5510be01e856c884700f437d41e9885e07a42164375809a07fa016c02d012d06262fa810c81af0c7c15c4047899219845b9403d808e405c01e40519f9e014422d404781ae0ecc0c48047044e2dda0c4cc1f07662c820a7c3b321fd035e87f803c808f00f487f83b315b500f626e84d90f8600f402381891586307c0c98fc7158e2b8c55790f10e6e1bbc3d5814f15a20e9c1bf837d000a141c1cf80d715ae112c56d4189807a011c3d88ada808f1a140c48e2500621f0c7e3837f183e0e9c26e8aff174e2af459080471711062606687b100822eb4590822916ed011e02390f0807b1ffc01e87fd174a0624211837510ae1f943ff87c309ae19d41f1822b044a2c3c00b8a93153a2a32211cba5083e12643ea4189807a1ffc3fe8189174a0dd61158b1a831300f43f287ff0ffa1f0c56c818909b6403c74f8003173e0dd455d4189974a1e1c37a87c908461fbc3ea403d8fca1f0c3ff87fd07c2137401e878f0f92130c26b8835031208ac5d28b248fcb20643f287fe906b2e941158b208fab08ac3ea48198ffa2e9440c87ff106a212c42bc22b1649212e20f8ba5204213cc0c9837f121a142c0048431089608ac26b87d516522c5c55983e1074a29e241ac7fd0ffe1f0c5d287b1106a10ec1158b1c86eb0dd45c2483580062be240cc7c30ffa10f440c90c121ed20663ff87fd174a1ec41158ae88fff1ff45d68ba5165a1f0c26e90212182064c1bf890d0006142c5828bb900122b045d0843121e2112c39b8941171d1ff63fe83b317591ff61d987e48fdf0f8c26147e58456307c59047d596362c941c28b1c84cb118c37182648f872eec3e18c1f16611f0e1148b7e8f27304c5e5822d17f5154e31485532089077e0dc81de87f706841fd457b88ea1802196c34b07f107761e185b6830f1e4c46981dd14221f0c50b857b067e0cb44cb89c30cc608dc0c38a148af7284446981b50002284c2bd8f128f87284446981b51e1515ee3be87d520e107763c988d3036a0004509857b0ef61fb40ee8a170002284c203895d0b1e280a0eec8d3036a0004509847513ea24941a281dd080e280a2bdc20f165e285c23a892485e715ec2a242ed85e623d417688ec85e70be41798a3c87a7019433083d28f370cd46254795878a33c23c9c0c513a91c161ff8a028c83053c01d8704876b0ed42e086410ad51e367b7854708fd1d4e67d8c2f045632f218bce6f062e04d44b142b7982a058c15b8bdc8e7709cc215821d045633246cc84391b2900de4ee85611459006601b8018834700dc0d14729806e350a03ac03700e914f601b853c899700dc265417b806e05ea156c03705591bfe01b87e48dfb00dc3c64173806e05ca332c0370cc901ee01b807a863f00dc18f46f9806e212a24ac0370929076e01b81da8aef00dc2bb4569806e15a210cc0370431007601b801c8dbb00dc52746b5806e269a355c0370d551abe01b89ba872f00dc1cb464d806e193233bc0370f29196e01b86fe8c7700dc5644619806e375a072c03701c9181e01b8d148be700dc6724575806e15d21e9c03707a5176601b8a368b6700dc30c45b1806e2c222cec03710ad15be01b8834809b00dc02640a9806e02a20e9c03703a5156e01b86f8834b00dc0d24545806e151229fc0370a7d141601b850489cb00dc27244e3806e138a26fc03709bd153601b8ac487cf00dc1f34085806e0212073c03701cd067601b819c831700dc0c54105806e0412034c03700d1019601b8064808b00dc0224543806e243a052c3b70149147e13085df01de19ca270c0371d56138228bc1b31e79140e0748eda81bb06e42c780a101ba420a145c2890516058a27ac1ab1999133e084834b01e60fe2249c5f30bf61452246c5df1d21103e0a68109080617643008162880705345268903116623a21fdc0371a5218021fccc1f196a339c1fc822b18550fe63428ce087d3015400d43ab84aa0e760628258870f1e4c1c38d3f045637721c3c227045a35ba138c2711b3a0884656436185260a0414a8cb081730174390870f01723ec2094c1ad02be1ca4395871f0e1a02e4094435f810e24b21aec4ab1ee5025601b803101290b2e0e083088337234c0a9c8a901f2231201bc361032600dc165819b06ba13cc0a9435d86c22de20cdc193006e0d840cd82cba1fe1aba0cdc36106be3a7c1c3835d006e0d848188aef16de2adc21e819b11a6279400082ca86bf00dc5b49031006e064c1c386ae806f0e1c01b435d86c2430201bc03706c20dfa01bd00106c20d741af837d0a1600da1c3d0ff06c30ecc0a9435b899e41cc45843298c1a2912111c4f30d3d086e111822904363322111ccc3044632ba165c05d10dd09ee00088da84eb33447574271844608b46324019800215ac00c4251a096006211dc96b13e107160e08170836f1b4c40c41739292235207dc3511e39031604080cd01870ecc52e40a58766006a040c0c3014a020489940a7978224d45f74081810203ec126835b038a02943728001014e))) (q (ReplayFast.packedGroup 6 0xd1c24e403782b2139c01b4159818a27fc0ac8a310b1221e40dd808b040a0af427745b9811616ce15e8ef8893b3b742588a148473456c4ee84e70472097c2e283b7139908e68ad8001006f015401b4047808e097a102c4af1429060e17589ff02b227748668a1482b3000443c89ff03761ba412789870116027c7a787070e1a3a2c3e98159146a39fc513849d1df61a7411c8203040a3d6c4e641598d923ff2095c7d10f9e1c7c393812b030605622d7c4b3142916ae2b6805d0aa23a9c2d5870b0e3e0bac2b6805d21862d0c09689b701ee0c046a945ab8176022c6a845a386be02ea2b6c8db11ba1544466455b91b621dc02e89ec8a4b43a44c8452192aa199c4b444ad924212b45428a928807100c49044118dbe3a447c7868e8807042420143b79f7200040158f86853300042088f8700563ee2030c615229e1b845a790c90bea3b4c032404b9f8e006c030840508160dfc87f90c10b7a3f1c02584f309f627d44f0800110d61b9c3d982ff08de0adc1279033003901860258fc70f96006a025c56d0326089c1d9864f1dee307c29283b7074e0e8c31283bd009601842ad82990ea5018667c8de11bfa306401d852100c1156e6058de304563212025c04b1ac235046af8beb0a422032113d0ff174a430411344d981a63142113c297058a264a053c4d9014e08ac1138c008a9b004403985ba895b12fc2568a8a8a4b3f1c00f440388060fe228bc007001a15cc63044e189c210ca073c00f01cd1326068854c893f00041d5448f826a3e9a243c36f05ae0314018865a89070f8c490448187f2367c14c82851a35112e5f0843d887234ec6b54439845223fa214c85512410fa608488e7046d0f6627983bd87d22fe472c8ed6875317041d48e37077a006a1d4c3bf0901028e0dc80a101463ca21d0c93f02120fe21cfc3d90906121c2478b4086ab031c2f442ff93fe233c08389d285c314bc70042d3887237e421e8cf481af09fc06b829681cb0b1433980e505a609f216fc7e905bb451c51784bb142108761d48f3905be0b741d48003174a356c64b82e1043a3652170c3a922122e9416e82df202224341bf800700060df428490c119ea37e46fb8c131ab643c439b8e1f042a08cc11f80fd1af50a8614f82a102c50b7e1d4844b0a490b761d48ba51e72000c1be850706fe00141cf844b05ba0b7c1158c7685bf0ea45d28f3900060df4283837f000a0e7c225822905bb310c1168d348563343c1894237983e08dc6148cb304563362137c1c11f4108de3428cd6834b09fc30085af0212058a08ec27f1275024646f82ff13bd004e175915b00260154005811d0122069430b855681230bac00980c90121076e0ed853b16c1076e0058b96823b20b440b40a9822a351202ac01305d6032402a80918f5a1d0c8ad82370aad015602a82eb019e404400d405585d6076a00ac0c90d29004e00a847505d6132428b849922b6004c2f2907f07422ffc04584eb0fa61c3405d8055003611cc354846c802b0054009800b0a2e0bac8ad8f6f04aa097c36d8695005617ec17181f308fd0056175868c80270bac8ad82fb0016145c175915b08ea047400a8e4d08da024421482e305be0b8430f861b20d20d545ad801304a902460b38091011e38542ad401588ea0bac28b811d00161f1c137801501520ac416e849e8b271a243458064893f1bcc21442b18a2e002c175811d04de0054054847505ce0d5415882eb0c5e11b412940a988ea145c310853b08da0acc129401582ce024404780151c2a02a208ec00b037e456c8a886951ede404c08e82e705ca1f740bc849f00290476005811d16e9145e175915b0fad0b2e127813881bf04540d9805d01bd06de36981b7030a20120cdc0010a71046e474858911e5025e88685d1023501be4cc819a804b170437085930d0a000483180990a6e145c00580250036405c0188d8b0c92328404b8f83059601bc1b48044804b000401245938d0a16e480b91808a2f145c2b6c0311c4a1a1442f45178b823ce41d9800120c614dc18386e100621dbc2de82550b7617643c88ca08a1f192c3d68617161513961808b9289bb139433944db8b7a019226ccbd3178208a45e244d7984a330c1f08cb8887310dc21c8162864b198c192824300c9130e8368f6684b3046412c42c9818a218446281b30592267c127883712ea027c26189950b263d3c3838e8b0f3e08e459e8203040a266c213898c89870b24202899e87cf145c7bc8e38859311d44d180c510c2161404582c90e121e5c71c8996859311d44d180c510c223140d9808b0bf202ec4ca805d07fe264212dc40d01010836079834107f107f6157807b1ab1075e0ca81fc805714ac06484750ba6075c16486db1da604341f38689160e456c0158f5b04aa08342d9846d04b500ae06485d305921b6c08683e703ae3b4c58386b704fa1b6c34480650c42032423a879108da00ac00d43e79ed21f740bc42c98192174c30182af03b7456c12f418b80163b4a0c4c00b0b4505ee1218fd0819317bc2fa85f70db2002c0c486631eb6032432186330c7e05ec3a785a314b23c7c12c8573037e05ca064c1891eb6198c0c58073019229642ce801a831717d477e81890bde04fc331800b0bea11d45a9818b0b3a43bc76984188317062409f8b53038a1b642fb85ef1ed23d6c331800b0bea076c82a82c921b9) (q (ReplayFast.packedGroup 6 0x2a423a8a330bc209ec1b19081036a19641988bf5008e27f20e6c05514560db401b80a908ea28cc2f0827b06c642040da81cc815309ec02a8a2b06da00dc3688363210224b461b89fc80ab15841b1908107260db43b5836d14560e4c83887d10f7227f40238a1304f6119402a892d01ea000c21f405586da0e4c232820713fa284c51580a920e21f343b4836304f6433417c8c0d00aa267c726812115ea28cc1308729139604cc1988fec86db0e4c1b1840d06da118c0678a1d13da09ec20384f3140e27f41c4804707ce30341cc8c05024e1ec467643e78b9236f21c9c41306db0fbc054c0a9143a0cf417583e681530bac13d811501520e4c3bc87c10e3e0db455c8f2d136a0c0c4cf80f714250fbe17583ee86db0bac1b689ed07df10341f3c56114550db61758389140e15842038a2a815309ec08a83930f761f040da836d1ce21a6c3658a2b146611d44fe8a13125a011c07a80a908860f9c512439384f606d43bf872306da39c43658a2b146611d45098d2112590d76285851110550c861298763043d0b7e37290ec85bb24346ff41bf86ba193c01b417f900636d20a9ca9f0a4105064cc815282530e4c6544117898e05d2083c4c10379039e17b84f481b73cfc23d80db022d0236581825e810310a4040808c81bf039c2704091810e01740944047893202448cd849902fe0244020915b1ede1b7c0bc8695212207541908290808305fc04884750082004c6d0404182fe024423a8499095e128c511866102822cac02381bf04aa02ac02280df11b2276401b87bf1436113c090804081bf0324867409182fe126416f82dd0872122c06f84bb10f605040e1914d0386102c519809108ce45c2048c9df006e02441ff83ee81bf122c0bf82dd05be126446989d510de037c01b8c3d020e27942058a1301ba1c1206fc1c322e2119c4f28463141a21bc46980df1406101412f448b887205fc24c8174887310e450b84a3145110e625d84a9141d05d60e081411ef600b40ba43ef81ba282a16fc2df093205fc0df840d07de285c2518a29028245321f7c4bb030d05fe0bf895b124a130450b417f95c205fc25e8a1107d705fc25584bd1ea6283a1f3c5df153905fe49284a312522b847a9892a811f1fdc0bf8f1880e70674331837b0b2e1db2020c7d706220ef2016c0cd005a023c020807305231a1410f428b85160a441fc41a38ba6068a1ebc6df1cfd0da638c83d686bb2e0c1de4347a24632221a1c4391b190c9619a848e857b1b7c192410b8d4e042a03ec57500f9031e0638e06855b001c2a6405580020152133c2bb02124174321847508da3a545eb830f02421b7c73f8ec30de508e66c586aa83a30744265418586d201920c0c199092900f62d6803c82bb122c357415b89560fba085c6b30559030636c8528803b00742a140a3834619ca046c08710fd02060468428806f285446e89ff006e28c42c4810b010224bc04680a3097a0fac3ce8711018a030201bc081125e000443c81ad13fe02340858037145a028c12789871e9e1c1c3cf8e8b013223740338af1080a2f4c504858b167a3d848438185146902064ff810b13de00dc51680a308ea237451a858b010228c4000824f10f2261c045809f07ce2852040c10b01463a7c0ad808110f1056e01b8a2d08ea16a4085856b13fe28d42c588dd13de028c2d5805d1841042e4ff8037145a028c0858987049e28c40ad8a35049a21e404588dd036617e411c415b806e28b4051810b130e09341278a3108ea24bc4ff8a15011a12f42c4809902b61314652415b806e28b405189ff0216261c1278a31049a21e423a8589125e289c11c858f01420d7434c8a98821700dc516810b081a21e2085c037145a042c2058a30821702dc1198e5a814727fc08589dd0146057446e81b5146228d411a8a148217028c0ae815b13ba00dc51688dd036a28c451a85850daa41ec1a189a107fe28240858fd70fae1fe40c08773144d05760ad8037145a103401b8a2d02b6028c51888791ea6289c0ae87250f3e049411cc3ff1411057601b8a2d08ea24bc0ae89dd1ea6289c09b8a15065e27347b5849914823e2c46e415d93ba00dc5168475125e06bc0ad80a314621b541b5877d02ba21e40de84bd1429057601b840d1459056e4ee80a314621b5401b8a2d02ba11d449781af04720dac3be872d04ce285424c84c5144e056c07a88dc84cf057487f8694847300dc516815d08ea24bc1a289dc82bb277451a834713ba028c46e81b5146a28c411c815d0b0a27fa11cca3513fe12ec50a42358b0a12ec0aeccdb2159030643c8af1113d028e01b8a2d014624bc23a8a3511ba27fc4ee800110f206e4045820f0efa1c3c2058af10175028e4ee89ff142a12f4000815d146a21e401b8a2d0146101450440a3810e0d1401b8a2d0182028c2c08185944e0f0c4e684c50b6d0576000887913fe06e4107877d010e0d142608e4282b3099c7d6818502ba1f3a01bc037125e16bc0ac8a31006e24bc0d8823910f2021c77c87cf0fa61c9c38680bd11ba061411a423982b228c401b892f04721f648c942398efe2cbc06289dc846b3e2c50a420585d6006a0c1c6d71d9e1f643bf84e70abd05660008879006e24bc0d8808713fe12dc11a89dd09d61f4c386824f1e9e261a01bc0371462060c0ac89dd0472081201bc5a902b2277401b8205946a) (ReplayFast.packedGroup 6 0x9be26e830a81470c04051426380161574082417587520b9208fc111142205d44928263060e21bc0098b37010e09bc33d811f105e285a137c26302ea044424c90bb0c45098e0ba892502ea0424037832d132d05d6437826f0026234c0d990d90dca441c4cb8263142e161c1a68ec5168e12640ba8a0e84c7265c4d780c9190619944e189f50666098c2c48da884df2844088c26f142e0444009827104de271413942778ee61fe47eb427393ea234c0d990d9011617e43828067023e2f4c05d87090e1e2a6c0f087e30ff22f7c5f78055054a391a088c27121b2004c4418587069a044444b84671ba504461d1811100ce3002138d159124a234c13880f3132d09c6084826f12da0fe2137c9f508ea072487e810911a6004c2a585890132266461a426588d60ef2110c60d05ee29120ecc08913e9073661f84d918f9058e40a806f02c5069618082aa804f0c1c0134183805a04220bec629074a2f520afc14904ee217200ac1191d5a00520acc273045610aa096c50706f904662d4811904aa436401341198db211d4103812d0b8203246418649004a056410e811882b308fc143412d819214ea095c1090d8208da08fc9e5022321bc02e88d280ef01dc03f83fc81df03bc1388c8081f736041108c6a81df09c46c740e18a5a0acc38940278026009400991071e2a0704370824f0a2e009c60f81730e65009e01390d304221cca046c1c104de00b475840558592264a013c0e1205e02bc50240138026236c5098027136a044c046899f05de015443b81b31c4227f2013c013142602344cf85e711b603dc02a8877036603ec01389db0d963f0c17c87790eba0a9c13080ef006e0c4c7e68e4d143903be02a8a1311b6004c046899f01f6009c4ed811f125a3f0c3bc871f05f203bc07b811108ce156c096411f85f2179c07b8fc30ef21d74154877d0e5a12fc0ec822b1c31044607786e311b6004c046899f004e276c7e187770fc603ec50985e71fde1144340402781de009c054c3051d4d009e02a808d11b6284c4cf80f70026179c338860102c6009c43b81b3006e1b147e68a1d01f603bc6ea80a9180503ee009808d069a267a077c013142602344cf88db01ee015443b81b31456115425886c90fa21f643dc880b0efe11047e1841f13b603bc1a7892d220e00dc7838ba31f9a28643048a1d02221bcc22d40ef91b6004c046899f142611543ec877f1f86276c25882fd0742441c01b408d8026236c50980ef01f600dc2f0808d14561af441289db08ee272a046c0ef00aa023207dc0ef00aa03ec0468a2a81f703bc00988db1426015443b84550d7a1f3c4ed872721b211dc4968583012103be00988db1426015443b80ef006e03ec1758c0d1d4e4364515892d08aa0d44743809081f703bc01b805504be004c46d8a1321b2456449680fb145503be4da80130ce2236c50986c50bc23f2c30682f7125a18ac0778809144a1f8c252865714d619f2077c01300aa21dc46d81b31426317417b8bb501de443c51540a988c2156a048c4bf010e3862009c09113b628cc009892d11b602a44cf8341074102a604889db1466004c4968a1301523b8c51540a9946602a42fb8013125a284c02a8a9d144a129c08f8265143a1084417835d0ab6019c2168c0f203a304208fca33002624b450980a90bee2a7451284a705d602444ed88db142628cc009892d01ea015443b81b30b6a272c68490e11dc102a604889db11b6284c5198013125a03d402a8877006e420436881831456047c1888f990f7e02a42ad8a1d21363d4c5038a2502b627f208fc09121020ef4054c8db00aa284c04889db1466004c4969081006e060c51586d101ea3e643df855b08c22872048c8db142628cc009892d01ea015443b81b3012228ac25980a9031a047c095803709da1f443e7871f0e4e039c4da8d27139604d41af8f8a8257004c4968a13012228ac259805510ee236c0d98307105e156c2758e170b45047e5198013125a236c4cf834b074102a65198013125a284c0488a2b09661b7c46d80f51d0a0bac0548037060a35944da40a985d628cc009892d1426024451584b311b603d402a8877036613b4043812a8027015443b88db0366284c23a8a2b00261b7c73f8a25093613ac3e8871f0f7202a44cf80f7023e26d48838e1d006d02a602a887711b606cc23a8a131456004c0e086df1cfe289424d84eb0fa20dcc87e8301183e00dc54780a8802711d451580130ac2276a0a8c4b902b102460af803700aa21dc509809106720d2c1a88ea71396267c51982eb160626d446d89fd022603d45ae80470e361c743b087271a4634cc0a840919426024446d8a3302be00dc0d28fcb160626d2048ca13029a015443b835f13fa011c0be809113da118446d8a1d01ea04548828b7c8123011c02a809110ed05f64fe804700aa053404c887706be072437585d5144a04dc48e809f01422614503817d07fe000c648415f829a015443b835f039206b487e899f13fa284c1a5804701f2057c395870d039a27b4048c09111b5073602a887707fe3e14503409181ea02420d2c99f01e605340d240a992b226d202ac055018a276a02aca1304f60154515836d006e02a423a8a33039a267c40989fc839b07344da805514560db4054847514660d8c840827b036a0e244e58f330cda289462689fc87130154515836d006e)))) (q (q (ReplayFast.packedGroup 6 0x5b41db86db004a1d2c80b82ad09c60b5c13740678d0a006a02bd0170d290146033840513c601cc0338ea7060a0c0400c8051119e1ecc53e8a49112a06cc414870b0e3e20ec4fa4051919a0064434807300ce3a9c18282eb049e10141638161036620cc418803712f2014402b805b011e1c1c3cf8f351ec20f1c036408f8116096a036c3591d161ef45b38559007e07d47f087470846036437b4051836602fc38587070e3e3a2c3cf8f2100a1019e03689d100ce0bac78a808f003221a448f815113d5023e03382eb003227c40478e330c2e17043a7824f03de4522047c7df123e0bac27b8477204a26f41b986950b820ce4047818f03220264398408f8dd20bac8128f43049e076c5418a3b13d6255c20a816880cf01b44e88119011e006478a806708e6116c374824f0b7a139418c89d720d9019e78a80670dd24584238819b0a4a06c41a6833313e20edc4de41b18dd2458416385a91ba6093c2e08dd10a3206c424386ed04a506c66e887411ae5066e5fe8c1b0452307c5f54119811e0c1478a408f80e6023c18280250dd207b412785bd08360e0c18e8434811f27ac48f825d010e06c4039808f1202332c3e9870d1e9e093c471408f806e2e743e9870d1e9e093c4bc407393a201b608c89eb06c60064160835b03be0bac202808f00e60b7c0cd870d0ef60d940368257060600da0cdc289123d01ce047840506c60064160835b03be0bac0cd86170606247c03983650efa1c3c12882890f65094644f829e80e701cc2a0419b8582247c0ef82eb080a023c0cd82c107d609420cdc0190f66066c539425183be0d8c047801905820d6c1758251214e09ca128d0ff1f0d023e1b1801905820d6c0ef8859112a023c128889b0da23d4c79b889884a3211c17583630c2e0c0c43e834106ca1df439685bd05620dec3308889113212ac3cd408f912a211c42c86e7113a1fdc260877d011e1cb444c82510c2e0c0c43e879b111216f4735425190b22274423825111350b0608c89eb03be0bac202847504ba0b7c4f88f6d0582097216fc0190f6629cc6348a7e84bb006443441df8232006412e89eb10d2006436883630c4a3e8c1608f0f0f661b441b186251f46022c0ef42c1880a02844f1429f905229ca144c18513c5097601b825d0b821b8487f864a84bb0d8c30b8fa30c4211bc1de41198ac209741b182eb1f4604642e0861720f21d3c2a08f0c84bb0d8c12e8fa30ac109764f884e706c6185c2b082eb0d7e17041c58f0d08d60cc457a89bc84b7058405e42519fb2225a126c475002a11ca116cc3118e6049c5e742279f7200ac34a41af80321072047c1af226e023c1a483e10799083e00c841684030b0416241559a6e05543428c3e82ab020c10e801907661ec487f8d3d02aa13cc0ab841d0d5a000c2e18d35128e0e142244155810634e40bc8155090507460e880831bb6307c1a141d198fa1a146e841c78be63e520dac2fb0aae1c5c20d419b8d0e29f20c3cf9503a106160448f84830306bc7d54161813e028451c412d94c22522090c51d1621043e2408361046e0a7c1448d1881f714e48c040d18c6a18f4295859309be06848988514819f33ac6f2843b1bbd033600c825c818b11d43234099803219dc04c40b790022e02056c4af116d025e11680fa80f718a401b4019819a307c00c806b8766094a020c615012d006687f80410002004c0c9806b015a03346b68019018a0bac05b804700f637ec86090b0816f27ec86f89d2815b0104062819321fe0c4c860825080d70064239804100d60c0c087407b8026161424b8a7513bd01ae02090ff218208743428ba50326006410380ad07da03140678309003e0bac00c80b700d6360c1cd816101a201ea087c041043a031400c82070002034412a90a119ba06042b786070242043c03f839e824304b41ba4041819e006c00c804108d501ae54085f1059e19042344041a1fe087400c820703260004090824d19ba0f0c239806b0d3e089c5b086c3008229ac1f2879d0f321dfc3e984e911b2276451781b5041d048609090ff03260064000847306fe0df43c482df000a001c2838509042a08040874121a1fe087400c8207015a064c72681211f9e03b42ee847308661e241fe84890991006600c849e8157154401b40519e6a15645b3401d96aa12141ea8df100f201140068011030900660e380cf019a02ac20682fd0032096c203818700a2006c27984f9003a11bc24887d721fe2e9486081590fcd014617e8019038e02ac206825b080e0c446dc84f9003a11bc028812105d2066a17ec0cd14ba1b8c00c80ab019a071c20684f308c6150c0c38ba5218243fc001815905a637d20cdc40d04b60c2c17e40198032103487f4019819a090c206819b003213cc5d287b1065a00841bf837d030e002428584310e750cb600c80cd019e08743d8840d174a090c0cd825b05fa07b45408fa285fb103412d82fc8617259c1894019819e10340cd825b003636448c090c100310bf600c831285d313e43218bd7003a0c4423782af0c42014417442f588a60112177c3ad21810b460348fbc806b00d417a415382a612b20fdc2d106de0dc40fd417582ea0b8a172cd4d1ace0f8462342b3848615a2155c57d0b3d058e0848162855316441c7417f821205fa153c451021109ee60b8bdc84e706f48c842718132029a10dc21b07f1) (q (ReplayFast.packedGroup 6 0x2040c5818904e603a448288e5216a241a074c1ad01b2027407c85ef0bea02040c584990bbe03a448887b709d503a62f785f50102062446184990102163431288d9014206b408d40d98bde17d4040818b031209cc2c684990bee032431280d9115a095c47988e111d606b404f80e911e2046e3698653041229dc082d07d0f4a14643ad40e984ae131446788ef030a3a8459e40d98bee032448b85f7019204242f785f50102062c139809d01ea03a408c819d098a05b484e80d9078a13cc67840e9820a17dc2fa85ef010209cc04e80f5098a03a2082c5ef0bea02040c580130bee027424c85df133a06ac07a80f38da644e2074c99b132a056c4c940dd91f204b4467815b11f9003e074827916b2003c2bb40bd810217bc2fa818b04e60462040c6890b3a15141de85f7019202f408486d90d12167400685f50a8a106c2f780dd06b6372c04087b5193e260408d40e3810e06da06ec29505260a046678715197902f62fb86890db204142a2859d036a0ef204ec0dd0bee027405e85450bea1b642ce841b01c6032419f82ed13ea04340958c6d1f8e02240bf88b681bb027436c80bd0b3a106c13285f7019213c41f440bd813a1b641d782650bde17d40c5801301ba03cc05e8a111e060c4a05ec0f301ba09942f785f50312062c009897f04e605d40e38a6d035a027c0c080bd123a1c1c09a81370f3e297c5378f01098a07720c0c26502ea071c0ec80f282eb03742fb80c902ea042415883f882eb03cc06e85ef0bea062c0098f17037a1df2079c0dd04ca17bc2fa818b002609cc06481d712a2258418181b90daa0dac7fd877d0f4e3c041f089f481bb17bc2fa818b002609cc0718265019203cc0eb895112c227d406e82f9116d03ce1a580e2813b09942fb80c90cc6198404e893d04b6290c52380f314ae0a1400986d503021df4396896f065e04d47fb89f481e709942fb809d148e032449e866314860cbc3308a5504b6128459a409d8cc609942fb80c9013a0cac4af409d84ca032404e80f30ee219840ba81c714e2254c4a881bd837a27d20bac09d0ed21dd40798fbb142103ce04e87690eea198c13285f701920a141a1822700260cac789409d8bea027432f86610cc61a2432a86b104ca17dc06486d903ee0834084822706560fe40798325062e0984142837b03e60ed40ba41f385c6190c27f818f03e60cb21bdc94311e90b8e08486b1021e19445d242858bea0dea132c00d023d07de33185f7019207dc113c109044d07de2fb80c909ce17d404e86610cc6195435886d9065607dc175878083ef04241fc80f3062e0c940fb893311e903ce47b80f3129907de13082851c9a0b8c132817503ee0ecc37f437b88160df2106ca7112ca0424106890886570cac1a0894c864b0c947d48962830324f40c08a4286db1acc1b64185835a0612030c56500c10a2e2ef828a85bb0b7461142ff85fe09421b9cc1f0f090db62bc839e86cb146c2a940b9836602e203ac40100e90d862a1800f0c750bce2e184da853f0bcc14f41f383e603320d8c58b03610c6e200818b07a60c6c56f435f80de0fe2194cb9d0fa2202c3b286cf05ee044c69183290a3e3fca1aecbb31ae90d262698a65099909368488348844f239c4af83f880a30144187401980320932068c019044d002e00580d084e30064138435b803211621acc0190a49044600c8110823f006408f415f8032057a095c0190255005600c801481bf006406f43538016124a030c00b00c10d3e00c8af2801f006400740818032020212cc01904b100ae00c802a8693002c3c6434380320d6a199c00b16b5025600c80948663002c23f432d80162baa18cc01915610c4e00c88a28617006427b414980320522029c00b00a50c2600c87508607006428642fd80161b7217dc00b072d0ba600c845685bf006429b42d780321eca160c0190f15024e00c80928563006436042ad8032181214fc00b06a50a6600c917c85130064831427380161682137c01917e10276005809c816b006405a425f8032214212dc0191105095e00c884084a30064435424980322182114c01910c5085600c8852842700644334211803222320fec01910c907d600c884283df006444541df803221b20edc0191091075e00c885a83ab006443741c78032223a0d8c0191141067600c88808323006443a416f803220fa0b6c01910fd05a600c884e82cf006443d4161803220f20a8c019114d04b600c88448233006420c40e58032229206cc0191109031e00c8872818b006442640bf9c121cf2047c3dd07c62efa033cc0100ce2f1460f822b17cd01ce15283f880db006412f40678d0a2ff2006cc1f049e019c0c9806d000201cc00d800d0c661d3c0ce82130e65003603680730036019c753800d07664092006c06d00e6006c1278ea700ce000436d8f9508da017c39980cb042a084c317800d0cc6075a039c90d0002094a036c067049e07541b7806d00021ccc87f87910816001c14c821080db00040ea873300da1b6c0e38eed04260c7c72b406d8b2a05ec12481fd1cad019e0008c1f1d22093c76583830e65015e3ab87328003140436d80570002405c5654025818e006a000c05702ce05b41aa80250b7a405c033805700021b6c1db824f0a6e307c0b7816d1d96197479c84010a7a04b406b80e50189019e12a859b00ce015c000906302de) (ReplayFast.packedGroup 6 0x400682af04b209d476d400180020c3a02cc059183e0d9c1294059801a307c028811907ee0fcc01f859300020164025806106ce2ec4065805e80c30dbc17a846c80b300340288193000a00fc2c9868b000217ec036800d02320fdc0d7803f08da0bec229805901321ad40e24051801a04643ed800507ee0aac003c00d07550016006868b0d1206540288353007e164c003802b08ea04641e88c1f00c20afc16c80050f21018658f816b0139001e028868b0d1206541a98059000e0ffc87f4007898a001c1ea4059801a0f3c08c4051a02e1a2c000803f030e15fc399404b801a01b201fc00d07ea37c42628118806b14ac01a8bec807700340d74027823200360628c1f04a6009c1d984730096003401d8c1f1f8e087406287b1003e13cc03a85c1010205e413f83b321fe19cc0288695004e011c172831106e60e44163826d06ba1cdc5d98e1f007e3732028c5c1007601d406285a9049e07ec02382e905ca2a240698c54809703143d884f302f200342e083b3043a00ec7e3802700a2011c1748a88804f01fc1d9802700fe012c02c8254809700ec31b82f30b7a081c12780c5183e0874399807713ed009e205800d018a2974202846306fe0df400180090a1610c403a80c5008e055c6f6400d80962484006806108ea101401d82eb0b5227cc1288a01014201ec013916d13a501ee00684050096248403081c3018a102c74f807b13c20bfc0ab824f0dfa307c167406188160b5a006c061001a0214500808913f600ec1758251006e051c4fa408980c2093c01d836f001a012c49080c5069a0cec4c98c1f0e6605cc37e89bf147e1332042c0610076012c49085a9004d01864e9803b05d6369a025c8cf009601844e9803b05d627d47be80c880c3012c0a6803b001a0c1c20183510696294a025c07f00c2012c0428c1f018a0f04053408587460034467840f007600340a685c1018a16a413f8c1f06021ccc141825105d2280402d835103990186467806113a600ec175814d068a0a643be870f029a00ec175825105d23f9c05c8e6280ff031452e407b85ae3a7c0cd4061809610044f9404b829a3a7c16b8c1f04e100ee0258075007601841ec85c300f6064c1d980ea80f700ec1de4061818a02f40478dc880b301d41d9821d19ba081a01dc0a500ea064c01d805921fe031440e864f00f5016601d819300ea43fc29781be80772e940c9805900ea031410e90ff218201fc29780811bd238146b58d0102ae101401d81270b32000c38080611bed01fe860821d174a016403a80c5008e01fc26b82e5024e055c202859907fa067c22f88cd00c30214239806116c901fe02c804721fe2e943348fc7018a430400f821d032601d42d4829b07221ce4378807f0e9a379c6f5815706fe18a41b28cdd000a00dc29a81011af101fe0c9821d21fe3f1c5d280c52182007c3348047053608ac7e38075018a01fc29a853318a60d1c643803702ae1b8466e850e80ff0e4439c86f1018a16a41b281210aaa05f464640599f8e01d406285a903262fdc04f8ba5011201fc87f90c1003e03041b28058818301d40628fc7174a0874044819317ee14cc5e3822b180d01fe03a8fc700fd027e03a8fc7076601fa044c0c501822fba03fc0c5011101d603a80c5050d01d671a8eaf002e19b403f84011d3e0bac00d840500e901fe09c824f00fe274c71a84051b4d01fe09c824f008e38d42008405189e38d42008c1f0b82011c74f80c5013e01fc71a857f0272408c20282cb06da0334045807513cd03361098a75032103260078a00814716c405140c5983e08f414840c197820f845f440bd8932023c1ee83df1b81027e540821d1e4901665ea805905b902760268332811330245e683e118350206297812905c20f7c6f940638112028444940618746000436c85c10446030200ac15905a633fc6fa843b1c05003e000800f0a4e14ec1d9873e801f003c00080150ff5003e00087eb001e403c650400f800213cc34a40018326003c00080630102000400785f700c644d47ef900910720e74030809d019218d4848826915ee05044cd899d122e128467b40818e2e3a92000c00100d9001e003879080c317d42fb81e28003018c2fa837d00c21e4400490490bde062c13183a70802102c1d180071dfa17dc0f38001001a406c007809d01921b6431286931ede0cc412686630cc21c5c1ed831b0a62296c175827b0ac60b8417281a710360a32031c5f52041003e2fb800f019204241af400f817a17d42f7808101b2027c2fb80c90212062c0c480cd0bea17bc13984c5213a027407b818b031217dc36c862503263a9c0e48643060a003c06f8cfb19f233c48498ccf19e6146410783770ae2331c0e785cb0746018a04fc0d90bde17d4040818b04e6126404e85f70192177c04f82b102c2097c1a08335025a07d40628169029203ca062c1db0bee03241588109098a3a9c4678639018a190c3ca409f81b217dc06481090bde17d40408273013a027c26288cf01d20d0407c808901ba3a9c321810d185d03a62f785f5031209cc35c8499013a17dc06488ab116a22ec73b8b3d078a22bc3d090b91936130c3e2820303d6140c7598133032e11e417384210c86116c45c409f8bde17d4040818b031209cc2c684990192189407488bd117e22ac45a81bb0da6082453b8627013e0412074c5ef0bea))) (q (q (ReplayFast.packedGroup 6 0x11cc1198057002209fc032807d003e017427984fb05823ac4156407d80ae0904036862514c61cd43d4820b14ca070c758807385fa11ba032c07d01fa387c39b90a302a9004602b806d0c4a002403285db02aa01cc3008011070e085c152850907020fe2039c00902aa18047de8073070d01960368625061a0234032846e811b01b4312830d005e0b54226407d805e26a46834065848609040178aa10df20c7427e806480a701b4312802f00963a9c238862f00fa00c4012876300a601240d185130382413c13e407d80da189402f844b01320bc203ad02900d901c60d880e480df00942b3406d8076012c033c003006d01562048206805f307c01780550e65016e145805b012e36a41128d7e80b70a2c63382a3184d015611f800680a70afc0878008805f405c017804b000e00c40128247048a0136024837106de0112017c04b005e0704830402f800e091402580251ce6142c2838a9503c200bc4138053009a01c404991510ce607c40e9404d904e07840038245048e39cc2838a95051e01341ba4053800e09141238e730a0e2a540f0802f104e0a3c16f87f503fe01360d48672808b035c0518008806300b47ff40258d0a006e00d813f20c1006e018801b004a07041aa4025804a00c60189060807309040034031847a02340e091651f7e1acc00380450602050c018824b009a042c01c4031806202c201cc677049600e429140459f7e1a9c60f80070d66459401681c100a60c7c05980090d760114013405380061b940298305060e07840c1805b03820234033828900a9019e0038e6704820574348405b80a60c1c0c181e100120c14372904f00aa001c1b78e670482057457b4055860e002418286e503260c8c1dd823880a71b9439e802480930a5c16280088083086c34b81e5071a175a015c6630dbe1a3c830802b1f71007e467801f002500fe36384c106a2041c3fc88231e21007e2c4801f11b2015c0b7803f011641844698041118212f46d9404191a605bc01f808b20c212ec6d9403f809600fc020805711bd011602b86008083007c46c403f803e00fc08b88d8807f00fc46b804111a100fe00f88d90dd6070401f86251d0a0bac1ff80851cba1fcc405831511a500fe01f803680831b1c2c48276807f007c025800311b1007e0b7808b000e139c013816f003e00f425a84af007e0004485403f816616942738074807b16242d9401f8b1205bc045816f003e12dc2dc401f815a16cc0b7400b8006015c30081628013002c02b89a3007a002c00f898f0006015c3008009134100f6005801f00aa263a010c60b1de9007e00580571346265c009800b0492015c0dc8363132617fc11a401d8ece18341ab8ef90f9e1f8c3e8880b0eca1c7c3e686d305ee348c0978d65044218b42e380d500b6153c07e87470e8a16fc3f0875901fe17b4135803d1c1d003616386250212032c18780448017004c725800b008e264a005c993133a16e412440098c4a19c40b140039d4e0024001915f00cd000e18283070dd6015c0018467001a0a9c0848193003e002c010800d060e000c1ff86eb0392119c153801d0306002403e402183063a4c1fd817b0e65002e0b28193060e0c9c359800b1941007e3a49181015d003600183ff00120c141838057001a134c20183372206109c71a8144801b307c0c9910f0006119c004808f060e072402b83a7001a33540108611085a35544b982a113250036182830705d6405c0208eef13f10026004819300060c1c0f0818308ce0c140e486eb0062405c33783b92302328435080950a7e0ae416440098006119c0048057060e44c40d0800307fe072437584ff183e002c03682430e65002600183ff03260c1418380210012072437584ff206e15cc08481650a0a307c05a82410e65002618381930006457c66a861308ce32848c083a7183e3f1c1ff81c90dd6015c00680d704720ae40cc819f0092002400880ed06920da4029400d8006119c0c9918100420e9c60f8fc7011e0ffc1d183070c4a0724375800d06c2150c1208f24801b007c0678d5500ae004c164806f1346302c2c28d0080073ce4054830700ce023c006883908c6430402b883920ba00fc74f81c90dd605e400183f507ee150c15b8c1f01ae0d62001c1f9043a0dfc001837d0136337400485090a1608640a5842d02a637b2006c3071d3e064c37584f32182307c87f837f0006003419e80090c7608e41ac87928137102400340958136413c091809480cf0b5c74f830700ae019c500834d132502964fa80571c8901f63ab82530eae001c02b82ef19ba01f44fa8a01006e17841c3407d88ce00fa02bcc1f08ea015c279835a80af015c41c804a80af053c34a40018096015c00080b880af456c36f81c1015614ec55480a500fa015c0b840b99ede42441eb86df038204c403e817681572ab40688eae814b1b7c1eb853b0c9902864f885870025027e0078a2e813b163c15440998156004a006c00d01f5023e00681108113003408f4013801a004a042c00d0ad90206006825880ff003411d407b801a0c6203cc00d14d501d6006830880db00342d34061801a054202cc00d14cd01460068970807f00341074017801a2aaa002c00d14d10006006803f000a0004262801700f2092c1d5404580de08da000c00d00da0034028811907ee0fcc002803f0b2601641b7804505b6) (ReplayFast.packedGroup 6 0x1fb43e787e30d8e001489785871ff23a8c72e8009016e15242ef81bf060e0c0460f8037001e094c01289a48017000c00b8a2f0016059c0098019007a280200cc16701162802005c017008e2802001c04b0022005c00f8013001600b400c80210006249450b811713ea283c88b87048007007c025800b160600b400c80170022008400e80030056126401140039d4e0bac0098003006e1b3410a8229022e18340638ef51a064392011c003006e3a9c60f8b0304fe004c36681b3084a0aec157819307fe01ec1d98d6119f637f4011839101e21cdc3aa83cb08fa207c41089590fda3f5c4d6401d983e2c0c0098003006e1b340b389b9126206cc08b8959003a2802010cc1f1606004c00180370d9a00842f08167137224c40d9811712b2029400eca290f46049400e40219606004c00180370d9a249450b89af022e0d5c3068a0f0cae10bc2c78704803300b4005804b0056000c0088017003e004c00c8021004e075450b83ff00720292013cc1f1606004c00180370d9a17844dc89590fe63f5c00e4021829a2c0c75382eb0026000c01b86cd00620084341908b01ea00cc4d2846109a628fc67d4021800600dc0108b0300260ffc013803980c6280a019c0130d9a422c07a903d136100c600986cd1372422c50b402d802e01e2005c0110096002c0018017102a15ec03c83b31bfd00ae008804b076620e2013c9f51f9626aa00ec3ff1415005e02586df002e456c0e08c1f000e000410f825304860904016802b202e011200bd0610186004200acc1f029a41840358010801f1a9400e400d8642009412940058096003400b84e708da003c00b84e7000213540138005011200940068001027600c418381090012005476481e90239005660f80148063001401380010dca3a140c681930f5a0c9c0188c1f009100c608480330401009e0c98005001e1b94012801709ce0034000802f0782190c3198e85031a063c8bb802709a20de40189173064e1acc01c8109053e0eb42a34039803e0ba4116403189a203843a480410566001a013c427220644041598138800b0014007801709ce00c2002c01709ce0034000846d1ad20224003803b000a352425887cf0fc6004c2c38ff922ae07bc59b894a800b001449880270672273a002c05100c20014259808706721172013c6d309663b3c781801f0f9e084407a85ea803306b40d5816e802f004c01c8017003200dc013809e8073189400b80190063003423640278b0e064401f89fa80330004033801f0356006400985870016008404385f90e0a0d442e6872f0121008636281d51f961a0c114847703f90066009801f0356019c0018057000e08cc00680010d9a059c0058a171442021c13f80f50c16045458186451372111c81e8043086e1c6c5be87610f7a0ce406d4017801a00041d180170006441401b8003124a015c0038233002622a4493800b126221c40108b030bc2161c403880f1232072c3b087ed1fc63f5c1c74017800224aa006c00108c2003449580130002003410a83a300021194230800d003e005c1ca83ed005e3f9485a87d30e1a248483083bf011616246458c5719522e6c05d401782be001c009892319de1f4c38687cd0f3e1f443ae8233088a00bc8ab8037042a24947f3891322a608ac6a58ba90ece00248958918801b007c230814908ca000400b8019006e009c4d783290019009e07a84b309da1f4438f80e70026038c1144019805e44ac2678008802f11842328a1101ea006401b8007005e0d2c004912b06a20ce455289b3022613d438d87210ec220441668261004e016400b82bd0cd63a4430e8352804f18347118a2f091a272200cc46108ca03d400c8001145a009c11b8e29006236dc0f68c6d00be021c749841100e1009e00083f9183e00c4714826718b60e1c20885e1145d00662308465005e0bac3178aa68003307c342873300721a143998011003243640e08001009a17f4013806f0f5d009e34281c10e66006486c8011009a00042fe813d005e0ad403482bb0d6a462405f8ea705860204013404d8d0a1ccc0038243009a1a1400c83c121b20704017810305de0a7480f81c107821a1400c82ef005e040c14e8733000e090c23082fd00ee009a026c06f0099006634280190e66001c12081c10012090c0298371063e000482e82d10571014e34280190e66001c12081c1005e017c753912d01961be423640198d0a00240e08f9303c6434c284850b00de25243d7861900b603ba008c011000d000600c800100ae001c2e780268077004401784091d5e173a00dc587069a0f22008c01100da189457e80531e72074460f843c8023004400d80a08023004400dc05700750046008801b001201b400986cd13e20d342f1805513c63f5c3f98d110fe1015612e802f0812080c4f0808b008e08c200dcd8700d90046025801b05d60c2c036862515fa00bc0088ea700a9006e025805d13e2006c12e806d0c4a2bf4009802f0022102460f8733119a278c04183f08037307c6e982530676006c4de405d80da18940258057162a307c0d240538c4a0262008cc1f048201b4312805300220dbc032805d08dd0196036862500221a14225807500ae01fc04282411d3e014c1b780a7046609fc032833b06a202641a789bd1d623bbc105807280bb00bc37c830e80231a142258e9f014e0904029806d0c4a)) (q (ReplayFast.packedGroup 3 0x17f40064009800e00440018001000a004c00b8e97002a24ac00586c70096007c86c819300123f7c1a685e701ee26cc3c1800f13922b9455a875f0cfd003e03780351bb9001e0018a110003002c00a800109622494009800b000200441d1804b003e001c86c8037173a1f443e9880b0fda00bc00285870c1e374c6be86a3013a19e46f18a4507620812003c0090016004400980051cf900060058015003e000c13780110746012c009800f042a0704000802f0b0e001c11980190012455c47d8d7d03be0e3c0fe80b31bc601bc23b822f00d20e5402740198026006c0ea400f803e012c008800304de002c0098ef90fa6) (ReplayFast.packedGroup 0 0x580030022012c00b801300023a5c0028007001200dc2f08dff0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23249 : (runProg 6 (evenMask 217) (s23249,get4 s23249 0) p23249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h44 h76 h84 h88 h94 h98 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23249 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R (R Z5284 u20 20) u84 84) u102 102),Z969,Z969⟩,⟨(R u104 Z2062 104),(R (R Z6837 u94 94) u118 118),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z3014 u106 106),(R Z7849 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z244,Z4818,Z244,Z244⟩,⟨Z1289,(R Z5773 u106 106),Z1289,Z1289⟩,⟨Z2327,(R Z6991 u94 94),Z2327,Z2327⟩,Z3200⟩,⟨⟨Z491,(R Z5019 u76 76),Z491,Z491⟩,⟨Z1421,(R Z6152 u44 44),Z1421,Z1421⟩,⟨(R u49 Z2509 49),(R Z7170 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R u15 Z728 15),(R (R Z5216 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6532 u94 94),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2756,(R Z7421 u118 118),Z2756,Z2756⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1084 22),(R (R Z5302 u20 20) u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2084,(R Z6881 u118 118),Z2084,Z2084⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z309 15),(R Z4872 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1306,(R Z5849 u106 106),Z1306,Z1306⟩,⟨Z2352,(R Z7030 u44 44),Z2352,Z2352⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R Z6215 u44 44),Z1493,Z1493⟩,⟨(R u49 Z2548 49),(R Z7222 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3437⟩,⟨⟨(R u79 Z752 79),(R (R Z5233 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1817 u97 97),(R Z6667 u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2849 127),(R Z7573 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4737 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),(R Z5523 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2159 u44 44),Z6908,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3112⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4920 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1336 u94 94),(R Z6023 u118 118),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2368,Z7050,Z2368,Z2368⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z648 79),Z5116,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,(R Z6276 u44 44),Z1512,Z1512⟩,⟨(R u113 Z2634 113),(R Z7260 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3498⟩,⟨⟨(R u79 Z787 79),(R (R Z5250 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1862 104),Z6714,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7665 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3724⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4770 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1235,Z5662,Z1235,Z1235⟩,⟨Z2273,Z6942,Z2273,Z2273⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z440 65),(R Z4952 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z6090,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7123 u44 44) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨Z697,(R Z5165 u106 106),Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6464,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R (R Z7285 u44 44) u118 118),Z2684,Z2684⟩,Z3572⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5268 u20 20) u84 84) u102 102),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1934,Z6747,Z1934,Z1934⟩,⟨Z2977,(R Z7788 u44 44),Z2977,Z2977⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1032 22),(R (R Z5290 u20 20) u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u104 Z2066 104),(R Z6858 u44 44),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3018⟩,⟨⟨Z262,Z4839,Z262,Z262⟩,⟨Z1294,(R Z5791 u102 102),Z1294,Z1294⟩,⟨Z2339,Z7006,Z2339,Z2339⟩,Z3209⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5038 u76 76) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6168,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),(R Z7186 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3393⟩,⟨⟨(R u15 Z738 15),(R (R Z5221 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1770,(R Z6583 u44 44),Z1770,Z1770⟩,⟨(R u22 Z2769 22),(R (R Z7439 u44 44) u94 94),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1094 22),(R (R Z5306 u20 20) u84 84),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2108,Z6889,Z2108,Z2108⟩,Z3086⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1314,Z5868,Z1314,Z1314⟩,⟨Z2356,(R Z7034 u118 118),Z2356,Z2356⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z587 u44 44),(R (R Z5068 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1497 u94 94),Z6223,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2571 113),Z7226,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3454⟩,⟨⟨(R u79 Z757 79),(R (R Z5237 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u98 Z1846 98),(R Z6680 u44 44),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2859,(R (R Z7586 u94 94) u118 118),Z2859,Z2859⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4743 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,(R Z5542 u102 102),Z1171,Z1171⟩,⟨(R Z2214 u44 44),Z6914,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3118⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1343,Z6036,Z1343,Z1343⟩,⟨Z2384,(R Z7080 u118 118),Z2384,Z2384⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z659 79),(R Z5129 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z6292,Z1516,Z1516⟩,⟨Z2647,Z7264,Z2647,Z2647⟩,Z3506⟩,⟨⟨(R u79 Z794 79),(R (R Z5254 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1879,Z6723,Z1879,Z1879⟩,⟨(R u49 Z2930 49),(R Z7683 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4774 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1259,Z5706,Z1259,Z1259⟩,⟨(R Z2289 u106 106),(R Z6966 u44 44),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4970 u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z6103,Z1393,Z1393⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7127 u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3299 127)⟩,⟨⟨Z708,(R Z5177 u106 106),Z708,Z708⟩,⟨Z1629,Z6478,Z1629,Z1629⟩,⟨(R Z2696 u84 84),Z7289,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3589⟩,⟨⟨(R Z915 u86 86),(R (R Z5272 u20 20) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1948 u40 40),Z6756,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2986,(R Z7794 u118 118),Z2986,Z2986⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5294 u20 20) u84 84) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2076 104),Z6870,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z3045 127)⟩,⟨⟨Z284,Z4855,Z284,Z284⟩,⟨Z1298,(R (R Z5800 u102 102) u106 106),Z1298,Z1298⟩,⟨Z2343,(R Z7022 u44 44),Z2343,Z2343⟩,(R Z3226 u94 94)⟩,⟨⟨Z512,(R Z5051 u76 76),Z512,Z512⟩,⟨(R (R Z1445 u76 76) u84 84),Z6184,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),Z7193,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3399⟩,⟨⟨(R u79 Z744 79),(R (R Z5225 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,(R Z6596 u118 118),Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R Z7459 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4213 u20 20) u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5310 u20 20) u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6897,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3099⟩,⟨⟨(R u79 Z343 79),(R Z4910 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1322,Z5956,Z1322,Z1322⟩,⟨Z2360,Z7040,Z2360,Z2360⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z591 u44 44),(R (R Z5072 u20 20) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1504,Z6231,Z1504,Z1504⟩,⟨Z2594,Z7237,Z2594,Z2594⟩,Z3460⟩,⟨⟨(R u15 Z762 15),(R (R Z5241 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1851 104),(R Z6686 u44 44),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7628 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4748 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),(R (R Z5552 u102 102) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,(R Z6921 u94 94),Z2224,Z2224⟩,Z3122⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1369,Z6067,Z1369,Z1369⟩,⟨(R Z2397 u106 106),Z7104,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3271 63)⟩,⟨⟨Z682,(R Z5141 u106 106),Z682,Z682⟩,⟨(R u22 Z1520 22),(R Z6408 u94 94),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2664,(R Z7270 u118 118),Z2664,Z2664⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5258 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1913,Z6728,Z1913,Z1913⟩,⟨(R u113 Z2946 113),(R (R Z7724 u44 44) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4778 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1267,(R Z5734 u106 106),Z1267,Z1267⟩,⟨(R Z2293 u76 76),(R Z6977 u44 44),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3177⟩,⟨⟨Z463,(R Z4975 u76 76),Z463,Z463⟩,⟨Z1398,Z6124,Z1398,Z1398⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7147 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3320⟩,⟨⟨(R Z718 u94 94),Z5191,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1650 88),Z6492,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2706 49),(R Z7338 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3595⟩,⟨⟨Z960,(R (R Z5276 u20 20) u84 84),Z960,Z960⟩,⟨(R Z2002 u40 40),Z6763,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2995,(R Z7811 u44 44),Z2995,Z2995⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,(R (R Z5298 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6875 u44 44),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4863,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1302,(R Z5810 u102 102),Z1302,Z1302⟩,⟨Z2348,Z7026,Z2348,Z2348⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5060 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z6200,Z1471,Z1471⟩,⟨(R u49 Z2542 49),Z7215,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3420⟩,⟨⟨(R u79 Z748 79),(R (R Z5229 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1812 u97 97),Z6628,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z2840 127),(R Z7484 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4561 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),Z5465,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2143,Z6902,Z2143,Z2143⟩,Z3108⟩,⟨⟨(R Z375 u40 40),(R Z4915 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1329,Z5996,Z1329,Z1329⟩,⟨Z2364,Z7045,Z2364,Z2364⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z634 15),Z5105,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1508 22),(R Z6250 u94 94),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2621 113),(R Z7244 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3489⟩,⟨⟨(R u15 Z766 15),(R (R Z5246 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u98 Z1858 98),(R Z6703 u118 118),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u104 Z2891 104),(R Z7642 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3710⟩⟩,⟨⟨⟨Z150,Z4758,Z150,Z150⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5569 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2237,Z6934,Z2237,Z2237⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1376,(R Z6082 u44 44),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7116 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨Z693,Z5156,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6436,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2672 u20 20),Z7280,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3559⟩,⟨⟨Z864,(R (R Z5264 u20 20) u84 84),Z864,Z864⟩,⟨(R (R Z1922 u97 97) u102 102),Z6735,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z7728 u94 94) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4782 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,(R Z5757 u102 102),Z1285,Z1285⟩,⟨Z2317,(R (R Z6987 u44 44) u94 94),Z2317,Z2317⟩,Z3196⟩,⟨⟨Z478,(R Z5004 u76 76),Z478,Z478⟩,⟨Z1406,Z6147,Z1406,Z1406⟩,⟨(R u104 Z2497 104),(R Z7164 u44 44),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3326⟩,⟨⟨(R Z722 u94 94),(R (R Z5212 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6516 u44 44) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7368 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3616⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5280 u20 20) u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2009 104),(R Z6824 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3006,(R Z7842 u118 118),Z3006,Z3006⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1023,Z1023⟩,⟨(R u104 Z2063 104),(R Z6838 u94 94),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3015 u106 106),(R Z7851 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z247,(R Z4819 u106 106),Z247,Z247⟩,⟨Z1290,Z5781,Z1290,Z1290⟩,⟨Z2329,Z7001,Z2329,Z2329⟩,Z3201⟩,⟨⟨Z502,(R (R (R Z5022 u76 76) u102 102) u106 106),Z502,Z502⟩,⟨Z1424,Z6156,Z1424,Z1424⟩,⟨(R u49 Z2515 49),Z7171,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨(R u15 Z731 15),(R (R Z5218 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z6572,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2761,(R Z7423 u94 94),Z2761,Z2761⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1085 22),(R (R Z5303 u20 20) u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2104,(R Z6883 u118 118),Z2104,Z2104⟩,Z3068⟩,⟨⟨(R u15 Z314 15),(R Z4885 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1307,(R Z5851 u106 106),Z1307,Z1307⟩,⟨Z2353,Z7031,Z2353,Z2353⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z562 u76 76),(R (R Z5065 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1494 u94 94),(R Z6216 u44 44),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2550 49),Z7223,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3439⟩,⟨⟨(R u79 Z753 79),(R (R Z5234 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,Z6672,Z1818,Z1818⟩,⟨(R u127 Z2850 127),(R (R Z7583 u44 44) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4739 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),(R Z5525 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2162 u34 34) u44 44),Z6911,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,Z3113⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1339 u94 94),Z6031,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2369,(R Z7051 u118 118),Z2369,Z2369⟩,Z3264⟩,⟨⟨(R u79 Z656 79),(R Z5120 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,Z6280,Z1513,Z1513⟩,⟨(R u113 Z2635 113),Z7261,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3500⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z6716,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7679 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4771 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1236,Z5671,Z1236,Z1236⟩,⟨Z2274,(R Z6944 u118 118),Z2274,Z2274⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z441 65),(R Z4956 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z6091,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7124 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨Z702,(R Z5173 u106 106),Z702,Z702⟩,⟨Z1606,Z6472,Z1606,Z1606⟩,⟨Z2687,(R Z7286 u44 44),Z2687,Z2687⟩,Z3574⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z5269 u20 20) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1944,Z6749,Z1944,Z1944⟩,⟨Z2978,(R (R Z7789 u44 44) u118 118),Z2978,Z2978⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z5291 u20 20) u84 84),Z1063,Z1063⟩,⟨(R u104 Z2073 104),Z6860,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u22 Z263 22),Z4841,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1295,(R (R Z5797 u102 102) u106 106),Z1295,Z1295⟩,⟨Z2340,(R Z7007 u118 118),Z2340,Z2340⟩,Z3215⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5041 u76 76) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1442 u84 84),Z6170,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2527 113),Z7187,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3394⟩,⟨⟨(R u15 Z741 15),(R (R Z5222 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1773,(R Z6584 u44 44),Z1773,Z1773⟩,⟨(R u22 Z2773 22),(R Z7440 u94 94),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3651⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3882,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u22 Z1095 22),(R (R Z5307 u20 20) u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2128,(R Z6890 u94 94),Z2128,Z2128⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z334 79),(R Z4906 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1316,Z5870,Z1316,Z1316⟩,⟨Z2357,Z7035,Z2357,Z2357⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z588 u44 44),(R (R Z5069 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,(R Z6225 u118 118),Z1501,Z1501⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z7227 u94 94),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3455⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5238 u20 20) u84 84) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u98 Z1848 98),(R (R Z6682 u44 44) u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2860,(R Z7587 u94 94),Z2860,Z2860⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4744 u76 76) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z5546,Z1181,Z1181⟩,⟨Z2217,(R Z6915 u118 118),Z2217,Z2217⟩,Z3119⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1363,Z6040,Z1363,Z1363⟩,⟨Z2390,(R Z7096 u94 94),Z2390,Z2390⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z660 79),Z5130,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1517 22),(R Z6332 u44 44),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2652,(R Z7267 u44 44),Z2652,Z2652⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5255 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1880,Z6725,Z1880,Z1880⟩,⟨(R u49 Z2932 49),(R Z7687 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4775 u20 20) u84 84) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1260,Z5716,Z1260,Z1260⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6969 u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z450 65),(R Z4971 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z6104,Z1394,Z1394⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7140 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3300 127)⟩,⟨⟨Z710,Z5183,Z710,Z710⟩,⟨(R Z1630 u24 24),Z6480,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2698 u84 84),(R Z7290 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3591⟩,⟨⟨Z917,(R (R Z5273 u20 20) u84 84),Z917,Z917⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z6759 u44 44),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨Z2989,(R Z7796 u118 118),Z2989,Z2989⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6872 u118 118),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z294 u86 86),Z4858,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1299,(R (R Z5801 u102 102) u106 106),Z1299,Z1299⟩,⟨Z2344,Z7023,Z2344,Z2344⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R u15 Z518 15),(R Z5053 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6188,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),(R Z7197 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3412⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5226 u20 20) u84 84) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,Z6600,Z1791,Z1791⟩,⟨(R u63 Z2826 63),Z7476,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4215 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z5311 u20 20) u84 84),Z1129,Z1129⟩,⟨(R (R Z2134 u97 97) u106 106),Z6898,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3100⟩,⟨⟨(R u79 Z346 79),(R (R Z4912 u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1323,Z5963,Z1323,Z1323⟩,⟨Z2361,Z7041,Z2361,Z2361⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,Z5102,Z618,Z618⟩,⟨(R u22 Z1505 22),Z6232,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2597 49),(R Z7239 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩,⟨⟨(R u15 Z763 15),(R (R Z5243 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u98 Z1855 98) 104),(R Z6688 u44 44),(R u104 (R u98 Z1855 98) 104),(R u104 (R u98 Z1855 98) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7631,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3704⟩⟩,⟨⟨⟨Z139,(R (R Z4751 u20 20) u84 84),Z139,Z139⟩,⟨(R u88 Z1228 88),(R Z5558 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2225,Z6923,Z2225,Z2225⟩,Z3123⟩,⟨⟨Z406,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z406,Z406⟩,⟨Z1370,Z6068,Z1370,Z1370⟩,⟨(R (R Z2399 u102 102) u106 106),Z7106,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u63 Z3272 63)⟩,⟨⟨Z688,Z5143,Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6416,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2669 u20 20),Z7271,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5259 u20 20) u84 84) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6729 u118 118),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2947 113),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4779 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1268,(R Z5753 u102 102),Z1268,Z1268⟩,⟨(R (R Z2294 u76 76) u106 106),Z6978,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3182⟩,⟨⟨Z471,(R Z4976 u76 76),Z471,Z471⟩,⟨Z1400,(R Z6128 u94 94),Z1400,Z1400⟩,⟨(R u104 Z2491 104),(R Z7158 u44 44),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3323⟩,⟨⟨Z719,Z5192,Z719,Z719⟩,⟨(R Z1655 u94 94),(R Z6500 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2707 49),(R (R Z7348 u44 44) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩,⟨⟨Z961,(R (R (R Z5277 u20 20) u84 84) u102 102),Z961,Z961⟩,⟨(R u104 Z2004 104),(R Z6782 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2998,(R Z7815 u118 118),Z2998,Z2998⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1081 22),(R (R Z5299 u20 20) u84 84),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2081 104),(R (R Z6876 u44 44) u118 118),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u127 Z3057 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4866,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1303,(R Z5813 u102 102),Z1303,Z1303⟩,⟨Z2349,(R Z7027 u44 44),Z2349,Z2349⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5061 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z6203,Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z7216 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3432⟩,⟨⟨(R u79 Z749 79),(R (R Z5230 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1813 u97 97),(R Z6654 u44 44),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z2841 127),(R Z7486 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4593 u102 102) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),Z5471,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2146,Z6904,Z2146,Z2146⟩,Z3109⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4916 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1330,Z6007,Z1330,Z1330⟩,⟨Z2365,Z7047,Z2365,Z2365⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z645 79),(R Z5106 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1509 22),(R Z6252 u94 94),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2624 113),(R Z7245 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3493⟩,⟨⟨(R u15 Z767 15),(R (R Z5247 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u98 Z1859 98),(R Z6711 u118 118),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u88 Z2892 88),(R Z7655 u44 44),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3715⟩⟩,⟨⟨⟨Z152,(R Z4761 u106 106),Z152,Z152⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5652,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2238,(R Z6935 u94 94),Z2238,Z2238⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1377,(R Z6083 u44 44),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7117,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨Z694,(R (R Z5158 u102 102) u106 106),Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6448,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2673 u20 20),(R Z7281 u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3560⟩,⟨⟨(R u22 Z881 22),(R (R Z5265 u20 20) u84 84),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z1923 u97 97),Z6742,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2956 113),(R (R Z7730 u94 94) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4783 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,(R Z5758 u102 102),Z1286,Z1286⟩,⟨Z2318,(R Z6988 u94 94),Z2318,Z2318⟩,Z3197⟩,⟨⟨Z480,(R (R Z5005 u76 76) u106 106),Z480,Z480⟩,⟨Z1407,Z6148,Z1407,Z1407⟩,⟨(R u104 Z2498 104),(R (R Z7165 u44 44) u118 118),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3327⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5213 u20 20) u84 84) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u98 Z1754 98),(R Z6520 u94 94),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2744 113),(R Z7386 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3617⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5281 u20 20) u84 84) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2013 104),(R Z6833 u94 94),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3009,(R (R Z7844 u44 44) u118 118),Z3009,Z3009⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1025 22),(R (R Z5286 u20 20) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2064 104),Z6852,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z3016 u106 106),(R Z7852 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z256,Z4821,Z256,Z256⟩,⟨Z1291,Z5787,Z1291,Z1291⟩,⟨Z2330,(R Z7004 u44 44),Z2330,Z2330⟩,Z3202⟩,⟨⟨(R Z506 u76 76),(R Z5032 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1427,(R Z6163 u118 118),Z1427,Z1427⟩,⟨(R u49 Z2524 49),(R Z7172 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩,⟨⟨(R u15 Z732 15),(R (R Z5219 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),Z6579,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,⟨Z2767,(R Z7429 u44 44),Z2767,Z2767⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1086 22),(R (R Z5304 u20 20) u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2105,Z6884,Z2105,Z2105⟩,Z3071⟩,⟨⟨(R u15 Z320 15),Z4900,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,(R Z5852 u106 106),Z1308,Z1308⟩,⟨Z2354,(R Z7032 u118 118),Z2354,Z2354⟩,(R u63 Z3247 63)⟩,⟨⟨Z567,(R (R (R Z5066 u20 20) u84 84) u106 106),Z567,Z567⟩,⟨(R Z1495 u94 94),Z6219,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2569 113),Z7224,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3451⟩,⟨⟨(R u79 Z754 79),(R (R Z5235 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,(R Z6676 u44 44),Z1828,Z1828⟩,⟨(R u127 Z2852 127),(R Z7584 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4740 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),Z5532,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R Z6912 u44 44),Z2189,Z2189⟩,Z3116⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1340 u94 94),Z6032,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2377,Z7052,Z2377,Z2377⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z657 79),Z5127,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1514 22),(R Z6286 u118 118),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2636 113),Z7262,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3503⟩,⟨⟨(R u79 Z792 79),(R (R Z5252 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1873,(R Z6720 u94 94),Z1873,Z1873⟩,⟨(R u49 Z2920 49),(R (R Z7680 u44 44) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4772 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1241,(R Z5679 u102 102),Z1241,Z1241⟩,⟨Z2276,Z6945,Z2276,Z2276⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z446 65),(R Z4958 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z6096 u118 118),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7125 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨Z704,(R Z5174 u106 106),Z704,Z704⟩,⟨(R Z1627 u24 24),(R Z6474 u44 44),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2690,Z7287,Z2690,Z2690⟩,Z3575⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5270 u20 20) u84 84) u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1945 u34 34) u40 40),Z6751,(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨Z2981,(R Z7790 u44 44),Z2981,Z2981⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1064,Z1064⟩,⟨(R u104 Z2074 104),(R Z6861 u118 118),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u22 Z267 22),Z4848,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1296,(R (R Z5798 u102 102) u106 106),Z1296,Z1296⟩,⟨Z2341,Z7008,Z2341,Z2341⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z510 u106 106),(R Z5047 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1443 u76 76),Z6172,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2529 113),Z7190,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3395⟩,⟨⟨(R u79 Z742 79),(R (R Z5223 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1774,Z6588,Z1774,Z1774⟩,⟨Z2806,(R (R Z7442 u94 94) u118 118),Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1096 22),(R (R Z5308 u20 20) u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6895,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z335 79),(R Z4907 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,Z5871,Z1317,Z1317⟩,⟨Z2358,(R Z7036 u118 118),Z2358,Z2358⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z589 u44 44),(R (R Z5070 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u22 Z1502 22),(R Z6227 u118 118),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2576 113),(R Z7233 u44 44),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3456⟩,⟨⟨(R u15 Z760 15),(R (R Z5239 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1849 104),(R (R Z6683 u44 44) u118 118),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2870,Z7604,Z2870,Z2870⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4746 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1216 88),Z5547,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2218,Z6916,Z2218,Z2218⟩,Z3120⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1364,Z6056,Z1364,Z1364⟩,⟨(R (R Z2395 u102 102) u106 106),Z7098,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u63 Z3269 63)⟩,⟨⟨Z671,(R Z5131 u106 106),Z671,Z671⟩,⟨(R u22 Z1518 22),Z6336,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2655,Z7268,Z2655,Z2655⟩,Z3534⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5256 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1894,(R Z6726 u44 44),Z1894,Z1894⟩,⟨(R u113 Z2940 113),(R Z7701 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4776 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1262,(R Z5725 u106 106),Z1262,Z1262⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6971 u94 94),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4972 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z6112,Z1395,Z1395⟩,⟨(R Z2477 u44 44),Z7141,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3317⟩,⟨⟨Z712,Z5186,Z712,Z712⟩,⟨(R Z1631 u24 24),Z6482,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2699 u84 84),Z7291,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3593⟩,⟨⟨(R Z940 u20 20),(R (R Z5274 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6761,Z1977,Z1977⟩,⟨Z2990,Z7804,Z2990,Z2990⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3866,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1072 u86 86),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6873,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z295 u102 102),(R Z4859 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1300,(R Z5802 u102 102),Z1300,Z1300⟩,⟨Z2345,Z7024,Z2345,Z2345⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R u15 Z519 15),(R (R Z5058 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R Z6192 u94 94),Z1447,Z1447⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7198,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3417⟩,⟨⟨(R u79 Z746 79),(R (R Z5227 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,(R Z6612 u44 44),Z1796,Z1796⟩,⟨(R u127 Z2834 127),(R Z7477 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3671⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4229 u20 20) u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1150 u24 24),(R (R Z5312 u20 20) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2135 u97 97),(R Z6899 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3101⟩,⟨⟨Z349,(R Z4913 u76 76),Z349,Z349⟩,⟨Z1324,Z5968,Z1324,Z1324⟩,⟨Z2362,(R Z7042 u94 94),Z2362,Z2362⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z621 15),Z5103,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,Z6244,Z1506,Z1506⟩,⟨(R u49 Z2598 49),(R Z7242 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3467⟩,⟨⟨(R u15 Z764 15),(R (R Z5244 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u98 Z1856 98) 104),(R Z6696 u118 118),(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7638 u44 44) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3706⟩⟩,⟨⟨⟨Z141,Z4754,Z141,Z141⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5567 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2235,Z6928,Z2235,Z2235⟩,Z3124⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,Z6072,Z1371,Z1371⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7107 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u63 Z3273 63)⟩,⟨⟨Z689,(R Z5148 u102 102),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6430 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u20 20),(R Z7278 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6730,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z7726 u44 44) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4780 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1282,(R (R Z5754 u102 102) u106 106),Z1282,Z1282⟩,⟨Z2295,(R Z6980 u118 118),Z2295,Z2295⟩,Z3194⟩,⟨⟨Z472,(R (R Z4984 u76 76) u106 106),Z472,Z472⟩,⟨Z1401,Z6136,Z1401,Z1401⟩,⟨Z2492,(R Z7161 u118 118),Z2492,Z2492⟩,Z3324⟩,⟨⟨(R Z720 u94 94),(R (R Z5208 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6514 u44 44) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7349 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3614⟩,⟨⟨Z962,(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),Z962,Z962⟩,⟨(R u104 Z2006 104),(R Z6791 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3002,(R Z7838 u118 118),Z3002,Z3002⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1082 22),(R (R Z5300 u20 20) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6879 u118 118),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u127 Z3061 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4867,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1304,(R Z5816 u102 102),Z1304,Z1304⟩,⟨Z2350,(R Z7028 u44 44),Z2350,Z2350⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5062 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z6211,Z1491,Z1491⟩,⟨(R u49 Z2545 49),Z7218,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3433⟩,⟨⟨(R u79 Z750 79),(R (R Z5231 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1814 u97 97),(R Z6656 u44 44),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2846 127),(R Z7488 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4733 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R Z5514 u106 106),Z1155,Z1155⟩,⟨Z2155,Z6905,Z2155,Z2155⟩,Z3110⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4917 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1334,(R Z6011 u44 44),Z1334,Z1334⟩,⟨Z2366,(R Z7048 u44 44),Z2366,Z2366⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z646 79),(R Z5108 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z6260,Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R (R Z7246 u94 94) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3495⟩,⟨⟨(R u15 Z768 15),(R (R Z5248 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u98 Z1860 98),(R Z6712 u118 118),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7656,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3716⟩⟩,⟨⟨⟨Z159,Z4764,Z159,Z159⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5653,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2240,Z6937,Z2240,Z2240⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z6084 u44 44),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7120 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨Z695,(R Z5160 u102 102),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6452 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,Z7282,Z2678,Z2678⟩,Z3566⟩,⟨⟨(R u22 Z882 22),(R (R Z5266 u20 20) u84 84),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1932,Z6744,Z1932,Z1932⟩,⟨(R u113 Z2958 113),(R (R Z7732 u94 94) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4816,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5759 u102 102),Z1287,Z1287⟩,⟨Z2319,(R Z6989 u94 94),Z2319,Z2319⟩,Z3198⟩,⟨⟨Z483,(R Z5007 u76 76),Z483,Z483⟩,⟨Z1410,(R Z6150 u44 44),Z1410,Z1410⟩,⟨Z2499,(R Z7166 u44 44),Z2499,Z2499⟩,Z3328⟩,⟨⟨(R u15 Z726 15),(R (R Z5214 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R Z6528 u94 94) u118 118),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,⟨(R u113 Z2745 113),(R (R Z7390 u44 44) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3618⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5282 u20 20) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,(R (R Z6834 u44 44) u94 94),Z2029,Z2029⟩,⟨(R Z3012 u106 106),(R (R Z7846 u44 44) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1031 22),(R (R Z5289 u20 20) u84 84),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u104 Z2065 104),(R Z6854 u118 118),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R Z3017 u106 106)⟩,⟨⟨(R u22 Z261 22),Z4838,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1293,Z5788,Z1293,Z1293⟩,⟨Z2338,Z7005,Z2338,Z2338⟩,Z3203⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5033 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1433,(R Z6164 u118 118),Z1433,Z1433⟩,⟨(R u113 Z2525 113),(R Z7177 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3392⟩,⟨⟨(R u15 Z735 15),(R (R Z5220 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,⟨(R u22 Z2768 22),(R Z7432 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1093 22),(R (R Z5305 u20 20) u84 84),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2107,Z6888,Z2107,Z2107⟩,Z3073⟩,⟨⟨(R u79 Z328 79),Z4902,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1311,Z5865,Z1311,Z1311⟩,⟨Z2355,Z7033,Z2355,Z2355⟩,(R u127 Z3248 127)⟩,⟨⟨Z579,(R (R Z5067 u20 20) u84 84),Z579,Z579⟩,⟨(R Z1496 u94 94),Z6222,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z7225 u118 118),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,Z3452⟩,⟨⟨(R u79 Z755 79),(R (R Z5236 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u98 Z1845 98) 104),(R Z6679 u44 44),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨Z2855,(R Z7585 u94 94),Z2855,Z2855⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4741 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R Z5535 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2212 u44 44),Z6913,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3117⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,Z6035,Z1341,Z1341⟩,⟨Z2378,(R Z7063 u44 44),Z2378,Z2378⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),Z5128,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1515 22),(R Z6288 u118 118),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2645,(R Z7263 u118 118),Z2645,Z2645⟩,Z3505⟩,⟨⟨(R u79 Z793 79),(R (R Z5253 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1875,Z6722,Z1875,Z1875⟩,⟨(R u49 Z2921 49),(R Z7681 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4773 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1242,Z5702,Z1242,Z1242⟩,⟨Z2285,(R Z6960 u94 94),Z2285,Z2285⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z447 65),(R Z4968 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z6100,Z1392,Z1392⟩,⟨Z2454,(R (R Z7126 u94 94) u118 118),Z2454,Z2454⟩,(R u127 Z3298 127)⟩,⟨⟨Z706,(R Z5175 u106 106),Z706,Z706⟩,⟨(R Z1628 u24 24),(R Z6476 u44 44),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2695 u84 84),(R Z7288 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3578⟩,⟨⟨(R Z914 u84 84),(R (R Z5271 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z6753 u94 94),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨Z2984,(R Z7792 u118 118),Z2984,Z2984⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1065,Z1065⟩,⟨(R u104 Z2075 104),(R Z6869 u44 44),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u63 Z3037 63)⟩,⟨⟨Z275,(R Z4852 u106 106),Z275,Z275⟩,⟨Z1297,(R (R Z5799 u102 102) u106 106),Z1297,Z1297⟩,⟨Z2342,Z7013,Z2342,Z2342⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5050 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6175,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),(R Z7191 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3397⟩,⟨⟨(R u79 Z743 79),(R (R Z5224 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,(R Z6595 u118 118),Z1788,Z1788⟩,⟨(R u63 Z2814 63),(R Z7443 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4198 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z5309 u20 20) u84 84),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6896 u44 44),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z340 79),(R Z4909 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,Z5955,Z1318,Z1318⟩,⟨Z2359,Z7038,Z2359,Z2359⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z590 u44 44),(R (R Z5071 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,(R Z6228 u118 118),Z1503,Z1503⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z7236 u118 118),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3458⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1850 104),(R (R Z6684 u44 44) u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2880 u40 40),(R (R Z7625 u44 44) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4747 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1217 88),Z5550,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2219,Z6917,Z2219,Z2219⟩,Z3121⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1366,(R Z6060 u94 94),Z1366,Z1366⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7102 u44 44),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u63 Z3270 63)⟩,⟨⟨Z676,Z5138,Z676,Z676⟩,⟨Z1519,Z6338,Z1519,Z1519⟩,⟨Z2658,Z7269,Z2658,Z2658⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5257 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6727,Z1911,Z1911⟩,⟨(R u113 Z2943 113),(R (R Z7718 u44 44) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,(R Z5733 u106 106),Z1264,Z1264⟩,⟨(R (R Z2292 u76 76) u106 106),Z6974,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3175⟩,⟨⟨Z459,(R Z4974 u76 76),Z459,Z459⟩,⟨Z1397,Z6122,Z1397,Z1397⟩,⟨(R Z2478 u40 40),Z7144,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3318⟩,⟨⟨Z715,Z5189,Z715,Z715⟩,⟨(R u88 Z1649 88),Z6490,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2700,(R Z7292 u118 118),Z2700,Z2700⟩,Z3594⟩,⟨⟨(R Z941 u20 20),(R (R Z5275 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u40 40),(R Z6762 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,(R Z7809 u44 44),Z2992,Z2992⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R Z1074 u86 86),(R (R (R Z5297 u20 20) u84 84) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6874 u44 44),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u127 Z3051 127)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4861 u106 106),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1301,(R Z5807 u102 102),Z1301,Z1301⟩,⟨Z2347,(R Z7025 u118 118),Z2347,Z2347⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨(R u15 Z531 15),(R (R Z5059 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z6199,Z1470,Z1470⟩,⟨Z2541,(R Z7200 u118 118),Z2541,Z2541⟩,Z3418⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,(R Z6624 u118 118),Z1799,Z1799⟩,⟨(R u127 Z2837 127),(R (R Z7481 u44 44) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3672⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4231 u20 20) u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1151 u24 24),Z5421,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2142,Z6901,Z2142,Z2142⟩,Z3107⟩,⟨⟨Z353,(R (R Z4914 u76 76) u106 106),Z353,Z353⟩,⟨Z1328,Z5982,Z1328,Z1328⟩,⟨Z2363,Z7044,Z2363,Z2363⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z622 15),Z5104,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,Z6248,Z1507,Z1507⟩,⟨(R u49 Z2610 49),(R (R Z7243 u44 44) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3488⟩,⟨⟨(R u15 Z765 15),(R (R Z5245 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z6700,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7641 u94 94) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3708⟩⟩,⟨⟨⟨Z146,Z4757,Z146,Z146⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5568 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2236,(R Z6930 u118 118),Z2236,Z2236⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1375,Z6079,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7113 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨Z690,Z5155,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6432 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u20 20),Z7279,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3555⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5262 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6731,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2953 113),(R Z7727 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4781 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R Z5756 u102 102),Z1283,Z1283⟩,⟨Z2300,(R Z6986 u94 94),Z2300,Z2300⟩,Z3195⟩,⟨⟨Z475,(R (R Z4995 u76 76) u106 106),Z475,Z475⟩,⟨Z1404,Z6140,Z1404,Z1404⟩,⟨(R u104 Z2494 104),(R Z7163 u44 44),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3325⟩,⟨⟨(R Z721 u94 94),(R (R Z5210 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6515 u44 44) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7351 u94 94) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3615⟩,⟨⟨Z963,(R (R (R Z5279 u20 20) u84 84) u102 102),Z963,Z963⟩,⟨(R u104 Z2007 104),Z6817,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3004,(R Z7840 u118 118),Z3004,Z3004⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1083 22),(R (R Z5301 u20 20) u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2083,Z6880,Z2083,Z2083⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4869 u102 102) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,(R Z5846 u106 106),Z1305,Z1305⟩,⟨Z2351,(R (R Z7029 u44 44) u118 118),Z2351,Z2351⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5063 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z6214 u44 44),Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z7219,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3434⟩,⟨⟨(R u79 Z751 79),(R (R Z5232 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1815 u97 97),Z6663,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2847 127),(R Z7567 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),Z5522,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z6906 u94 94),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,Z3111⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4918 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1335 u94 94),(R Z6012 u44 44),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2367,Z7049,Z2367,Z2367⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z647 79),Z5112,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1511 22),Z6272,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2633 113),(R Z7247 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3496⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5249 u20 20) u84 84) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1861 104),Z6713,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u88 Z2903 88),Z7663,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3719⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4767,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5656 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2241,(R Z6941 u44 44),Z2241,Z2241⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,Z6088,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7122 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨Z696,(R Z5164 u102 102),Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6460,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2681,(R Z7284 u44 44),Z2681,Z2681⟩,Z3570⟩,⟨⟨(R Z888 u20 20),(R (R Z5267 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1933,(R Z6746 u118 118),Z1933,Z1933⟩,⟨Z2965,(R Z7782 u44 44),Z2965,Z2965⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4817 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,(R Z5760 u102 102),Z1288,Z1288⟩,⟨Z2326,(R (R Z6990 u94 94) u118 118),Z2326,Z2326⟩,Z3199⟩,⟨⟨Z484,(R Z5008 u76 76),Z484,Z484⟩,⟨Z1413,(R Z6151 u44 44),Z1413,Z1413⟩,⟨Z2503,(R Z7168 u118 118),Z2503,Z2503⟩,Z3351⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R Z6531 u94 94),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,⟨(R Z2750 u118 118),(R Z7412 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3619⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5283 u20 20) u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2061 104),(R Z6835 u94 94),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3013,(R (R Z7848 u44 44) u118 118),Z3013,Z3013⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23249 ok23249)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s21608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 11544100996) (lf 16643981364) (lf 11544100996) (lf 11544100996)) (node (lf 44535523139655) (lf 111060070252556) (lf 44535523139655) (lf 44535523139655)) (lf 7718199347)) (node (node (lf 10403029131) (lf 117660831105076) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 9150593980134220103758) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269451923604) (lf 114361826410556) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 8389615675)) (node (node (lf 5570256915) (lf 92368640737296) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184553) (lf 14966636582) (lf 136902151184553) (lf 136902151184553)) (lf 1810589) (lf 8657969249)) (node (node (lf 12550627475) (lf 9150512887853136592924) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118368) (lf 909830485197799484) (lf 869299194305118368) (lf 869299194305118368)) (lf 13282196222757368004648) (lf 3375413))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1035927981531660455) (lf 105565599039546) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62128917192783) (lf 103364025614356) (lf 62128917192783) (lf 62128917192783)) (lf 139104933028083)) (node (node (lf 9887652997285959254020) (lf 981891933633462330) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133053122240658) (lf 1004384089891045384) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798002144061571222) (lf 120959567364166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020102025499227619420)) (node (node (lf 10537312403) (lf 9150449830861283524624) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 1004410480452206634) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 53332555735073) (lf 3195139)) (node (node (lf 103914386186381) (lf 131952670539816) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221259480481796) (lf 1004413780866187334) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1925323) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 15637749897) (lf 138551351017536) (lf 15637749897) (lf 15637749897)) (node (lf 12470512453668770955282) (lf 127554489745446) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16577650871)) (node (node (lf 5301985295) (lf 963883583041880142) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 765688908842614796) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 7305757431078695960632) (lf 51133398278219) (lf 51133398278219)) (lf 1056879)) (node (node (lf 12282159251) (lf 774704901304713244) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 14966898758) (lf 68723839311901) (lf 68723839311901)) (lf 942183) (lf 3457297)) (node (node (lf 1564833) (lf 136350985551916) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 1004421478253002834) (lf 50033081278475) (lf 50033081278475)) (lf 1957999) (lf 3260747))) (node (node (node (lf 13355901063) (lf 1008913529384468508) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 131955757547606) (lf 33538124898317) (lf 33538124898317)) (node (lf 14161584277) (lf 114361155321906) (lf 14161584277) (lf 14161584277)) (lf 141303956283625)) (node (node (lf 44532435656717) (lf 1117024662070427760) (lf 44532435656717) (lf 44532435656717)) (node (lf 66524279136309) (lf 9932890132) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846489067610) (lf 7748569367438147846212) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2056383)) (node (node (lf 14564139145) (lf 7084387479601361141788) (lf 14564139145) (lf 14564139145)) (node (lf 1135012671898730652) (lf 1004406082942500914) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7047274535) (lf 3522847)) (node (node (lf 4362346513) (lf 8265123225404600696878) (lf 4362346513) (lf 4362346513)) (node (lf 14027415693) (lf 111059801817096) (lf 14027415693) (lf 14027415693)) (lf 13577380161132323209296) (lf 3359067)))) (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 1409156) (lf 8265006136212335362102) (lf 1409156) (lf 1409156)) (node (lf 100949364644900102929465358) (lf 127552744914956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662515)) (node (node (lf 13624270987) (lf 878304194132918326) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 8855446081551400173658) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254355) (lf 127555966140476) (lf 65426915254355) (lf 65426915254355)) (lf 16980599027)) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1004413778718703654) (lf 1531963) (lf 1531963)) (lf 794719) (lf 17249050865)) (node (node (lf 14698373275) (lf 9150593952646429409308) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 891820491177246788) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136355549880550) (lf 3178809))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (node (lf 15101206735) (lf 127553281785876) (lf 15101206735) (lf 15101206735)) (lf 138555110105330)) (node (node (lf 95118293082253) (lf 1135014320964337722) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864371) (lf 1004403881100640264) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769431) (lf 127556905664586) (lf 66526963769431) (lf 66526963769431)) (lf 14020088513050675216444)) (node (node (lf 1220741) (lf 123154966773776) (lf 1220741) (lf 1220741)) (node (lf 35738222026781) (lf 1044940128319766570) (lf 35738222026781) (lf 35738222026781)) (lf 106390194929471084095537184) (lf 3326211)) (node (node (lf 8117414157133615939732) (lf 11543150636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834057990151) (lf 1004423676470984774) (lf 47834057990151) (lf 47834057990151)) (lf 15772246187) (lf 3227973))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 9298167925027583557696) (lf 32438747504683) (lf 32438747504683)) (node (lf 16309248211) (lf 7748569350945473429542) (lf 16309248211) (lf 16309248211)) (lf 70926621122665)) (node (node (lf 13892722831) (lf 1135020368882270286) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 801717705861644300) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 9002857885863061717048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007711)) (node (node (lf 14429905047) (lf 9297933718055750565916) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 13960208464) (lf 68723570745373) (lf 68723570745373)) (lf 1925351) (lf 3195157)) (node (node (lf 1564827) (lf 8855446056262632734764) (lf 1564827) (lf 1564827)) (node (lf 12175328513094792527882) (lf 1004423677678944344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7449960495) (lf 3490127))) (node (node (node (lf 9740061023700435124228) (lf 1008913530189774888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234445) (lf 131956025983066) (lf 11611234445) (lf 11611234445)) (node (lf 14832836757) (lf 107764488110136) (lf 14832836757) (lf 14832836757)) (lf 136905641238713)) (node (node (lf 10035389081661512712200) (lf 6420169578360718196752) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35737953542185) (lf 1004410478975811604) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890977949) (lf 8560235120479169036368) (lf 123709890977949) (lf 123709890977949)) (lf 1958111)) (node (node (lf 972878684649324680) (lf 105563585773596) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 516155) (lf 1004418177570586674) (lf 516155) (lf 516155)) (lf 15638257863) (lf 3326247)) (node (node (lf 10805813393) (lf 1080963973643681844) (lf 10805813393) (lf 10805813393)) (node (lf 1663117) (lf 127552476479496) (lf 1663117) (lf 1663117)) (lf 13577380161132323209296) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 8560117989505461846028) (lf 131405666967695) (lf 131405666967695)) (lf 9224480056519836713138)) (node (node (lf 7453250302387237781643) (lf 981891933365026870) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 9298240000213807661152) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151174) (lf 114362363281476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16846315739)) (node (node (lf 14161240211) (lf 1008885487811067920) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 1004423674323501094) (lf 103916399648939) (lf 103916399648939)) (lf 1843423) (lf 17249018081)) (node (node (lf 33537050976269) (lf 94569274638376) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 936856481008582724) (lf 680003) (lf 680003)) (lf 136355549880488) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 8265105217603160948794) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079633) (lf 7674737328758622568468) (lf 16175079633) (lf 16175079633)) (lf 16712130803)) (node (node (lf 11610988677) (lf 14362894422) (lf 11610988677) (lf 11610988677)) (node (lf 33538930286613) (lf 1004411577682149384) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930391) (lf 127557308317776) (lf 136904298930391) (lf 136904298930391)) (lf 139105067049149)) (node (node (lf 5838659603) (lf 8265069165716397735952) (lf 5838659603) (lf 5838659603)) (node (lf 33539064438813) (lf 12819300408) (lf 33539064438813) (lf 33539064438813)) (lf 141302345441489) (lf 3227913)) (node (node (lf 270351) (lf 8264979109117012951084) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 1004418179181199434) (lf 118211393151111) (lf 118211393151111)) (lf 2072811) (lf 3162439))) (node (node (node (lf 4765048839) (lf 878294296783290396) (lf 4765048839) (lf 4765048839)) (node (lf 96218878664843) (lf 117661569302606) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832836819) (lf 108863060230186) (lf 14832836819) (lf 14832836819)) (lf 70926621024345)) (node (node (lf 13892706439) (lf 1135024766928781398) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 882782499154460684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 7674755365147364638780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105595)) (node (node (lf 14563860617) (lf 837755296490618908) (lf 14563860617) (lf 14563860617)) (node (lf 103916399599773) (lf 14967046232) (lf 103916399599773) (lf 103916399599773)) (lf 1925315) (lf 3375389)) (node (node (lf 1826967) (lf 7084369475098456277038) (lf 1826967) (lf 1826967)) (node (lf 15772278987) (lf 6789032397843495747592) (lf 15772278987) (lf 15772278987)) (lf 16175194287) (lf 3277139))) (node (node (node (lf 11342520453) (lf 1080971124496269356) (lf 11342520453) (lf 11342520453)) (node (lf 11611234445) (lf 136354475212896) (lf 11611234445) (lf 11611234445)) (node (lf 16443482309) (lf 115461069619256) (lf 16443482309) (lf 16443482309)) (lf 9445854497302812360920)) (node (node (lf 936836693155233932) (lf 7084252365015470014480) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11511308765289750364200) (lf 936830092729516052) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 16980353243) (lf 2105473)) (node (node (lf 1946378251) (lf 117658213859356) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 1004406083345154104) (lf 1564859) (lf 1564859)) (lf 16577781959) (lf 3326251)) (node (node (lf 1581217) (lf 12885426228) (lf 1581217) (lf 1581217)) (node (lf 1810641) (lf 7674512144379207122956) (lf 1810641) (lf 1810641)) (lf 17248952553) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 9150566945342316298294) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297806) (lf 91269397528596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528306044981)) (node (node (lf 24740957921293) (lf 1135014320695902262) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213631667) (lf 122606687084582) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 134153572876356) (lf 119311441649815) (lf 119311441649815)) (lf 16846119099)) (node (node (lf 1243022086335799314) (lf 9150404794865009737744) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 7010609527555859234970) (lf 11409285162) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1843297) (lf 17248821441)) (node (node (lf 85835946946058649289785356) (lf 113260972589096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 990899676537126980) (lf 1728707) (lf 1728707)) (lf 7181262891) (lf 3408193))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 119859653066816) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033618214931) (lf 97867675353126) (lf 50033618214931) (lf 50033618214931)) (lf 16577880279)) (node (node (lf 3154255887) (lf 16107044931) (lf 3154255887) (lf 3154255887)) (node (lf 11363464596172608782356) (lf 1004421473286946824) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1843417) (lf 134154915053656) (lf 1843417) (lf 1843417)) (lf 16980549821)) (node (node (lf 1237139) (lf 9298275985030361579536) (lf 1237139) (lf 1237139)) (node (lf 35738221977629) (lf 13154902084) (lf 35738221977629) (lf 35738221977629)) (lf 9445746397716005126304) (lf 3244301)) (node (node (lf 86441664369572614215221262) (lf 113261241024556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 1099000918181838922) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980517037) (lf 3293511))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064430763) (lf 136353267253326) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14832787653) (lf 127554758180906) (lf 14832787653) (lf 14832787653)) (lf 136905775554793)) (node (node (lf 9346855575561) (lf 1135026965952036954) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 1044912086343999500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 8560262131081817030716) (lf 68725987057755) (lf 68725987057755)) (lf 2105535)) (node (node (lf 12416360585) (lf 1008892084880834588) (lf 12416360585) (lf 12416360585)) (node (lf 139101174472877) (lf 16376127604) (lf 139101174472877) (lf 139101174472877)) (lf 7047258181) (lf 3490077)) (node (node (lf 1318945) (lf 123156980039726) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 97865662087176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040911023) (lf 3490135))) (node (node (node (lf 2885787659) (lf 107214866432052) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (node (lf 1098999269854691524) (lf 134152767569976) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 9445854497302006923448)) (node (node (lf 3422724115) (lf 8855139796094808195088) (lf 3422724115) (lf 3422724115)) (node (lf 12416639145) (lf 1004423673115541524) (lf 12416639145) (lf 12416639145)) (lf 16980386013) (lf 8658067521)) (node (node (lf 10537361555) (lf 136349911810076) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 1044940129259290680) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1908841) (lf 3408175)) (node (node (lf 319523) (lf 14362001460) (lf 319523) (lf 319523)) (node (lf 1613965) (lf 101164465455116) (lf 1613965) (lf 1613965)) (lf 1990771) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 1409192) (lf 16912449588) (lf 1409192) (lf 1409192)) (node (lf 61028331806791) (lf 114358605185036) (lf 61028331806791) (lf 61028331806791)) (lf 16577896691)) (node (node (lf 11476770955) (lf 123158389325876) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 8265123247394833252438) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854576788) (lf 115461338054716) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 8255332443)) (node (node (lf 5570453523) (lf 9297915697060171284496) (lf 5570453523) (lf 5570453523)) (node (lf 16711688377) (lf 1004400584578973734) (lf 16711688377) (lf 16711688377)) (lf 16980353181) (lf 8657969217)) (node (node (lf 14698111123) (lf 8265105201110486532124) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151800) (lf 1004418178241675324) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132506789404841) (lf 3424565))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487942) (lf 8265006138411358617658) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412305) (lf 107762072190996) (lf 53331750412305) (lf 53331750412305)) (lf 16712114419)) (node (node (lf 9887652997286160605188) (lf 1008913531397734458) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 133053390676114) (lf 12818907144) (lf 133053390676114) (lf 133053390676114)) (node (lf 9076798002144061472918) (lf 114362765934666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020102025499227619388)) (node (node (lf 1220755) (lf 9298023783451228373008) (lf 1220755) (lf 1220755)) (node (lf 1548349) (lf 1004413778987139114) (lf 1548349) (lf 1548349)) (lf 70925010313249) (lf 3219847)) (node (node (lf 88521223348365) (lf 136350717116456) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 936857586962661446) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1925291) (lf 3547567))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 128105521160329) (lf 8265105220901695832128) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698602707) (lf 134151559610406) (lf 14698602707) (lf 14698602707)) (lf 9150697582724241866934)) (node (node (lf 9731956875) (lf 1008919579315667022) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 12818939916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 7748479288848530505784) (lf 51133398278171) (lf 51133398278171)) (lf 1056863)) (node (node (lf 14429642899) (lf 7084324429206577840156) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 13557555274) (lf 33538661785629) (lf 33538661785629)) (lf 942187) (lf 3490065)) (node (node (lf 1826977) (lf 138550008840236) (lf 1826977) (lf 1826977)) (node (lf 58829174300683) (lf 990907373118521426) (lf 58829174300683) (lf 58829174300683)) (lf 7584211023) (lf 3293515))) (node (node (node (lf 13356032135) (lf 1080971123422527516) (lf 13356032135) (lf 13356032135)) (node (lf 1351112876580225036) (lf 136353804124246) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16443400341) (lf 118759201898546) (lf 16443400341) (lf 16443400341)) (lf 141303956283609)) (node (node (lf 10035172900632860393480) (lf 1135039060579942512) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 14966489108) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567305453124927516) (lf 7969930296323065118788) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2023663)) (node (node (lf 828750302433935496) (lf 102265050841116) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1135011022429847708) (lf 1004410480989077554) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 6912794663) (lf 3162407)) (node (node (lf 6509830161) (lf 837769590141796404) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 114358336749576) (lf 1663173) (lf 1663173)) (lf 1657395039200723048) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8855301946572114755638) (lf 1368103) (lf 1368103)) (node (lf 100949364644899552838074382) (lf 134149814779916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577880243)) (node (node (lf 11476885643) (lf 13087719478) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 9150593986731289870426) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 134153036005436) (lf 65426915254343) (lf 65426915254343)) (lf 16980599019)) (node (node (lf 14161191059) (lf 819734300642934800) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 1004417077253636134) (lf 33539064487979) (lf 33539064487979)) (lf 778331) (lf 17249050849)) (node (node (lf 8043618171440365453450) (lf 9298167905236374257692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 1004411581708681284) (lf 565315) (lf 565315)) (lf 1117024664621465768) (lf 3309881))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 131953878499386) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174948559) (lf 134150351650836) (lf 16174948559) (lf 16174948559)) (lf 8121147479)) (node (node (lf 10537279629) (lf 13087801408) (lf 10537279629) (lf 10537279629)) (node (lf 33538661834773) (lf 1004406080123928584) (lf 33538661834773) (lf 33538661834773)) (node (lf 189124053770326) (lf 115462680232016) (lf 189124053770326) (lf 189124053770326)) (lf 14020102025498824769596)) (node (node (lf 10537312389) (lf 131951059927056) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 1099000916034355242) (lf 68723839311931) (lf 68723839311931)) (lf 106390194929471084095471648) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 1008900880973856812) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736546106338197510) (lf 1099000917913403462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980517099) (lf 3260741))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 58827026571307) (lf 9150666030031676768320) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569875) (lf 101166478721066) (lf 14698569875) (lf 14698569875)) (lf 66528306077785)) (node (node (lf 11745222795) (lf 981902379597906006) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 1004400582834143244) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 7674728341350577111096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 974959)) (node (node (lf 10134659209) (lf 95667980976156) (lf 10134659209) (lf 10134659209)) (node (lf 106115557187757) (lf 13959422032) (lf 106115557187757) (lf 106115557187757)) (lf 1990887) (lf 3277077)) (node (node (lf 1826971) (lf 819750793317351470) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 1099000919121363032) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16175194347) (lf 3539279))) (node (node (node (lf 1188972292462395396) (lf 13087637548) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1417387) (lf 136354072559706) (lf 1417387) (lf 1417387)) (node (lf 16443449541) (lf 108863999754296) (lf 16443449541) (lf 16443449541)) (lf 136905641107641)) (node (node (lf 720655664502898824) (lf 702640710196887568) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023605) (lf 1004411578487455764) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810651) (lf 8560262142076933308496) (lf 1810651) (lf 1810651)) (lf 1958079)) (node (node (lf 972878685320429704) (lf 8265006121918684200988) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 516151) (lf 1004423675128807474) (lf 516151) (lf 516151)) (lf 15638257831) (lf 3162411)) (node (node (lf 12953329821) (lf 1135007169977434164) (lf 12953329821) (lf 12953329821)) (node (lf 14832771269) (lf 134149546344456) (lf 14832771269) (lf 14832771269)) (lf 1657395039200673872) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 131953610063926) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 7674692288364302270476) (lf 131405532717255) (lf 131405532717255)) (lf 2007157)) (node (node (lf 1155085) (lf 1008913531129298998) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 9298276029010826690656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 118760409858116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846315707)) (node (node (lf 14161436819) (lf 1080943082922737680) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 1044957720237375526) (lf 138001394393259) (lf 138001394393259)) (lf 1827035) (lf 17249018049)) (node (node (lf 51129237020685) (lf 11274715176) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 1004417079266902084) (lf 1614019) (lf 1614019)) (lf 1925227) (lf 3506491))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 12416524455) (lf 9298167921729048674362) (lf 12416524455) (lf 12416524455)) (node (lf 16174948497) (lf 7748569341049868779540) (lf 16174948497) (lf 16174948497)) (lf 16712130791)) (node (node (lf 11611119757) (lf 14631329882) (lf 11611119757) (lf 11611119757)) (node (lf 64325524332597) (lf 1004413776705437704) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101272279) (lf 134154378182736) (lf 15101272279) (lf 15101272279)) (lf 17249050869)) (node (node (lf 3691175943) (lf 8265105194513416765456) (lf 3691175943) (lf 3691175943)) (node (lf 68723570860077) (lf 14966784056) (lf 68723570860077) (lf 68723570860077)) (lf 9445746397716005191888) (lf 3293449)) (node (node (lf 221207) (lf 105564659515436) (lf 221207) (lf 221207)) (node (lf 1035945575865442498) (lf 1004421477716131914) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16980467885) (lf 3211591))) (node (node (node (lf 9597689991) (lf 107212853116956) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 119860592590926) (lf 102815948431499) (lf 102815948431499)) (node (lf 14564352197) (lf 114360618450986) (lf 14564352197) (lf 14564352197)) (lf 66527500640313)) (node (node (lf 13892968591) (lf 1008926176385433690) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 909804096918732812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 7748569363040101335100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105591)) (node (node (lf 10805747849) (lf 864776894657495068) (lf 10805747849) (lf 10805747849)) (node (lf 139100906021037) (lf 14967079004) (lf 139100906021037) (lf 139100906021037)) (lf 1990851) (lf 3391773)) (node (node (lf 1564815) (lf 9150404811357684154414) (lf 1564815) (lf 1564815)) (node (lf 13893197963) (lf 81372987424776) (lf 13893197963) (lf 13893197963)) (lf 16040943823) (lf 3293523))) (node (node (node (lf 11342585993) (lf 13087653934) (lf 11342585993) (lf 11342585993)) (node (lf 12684992653) (lf 138553498501216) (lf 12684992653) (lf 12684992653)) (node (lf 14832672917) (lf 118759604551736) (lf 14832672917) (lf 14832672917)) (lf 9445854497302812360888)) (node (node (lf 936836693155233928) (lf 85771570872336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115288719529) (lf 1004417076045676564) (lf 106115288719529) (lf 106115288719529)) (lf 14832853149) (lf 8658067577)) (node (node (lf 3959660571) (lf 119857237147676) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 1004410481391730744) (lf 1564855) (lf 1564855)) (lf 16577781927) (lf 3391789)) (node (node (lf 1843361) (lf 1080969471201902644) (lf 1843361) (lf 1843361)) (node (lf 1712269) (lf 91268860657676) (lf 1712269) (lf 1712269)) (lf 16175145169) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 9150593966940080570422) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092566125265038) (lf 7674593213570546450452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13724936103172250681444)) (node (node (lf 9887580933094851559428) (lf 13087752250) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 122608700391487) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116066455) (lf 111063962566726) (lf 135804116066455) (lf 135804116066455)) (lf 9298289549712696230074)) (node (node (lf 1243022085866012676) (lf 102264245534736) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224227824150620029098) (lf 14966669354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 53332555800657) (lf 9482761497348356702400)) (node (node (lf 85837127663781805736280084) (lf 117659019165736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 1004423676336767044) (lf 1613893) (lf 1613893)) (lf 13355992209000575352874) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160359) (lf 123158187999296) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668972421186) (lf 101166210285606) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16577880247)) (node (node (lf 5301739535) (lf 16107724912) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966136882) (lf 1004423672310235144) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2040025) (lf 127558113624156) (lf 2040025) (lf 2040025)) (lf 16980353213)) (node (node (lf 1237127) (lf 92369446043676) (lf 1237127) (lf 1237127)) (node (lf 68723839311925) (lf 13154115652) (lf 68723839311925) (lf 68723839311925)) (lf 9445746397715736690848) (lf 3260685)) (node (node (lf 1319067) (lf 119858310889516) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 945870277333106768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1974445) (lf 3162443))) (node (node (node (lf 11208351879) (lf 927848736091652124) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 138552290541646) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443482323) (lf 101167015591986) (lf 16443482323) (lf 16443482323)) (lf 136905775554777)) (node (node (lf 44531361898509) (lf 1080987068958376032) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 1099000914021089292) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 9002983988851651575868) (lf 53332555816989) (lf 53332555816989)) (lf 2056439)) (node (node (lf 14563844233) (lf 1080949679992504348) (lf 14563844233) (lf 14563844233)) (node (lf 139101174472861) (lf 16375513183) (lf 139101174472861) (lf 139101174472861)) (lf 7852564549) (lf 3522845)) (node (node (lf 2214830097) (lf 131953073193006) (lf 2214830097) (lf 2214830097)) (node (lf 14027415749) (lf 101164197019656) (lf 14027415749) (lf 14027415749)) (lf 16040714415) (lf 3539287))) (node (node (node (lf 5033271307) (lf 426019) (lf 5033271307) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 8043744299713359953998) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 990910679371776148) (lf 107764756545596) (lf 990910679371776148) (lf 990910679371776148)) (lf 9445854496202495295672)) (node (node (lf 5570207763) (lf 9150287701274697891856) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297257) (lf 1099000914557960212) (lf 136901614297257) (lf 136901614297257)) (lf 15101304989) (lf 8658034801)) (node (node (lf 10537361547) (lf 138548935098396) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 1099000916973879352) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 66528037642341) (lf 3162419)) (node (node (lf 352291) (lf 14630469684) (lf 352291) (lf 352291)) (node (lf 1810573) (lf 103363488743436) (lf 1810573) (lf 1810573)) (lf 7852679251) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 11544100996) (lf 1008926169741606964) (lf 11544100996) (lf 11544100996)) (node (lf 61028197556295) (lf 118756651761676) (lf 61028197556295) (lf 61028197556295)) (lf 16846332147)) (node (node (lf 13624254603) (lf 131954482479156) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 8855446079352376918102) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 118759872987196) (lf 1761367) (lf 1761367)) (lf 8255266907)) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 1004406082137194534) (lf 16711622825) (lf 16711622825)) (lf 16980353181) (lf 8657838145)) (node (node (lf 12550627467) (lf 9150566931048665137180) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 1044940129527726140) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 136904835915945) (lf 3359031))) (node (node (node (lf 873778601320824964) (lf 3424633) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1035927981128999046) (lf 113262180548666) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62127843434513) (lf 114359142055956) (lf 62127843434513) (lf 62127843434513)) (lf 16980549875)) (node (node (lf 95118293049483) (lf 1080971125435793466) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538930286643) (lf 14966390792) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 118760812511306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 10537312389) (lf 113259361976336) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026805) (lf 1004418177033715754) (lf 35738222026805) (lf 35738222026805)) (lf 53332287299617) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 138549740404776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 1004418178912763974) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16040943787) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 8855446067257749012544) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16309215443) (lf 8560172046994641551398) (lf 16309215443) (lf 16309215443)) (lf 2039929)) (node (node (lf 9731956871) (lf 1080977173353726030) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 9396019212) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978123) (lf 7969840217733447778360) (lf 67626206978123) (lf 67626206978123)) (lf 1007735)) (node (node (lf 12282159239) (lf 94568469331996) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810925) (lf 13556768842) (lf 68723570810925) (lf 68723570810925)) (lf 876579) (lf 3522833)) (node (node (lf 1269911) (lf 8265069181109560524844) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 1004423677276291154) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7584210991) (lf 3342667))) (node (node (node (lf 1122313) (lf 1116999920441557020) (lf 1122313) (lf 1122313)) (node (lf 164930771066892) (lf 138552827412566) (lf 164930771066892) (lf 164930771066892)) (node (lf 14832836805) (lf 134152364916786) (lf 14832836805) (lf 14832836805)) (lf 141303956283577)) (node (node (lf 10035389081661512728588) (lf 1135043458626453624) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524816023607) (lf 1004400583371014164) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 8560226107782356140102) (lf 15101305051) (lf 15101305051)) (lf 2023647)) (node (node (lf 972865490509791368) (lf 8264979100320919928860) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1135012671898615964) (lf 1004411580500721714) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 16040927463) (lf 3211559)) (node (node (lf 6510092321) (lf 12214255668) (lf 6510092321) (lf 6510092321)) (node (lf 13624713357) (lf 118756383326216) (lf 13624713357) (lf 13624713357)) (lf 1657386792662138960) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 9298023804341949300790) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 7231952416195958210572) (lf 131405666967751) (lf 131405666967751)) (lf 16846315699)) (node (node (lf 13624369291) (lf 927848737836482614) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 9298167939321234718810) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 108864805060676) (lf 48934106488855) (lf 48934106488855)) (lf 16980599003)) (node (node (lf 12013723795) (lf 864770297587728400) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1004418176765280294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 778327) (lf 17249050817)) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 909834883244310596) (lf 581699) (lf 581699)) (lf 131957033582760) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 136351925076026) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448465) (lf 7674647256766074994708) (lf 14027448465) (lf 14027448465)) (lf 8121147447)) (node (node (lf 11611021453) (lf 13826023502) (lf 11611021453) (lf 11611021453)) (node (lf 64325524299827) (lf 882810539452432392) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711885015) (lf 118761215164496) (lf 16711885015) (lf 16711885015)) (lf 16980599029)) (node (node (lf 1237015) (lf 136349106503696) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 12819251250) (lf 33539064504349) (lf 33539064504349)) (lf 106390194929471083827036192) (lf 3178761)) (node (node (lf 8117414155484147122316) (lf 1135001672419278892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504384708614) (lf 936859779543466058) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1974507) (lf 3293509))) (node (node (node (lf 4764803079) (lf 981891930814890000) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 9298239982621621616704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092909203) (lf 103365502009386) (lf 133605092909203) (lf 133605092909203)) (lf 66528306077753)) (node (node (lf 13892706443) (lf 1008923977362178134) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 1004403881369075724) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 7748569360841078079544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 909407)) (node (node (lf 12416376981) (lf 8264925057125391384604) (lf 12416376981) (lf 12416376981)) (node (lf 106115557187741) (lf 14966980688) (lf 106115557187741) (lf 106115557187741)) (lf 1892547) (lf 3293461)) (node (node (lf 1237135) (lf 864786790262145070) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1099005865245966440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194343) (lf 3162451))) (node (node (node (lf 1188972292932182020) (lf 927848737165393964) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 103915460059277) (lf 138553095848026) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564237461) (lf 111063023042616) (lf 14564237461) (lf 14564237461)) (lf 141303956185305)) (node (node (lf 7674566190327676371080) (lf 6715317483540607893520) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279119913) (lf 909808494965243924) (lf 66524279119913) (lf 66524279119913)) (lf 16980353243) (lf 1827007)) (node (node (lf 972878685320413320) (lf 9298023790048298139676) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 516143) (lf 1044940128856637490) (lf 516143) (lf 516143)) (lf 16040911047) (lf 3244331)) (node (node (lf 15100813469) (lf 12482723892) (lf 15100813469) (lf 15100813469)) (node (lf 1712325) (lf 8117414143935113560072) (lf 1712325) (lf 1712325)) (lf 16175194345) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 136351656640566) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297862) (lf 8117414146134136815628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528306159669)) (node (node (lf 15944059559947) (lf 1080971125167358006) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 9298276037806919712880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 120959433146436) (lf 119311441748167) (lf 119311441748167)) (lf 16846250203)) (node (node (lf 1220629) (lf 1134986279256490000) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1099000915765919782) (lf 102816351084699) (lf 102816351084699)) (lf 1827031) (lf 17248952545)) (node (node (lf 51131384569877) (lf 100066832859176) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 1004418178778546244) (lf 1630403) (lf 1630403)) (lf 7449960523) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 113262583201856) (lf 11342766217) (lf 11342766217)) (node (lf 1080987069898670224) (lf 7969930269934786052116) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130775)) (node (node (lf 6346382602072256233604) (lf 15033983072) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864341) (lf 1004417075240370184) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885015) (lf 118761349382226) (lf 16711885015) (lf 16711885015)) (lf 17249050813)) (node (node (lf 5838659591) (lf 9150566924451595370512) (lf 5838659591) (lf 5838659591)) (node (lf 68723570860061) (lf 12819333180) (lf 68723570860061) (lf 68723570860061)) (lf 8302034753247350751392) (lf 3326217)) (node (node (lf 221199) (lf 8265006130714777223212) (lf 221199) (lf 221199)) (node (lf 963883583311200390) (lf 990902975072010314) (lf 963883583311200390) (lf 963883583311200390)) (lf 1925293) (lf 3227975))) (node (node (node (lf 10134560903) (lf 878301993364799516) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 123159127523406) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443449555) (lf 118758665027626) (lf 16443449555) (lf 16443449555)) (lf 113643749955258445950812216)) (node (node (lf 7600842263877932630150) (lf 1080983770423492698) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 936825694683004940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 8117504244514963456060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105583)) (node (node (lf 12416458901) (lf 10469408796) (lf 12416458901) (lf 12416458901)) (node (lf 139100906021021) (lf 15570821224) (lf 139100906021021) (lf 139100906021021)) (lf 133056612319426) (lf 3440925)) (node (node (lf 1826959) (lf 105564793733166) (lf 1826959) (lf 1826959)) (node (lf 14698504331) (lf 91268592222216) (lf 14698504331) (lf 14698504331)) (lf 16040943791) (lf 3342675))) (node (node (node (lf 756683911430455428) (lf 1008913530592428078) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1548461) (lf 136355548954736) (lf 1548461) (lf 1548461)) (node (lf 16443482261) (lf 120958627840056) (lf 16443482261) (lf 16443482261)) (lf 9445854497302812229816)) (node (node (lf 936836693155217544) (lf 7600761199080276983824) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953526455) (lf 1004418175557320724) (lf 12953526455) (lf 12953526455)) (lf 1843421) (lf 8658067569)) (node (node (lf 6107144219) (lf 123155772080156) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 1004411580903374904) (lf 1564847) (lf 1564847)) (lf 15503777959) (lf 3457325)) (node (node (lf 12953329809) (lf 1135012667535654964) (lf 12953329809) (lf 12953329809)) (node (lf 1810629) (lf 6789149493632830849036) (lf 1810629) (lf 1810629)) (lf 17248952529) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 9150666024534118629430) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 93468420816916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724918087124272316468)) (node (node (lf 9887652990688889487364) (lf 927848738104918074) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102266796662930) (lf 122609103093823) (lf 102266796662930) (lf 102266796662930)) (node (lf 9076798002144061571270) (lf 114362497499206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701)) (node (node (lf 10182836931262867980292) (lf 105562780467216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 1004400584847409194) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 70925010313305) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 119858042454056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178127595151426) (lf 1044942878508122180) (lf 178127595151426) (lf 178127595151426)) (lf 1958123) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 12416524425) (lf 131954281152576) (lf 12416524425) (lf 12416524425)) (node (lf 12470404365078690807826) (lf 103365233573926) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16577781975)) (node (node (lf 5301723147) (lf 16644595832) (lf 5301723147) (lf 5301723147)) (node (lf 93091568025198314593337364) (lf 1099000913752653832) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950553) (lf 134155988795496) (lf 16711950553) (lf 16711950553)) (lf 9445872513900345000124)) (node (node (lf 1499287) (lf 7600815248872875294748) (lf 1499287) (lf 1499287)) (node (lf 35738221912093) (lf 14966882372) (lf 35738221912093) (lf 35738221912093)) (lf 876645) (lf 3293453)) (node (node (lf 1319063) (lf 123156845821996) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 1004421478118785104) (lf 1663051) (lf 1663051)) (lf 2072749) (lf 3195211))) (node (node (node (lf 13355835527) (lf 963877533110681628) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204810) (lf 119861129461846) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14832787605) (lf 103366038880306) (lf 14832787605) (lf 14832787605)) (lf 136905775554745)) (node (node (lf 18143082815497) (lf 1117015865977405536) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558581) (lf 1004393986301149204) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 9003056046445689634876) (lf 68725718605853) (lf 68725718605853)) (lf 2056431)) (node (node (lf 14564139157) (lf 1134992876326256668) (lf 14564139157) (lf 14564139157)) (node (lf 864795044787617948) (lf 16376389748) (lf 864795044787617948) (lf 864795044787617948)) (lf 1892455) (lf 3359007)) (node (node (lf 4362346525) (lf 136351119769646) (lf 4362346525) (lf 4362346525)) (node (lf 14832771275) (lf 103363220307976) (lf 14832771275) (lf 14832771275)) (lf 8855513644349823500462) (lf 3178841))) (node (node (node (lf 5033517067) (lf 1597492) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 8265105228598277226574) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1098999269854691476) (lf 108864268189756) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2056315)) (node (node (lf 5570224147) (lf 9297861653864642740240) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 1004396186532397094) (lf 16711622839) (lf 16711622839)) (lf 139103322218653) (lf 8658034785)) (node (node (lf 12550643867) (lf 7896134290838605381660) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 1004410481660166204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 66528037642281) (lf 3227955)) (node (node (lf 417827) (lf 15033172020) (lf 417827) (lf 417827)) (node (lf 990906280788394124) (lf 107761535320076) (lf 990906280788394124) (lf 990906280788394124)) (lf 7852679219) (lf 3539297))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 1376388) (lf 105565330604086) (lf 1376388) (lf 1376388)) (node (lf 43435743043599) (lf 120955675049996) (lf 43435743043599) (lf 43435743043599)) (lf 16443662547)) (node (node (lf 11476787339) (lf 138551552344116) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 9298167937122211463254) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 120958896275516) (lf 48934106587207) (lf 48934106587207)) (lf 8255135803)) (node (node (lf 10403094675) (lf 8264916043329066860560) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780456) (lf 1004410480183771174) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1826911) (lf 17249050873)) (node (node (lf 14698111115) (lf 8855446047466539712540) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151776) (lf 1099000917242314812) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 136905372803241) (lf 3506487))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 119859250413626) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192721) (lf 120956211920916) (lf 62128917192721) (lf 62128917192721)) (lf 16980582645)) (node (node (lf 10537246859) (lf 1116999922454822970) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579221) (lf 1004400582565707784) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 120959835799626) (lf 1777753) (lf 1777753)) (lf 14020102025499227422780)) (node (node (lf 1286293) (lf 119856431841296) (lf 1286293) (lf 1286293)) (node (lf 35738222026797) (lf 1004423674591936554) (lf 35738222026797) (lf 35738222026797)) (lf 106390194929471084095537232) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 864785690750517292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613957) (lf 1004421477447696454) (lf 1613957) (lf 1613957)) (lf 16846250155) (lf 3195205))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 9150593972437638709312) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 9002893904764476096550) (lf 14430134419) (lf 14430134419)) (lf 66528440393833)) (node (node (lf 11745239183) (lf 1117005970372755534) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 14966423564) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 8560136028093227171896) (lf 51133398212635) (lf 51133398212635)) (lf 1007727)) (node (node (lf 14429642887) (lf 8264916049926136627228) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 14966931530) (lf 68723570810909) (lf 68723570810909)) (lf 106994141370981130044981282) (lf 3178773)) (node (node (lf 1269903) (lf 8265105209906579554348) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 1099000918718709842) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7449960527) (lf 3457359))) (node (node (node (lf 9740061023700435124228) (lf 1135014318951071772) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12684992683) (lf 123159932829786) (lf 12684992683) (lf 12684992683)) (node (lf 16443482329) (lf 103366441533496) (lf 16443482329) (lf 16443482329)) (lf 136905641238745)) (node (node (lf 10035389081661512728584) (lf 6198808649475800924176) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524279136297) (lf 1004406080929234964) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 7969939310119389642832) (lf 15101305051) (lf 15101305051)) (lf 2023615)) (node (node (lf 972878685320429716) (lf 9297996768450533867548) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 532543) (lf 1004413779524010034) (lf 532543) (lf 532543)) (lf 16577798375) (lf 3309863)) (node (node (lf 1319069) (lf 1008906378532012084) (lf 1319069) (lf 1319069)) (node (lf 1810635) (lf 120955406614536) (lf 1810635) (lf 1810635)) (lf 1657395039200723024) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 113261912113206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 8117396131735627300876) (lf 114912858267791) (lf 114912858267791)) (lf 16309182643)) (node (node (lf 13624500363) (lf 963877534855512118) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 9298276025712291807322) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 111063828348996) (lf 47834326425623) (lf 47834326425623)) (lf 16980598971)) (node (node (lf 12013756563) (lf 9664102416) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1004421475300212774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 778319) (lf 17249018097)) (node (node (lf 51129505521677) (lf 9298275991627431346204) (lf 51129505521677) (lf 51129505521677)) (node (lf 614467) (lf 1004413780731969604) (lf 614467) (lf 614467)) (lf 136355080093864) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 138550948364346) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353743) (lf 7674692292762348781588) (lf 132506252353743) (lf 132506252353743)) (lf 7986667575)) (node (node (lf 10537246853) (lf 14362001443) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 1004410478170505224) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777879) (lf 120960238452816) (lf 1777879) (lf 1777879)) (lf 16980598973)) (node (node (lf 3691175955) (lf 138548129792016) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860085) (lf 14966734898) (lf 68723570860085) (lf 68723570860085)) (lf 123709890961569) (lf 3211529)) (node (node (lf 8117414157133615890572) (lf 102266124582956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 945866978798223434) (lf 127008023109831) (lf 127008023109831)) (lf 16175161517) (lf 3342661))) (node (node (node (lf 4764917767) (lf 1008913528579162128) (lf 4764917767) (lf 4764917767)) (node (lf 102816082665643) (lf 9298276011418640646208) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 107763548586026) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528305946681)) (node (node (lf 11745222791) (lf 1117010368419266646) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 846753702135431180) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 8560226100085774745656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 115457138689183988937637950)) (node (node (lf 14563860629) (lf 819740897712701468) (lf 14563860629) (lf 14563860629)) (node (lf 139101174472891) (lf 14966997074) (lf 139101174472891) (lf 139101174472891)) (lf 1990891) (lf 3326229)) (node (node (lf 1564823) (lf 11677368366) (lf 1564823) (lf 1564823)) (node (lf 14698537163) (lf 76974940848136) (lf 14698537163) (lf 14698537163)) (lf 16175194319) (lf 3227987))) (node (node (node (lf 11342520455) (lf 1008913530458210348) (lf 11342520455) (lf 11342520455)) (node (lf 12684992683) (lf 131956428636256) (lf 12684992683) (lf 12684992683)) (node (lf 16443449493) (lf 114361557975096) (lf 16443449493) (lf 16443449493)) (lf 136904835801273)) (node (node (lf 936828446616682632) (lf 6862891436130552741904) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023593) (lf 1004413777510744084) (lf 66524816023593) (lf 66524816023593)) (lf 14832853149) (lf 9445859000902036996286)) (node (node (lf 1269787) (lf 113260167282716) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 1099000916571226162) (lf 1581247) (lf 1581247)) (lf 16040911015) (lf 3309867)) (node (node (lf 1319057) (lf 1135009369000722484) (lf 1319057) (lf 1319057)) (node (lf 14027366541) (lf 81373255860236) (lf 14027366541) (lf 14027366541)) (lf 16175194321) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 9298122883533751631926) (lf 100616656707719) (lf 100616656707719)) (node (lf 8191291231262545068174) (lf 8117504218126684389388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727597867061)) (node (node (lf 15944059559941) (lf 1116999922186387510) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619585683) (lf 122605479125012) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 127556503011396) (lf 135804250415303) (lf 135804250415303)) (lf 16846250171)) (node (node (lf 1243008891726479364) (lf 100065222246416) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001260109979) (lf 12819185706) (lf 138001260109979) (lf 138001260109979)) (lf 1827023) (lf 17248952513)) (node (node (lf 51131384569869) (lf 105564391079976) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 1004421477313478724) (lf 1663171) (lf 1663171)) (lf 8255266891) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 117660629778496) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 8117504222524730900500) (lf 1728595) (lf 1728595)) (lf 16712130743)) (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 1004418174752014344) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711950553) (lf 127557845188696) (lf 16711950553) (lf 16711950553)) (lf 16980549853)) (node (node (lf 5838921751) (lf 9298239956233342550032) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977645) (lf 14966816828) (lf 35738221977645) (lf 35738221977645)) (lf 9445746397716005191840) (lf 3178765)) (node (node (lf 778267) (lf 9298023798844391161900) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 1004423676739420234) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2072817) (lf 3260743))) (node (node (node (lf 11208302727) (lf 878304192388087836) (lf 11208302727) (lf 11208302727)) (node (lf 129204227498123) (lf 131955220676686) (lf 129204227498123) (lf 129204227498123)) (node (lf 14564352149) (lf 120957688315946) (lf 14564352149) (lf 14564352149)) (lf 113643749955258445145505848)) (node (node (lf 1187857) (lf 1117012567442522202) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 990868890211549196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 8117540273311982485564) (lf 1810525) (lf 1810525)) (lf 2105567)) (node (node (lf 14563942549) (lf 981870486713958428) (lf 14563942549) (lf 14563942549)) (node (lf 106115557073053) (lf 15571083368) (lf 106115557073053) (lf 106115557073053)) (lf 7852597349) (lf 3473693)) (node (node (lf 8191210140627507527822) (lf 9150449847353957941294) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 93467615510536) (lf 129207314800843) (lf 129207314800843)) (lf 16040911055) (lf 3424599))) (node (node (node (lf 1138699) (lf 107214597963828) (lf 1138699) (lf 1138699)) (node (lf 1417357) (lf 138554572243056) (lf 1417357) (lf 1417357)) (node (lf 16443285653) (lf 127555697705016) (lf 16443285653) (lf 16443285653)) (lf 9187586568371679461560)) (node (node (lf 1204243) (lf 8264843985735028801552) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1004421474092253204) (lf 136902151184567) (lf 136902151184567)) (lf 16980386013) (lf 8658067553)) (node (node (lf 6107389979) (lf 131951865233436) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 1004413779926663224) (lf 1581121) (lf 1581121)) (lf 9076870068535266164902) (lf 3359023)) (node (node (lf 15101075617) (lf 13825065012) (lf 15101075617) (lf 15101075617)) (node (lf 14832672909) (lf 93467883945996) (lf 14832672909) (lf 14832672909)) (lf 1153054011731804368) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 819750800968704134) (lf 9298276005921082507318) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1712209) (lf 101165002326036) (lf 1712209) (lf 1712209)) (lf 13724936101522781798452)) (node (node (lf 9887652997286160605194) (lf 963877535123947578) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 133053390700723) (lf 1004379691844468744) (lf 133053390700723) (lf 133053390700723)) (node (lf 8191327264458147414166) (lf 118760544075846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727329235005)) (node (node (lf 1243022086335799300) (lf 8265006115321614434320) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9224227824150619963546) (lf 1004403883382341674) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 53332555800609) (lf 3187075)) (node (node (lf 86322065875085) (lf 123156577386536) (lf 86322065875085) (lf 86322065875085)) (node (lf 178125514752004) (lf 1099000917779185732) (lf 178125514752004) (lf 178125514752004)) (lf 2056427) (lf 3506497))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 136352327729216) (lf 15637881001) (lf 15637881001)) (node (lf 12470512451469747699730) (lf 114360350015526) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16577781943)) (node (node (lf 5301723143) (lf 16913031292) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 1004393985764278284) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 6936804531906789441586) (lf 1794139) (lf 1794139)) (lf 1056891)) (node (node (lf 1761431) (lf 8264898035527627112476) (lf 1761431) (lf 1761431)) (node (lf 68723839311917) (lf 13289119814) (lf 68723839311917) (lf 68723839311917)) (lf 876647) (lf 3326221)) (node (node (lf 1319055) (lf 131952938975276) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 990906273606893648) (lf 58829979639883) (lf 58829979639883)) (lf 138554573144236) (lf 3244363))) (node (node (node (lf 11208417415) (lf 981891931620196380) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 16443400389) (lf 107764085456946) (lf 16443400389) (lf 16443400389)) (lf 136905775456473)) (node (node (lf 44531361882121) (lf 1135030264486920288) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813353) (lf 12819005460) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057693) (lf 7674737355146901635140) (lf 68725987057693) (lf 68725987057693)) (lf 2056415)) (node (node (lf 14563942537) (lf 100066027552796) (lf 14563942537) (lf 14563942537)) (node (lf 1135012671898730668) (lf 1004403883919212594) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7047274567) (lf 3490079)) (node (node (lf 6509830173) (lf 8265105211006091182126) (lf 6509830173) (lf 6509830173)) (node (lf 1712331) (lf 107761266884616) (lf 1712331) (lf 1712331)) (lf 1974385) (lf 3277145))) (node (node (node (lf 9597722763) (lf 113262784528436) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 8265123242996786741326) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098997070428668052) (lf 111063291478076) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8389615707)) (node (node (lf 3422773267) (lf 756683905725431824) (lf 3422773267) (lf 3422773267)) (node (lf 12953526441) (lf 12819152934) (lf 12953526441) (lf 12953526441)) (lf 2072797) (lf 8658034753)) (node (node (lf 14698127515) (lf 8265069172313467502620) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 1004411581171810364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13282160193960349040680) (lf 3309875)) (node (node (lf 11611218053) (lf 16107044916) (lf 11611218053) (lf 11611218053)) (node (lf 1695823) (lf 108861046964236) (lf 1695823) (lf 1695823)) (lf 7986896979) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p21608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8640285468ebf200c2a341b98ebe06e23aec76103711ca63ae81b8801f1ca400747218e42003a38ec71d001d1d4e0ef85090a561fcc41a875302e6066c41986810d4a1fc441f878d055e0c361b4830c861f0da418744c98a161322248c50d0921124e28684928817143c20543c7871e0f1a1e5c38f07950f161c783c488830e4422045298a1214a2293c5090a4d372e0f28dca9be308d46e34dc386e2370a1c2c36f07090e260fb83889b0714546c14da786e2369a6abc5751aad358e0f18d629a771c1469d4d7d8b3235f26aec60f1ab90e961c583a49a6f0da469b482f871a20ba6a0c5131a8134561ba8d149a23010c688428786ea0a1a146c3750519107628b841c899b144c26643d9872e0f6220bc517082d105628b84148837145c20d42d386e60b4a16bc37305ad0b661b982d886430dc4190431b86e20c6a18cc3710631113e1cc844e87730e541dc44a58a2a1292251c5150945128628a84a085a30dcc16842d586e60b5267dc37119f50eee1ca83ba876f0e541db43b3872a0eca1dac3950769127628a849c893f145424f438386de0e0a1c0c36f070114de288853699fb173c67e44d58a261352268c51309a1133e28984ce89a7144c26945358a2214d2299c5110a6514e628885389ba70e546e94dcd85fa37321adc1eb06b5348628a8d209a4f0dcc6934def8ba217da144c21f044a15bc1444ded83aa1bba6f5c033074537a66b783a29bcf03ec6de4de58a9618a23ecc7fb0fb1378e0be81a49bc3087c00882069bbf18741d187ad103d377607c8dbc9bb707ac1c34dd983e20e1a6ebc74d103d37562d5855485071bbc14181d69ba7018c2ba83ba9ba3033c065802487470e2c1d14dcf802e08126e6c3730c6e04f416a4dcb8a121c142944dc9984e321c0c88c069b8f00e4102475b8f461d6a6dcc1e51b7137160f781629b871a3c18d452d8a1214b22e6c56b0b1d172e2e685cb0aa937061b9813d05a136fe3fa8825904e20922c5c56b0b1536f61c58033023635bc1d14dbb87320e4c23f40a582f602940d24db98a121c142948d3d06f936de01f8277040936d62a6801d04490c761b8831c9b6706ec0e281628ee31e543b84db1838607440b14daf9b5236b60f381c5035136ae02b82248ae715cc2b786ee852707f41494da983ce058a6d3c68f06390e1638683849b4b157c0268da38b0236860358d9f90161cce3f787329b3b04f416b4d9b8ad608823dec0b906d61714380842704fe17a43bbc7bd0eed0c7e1b8831e9b330dc4347831e9b2f05f40d54d958b52023c12e4d938de6185c352428b86ea0a2a6c8c36f03d60e026c7c5590b01363614385d98bb217542aa4d8b890e12aa1c4c719071136265ed80df17f1361e36d86d10cf1361637a86a49b0704fc250476f871e16643b78d7c9b0306ec0e281649aff0dc43028609063535f60fd807d049935ee1398d729af3181c23d47ad8fde1eb26bbc1bb038a05aa6bac047040d1d363f7874c9ae700fc1044d718716064c1d28d2f1adf1ebc3a7c7950e9d33fe2ba8cfe9adb17143fb88151026179a6b5c71903ee0e1a6b4c5c506da02e413e435b86b6359e38683869acb1be41bd4d638a121c04213852a9ac307d41c34d5f9a921c1c377477b872a145c28a83ba82db1c640b640f5905a1dea077c0f5037e03ba29dc043040d05b628881f70a7505a60b481bd02d93576089844e85870dac1614d5b8e5e1e9a69dc3671a750e8601683a09ab30e5402e80d30775355e1628cfe9aab0094681829b05a9354e01f82049aa320fc3bb4d4f8fe6353641a87529a9704fc0b54d498d161a242aa4d4786de0e226a2c1f501e9350e2e285e884ff1714106827e8833145c06984189a831a4422484d09a7f14240f28d3b0a5634f63cf87f98ff61fe269dc1e506fd34e609e81f105ea05aa69bc68702ee0c3269ac3710d2e172c3774d338c1e044c1504d31818e06be0fa80ea835b06b40dd81ae9a5f0abc07c811c905f158c02883ac8e5f20bc397467b809a01aa33bc67b0da619da696c71f0f4934ae0f881668e97079c0b347258f561c943a58116834702d40cf81a303ad34a6392881d0c3d349e320814905a91eee3dd882d0f49052e0a9814b03ad0e962ad80330749349630686990545348e07d811c9a4319040a484a09a3f0e442fd80fb08813476407874a9a371eec41687369a33196433086ee9a2f06fc0de828b0dc60b5a68ac5d10515344e288853a8f73197c33686ee85930b2402f8224820f05540a681d6800f001c00287b8820b041c08281d69a2308cc1004d0f8ef620b440d44198bb61062686c3750511204628b85db08391ee62fe82928ed3145c20c472b8e561da23b3c7670fde1ee23dec83f10211ec641687ba8e3f1c7c3d8476b905a1daa3d9c7b30f79342e09f81d68fa31c943e84d098abe0eaa404c5810e471c8c40447c38b02150430d47b38e461eca3b7c3c90e4e1dba3b2c82f0ec91df613a8bfa850b0dd414247278e4e1f0a3b1c82d0ec51db63be88210ed9341e2b085809a0b1fdc3a0c8150e81340e0a281410049340609d813900490e1e1b7838699ff018c1124cfd8a2610ac1e7841899f70d340f5838686fb0d9c1be4cf982120a82071c09901c533de0848cf58c120a82679c54b0532089a678c6d90da205f418e4cef80b6017c0eb439f87160e7a676c1e506f5) (ReplayFast.packedGroup 6 0xc32777c3531b313ac60fb8eb09ddb1bdc26c852a9dd707b429b4ddf8e22377a774c357070d3b9e0f184231d09195e18086569aab0a2c2ea86d519f51b3e40986ce8d97355435546578e26351a2f0c7f50fee209440986570d96178276ecedd14e93b9621089769a9f077c0ba84db1a9e14a2187c1df061d389e33f8e269dc718ac32a4ee186e205f40eb4edf824e0592166ccf305993b762108a589db7176c069841a9db30f4c1fe4ed7884e29c2041c0831da93a5674a83a29dab168c12d4e0f83ca383a716c6871c593b4e538892d0846296248cc2dd12313a9e3438778861f05cc34384db061e3a9c0ce4ed18176076c2118d059cc634140724e7d82fa39f23a2c70103c61d12767c1370c5e06e43c382c29d9b048c09480249d97110c2504ec39d86060c14e4ec9809608426b4c5db1ad13b0e6998ec3053d3b1e33f86a69d8b3a9c0cd4ec38c1a1342692c6db1a4a0b523e3c4090f8e1fda6cbc0b306a2365a760c29106193afe084829c9d7b04fc2514ebb8a5235543524eb9824e06a2713c6f71c4d3ade6e8828a9d6b0e641cb84ce9cdb02cc7364eb3852231726b4c0d305151de61248d690ef20c3a422c501038a04ec09c8e17025621126cac4191b2a37e21eac3d5030e134a757c3cf1d5d1f2e3ae87ca9d631c6429c4eaf8da21b54756c4d31d57071c3b44ea185e6351c36986d51d413aa63ad819c9d4f1d643c947798f1e1de26fac4e71be900f601e80b48ea7137c3a9425184a23432752c30f09961e543c94ea3838e134a750c2130516073416b4e9f8886348274ec57500c60ee274dc11502d138e61a58e389bf3034c6fc4e99813a3a5e39f87ae9d2b1604749c7230f4d1a5e34b8255063d34be01b8d2f00493a462b883b89c331a3470c4e8f827a059a704c1e51c110a5e12982969d1b00e41044e8b8fc61fca744c37d033a3a1e3ac879e9d0b02ec07247458b8602ec3a24e838e2e3762740c23f0a7539fe0df8386852f0a5c0124e7d849e366273dc5c504fe1ddc2f3417982f205ec0124e7983ea359a73bc17f03550b3616682a09ceb18e4377460b8c161bba739c717070d39c60f58d969cdf010c1044e6d824e06b2735c79f0ff214b2734c697063d399e05c85c50e8939961a086f906f9391e19a8e469cc7137c37b852a9cc31c346ec4e399bb2093c36886d5063e071c71c4e418682390272fc7150a7139762d182589a1714546854d3f8e2a34fa72dc7170bed39661be86a71caf20743cc4125824a04840124e5582fe3862701ce030bcd04ae057812b034d35963808d651ac538d63818e348bab0a1414585d504b9394e0e681629ca307cc29b4e4f9a060b5a726c2db02c539060ee84df1c81392e38b8e309c931a6426a4e3183e238c2706c1df084e02646b18e0d0fee06d43a080e49c8f1a0426f86f71ac939160398e4383de03aa720c4271c1138fe09e82d49c7b1c640fb8e309c7700541504e1186fa38440724e39849e343271bcd33064138d670a8e339032179a718c2ff1a8d1d6e3ad883a9c5f06746ce80e49c5b05dc2654e2b852e0b42714c1bf039a0592713cd650a553896708837c9c4707cc29c4e2189f214e269fc1ed1a7d387e0bf84d29c3b110c2664e1b82ea137433f84ca9c330f3c2694e0d83be383270bc1e7024e069a360c3cf0bd7062434c84d281e302b407845e58bd61b042f24e1583ba384e381837c9c231d0c3cf4775818e3432132c37d04ca1dd43ce4e0f8e0a0df2706cd631a9f353c0ce4e0b818e37ea704c70506fa34f429548198f422062703c71d0f49381601c82069c07205c2964e018166354a6ffcd2f00e937f629588178ff2205a6fdc5d11a1937e62ed8d0c9bef12e40f98dde9beb12e429b4df38ad2163a6efc4f50a6d36763a087569b1b0d2c1514d71839a05aa6b2c6a71aab20743f9438986de0e2269fc4fb0a711dc63d6875e8ec31dc43b04d2f80a601540eb4d1783e2351a684c1b910091d1607285e70e8a2062676c55b1bbd211e22e8d20908b029c01248438176039a420c6f709be14a241fc1130c1e0a8a141c3750505068e01e81a2907b0dcc6aa47c38aae1f0a41ac3731b3920ce1ba8d8c905b0d9c69f40e383b6038a3b7c07d0edd209e1b38d6487430e2c1d04821806635c240ac1c11a2d1fee1c68d088fdf00cc697437f86ce0dfa13ec36d04f909360fd824c879b0e3c1e6452b8a1214aa1d6c38d075908460fc8210841f07e4107427b86da09ea1e4c38f07910a560fe82948fcb0d9c676437b86ce0dea1bcc36706f11e8e019839e873b0e2c1ce443f872210fa1d5c38d075510ee1c8843a887b0e4421e44cb8a16132a204c50f08111d763d1875c8f431e8c3d047458f461d120dcc7fb03711d663fd87588f931fec3e447958ff61f923a1c7fb0e85003e3ca800e8e7f1e5439f47358f2a1cd239ec7ef0e791f4e3f787d29027205440947c7902a1f1a3bac8150ee91e0e41387828faf209c3eb481d906a20ca3f1c8350fc51e3e41a878e8ee720d43b94801907e2002394c83f0e511f8641f87e08f1b20fc3c64785907e1e12407c80f10391fb640787ec8fbf203c3ef47eb90421faa3dfc8210f7d1ce641087388fff20b43ff471d905a1c723e6c82d0f991b3e42286ce901b21043674805908e1b3a401c8430d9d200641e86ce8b3720342cd45479002151a3ffc7ff0a8d)) (q (ReplayFast.packedGroup 6 0x28641608b72898f15840fc864b0aae0e3c2608b95175226042fc85470e4616041148e04891b2e7c5cb864b1536145428b8dd31716101628885150a0e144c28b840489172d5c5cf8b970c962a6c37286d70ce2144428a85070a26145c557802916a22c1c6e98b8b080b29645388a6b14c6101c202851f0a3a131c262848d091634225a8cb97173e192c2ab856116cd2a063bd8b5316ae2a045b5864b16a12dae018855907461e9c3918bb716d52a065ab8b9b0ac2157c5404b9b96ae2f2c018855907461e943d88bb917361e9c391871f071614542898b6b0ca62dec23c8ba90a962f241cc8d5d16de07f43ff8da31e6e2c526d1c5110a2620bc7c784a9077e299a5e4c5150a2e0ecc5d54bb78ab215042b0855f150200c428a851707461eac407861b0d3e2edc6e98bc59eea2dfa5dbcf7516092a0628a8517162a374c5d549818a22145c1df8a8109b6049c4c04ba98a2a144c7bd4b9b8a2a144c2a185f9155a3dec5e34b6b8086081c1148d8e96cf012c1178da2963b168c2df459b88121f242cd477b95c62d5c23b846308de3e4458e807903f62d9c5e48bc5176e2e6c1c885990ab200c41d187a50f5e1f347c98b2516d6040c300843f001e1ffc24380490aba1dec5d44b6796ae11dc231846f1f222c7403c81fb03961b7c7cb8bb117662e3c2ac803107461e943d787cd1f32150c7cd8f9516cd3e6e2318bb1072211bc5d985150a2e040c21f800f090e01241da8ba09f331f341c8807903f63e4c5928b670206180421f800f0ffe121c024855d0ef62e827c9c6df03963e4a7cbc6df039616647cb8b9509822ab43e087d11e4e3e545b14f978b321564593c03107461e943d88aad169d2c963048b2182120a8a58ec6df03962c845918b25164e156401884c107461e943e68f27163a3e56304810905463e4e7ba831e9f2309ac7374f81847a3812034cf8100d13e3e02885630755375e2fd8dd71a453e3628a85171ee534a669487aa9f1709d41044f898a26145c04785a907b13e1e30482a29dbb3b745384d1d9a3a1e8e3d587a2817f02f405f871c9f0b395c3514f838a2a144c7bc4dd79bae187a521cd4714853e0639c87309eff205c2f44f7d809601aa7bdc10b089d3d067a0880a9ef30e646ae4f7784ea080a7bac2751cdd3dce02c83b49dd71bdc35544fd8e1613f47754f718d32062418f4e598df219fc72c4d3f886234fa7b7c1f10606351a7b6cdbf0ca93b96772896e9ed71c3c33c4f6985f20b5a7b3ce930afd3d962ac8f638ca608b42c04f618cde163a7afc56b1e9d3d762a184408e77347439d4f5b8e9e045a7acc2af05291f4e3e9877e9eaf10fc00483ac9eab0adc0c88d229ea71a342664f518abe01341d5472d8abe1cb27a7c2c504493d362b08ec89e93157c2c04f3f8eca1c825d1c2c505411f565d187d49e6b094c0c283189e670cd430f437b8dfe0dec72686549d1307747444f27820618042204f118dfe1954786c37f1c9b1e844154de190161eb41ce4d5b855e2f362ad8ddc97471d3c08d4b8989821102395c72b0f5d2db608a8e4c969315041494b4380660472561cd7315852cfe1b883731e3d2ca61b883731d7d2bfe326861c955b01ec26083ca8e5b013420083aa83a7074c3968aff1e1a2a8c0148ac28e5b2bfc396802d16d9074e59481d30e5b0fe459c41d39ab62ca45e68b5516720f8c1f68aff1e1a08a40e98ac315fe3ccc5518f3500d21cb438f8b3f16922d0c20087fa83a72bfc78681d3038203ac7998aad07da2e8a556caad009a2e225d1c6eb179a1b6457f85f71e1a3ccc551804d17122bfc7998ba303a61bac20d86d903820fd429c8f028f671ecc1e44d5b95fe0dd41b98de096532bfc7868aa315fe0dcc1ba8d5b15fe3ccc59f8aff07362f345948f449ab708a46f04bcd86e62bfc1ba82371b352e7601683a31ab601a23b0c5990ec235f25bcc231005a3cea5b6cf0d15452ca67a68b7916da2ca45c2c26b1e4d2de61b98375046637825b6cf4d173a156c5e6837106de2de479f8b6d1e922e1413a8f109e9b156459c4f49854a3d22786c2351e193d2e3268a009e930dc418589ec9e8f153c3144f45809a3d0e79d83a29e831eb41d14f3f86e20dcc1ba8f3d853e0a742a5801b044d3cee3d7873500d53ce62cc83c89e6f08cc29d4f3581be2d22794c557055e3ca23dbc7d10f6d3ca62fe8f289e670dcc1ba8f318aea018c1134e879d0e066a797c4951e5b01641dc4f2b80f60282794c64b0c393c9e1b883751cb93c9608d8dd70c393c8e236816a9c9b073c0e08e4c9e43073c0e081629e3f182414f4d7384ee35ca4f7c32913dd3c7603c80a09e37073c0e0816492a3254c4a8832b12b93c662af8f17809a0eb278ac601020610fa789c015040d3c4635c835e9e1f19cc0ae86709e1b0dcc1ba8f0b80ae087a784c33b104d3c1e78389f1065627b2783c32f067628823cbc32b026e18bc14882dd0586209c3c287969e0b1c0c708c1e11c213c0e7818f0514aa10944944f05884e10844924f039256295c2118a6e8c1b2554501833513d9182e306860a8d4f1a043534251804a37441284f018e8e046a77fc13f02c91f1e0f180bb0f8e14b20d5c0ab03d206aa77ec1f107013bee025802d00d63be66ad839e9def062434c84d09d771bdc75d4ef58e2219d2779c0c3018a0092710c1f30e163882778c1730d02) (q (ReplayFast.packedGroup 6 0x3e242d08afd07b23c74009825f04110eb62608f5d1559026e1f680bf161a013c58784651622131c585809b07c62c2205fc04f161e114c583855908a62c1c28a851307323574581855d08aa148458a404f898e15e40278b0707ee145428b806915c62afc23083e5161a2c242438a5108020fbc585404f8af2063c2bc853f0ab2131c54c838d0796144428a85070a2e0e8c3d287af0f561c7c3e6874f101e1f7c2a38b110aba10145868487087e10f44578a5114be0eb42ff8683017e013c08b8d8b0ca205d40ef81b90e5220143f884030a55101628a85130732357422d84048abb145428980fb01f22c347bc8b028a8f15e429f84c70ab20e8c3d7874f0f4a1c7c1e585110a2a144c2a38a5d14be0eb426d8009022d151e2bc853f098e15641d187af0e9e14542898487161a0e646ae8b0301f2151c2ae81951af62c122aec0f9022d151e55f85458326045a29fc033031d10165818f2916290fde25381150dae144428a81c303961b942898579080a2c441fb8b0907ca2afc0d3819312e225d44b984a909b203644bd86270ce1101626384a70dae1454372857908e219c42a28a6308b2121c58643f7898e2a6408a85150386072c5888405162a0fdc22f8abf034e2c340c9848712e1101625386d70dca15e4309864b0ce210121fbc3e51612145428983f71622117c29f8b0c8a8b2c543258b0e8a7f121c2608a5c8a472aec015867a891f0adc2474521855e36f228ec3051ae9131e28a85171682374c58044c583a2070c0b2448d8a2a145c24644c3858a0c1a249c2b51e95124611a8e048797157c2ae83ca880f0194203448f832a1a7c6eb448b846635d221cc15d15c510263978748880f04546d843cb9682145428b83b2847308e46d5409b8982026a1dfc2c5053d083e7c18b4e831f01a46b98ac680d301a41f18ae3041e144c28b85a107b201dc1f183e71f122d5c59e80c10f5e1cfc7ba818f01422cdc0cb8b5287573a4c6c743a982b62ac207fc5fb0c3901a60348ae301fe11cc107c031167903fe57180ff04be39ba0c7cb3704c22c6a07fc06915c60fd407f8b3d08ba2d5c2ab8b47169e01ec2fd8f7507462cdc3d287af0f561dac39f880f014239bc1358b1b1afa0cb4799413187e217da080ce97014103fe571806908ea2d72060c559074502f62d1825c80d3024c5ab85150386072c28b877b00d22be457781a715f6155c05e8ae900620e8c3d78735090603045758dd31f1a2b74550804b045e01aa060cafb15f22ba42ab803107461e943d8807b0126070c0e581a7094e03041e585970b2a15142a183c7071e14542898407020229742ab803107461e941d480ff0e39040621b848081ff04c4080855700620e8c3d387230f561fb44078a970a2a141c2898af50732357457280ff031e18ac30d8d8f0d3e08a47bb8ae6831f124c3ed87d70eba200c0c7852309c50306080855700620e8c3d5880f0f5e1cfc3d2871f00f60e3c54b85150a0e144c26084c515ea0e646ae8ae503fa17f406086470c921ffc2ca83bf100a1f6410784910926013c1d5420f8a22145428b8a7d09b625f2080c5150a2e15842af8add1ba62baa060c5fd0a22070c30d869d0d3e136426e8ae71312028412f8f770cae0d9205ecafb16ae1b5c28886e5017a2bdc338864b018203664bc84db14e103062898a6a817b114c57a84c107da024c0ea81c30a262bcc04d8aeb1f1a0404550409b8a26145c2008a5280d31dec5a98069017a11b436b86e50ce2026a05ecb530ef601a405e846116ae11b4060864b1782130404981d50386144c28b8a5301b22e9c7c68ab907da2ef4080c0ed01be249a06cc40107da2ef2060c5110a262f2c5e384c114ce145428984a914b902f65ab8bb9017a026c326864b16ee05745d940bd8dae1b94787409b8a22144c5358a7109b6049c4bc406996a61dec5ab848b08ae2cf41c58559006201a404d8bb1177217ec1d187a5017a1ffc0fd8f91164502f628a85170ac2157c5848dd31741026e5ab855908ae2c9a034c48b00d2115c5a740698a8614fc5a9877b09162cf40188b570ab2141c1d187a50f5e1f3439f84c7153a2ee43938ab3017a3c9c21d84410016002407e81010872171c0348b090182026c10780d9173a0274118825f1a222dda107c7cb0811026e018818f01ba026a060c093083e0ff2034c7a50ec600c41178f4d041e01a45bc80c11d9d10e6289851714a502f6018855907461e9438f85150a2e02f47a88ba11ba62c24205c22f1df502f63428a9d006215641d187a50f5e15141c584a70a0e02f42618439091e02fc03c840a8987144428a8a5e891f145428b84390a3e003c5d0804b1ba62c22205c0930b3502f62e384c30d0a00c42ac83a30f56203c3d7873f0f4a1f3438f854309b2186c3238649100220143f887c9017a102c290848f0a8d02f60d880bd0a3a14b2290c7c903721484204472782b6122a2cdc5c707fa107c2cd45478a8614fc7ab451f88720ea438e451d8062136c211809a898f1dec2cc84c71f222caa263cb5309162d5c26085990a261474326815d098d147625d8a6a898f3e4458f400d89820e3c55687c10e4e1f443af800d088112365838dd3171501a60c780dd00d2026a245cb530ef62d5c36b86e50ce22a045c78b9f172e192c245848d160e131c58381d10a2a1b9428988d708f235745b182d902b2) (ReplayFast.packedGroup 6 0x842784c32d065e25b2274c4e91c3d393630b86f303c20bac7848e4d1dc528364fa82e114193d360f2852c93a7207435049cb85d60b944e5491985ba274a485c91905d60b9448549199232280248ac91506760d04475491591fa0ce448a4f4b8bda2f2a79fc4eb089e11fa799c32f12c53ca61968a209e1f08f411a82d69de325ac511833514913bae06484169dd3111c25049fb940627f426c89fa815307a405480ea9dbf15b41d94afd837a2bf2767c72f1079259e19283390676259a763c8bd1d8b22d425488b09d530bac50a4e65895228da375c6eb0dba1ba436a8e649d430c841b04e979156216419c887c9d2b1bac3748e7d810201fc0eb4e6b80ba0eda732c573044d398e53a84a914c1395600882089c4f0a8c16c4e1988f6120c70ac6070c5137ae1cc839308f137862758ef6960315b45804bbd8dc62ee42578bbd0b95377e2188d129ba7078c211852c964f0bac5934dcb8a96153c2ee4d539aa6081401c80ee828b0b541698145044536fe0c2825a9b470ce44d94445888a12826b2c1bb070d195637981df0ca9112622483cf099935762ce85be9a7714040d64d1189fe1af232ac34709be185c32a85289a13286419a81731d892f2e2b285888ba7175c2e94bc9897619d25dcc4af17712f065de855492870d1c4a141f783ee195a0a3c4a1093a051c1db4bbd87320e5424e48158732183c2aa42f385e63a84109881490df21bc2aa4bb9888a360a5dbc17f034d2ea630b86fd17512ece0ef88f0976313c42694ba98a4e19563fa87f3104a207432a86c51b252e9e043825a8eb719fc0ba86a50eb6066a5d0c825103a2e5630b8b94973b1bf42964b9b8dfa185c365c4df127e0d1c3654b9780f63cfa5cac6a30d8a19525c4c81d1dd52dde02c841696e7139c29947cb89be0d043e54b6b89ea14ca5b3c33715f12d4625c84f70a6d2d063808f7f0a592c9e19c87ca8293052416b44b1896219e2591c341104d1f8e3f18798963f140470b4b1b82ea3aa47634b1389722bfa3a9c6f70ea52c466f08d8e82f705ec0c28362961f08f46e34b0d888e0092585c06304452c2630b8a74960f185c7b6852c960b0a441614b038de6185c32a472b8e562a6a121c2430606164257cc1e515f12c062068063076d2bfe27a859a95fb073407547cb9b9634f43e54af98e0a39ac3e54af783ea351a57ac56115712bce00f80b48147012c5ce409f8426294a001c0a30006027a577cdbf0a592b9e063828495cb06ec0e380ea80db00b43d7873500d92b762fe80f905292afe08782a095773d9c1d1420180860802290c0f90a412ae62ac8e94956315646de4aad896e377a3b0c38f0ec120f62a9883c9553155c57f4a9d89b2389a166c05f05991d162128744908b06f44224753865e1d4a341c10f0d0519260ef86488a8f136c2a34a9b8ab237aa54cc5611ec92a5e0178f54950300c41d1412b8a0204aa13fc36d04fd298e38b8d468e5f05143974a5d867a385252cc22f1e99294e09e8f6894330cd4778498186a639f24bec1dd1cc924fe0ef8e62927b13c470c47e589e639523e5c7050fc9186e01c87ca84e310a430d408384e2020a46bc115031d22be0278b12905b15641d048058ab60e8a401c3d3019a105a3edc5650ace1bba3ecc4df1ac91f5e0f58ee8858718b416147cf94ce249c2118a528f97090410247c983ce3b7a3e3c06107691dee0e281bd034d1d7e2b683b68e9301740eb472f842e0b5a393ccad17ca037c602468584823812341c1cb0392182c1514651872a15d46a4464989b614a22a2c4a90a89191e3f587ce857b0a4415e461d86b239e22e9c5d30aa9186e27383cf1d5e14e40dd81bf09a61b743b445ff8e0a20b22e3c6f50bcd166e0fb87190a6d165e3898f6e81e310b406481f501e1151e0ba85468b2b077c0cd455d83c6108c776454783be06722a2c6fd1dc514fe3fe87a11a75148e1198f768a4317f414945078a22144c533897309be29b2261c0fb171101a62bc818f009e124403444079b7a03dc07d8403169d101617a81668807145428983f78c0e113a034c11500d2131204dc6090c5101a6034846b167901a603483f71ae6131c2ac804f0af2063c248803301f60e8c3d7874f0e6a19ec54f84670a8a148a034c0690136013a034c40300d208a47bb440387ee2ccc0ae8ae301f619ac03482291ae6013c36b81c3070e130c019855907461ebc3a78dbd022e2cdc0c882ab159501a66b984c70ab2013c2bc8069031e12440198f45153d01a6027840300d2124455440698af2101c0344403898e0f2c2ac857900d200bc1d187a70e4616042bf86fb0f5e1cfc39a87a50f9a1ec41fb80fb022a35cc253804f0a22070c0e58517092208cc101825f0cf6119c55d81a703260eb449e893f0146170c21087c687ef11545a740bf8466081a04dc23109222a92027c579031e131c04d8b070af214fc2ac83a30f4a0fdc58880bf161a013c5878467162a17ec1f38b090f5e1d3c3d880f50dd207541fd83f1157e2c2c7aa807b08022c141e485930b322bf4137840305160962201c55d06120c447ac8b0287ef131c04d8b070af214fc2ac83a30f5e1cfc3d287cd0f6202fc586855d07ee100c58484c10882150c1e2840107e62c2a201c0bf161a026c2bc8b070a7e15641d187a50f621f343d7873f07d20fde2ae85130a2e2afc0c983ad1612)))) (q (q (ReplayFast.packedGroup 6 0xe8674c83a08f37121c78c47818dd21b5c1f685f685771be417588270f362e843cc41b385c20a44340861703661e0415d478585fe34aa0d9c7850f1a06ca1bfc7771a7a0dfa7edc6230aa93f662e585f69d5715a41d94187830e3aaa7e3c3571ce53ab60f381649caf12e47ed4b7383ea0e0252fc6d31b05294672b837c8d330f3c75643d78d2215541eb84d28313062434c831c8d2b0c0c1c14535872e3f1a0dec41f0d2a3f6452f8b73083e1a547ec8a5f14a21b4c2728ecb037a14d2528c50f0a1a294452f82711fb13aae0c1802494bf14242878a551fb23aac221850d0a12297a755cfd9079e107c7ec84eb1d553f761e787689fb33f6434a8fdb883e13d46774fd98a1614245334fd7838e1352751c415082e1b747514eab899a133c36e8eaa9c9306247244fd589da3d4a34ac4af0a1a142425c8a5e8d231a4434a85549fa7173c3b44fd18ab62a02711c7151c453f3e2b386390aa93f3601f80b48f771eec03e4fcb83261f047e4c7ed09c514ce38885329f8f16842aa4fc580623ef41e6c7bb074501f6287850b00fa16641e64fc38a1a142451889c706662a1a7e0c2b515513ef6287850b1f79185630a87fe8877142c28685fb08753efe3e687dc810b01fc04287689f7b01ec1e34647832610f432384e29f77064c271443d8a16143407d843c8fd30f1c3d887e88217042c0124fb98c020a4a7dbc70d07053ed61358ed496f3012c5bc4fb3808e08227d8c2030c3639bc11f8168997312d465c45af8b5e15521dbc063076d33be0f985348a731c542e78539037e106a2cdccef044d05b638b85d102da3eb2218c4e50972166a1dbc575076d0c4e31e84a285ef174468a8fb1050d05b617b843102d90bde38b8e311ad63ecc2e887170d760e24337851106de0bdc2c78d3f0b761f6c18983629f6710c47584fb1819609727d7c23f04050bde1438d0d00b608ec2b58fab05ee08927d6c4310bed180e30286030ddd3eae11d85cc9f53076c1a480990339112634884489f4f1a3c1904f7383c23c3619f837c864f0784193837c9e0b18cc31885549c9b16cc2aa4e2585fa20d26a1c42f0b9e1c542fb47778e0238922a2c6fd05d63c342a2427f8afa1bec05c8d430eee09fa712c1e3084e14b2700c6bb034d32e631a84a289fb16841ec409f813e12e427e4c0b87663b7c586c5710ddd28de3ed85888faf05f470b47198e321f5a51ac0df1815027e0f684fb07ee027c25c81271c2e38643bd8d8102ce249611e8d74815f3c1c057492399720ab4631490b9b02069a367c1c71c2d00362fd800c89d33a7414585db1dbd0fde38884bd0a6d0f862148eda861b078470941a392462692090c48307ee11ea074c1e106f902be5208325145d029e09e8162813f12e470080a7015e13ec69f81ed0a22166c29b853509fa1b4c36886d90e22107c21483e109d2027c1ca80e91ee601645868d8281d30e5405380af1a023934074805d0249027e04f8120834306844d489b30676270a0d0c19f13e20cfc501419f866e0d1452041218242029c0578d010f9104862a986291bd503a605381a302c9027e3698ebd0db21bc405980ab014e02bc04f40d59c4a03a204fc06f0126067c05b81c701aa027c18681a1064606a409081251f4a0cfc45f41a19c22242c0d0430d947e28d451b8a3d148228e4503850f0b8618ac33f836b0d9e171a0d0ce11125624942e1811e833f024c0cf83230342075c680884b115a22ac45d80bb1e09067e7d381c5033e0c327d3c14b03513e9643580249dff152c7354e4d9dfe1f1c0b2499b8a9216fa491c9931336268c4808e4d132d04e609c813d12453e8e1dc805d0ed13e8602c80749f3f0d5c6b04f9d83b60d2404c8b1a9f37167c2df4f9986b23982719c0b3035901a60348b569a2707cc25e87111a25047e3818e3306f1046638785f6800b047c00281189de315a42c641a3816602ac0d14e7b8326065c610432b86563bc2526c7010dee29325dcca7314760d044ba42cd821a0b32222c63908892d460f98b50961700b44024a158c722ee20a4c641029126562ba8b0a8a3f0e3428f42e786da39ea171c99505c60b9c1778a0685c728541718a3e9eff17b47b74f6594de29a426d89769bfb1bf429447eb9c06193c3298cbc8ebf01643af47a980ae3dfa2b7c4e10fd61ea2110c56f0441206640c837e8bcf1c046fe85e6932b265c4d182e513293d667b2837e94472f6c63b822f1875251e4a38a2295fb2bf40b2481990323d627cbc99713220cf449d4e139eca384a7cac9b114753d9640c8f649e7301f479c4f938ab636f27bfc56f04453dee2fd861e9edf15942c6406d80da0e82511ca2312d528867b7896913660cc45104a2394460cc44da4f6f9ede0cf419489ae9edf251419389629edb05d426d859486ff1c0c1bf4f69981219346054f658e06179a7aec8170bc9380e6398cb70c9a32e24d8c7011c0525960f287050a5a34f470749479362259419389469eb31c0c2f14f578e06178c6dfc8191c2526c619e8329136128ce6e18dbf1b4d0cae519832b06822592519ca330652262a7aac67f02ea13742644abf863e2afc18d4bc1977212bc5e04b078dfa2c1a577c6fd09522bbc2a249238542154c680430d847a059a161c1c5039a024468041b3858606cc186490d884628d2406c923068e24323c7c291101a1e3c50c405180a2) (q (ReplayFast.packedGroup 6 0xd5c10444d5802e08240f58553004638e41c382a309aa1c4c38c8f250aba13e417a88948abb0bd444944f99ac61fcc40e82f51132222444b8681065e364a26ac1b310ed12966c8884886d7005c42a82f3040d0a1e386835b10aa07c480d41379156067427c86b11c72212c80f81370176232444e8597050e21fc7f188c6826f407c3588e391096135c09b828789ae154c0118597054606cc4468897113221dc44486f30c2e1a0419a86a510721fe427584f51122157444941b383e20bd409e901105a904de80f81b31c7200742a6839707320afc09b816f02ea05cc45084d50da21b747188dd9044a09bc14341b3872a0e64284850d0a1e230c46084b3204904de71c81db203e12943fe882b0b2e0dac09681370f0e06cc3a988e08367165c426833510de06cc43f8fe9110521be46e8fe9118d1e1e1ca8399115221e4453889f05c218b458184a7093d0dae2a9862910560dac39481b90ea21e1c3c9886f115221e4453834705c218b4581819b094e04546dd486f90de221c47282e1160921be41d8a190522280437986a6894b0dac71c81db203e1d740968137094a2382436c4af093d21362cb8137025a35ac191884d1102227c0d988ce909b0e541cc84b3093d12963a984a5072a0e6471e8e31109a23323a9c395073223444268e30894b0e541cc8e4b1c6240a436984a511021d4c44f484d8da61292358cdcf1c9615442df44f991560674426884b09f20634141901f0e1a376426b8323069e1ac4278902910da21c446a88c501323b9c6ce854690db076c706886d0b86179a358c1db0aa615442a6886f1186228c46d8099017610940b98e2e85971c3468b4283804215441418a631fd606fc1a7825d1bf50a0e3868553004600842a8828305e60a846b2825d1bf61aec73f42838e1a00842a8839707320b2c1c3834f0d6209741418fd71bf50b2e2e88375037e070c4428d150dde0b2c6da484d9f3222aa424c01704111d167928cfb05ed06760ce884a8d372124771884c833b22ac0ce835b0d360bfc3a2469b8e8a3b8c1ba8553003a00842a8854d11b2174438b8f2519f6097434d82f71a1a08941658dec91b3407c6e783571ad60e4c1cb80b3202d1d160f5838103d6298c0fbc55106ae16fa0cec8ab03ee008400b80b511b2409c3a28093033a238c2de88a5914a237a471c8ab03ee008400b80b5204e407c81685bb086a32ba0ced01f205a38e442f819c91b3236413688e2833b076c742819d11463b4444e4e8583b61d5c6a687410fe624fc74288c2a04f07dc0108017204e02d2817c6d1099940b62dd902911b6109446150298846109c4624745a03e216c010801703ee1d1405a502784e635aa3a2c09307e616ec75888630e8a21820fbc1f711c1238e1cb83991d6a13340e386dd1a19238600b820691b30e5c1cc8eb5099a06ec3688386914b136c46c48858042154436e868f04ba3432141c023003a00842a8854d05ee09740c582251bf606fc0ea81cd1a8e0b2c14141f783ee392c2a8902683ef40a41798393072e38e42de83fd0b76107c44a8863114a238c4428fe30ea623840fb88daa057391c49f5029a03e177c1c9839707fa38f421a50278b7e1c347184d658e1a0d3c6b28da690bf217c26e84df11a5217e43084d910bd409609f849e955b07cc556502383e60fda353c3350d4d40863138dea9fab0e5c1cc8fd4a03f176c1ca839701a6107280ec5cf08293b8e0bf8eb49023034c4084cf199e2376a324c17303be1bf425486490fea1fc43f988250f1a353469b819b054e0abc7714e8f85fa3a3a4f7ccff1ad125461a0895092cf25444b389eea0370bd46a34bb783ce2eda80cc42b076d405e21a83fc9bc713fc240435186a2378a29ec53d079119062b886411e5940562578d82897b12f43888f810cf12e262b886351e591d7e2e7875e9647137c591834117121e622cec59d0b3e1bba809c5b50aa940463698d46a01f17642aa85a31a1940363688610a0171c1c33c500982263482800c14320013ba631a8ee8a00f1b8c36a8678a00b18842aa4d9186ae3642801c3d10ed1400631a84a0988f192c62342598b4609627ffc0310ab2158455d4f3f9e7e120a29ac6070a693ff601980f91a3b347408d4ffb8da61b8c2fb4259817a0964043828a896b04fc31a84b509412e760f18b9c9ff312e46774de99bd200127fbc3ab105914de0f880a689ef13dc38585369ec715847b14ff5809608ac0354ff38a9616227f8c71f1ea1389631b8e2481ab078419e809901a93fbe17f8efc9e130d1c30b86aa833b05cc19a819c9637137458d46958e261a526bccd790c5125860ca895192a2259c78489609c030dc40e081c906de09d41ae8e0106bd39d628a8e748b1f152c2c74de1888637827e3c75314013c960f58fc6889717ec07d8f248307060c22584ce9fdb312c62d830b18cd042e01b810a9d171be40ba84dd1d11132e2958e8b09953fae38b83829fd3108c49f4fe786b23eda7f2cd7301dd366e1108d9b0bed3d762138f5d1ac53f8e19781b29fc318dc33c4d6d8e021ddc2138d6c9f73040c7dc4fdf8b0a155227ec4fd07f93c660bc81a493c70a944f14e99805e064405046838cce163a18bc13d06e61bbc16c83170d0539ee73d8bef032a2fea69ec561058208b42c088070ec603d41088009052534ae0fd80790e392e8628a85171d55) (ReplayFast.packedGroup 6 0x7d442580a90b7a3e92054c103015221cc6b685b7117502a60818b9d0ffa1e8437e827901520c9c707833d033907d64258423084e22b40fa88ba826305b409b81310b6e22d417d88ba826305b409b8131116904de3858b50826305b437e81ef1faa040c2a98023004215441c9854d10fa22cc09b885909b62c9c05488ab0e1a1874435825b0686353c3248093113613fc09884fd069e28cc6cc8b5308660e1415082c7058a177418b413790fa0e4c1cc81270a061204309813703ca0bac577419d8206008c00e8021002e21f442c887311360bac5b389811f4905b645f816d117a07a431588b082db212443e810304be09b425c88b50dee154c31488bd06ce20a441187f9103a067420f81f71096374c3bb816d117507de20f86f707260e541cb8eeb015a0ff42dd84d70a023c24772419d8dee040c1c983991e9a149c49f8b9d1156135c0fb848105be049c5b982f7069606721b3c10316060b6c17582e11156222c17bc553004606cc6c68efc85bf0e4c1cc847902ba120215ec0731b890a1e17787ca83d312bc2524131872a0e5c098416f93a61fca081c4a7094a040a09bc35b1155040e08184a707260e6417b816f07ee0a1c430847908f610fc30981151106237c1a381e911b60af409b88d305be1d6441c84c906d50b7e0ba870f09aa066c45581db06062bdc42742bd82de129c08183f7050e07a446d843f11be0bdc4308883068e0e641c9847b022a11e4309855300460e5c72484cd11460a8c6e68893052228643c88783057a0b6c16f8d870b0e21a20f4c16f094e040c1fb8287087e237c441836705ee21841c1850d0aa6008c1cb83990b861bd40f48e49099a228c151867d1b9a224c317878e83d305bc253810307ee0a1c21f88df0dea170c17b886111060d1c1cc839308f2184c1b383830a1a04dc46981750cfe361441c88310f2a07a4400416f8a323b1c17b885902de0c8c2ae869511560ce421f888682df040c2538393073205bc21f847908f6184c08a88bf09b6077c37b875a887f040c253902082df10fc0b7870506d510fe08184a71bd505be3138103094e0e4c1cc847b116605bc26f88be82df045430983970732392475a84cd164a05bc33e8dcd0b2a1d443ac878d10721a9444388a91d8222621c1c2f70206129c1c983970732217423c847b0c2604544408383119a077c1fb862711a2137c37b83470eb6232c724889f164a34246e68291111d0fde76383838732129c081839308f2154c0f983f709ee18a217bc103094e0e4c1cc82f685f70e541cb841f08423bac45642958c020a52081c67b0a3213e47628102827307140b341038206140442c410389f219ec28c81031d8e154c01182a1002e081c253802105f618dc09c8e251e1e08dc0b484750ced040e35881030d361a546e688ab10fa0b74445410389f219ec28c8ec70706005c10486b1087e22fc358801704120e0c21f8719068e040a38cc8870aba040a21fc26b1b85040e00b8207060a040a1c1c6b10d36005c1038695060a22ac08183390705040e1ca8399197e33046618d8b090e040c3008fbf087d1ac600b8f8a8d3719ec28c84a7094a3b1a33dc4f5116917a60ee8e588abb0c8c1a0855c86cf0d9c1b680a910e9175638185e88b87170c2e288c3203e21d22b1ce8701d1157634a88aa89f3129c25244d583ba05d40cd44c98cfe1be435244a5872a0e64812448981323a22141c63705a509b61c98c9304da0e5c652426d802e3e2c642826d002e3e047c58489050601ec0188a810f5e1cfc050818d1dfa3a5a244c26d0ab223841208cb6852b040c18582950eda35f2212c17d06310a0e00b820704da08d411e887d084a3bf4455828318e510966bd8c0487070ca443c437592a2259a1b5c59711550bde093847a85e702b410442c98e260e0a143c7111ca10a0e16e82eb1116389445e426d87260e545f288e10452324c0168c9f1df219ea11cc6db0da219d2028c56300a1089609f886c82db05b445641f789ae137c26c869a83eb10ac0b641e9891213220b6c395072e4072098c42d1dd502a6054813102da22aa0cec85710ce3f8c42a416d8aa6008c4248e390546031c00e83930a9a0e642cb81b30c5205b41128ae705161b546b08af704da34c40b0815908fd05b60638e311fde391436a826d0ee904de42f88a510cd02a6054813111563f5473c834f0042154430e825d0eea1ba406385d50e1a2bdc0fa8375004615340c581d71c620b22054c1311156154c01180210aa20d6c0548137054205b412e8e0b0eea1b540fb8dda826f02a41ad80210aa20bcc09b834d04ba382c0fb4137818e00840548d5503d200742a8854d070e0e0436a8f4f0eea05b412e40a98a9a364417a80c71f3e02a46c886d504720a2a098c8ab033a04dc1438501026105b61a68cf08263238417f884b0262218c80f885b084a214c26b801702da219c7f3820882db0e24430839903e2351c32b83810da6219419182e11752129c2548d8310b904c615f816d0262392c42841318e2e17442a881eb1e4a33ec53182f71b6a08ec098416d8e2e00742a8854d045208943a2801d0a9a08a41128d1502da212c80f885b10a62184211816d10c206fc739832314c60b6c0e684d70b2e21941b58ba910ce3e64141436b872a0e6425384a9093e2172143c1371156067442584d7002e0a1c1b584a509aa))) (q (ReplayFast.packedGroup 6 0xa9c155819316e235ec56645818f4e1c8c3d28763079608b42c0864d16de2eac160805088730ea40c781c303a20194079811502c50ea607981d1038610e41d4846d0c3d0eb63d887cd07591ede42584df09b2255a1d4cb3d0f6e0ea4114853a87531edc21c815b075210e43db846f09ae1b7c36b85110a2620ac35e89fa90573dd43db43a9898e1edc41582b307523dd455543a98ab60ea4417c02d1e8920ae21c87b708de2af429d82371df62c523ffc7ff006600b455047ff95d200ac55747b781e60744341c1c30c3f1a140b143a988720ea4237866701e636c430d82410b7616421d4cba1171603cc5ba84d717560ea42408aeb1f060ad45e68b648753156c21c8ba108ae2e9430f83a907461eac4078f751ef61a7c5bf43a9974200b41d4461f81e62dd41598bc48777145428b85690775141e243882f0f6e3c52263c0f3166510e60e180f303a21a140b5439d83a2070c0b341fd8ad61632079c0f3073a122c0fe84d709060f0e74088d6873b03cc10580690476217a0fec16101e61a0c0fe846d07f2135c0e181cb034e03cc26b86df0dae141c29186bc83fb07f441580f30d0610e426b811509023e0c5978b570ab22d741ce87ab101e1ebc3a782af0bfa1fbc30f818d0d3a141a0fec82b16ae03cc10584c70d062e7c5578557009a08cc46b818f10c600ac5b181fd055e03e42fe8f01071a0f2c28985170e3e1c743ff87fb00ee164c1e183d9171d20ae07986ed8cde3eaa341c20b0dda1b7c36b882b00d208ec341440980d6102408b486581b229aa430c0331bd11eb63d68a9a905f121c417426f8b461ae413785be8a0f144428982fb0a0e136c26c897a90bb037c1d0440b89522992079c40b047e08f4430878101e62d740c788d709ae12047c18ac7167a208459740f3881608fc11e83f30dd21b5c2fb81d5038603cc288851710b91e063c081d50a22070c28b886507de03cc42e486583aa14440e1851701d610d442e4861881608fc0c788d7115e2d5c11e822903a2070c430886510ce11ac0b248679af6135c289851710ce2abc54f8a9b0f4a1e9c3d887cd0e4621ac22a886909fa004c7c5486b955e0f2c6bc86451b1d21a655b80fb075a0f7c55948679df62cf2432c6b910c30744205823d038608fc46b816508161b5c0e1838709ae072c11f88d70352063c457823d04521b7c235866b10c2219418e886712c22aac77d8b7c90cf1ba428a86e50a2e18942de85b10412155400883b50aed219604d8609054200542de820890c31b94529440b89ae074428a86e50a26102c42f88d710c235d41038203002a0484432866b05b216f404d486188161b940e8885f11ae218c16c886110cb12ec183486389ae14542898f791aea1202430c4d710be235c6ba84828817102c42fce8109ae145428985171aea081c0098015007e048427e866f0be61642205c8af11ae135c28a85131aea102c7898120881735d4101816116ae075428885170b7606bc21a8f031726102c55a41af815a06ba42ecf031699216e02587be90b32de44164857803201d242ac04b009a131a429c6d10db62f22428c5ad0aa9213e2d8875a909b0334068872488970ad4225484b92b21374502484981323412422c6350ce902ce0598b1e907b079c70b8127027120ee6a68fa88e9301843a4483989ba3e72419c0991c2116a60bc81a684b7023c2d4825a9063079c6d981a49057082c2b9856b00d120a6068802487ef13bc0bf83f69047265420c83b6899705d40ef84ca90030004004811a8fd71b8c36a86728f7f00ac035456d8ada2c3200bc017201d1e5600b90048f23005c809478f802e39323c3c0171d6d042e00b810a8eef005c7ef4775802e3f6a1ebc01707ad1a4600b86908ee3005c7e74187802e061a3b6c0171e311d8600b8fd882f3005c0bc475b802e3c123a9c0171c9d16be00b85ae8587005c1614297802e0a5a2e9c0170ba5094600b82508e8b005c7794125802e0492392c0171d99176600b85d88e33005c42246fd802e34ba37ac0171ba9172e00b85ca8d97005c41946bf802e357a358c0171a911aae00b8d028d53005c6804025802e00922aac0170aa91a9627a8ff88d371b742fb45d58b8a17521bac37706e919f66b98e00873f00c41cf467b86823a2a1bfc1e506fd198e2568ee88a731a345d8453785ea14da217c42f0a71196e3828a4c889313ac2244649837a2bc2317c1bd169518760de8b908bbb06f45df45c3837a2b522cac1bd175915760de8bba8aa7005c6e845518de62e522a6c2db0fd514fe31d8ece8a4f1bdc365451983f61d82281c63b107913e60bb8ea6819303243b441038e02040a26ac83b0f4225f2252c7bf1e7110fe0bf84ef1c2d0fde0f38eb8873300c478e430186020b221cbc1eb1ced0e5609f8cb8872731841858c52870b3e9c1ae43838df23dca1b5c6ab0d7e1aa21b3c1df09be37f2193c4951d390c5e32d86630ddd0bee539897509ba299a17bce9d05bf190441a427980661c941d1426d807601d20fbce7b1b9107d66098cd5032630ba0f4c1df03ba076c48f416d888612d2081c1e3084e399a010c7050041005e00b81031092097c0b6419d883a10d20b6c4bb04d904c636e86bc815300b47a1402383ce069200bc8bd002e07a445840218a7e3d3200ec5591536157c3b8401782da04dc45a813102da008c00e8021002e) (q (ReplayFast.packedGroup 6 0x19963ca87ea8c7f18fc31d85548cbb197433281d08e77157c39d48558d5e1ad40e8449b940e0b8451f406180c2126a3ffc7ff10aa33743278cd890ab19343298cda909712e40b3482b8eb619ca3ffccc9198e192c66247ef9c7608223edc2b314010d9e10581d306ce0b3c26285548f7312b474e4781838e06fc0d447758db61b4433947498eea1d244b44775867e0cf44bd47658abe1d1a107c75b041d1d2e35984028e930d2452047478ab22aea39dc5591ece2a02395c75b1ed5057e0af8151031d05e60bc818e8e43042401246fd8866354a377c05316ed1bb6354874a8dd30b8450446e585ca280225fc4bf1209150e1fa83ed1ff112fe4dc84231379110625d80ec87b3150c2c98441097e0f6236fcd131e05051e31a81468387070c50040ed8eea03b236bc36705411afe48d8a25084628a2341c9010846266230fc9170846283a305c90d1239180e4978a5b084629ca050c07b032600bc050873b000917f634884d2823b03ec0c9802f075a1d1c08e459d907e17ac7bc442193fe27dc21089fc830b137c26c8972830306140c080248937126c748459b837e394a2c7c373027a063a2c6c4af1d3d017e02f805b031d1606089860f174515ce016885c8adb013411887be8a4300bc0c98d228a2f155c68345158fde35bc40245138d1e0d3c35e4511860a05a2027c04f0e91131e027856c862f013c18b44c5809e1672246c04f0f7110e60278a36880f013c73e4403809e180a1e5c04f18150f0e027859a877f013c6ff414b809e052a1ddc04f0fb50d9e027860a86a7013c7704351809e1bf216cc04f0ae5083e02786be83af013c68c41d5809e34d2083c04f020d0416027810483a3013c377418f809e075a079c1e70ef6059a076c75b0ce901a602786ad0d6616c42b98554809f013c076818e809f01a40e88033009e03ec68e404f81e62d740278b5308b62d3a079c0f3041e2cbc6ad81d081e707442ad80f281db1a1407641d1809e2d4c1fa8b3c8397152c2c641c393fa12a44fc41a38ab2379a07bc5fd058214846878fc081db03b40278b5303a2070c07b8db081db03b4114823f031e068c5ab855900662a9442a81cb16ba3cec40241cb80d2101a0d1cb3d01da08fc3c040f380d2379a076c0f30346063c5ab83c300d2013c5a98f771b6e0fd43ff8ac701da119c22881cb105a1ebc3a781d5170e2e0c07d8f9283ab01a40c8811d01f62d3a0e5caab157a2adc54b8d6f153503b60e181cb034a145c0278b5307ce2d5c0ea8ac716fa2abc5c7819107e203b45c980df11ce23d411784010919068e103803f002a080c1e183bb05b20efc2c78069140207540e180eb0a220d4426284a703460d641a589ed140627f44aa8e4706cd068e0e886e5060e389c1a981a286a307440e186e506ae0d447138306877f070c0e883878cde059216cc3c303a2070c0b286d703860e1c10381cb0776005410186df03a21b94337830705b2163c151828784d60c7a0d1c0691402144428a81a313fa25544f8828714050eee1e186ed098903ce1e184c480d301a4027850116a501a603480f3009e2d4c1cec6bb04ea0e667bb82ff06c90e461338202871f1cac028423b8a020d9208bc23b1ebd01a61ce804f16a6045c034845b1f062dba034c39d165e045c07983c30dbe072c59b8069063e0e3c342823f1aea080c10387ff04be004400a803f07763e1c5d58afb178e2b6c5958abd173e0e3402680fb032234ac39b8398871f1b7c0e58069063e045c0278b53077e0fd40c7802f07962d5c1c78bc716562af45cf839101f607ec03c88551c0e20b21e5cf8101e50efe36f81cb00d20c7c08b838f1ae62b6a1c7c0f30dca18241df4069966e045c07983c30752100c5ae86091f0201a421c8ac701e63e041148aa500d22d5c1e5818f1f1221545a3807b071e00bc0fc8609169e03ec390871d0eca1cdc76482bf05420054104825f1d3110e60fc818f16ae3e246ba82070ffe005415082bf154a2d3c5638b4710aa29641c880fb172d100e08b80f30786100a1dfcf87077e0a7c00a8a53040d0ea601f82690411045e08b82b7166d03ce0798b32873b045c1d480f3055e2dec0278b5308ce04541ce43a99f02045c08a804f16a607440e183a9055e2d72201c68516ba013c5a981d103860ea62338164822f2b8c07983c3166503ce079868505b6045c0278b5303a2070c07b411785b6074434180f281ef11a40b540f3831e0ad45ae82db03a2235c0e18167009e119c5a9404f81ee0ea446b80f303a2070c06c804f167903de26383a90dca03cc36b867316ba0ea40c7849316ad03662358166809f013c01983a9031d013e1d48b570ab20e8c3d7874f073610e407984d70dae14440e586e50a26235c0c780f7009e01a43398481022e3e0c5b78b5f154e19346f88a6b0166036207bc3a9031e235c5ab855907461ebc3a7839b01e6135c10580f709023e0c6d88f8d022e16045af411781e603e408d82a7055e2dea07bc0f30dca074416b83a9031e2d5c2ac83a30f5e1d3c1cd80f70326065408b861f0805045e1d488d709ae14542898f79022e11ea201cb611af62b2a08bc0f30dca074416b83a90dd214540e585170c120a8414f8015003608241da85770aaa095477784bb013503de08b80f701f203ec2018cf516d1187e1d4818f16ae15641d187af0e9e03cc07c8dbd022e) (ReplayFast.packedGroup 6 0x1b540984577875e15da3c7c2d90f1d1ef62e2811e8ecf15fc2504747921e109c4fe46e982ba008a35ecc4718891ac635886bc8ae701e42b94635827e128436985ae8be317147ac45e182fe133a0cec3df0339172e2be85e08b5f1b6c37186fc80a31d9c028458393ca27fc4c989fd121e273c46787bc8aff1b6c37186e70df900f62dd8583048a15fc01e45838b7600f42c3857f8976080201ec635007912a65068a4e85c725d4211896e80db012c2b0857e807b01b41228887007a16b43a388f105c5101e0f18848829f25444c8403d8b6e16ec0368245110e25841fd809307e6080434d83e9007a36cc26984a8807b10cc01e8157029e3a5420386d90bed075615282b318c901b62f9891503aa16bc6b985830452221c24d806c86271ba416e82eb143507567378d73122a160c114888700da07540f380a70935075648a82290b0635cc036888703aa0d9424d88350c76172c18941d5922a08a42c18d7300da39bc10480151b66221c24d8dc1106a18ec36986e30c7e0a8c0ea8e6880db1f1c6348bdb00da156c2f8463583ce18d24b3cbfb1902037c5ee49158b76080a2d7c8350c76159c2d748f18c7e20d246ec84d0b35126e24d8a0113ca0b944f8489f802a2bca31ac1270e32058a203c407007912c631a84b0889719342ab844a8e931d2444f40d18ed2239406883b884b330f41158bdc83ab168c0ea825891332fe4625826118cd1d1e51185df11321d1a406c915101a23c2450c8dd114122666348c3b1ffe31da3a3c7471821182e3058a3a85a30b4c168863f039a168444c4961845236da3a3cbd1181a00b45fa856118221d1c606467b89ba2a2a2bfcda10afd12a64ce893b132e19ec4d241c3838612a45dc495785d2265c4c982eb134501761dc8eab00ba400a4a9cfa31d55017e00d805e92a3240404c893a87670edc1d9406180c21072341c683133d223e7cb888e929306fc6b84201840205a2174c2e9147e0bb44f84943855228023e3cd8918dd15c61dd8554876705241d987c70ae20b5a0c5c5db0315075631f81d48317034c146405f8032062c02f479d8c7e0b4a2d3c5a50b4e075a34cc4eb0d3117963ce88130bc917c62f688510be22cc42018c78928315847fb48f58c6623d248fc3371b71246e219890e921b18d47b5490b8b8a26c247ac63110a1043e087831e8daf1b5c699810908f923962e9841491c7262447d84271319237646e8a41068e25a2470c54f0b7d237e51f857d1479237619d833912f502be78380af1405149628d85251cb1236e2a68a0091b3309415b8cb291af1b9c36c867891ab1c447f046738dce1b6433948d3932227042be89be91a3131435685be912727f401089f0821b33d4304810f021a224c14f48cf9402264c2be89fe919b1c1c33948cb8d723eda464cdcb08052106420803300622fba463c6270ced20662e28818918b0d2419e89f490571c1c415489f913e26ca433c37310cd230e66a8c17032230da460c9ef1db519c636d86d10ce122fe37186dd0c22174a45ecd2d1f1d22ee27a8482916b3b944ba454d8a9a380c63b864b18f122ce2e9841a90832ff40178c22906715f463b40c9885a03223a9cc7117f231b463a811d183d1bfe31f875281ef0ad407b46fb867a20ca265c4db09950d161a286fe8a2b00cc28a46ed83be210233ec26b163905060a08e2a8a271c3428946639eea19f20a1c1430cc50b6610582d88ac7076c2b143a1805a0e822f0c6fb0bc1122619e84888a8b077c591421d83ca15120a5c1e712150296693821d1029022e0f380a50dd9021e043808b029522c638a8b6a90af004c42b44a989520ce41a38e65149d0dd61ba88b08fa73c9c3e98fb88d571aac16a48b19e0e290224dc49b05ba3aa2457c2671d4122b63ca8674915724ec4d28341132d22a64aa88a5914a25e2413c6f91f0a209a254c971095225e2453c443099d22964b1897b1fc6257a451ca7912f23f1c51648a192aa27c41a08a0282df1bdc0b7852a886716ec219489d8c6a402a42ece8d04891bf642e81d085df1bfc177443388661bf40398fe486270dcc38483128dff1bfc4a189b685770cec15d42ef913a26aa174c2e905de280244fc9c30682251237fc33b067225221bcc6ff06f122764d389ad0f9625021c2c38506c90b660e982d885f7321c0c2c2fb030a25ec26d8a6c913726944cf84df127522660e280910d55225e1a28953067e25722bbc63d0aed22566018c91196630946308821195d224e1b8818e912319cc2358678889700ac22541058d5200940828166911f265c4b2899e911b265c010899e911732245ee822f18792226604826118b10d1619b8343068a25b2189c5ab0d62219a113c313044d221e0f88a628d7718fc71f423b8d7608ea30dcfaf0c363c82442c25b07f9220e0be835e910307ac531487f8e2a07cc6ef487d8b12266c35a86af087121e637186d50ce9217e8048d2683ab0dc40e881d510bd18e6384863903a121de26285be90eb3d1c2df46f5880618a231cc4c7077218e437a48739a4e3a721e9c3d30ed121c652089f10c2e28fa163c2c70dad1a6e368869a90df004c104486d802a0822435ce6f02d121a65098fe314e90b3e02783b8858f0b3c163824490cf18fc0e84863819e1c940b24035806a0efa2cfc59f10bf1a4c2aa485d9cea18f42aa46e98dd2291a3f5c7151f59))))) (q (q (q (ReplayFast.packedGroup 6 0x169637c8f0c8503169414042c78da60b1a2e5c41f0dbd0e3619f8db8803b0e3400e40a5814a052229fc53f04321e422d7c5eb0d1a0f5405e429f853e26244c784d91309160e6408c03032e32ba098c1311ab915fe4cd88e1002d0bbe177857f112d0a7e33584df09b62a3a087c2a1021e0a7a0d5c1ab118515fe46282ee8ae731a45fc8c4b17b631e42b98c6e8aa7168c5198e5c85030a045d345518c9a145a0a2c54b0c760512298c5530bb234321c9c393190114b67f887a48a4f1b4c2bf41018062040228cc1e3176513ee2cf831e89d313ec27442ad98ce31e41568c5a89f713ec61582b1191513ee15982b5184113a66338c79056e307a245cc1501be2fb218ac769082e175c1dc42958e8e27fa128c0230a3a0036011800d1ae904765fd8c2118fe321c08e8c82849f33fc4088834801b09d411e8023001a0fd471985bd07f20fb4352824f03ee1ba447188a112ce322c30b88fc849f07dc640847f03da25720fac7c70ba61da20f6ccb30d3e32ba0e1cbd717ee037c62941ab835607d20a6cbe701be301a006c00d0a75041e4268768801b3a0400640cb909a106a006c2750b6a16f401183f907da0f8c1fa825f08c200340848b2908da056418282f919de049c31a871b19f20a7436b85f90612032c6e5884d082e041c06e8315029a070c6448c4d191631fc61e85610aae14620a6c727101a3212065c159049e032a006c5b50b7a008c1fc83ed07c60fd412f846d091609ac0f68305029a33bc093871b0ece070c626800d0b3231fa0f6c1ed0529085610a8250801b1df46448c8b187a321c6418c7f0ac2155c006429598aa32146528c63052a32d2205cc890c96322a1e9c5310e350e5e2ac8b10872b00943e383d280473e0401142e78da616bc7484285850a3cc2067c4e9019e034c1da427f8ee23af20d7cf3917ad008e01181af0cde08fc2c841af84fe008c33481af1de2072c1ca8e81040e005479f427f835e164401141b19bca16220d7c23f004506ae0ca819717e102b635686b30871008e0118b1304ea008c2de81b11ac206bc05686d1038e35141f883df0356134c0c28c8704d60c7c30641b184ee16f401182db0d2a0bd47f78dd90da606c420f8f03105223042c185ff04fe0b9c205839714f1102e20f84fb084e102c4ba44fb92ee102e1a38966872f102c53942e7925624bc49687cb11e509fe13f887114de25d453887cb14e509fe4978929125a195447941b185ea1a542de81b105ce17fc6ec86d31fde1a5413f81db072e29c45008a7514f2212426f87d90d8e179a1cbc4fb072e149c537439789f60e5c5cd840a84ff22a471c827e8817129c53b840b0afa04fc76581851eb90e5e50189ff119e208c4aa42e7925e24a4496890f0c2e17fc2a841b19bb21bc47f782f50d2a16f416d81b105ce17fc1cb8a71140229d453c884912f2078c3ec86c713610e5e1cb8a6f12ea149e53987cb13f90e5e5ce83971116185c4644397973a222c2e588c90a4e25da173c9a51346264c4cf8b9b03c60e5c49d41b19bb21bc47f78695125217fc2f886710a5a06c40ef88fb11ce23b447c8fe305ce23bc71c88e88a5b14b43fa86a111f11fd65cd84df068e2a7464384eb12691a8647d85cb11cd19c63388a008be3240c49c88fd126e172c2f8455191e624bc293890e872f14b43f9881d0fea209444588c90c2e2c1c2a886c5065e1a8426b84d9072e39c451348c993fe172c4c9488b94ee172c4d24871884e27fc53b8a750caa25da411c4df1eb91f2e1a3857d19111ba64ac88eb084e256a33dc26b1ee119c647f89130b9623ac2f889108cd719ec54945f183be14b227dc9a51346264c4cf8b9b127507b64918c84804709d40118aad03e607b429d8307027a12e40b241ed804616f411481ed0466218a145cd5905150e865ee8c89187a08bc2f841ed914202bc0f684fb1b2d008e135827700450ca64f689f10652255206ece9d1a423cc2011c5bd04ea037457280d700461ba445083a08a2b280c4f889fd0f962552142cdf9076e1b2c77f8284851308cc6ab40dd804616f406e846708de19ac314871b04ea25440d6837505121454464844905f517c66448bdd18f6250461e40dd8b7a008c25382db0976057413a85ff11421454645877d17ba0e8443880dd01be2be42f88e7b12e914566fc8435131911fe46c8c808743097c3be8c8917ba313463d80790ab20e82162cbd317be2f6428a8bea8513252c59a402392da360413a80230b7a0a2411482f9060a08cc4c0831906ea218a144c96d04ea16f46c080231c523c6c1038011002a0b14183828908fe33d418c8375104511fe23f86711a660dd462e8c2118f6356c64542c59b02008c7148e4305fa386416288a11047222c43142c587ce0b1418c837507e2208c20b898d9e0632024c0c09b1a6611fa338c47f0ce238da4b6c1270b7a14ec11482750466228443140cb8466032a4b0cd830dce18d23a2c7451c85218e61e8bdd1df631ea065c285037e0734065886292a335fc314460d8c1a2544799897a92a30d1c1968a2e92970dbc1b88374910f28f453b834112ed212653c834712f120d64ca821f0442016c20e447b99ee34cc23d482992022684213899e8bff140473645f18bfe29bc2f889d884ff257c4a5897911e624ec13f89768ae7156c2b947c7819a20a2192c32512c515de2e985768263) (ReplayFast.packedGroup 6 0x18dc2d9862883031824590853b1cde010c0c0831e839f0a5c10b81ce85033b6c12d8280861708dc2c542a9866e26a44f8833d12a90956037816284a7234c2a98099029e237c3be41d58152008c32e41d380823c0a0e7c25504a61bfa0e4c1d5055107066588c6f1966124c61241a59962157c64e40d987b61072054c663034a03645988f810dc20dc436c836f166a02a46888374815302a40e081c9039e11b423281a8839f073c3e441a581b22cc47c080a908d611dc78d40d981b2069456f40d9815203645aa868505b623120d2c0d916aa1a145b640d986e20dcc06c8b2d1e3e15e406c8b2d16522b7c16d830a81b302a406c84770af20b6c5ac86730c9a250a06cc57905b602a436c86e715be224406c849316b1036616d80a9039e070406c40a9958606940e980a916622ce42a88859154515460548b31034a15e41b9836f0aa2126c0ad88d68aa302a4598855116b22cfc59681a51672156456f82a71bb9154659c803101522cc40d2855903a63d042a8430b86162d62054cf8103a6069459c85591546012c054430b8ce6124a183c041086906960d28b85162d06963318371038207241b7830716aa2cd430d8277034a16f41ba43078cc62ca40e9837106e62d5459a8b2d060e0c2c31a8b3091df01bc0388024860f08fc18343878ab22a02183c1cf03820dcc1b78e810d0a0e1c18348ed877619e2475c64d04623d222dccd750b72080a204c02b08110ade15b88ea8f7f012c3df864b1b3e239a475c69f12b901e603c810091d31ebc002c74f0009239e117851691c728d4659452d81f614b246fc57d12551f962d585908543400469082a08e5716ac39541778d0e05da393c02d1fe9031e06980c689e316f427840618dc601822d7c63d0e4d14660f280410a3103462e980d0858f1b8c163405d8ad20172278c4f10b5d13be2b4895280a301447c7412b82fe13bc3f283cf0dc2060c09581e70e32063a095c1bf02561f1a46cc5ab0bed23460f98df4919f0b7448b442193fa27dc210842312351f567258f771d051ac635889a889ef07cc27b443988720eec3ea44f789ee2c72464c26b1d1903ae0758c76917f125c067433199e6155410c82a084930924198830e8b53079c2d446b1921e02644aa40a9845e02a234bc2310ca63692051c0df01450d9e6938367029119b645f841c8b0f161c33685850d6222a2349c64d10c9089e79882268553317464582a918cd0ab66338c8518f630f464485610ca60e5a0eac1d505590c7e18f86970d2633e2462c1cf03823c8a461c2771cdd05de0bb8ea4918328044f582e513e91a5e18c8697053222be2aa88ad843223c2056c571015922a64cd88a90b1121c638a8dee855f317c61182af193100d60f384bb024e00d438c8166806b05f458f8871060a01040f3817d06e200d2438c4bb10e10a0620a8281082d22a6336865f10ed225e0c08d988b5716ec48a8fb30b55223624d8c66911706fc0e6816690e3049c38c8eac90db08dc0fe4849854e3ff22e6c5910b9a00f241ac2b51f25209635c88748cbb3e6c6ae865d10e9208e0208fa08f1f0104496474b847e081a37ec23f0ad23d82046c08d02bd17b637e83288b5708fc3c740c7818e2042030c1cd00c115c638486ad0b5617b43a585708a6734cc77b8ec2896f12dc299482198ea307c5fc8c6918b6208463c480d816e33f23fac8f5060a161c38787d9897619e22eacdbf0ba91f56383884f0b6222b21b1c5eb06c51f2e00c801300eb010403a478f846e090401e477d925a02644bc4771855e2b723b3c50503591d1e4df8905084e26f23a2c015003601d22dcc5b900451c9e1d784a28e4b0ebc2ec46f18da6403229cc539133617f2372c8af06c91b5e2b08210824b04940b343439142369c1924329898e0ee2192c32906860ce41924553927625e42be89768a5b1f5468f4399801e1f141e440ab947a259453740a78416074c0538db3078501ce4ba896512d101060398399015601021ccc04115ca2c7a1a1cf2912d10cde15e8da312890af619b834312d10a3616e82eb1439031637289e8818712bc09f8166808335cc14681cd008203140618725057a38146e2438587be0b0a177c55316390a360398e4283df1b5c4cf40ef897619da020c04100e701cc702404181de01020c5c52d1059031e74e828d03163b7a020c1ef15fa01042198023018d03ae378888c818f1b7c10183850972129c16d804103de08a411980eb15ca030c06383990e4e0bbc43147279f6a36621ccca2110c50e16020843300460e141cc46df85fe080a1c2c203008207bc17f82f901d62b9406180c709fe1b7c7da83848dbf34cc240886d19e91aa636d86d111a10d16354872502cd010636f804085e70d144cf40ef824604a43a2404187da03bc02082f28de31b5c01088de8dd30bfc6ba46df80e635d2190c1c506ca0d8419082530d511b5e537857d14e10d164ce84db1275084e1098d6885df0d1417746c7988630641578c388d432f7c06f8bfc8d2b1424286850f14f917c62f888f08ce30fb4337c5bb004519ae35986ad0b661aec47886090f1d195662d8c670556307a31dcc6d18963fb43b746358582278a283cc3d0a0e31f2306c54d09d228022ffc14d195d17c61b386ba810f021c39245e78b760942080c10115010e3626c838c8bb3149c5e04551845a1542258c7110961)) (q (ReplayFast.packedGroup 6 0x35cc0d641b99b5e36b43c083b480fb01f40dc42af80fa1ca212ec07d0eb900362de800c843b1c8435541bd824e0872006ce6f0a0a00340de8d73043b079c0d3877b038e0ed46d9414b8ef6079c0b281a7038e0ed2006c5b7001900560258f3a801b010410e835b001a3ecc6b981bd046608f40938229013e0634282876706aa0054240883f112a0b1412e8294802b141410e804106b600347d98127037a08cc6b9876706aa082400a823d05b608a404f818d083e0be40a5829d094e224c162825d8d8e3bec157421d860a06f62de8202831316dc7814179827a05e20a2c5d1028a088401e40b78e9210cc0c2818914e624a44ba8a3b137a026437c8e11016e02ec67e8a54831306143a484330312137c4e1892f148202643828e11016e02ec67e8a5a83131d240c2894512d225ec37b85190b4a1e7c3a181bd09ae10cc1b28955043a0bf44aa843311e614cc4af81891d6618da10ec97b030a1df430b821d12e216346f088a4837b10cc4798ee71c2220344b741b7867e182a0d4c0af084a22820a3c569028e3aaa0bfc873050901f66b9807c811b35dc2694081815a1ab40eb407f80fe02040af407d8ade2b1403e8fbd0f621e941cf808c80fb01f412e808d158a142c2848bb515da064c27187ed0f4502f605681b080fb13d4285850914ce13ac03e843302fe18bc562850f0a1210ac4bf8931013216ec4e2407d8c5e01f40d4825f037a1b041e7842d0d5214e41ea84cd038e02f430385d3083a0c34221825f0d9206dc286850914623f0c4998a85018e1de44ef430d8d6616c42638554837b06a40bf8ac50a1e14244bf8099008224c20d4c0410c5e01f42868509086a0f3c0d489c70d5238720d4c62f086a06a42de807d0892165c31441a982fe06f4366850f0a1206a44e289c9136a241c3608947061906a631781a9079e10d20d4c17f00fa184c36486c30a1217ac2de832b03520c445488a4509aa1a8a188c1bd0d9a38d403e8613037a1b3436486c30a120d3452441a9837a1b3428488f7130e0c344b5417f8c5e2b140468031031a0c4421583df07e20e6c0bf853904be06a45a2439b80fa097431783f1035a1ae419183110856184c0de86cd0d92142c361850915122a341a6c6a3106e204c2e343118622142c284850f14fe097431783dd176d0c4628585090a1e29fc0bf869509e6229a12ec25d062215bc317808d073601f40de86cd0a1a142423a846308de17ac7a984cd099e178436d86d103760714765869513062a1c518842d08560cd44998a850d520c343378a4284bb0c4403e850f0a1614342848463150629fc25a9015044a285431486e307620972188c07d0a1e142c286834d078a118c53d84b306210f1603e856f08ea118c81788d0869b10a4317431194be37da046cac500fa2cec23b808d0c9201f4285850908e2117c2ee86470ab9023603e847707d60f6c22f808d0a1614245da8aed0c8e2eba046cfbd0f821f44570808d087a2f0a12ec6b30b621ab42f641a99f7a346c795408d80f6143c28587e904b901f621d8b3b00fa2d6c2ad8fc5011a2b1203ec07d087615bc0468b5b15a616545c68aed03520fc45da41a98a821a7c7ba8b8080fb10ec2b7834d011a2d6c28585090b8601f430e8b5b011a0d342b7843b0352155c03e8fc50cca170a12ec50b0a123eea03ec5c30a1e142c2848ad115a60fc41d28ad70f4a1eac07a87b10fda01f41e383c509c62b0403b8593032a0974567830906221dc456441a98b8617945688ad315b217cc1f883a515ae1e943d587b10fda01f40d48ac10d3a2c722f2c50b0a12179430ecb8d07e20e945da861d0f5517962f286658a1614241f88fbd1f962e6230ec1931f91170e2e185950c3a17962ad8fc4887715bc0468b5b07da170c2ca843b07ea177221dc50b0a123ef43e087d10fda10ec7dd86488877118421d855c8adf0f7c31745418a1614242b78fd089c3156c4028ced0f4e1504404434d811a2d6c1358ac50c5e2c641f68b3b0ab618bc1a684e0832f065c08044e187be2d121a6c7bb150106a6285850909c102361f9862e81130224046417d82fa0d340d4412583ce073402980cd02490ed6038806f02f1013e02783b4870717941c1420f8cca083a054c0a911d910e605484388dff02a445440ad815202b22c3c0a90b0d0236054808c8bdb02a42f6465d815219722b8c0a90ae10ca60548328810f02a404342e781520b9a02fc0a900bd169e05485a68deb02a443b46a981521aa2373c0a910a904160548104859f02a416746e181521bd2163c0a9058d057e054815e8db302a443e4639815218e2107c0a9041d013e054804e898f02a4263431781520c5a262c0a909891236054848c880702a420143cb81520f2a1e1c0a907850efe05483be8ce702a468543bb81520eea1a8c0a906a1075e05481d683a302a40e8418f8152063a331c42712c918d631a89be8c6f26bc04c89628c6b02644bb4069815201a217ec4bb05fa186e746886a8b6702a40a983508b171c5c46c41798152079c0bc4215842a1e1a2afc3050fb1154e304809b0aaa1ab435982d88aa307cc4254373839228021b8c1e70ed90dbe1148e0506e208a41b78231045631021b8cbe904522f54116836f94460cde6ba831f8cde080a14bc0a90cc219642c284c50f2a21da0c0c53b1cde010c3048cf70302006439782170dfe) (q (ReplayFast.packedGroup 6 0x72026ccab0c2600045f180f7192200240168cb1046a30942348e8118de17ec3098f7519020acc02640f7995600045f1846d008e11946128caf005603dc3a58c6f056a14b426083e3194503de0008be308da30940158465195e184c6558cb1082a155c03b848f075501de6578c2505c60a4a026ccb31922156c0f68d29100900760ae8c251b6e09a4140400182c231bc0ad8c25000200e4103849101ed00060ad8c2500023812004cbe3192215e441687a50ed600246128043003a3184084804d18de08c45bc8c3f01f232cc737853b0c1233dc592825f039e0b1c2988217043a0c241988c5300ee164c12640f9905a2de461f87a70e461eac3ef880f0ab208b4475864d195a082c64e404d808632444168579005a02fc61f836f002900760048c2519222f8c00e8c6f008620b4016853b017e08a400a8c3e803b00246128c9117c620b43d287cd0ab215e4016823116f230fc00e8301196611bc2318cad19561a5c78a81a3193900761528f751901002664881150012318415580f918de0a9c5584009822a32445f1882d0f5e1cd43a785590af200b400e8c6f04622de42b6806b187e327400488011d3a20d413c82b1196632043048d7b0d720b8c21e8caf08b612b4150401d992220b43d787350af200741ce8cad009a32741448c3f06de216a026c82d0f4a1c7c1c7879b1955007608a882d0f4a1f3438f8579005a32cc1f58c9d034a013478b87fb071e32ac68f85fb003a07e40fd887b187e314c23f82330721007607d83ff0f9a147c00e807707820f64651438f8af234cc2c082bf187e0dbc1c7439d88ce0eea155cc2518c203e464885591b7a09e4155818d190235ec171839d195d115677d8c3e87d720b43d78735005a15e41448c3f06de3df21ddc3bb190235ec1348292877732bc0ca8280875735ec640422d808619343e1822d08d232ba077cc6f0c2615e4077849281ef03dc61f43018c9a138215bcc91195a030432583aa85270a046598c03005e0454657829308fe32040d6869f056e16e47c08229047e08cc5f18cb1187e155c6eb8cab08a6324400a8fd085270a0c6488f770a4608a411e8c3f1df62f8a141c2751f650a0622a8cab01f611ac3378faf192232c42ac827884d304541718467195d08d66558cb3046a32cc07d868517c63244019838b1f5e08fc37e8db7193a300c1d2804d0f4a1ebc695874f18a62a5c1338c80846b324465580fb106a31ba108c5690801082e25581a3890a3a7207bcc61054e03e411482c101ee2f8c01583eb1e0103de1208cb118c203dc63082c1054e08a40d18cad0ca60bc43c4878b0ec61d3440086d6834715e416d820b048a119c08dc23d18de09046588235187e318407b8caf05820a9c08a80391d1a046c0d1828313d612dc4f384df129e3e2c71941a3987e31bc63082c101f20a9c5008f470c52194c3ce85f90c0e32b44f58293195611ac3bf87d319221d3426e8b42823730fc6378c6105820a9c3138a010ca632b42358c9108aa32ac7dc87ad0efd03de07b8cb28003090411e81150072000407f80ef038103fe6578c6f04d2026c00686b919020ac40ca89548003090411e81150002070435b809a800308f4637803901fe08441208cb1047a31bc11a8e251a6632ac23384710002324207fc645048232c411e8c6f196619dc2ab82b508a232ac07d80ff103e1d340d18c910066046a134c26904230ac410842698412189c25b8f8b195e04541808e33190206541ba895d0cf61eda116c69f04233e2c64041a388a611942358cab195e32cc2fd82b51552206c40f87cd0e9a130c2908ca307ca300a000c47108ea116c2ac8de7186a194c2bc82db034628043118001185a180469e8c1b092205a2000c2db0af2361c61a855905423a7460d8561153212cc1168807004e0004018876304122fc410882691af60afc08741a3850205a481289f90776068c6708c3319ce156401984b3092231220d1c4e3090e338c0d18c3489c7337c0d18c30877733a4675848719c90a0660f8ccb199e068c666408189de189414083df10220e6c1f686b9001a174c034841d0102071c6cc84e306de2884587886285031ae400686b30d5a16c41ff828109de18942aa8069116623941dd81c707c60fa46cc8a2118f631f45fd8c89187a22f41c344ef8d723982271c85d040513560ce841a8807100c03444b39ec63a4c06044a5925e23cc494890f123a24b430b8544891b3b5c53a447d8e0214a440b85e288970acc1588c2a85c70b8c601443d984a0ad41538cb30136318221dc77b1b51109624683bb080110566128c6f19622f8c659844b1955101635486b308060c32200c5ab0b11050e20a876909de050c3e343eb8ec603d45a48ec8862303ec18843dd8f663d421eac54911590f2e13a882482fb07ac0be43c78e5a100425287b486cf052410c8366878b320c62e850719090ed623684770ce904e60dd813884ff17642b4827e841f16c410743ad8e1639421cdc86f1da904f60f8813d080908be11787be846332c41188be286b715c43144355808220a2085c041027e352c6c1816700b2215c085405380a610720a5c12702950d36699847c86571ae404d4311875a1cdc79542fd83e6163a02ec5691de237cc38788790472211407683cb08560172171c19318490b1617188f284470b64111400d8b7a003435b86b91cde) (ReplayFast.packedGroup 6 0xc1401bc31f006e05ec2da805301fe0dbc3428f7f00822ab409040ff806e05ec2da805303fa1d6c80386790e22010421a819d038e06fc06689490e8a03fa029cef1014a0dba01bc3f1006e408c1404037863e05ec2de89a107be0fc420f8047085210b401b80531de23dfc090c9490339014e33b8d870c26265c480899f134a0784720893b1c3e267426c816e806f10b4214831f02f616d41ef83f10d0a1d1442b8d87200e014c01280370272222c26984d50e4a04820bdcdc70401041e7f9821111c903c62de808108261012064c081081a1012023c04701921ba433740c98dbe011e165822f008e10ac2e7858a808f07c41c0804704fe0a2411782791aba16fc2d080530192238457f807101e20a340828f2d02f619ca078ce6f1115011e144822f15fe03c410080410faa07c43a288571a8e1b4c36a80470526041c26a40f1851208bc57f85bb01e207c46a386d30daa011c14984d5038e25244458129077d0a4e7968d77059d02964ca8cff1d3a0294690428d8ba60674459428984f21f544cd42818082046a117c04115fe08ba13fc86b04f309d477e42698cee00042a681b5891a24b20d8c0410529069614a8000815b16ac05681b10cc2161432c84c50cce013407640ad8b5602b42de82968333137c0d240d5884e1c0c0f0809914ba0cf406a86fb0f3e198c03281b50eb2129c74d819884c718c430842558a9e1684472424d8b763eba111c5670801017e02f8222846f35dc4a482fc846b25f43f18e1a84630784494422f8faa046a116c1e503c62482115c8c109520b741758a1e81830cb406040ef84ea03ba110c6b308050876257827e824b04944a4421782760952054c6330151082e17c83d4840f0dbc15641f986460d0a0f6c2f9115d073e7318a6e83831b647bf86ff0cbe1b9a0d6cf11104e18ac3168a168357153c30486ba83073da45fc40b1883e3c0c1e781830892174c0fa8699074e1a441fe80b113350696203893f036a20ec3f941a3867a02641314195980230241e38bfe82df19fc0b74191867e09920c0c35f001a0d720aec90f119e2472062c0c502b905ce0b989cb123228020b9c9d1139a0b844eb415d941627cc1708a4a818b0a34062411d899e13340e28d24823710d47818000822f0a544f889ff0baa273a085c74510ae16ca083c1c701ff0d4444540fb87a2107207cc707109e074207bc74906ca001a03bc077086903d66368f39189503be35483cb0d72357418b40d98df2294426440c182e63b0205ec9950442106a01fc0bd1909001e01d83ed07c6036400385bb0b7a0fe47c0867d01821bbc01f82c30ed20c5422285d281b3001c2dd83f507da03647fc81d281b30fb4640402f984233546098cd10356334c0178310800f001c060c45308da11ac1fa83e307f20584274811c800f150c00383f507f20fb40ac80d8800f1a141fa83ed1ff203041fa83e307f20fb406c84770ffe04c433b8007020e3b7206ccc85000206b40fb8c870a3625d2060c3f507c60fe41f6887f0b5616dc2d680c1035a24943958c850d3604e426980bd053e321a060c15908c211dc05f85ad0b6e16ac43f83f507c60fe41f6872b0ffe1a6c7f584cd0182335c41e829e818329e45388a3f0a4a29aa05fc3ed000102f663386531911014e02c8052808700e4021816880ef1f1c06c4047827e042c251403f909a222a004c53b1c0a05a2000c0091aea00fc0008047000e08cc0b4403f808e2f8c0038c25007e32cc004845f195603ec2388caf045230fc0258409032a0eac1714047801200ec01f8cb308e2001c6128f8101fe046a004c0470d0a0022023c009000e30946488033000232b465885591f0231bc2598491187d002602380091961011e0038001007e32cc0238c610c1205a4334823f06b61642023c03f1966011c637804d8cd208fc3f240479922001c4248c24807f184c0038c25000232b401f80471aea01345f180770e9608cc658822f187d01de00080070c2600fc0b4804d800e000434289250cee070201fc007184a00046568c91006600fc01c86851962192c06087a70e4603bc05f8c3f06de145a01fcc910ab6001c3098be300122c2c65887af0e6a013461f872718de1d2c7d7803f180601dc13a847e80ef001c6128861032209d4640404d8002001c6128d5b18c208dc1038011022e05a2003c0770d0a000465680771d0231bc5f185ab10da30fc7ba8c81009a32cc159864f000e31847c8853b140216147128d7709f63afa003c22b0c9e0b0417887890f1603d439980071fe901de0008cad009a32cc658864b1eea320403b8c6f0cee1f6a03bce6f04d6314c6b98c0304be14ec1148001195a0134659864b1eea3cdc7c08c3f17c6158401488e7056e202c1fa873d0b063c72026cf751f2211dc03b80bd196201340008c8118de06046308393054a27b45008d87063502f66b98f910a763dd464080431d0208dc6378181187e0b4463082c1054a279203bc64500ee32c42d580bc80ef11dc0008cad0ca631bc026cf810011007600685be8003013400e822900022f8c648800901ee32c200ec077184a115c00e40778002045402680091962007422880770976173203bcdb700ed0136229801d80020134659846b001232c4333801d0b9a00045f1804d196611ac0048cb1192208a407bc23708a90076000804d196611ac0048cb1047e)))) (q (q (ReplayFast.packedGroup 6 0x1740c28029177200ac4948a3b14de1c0c2ea856302ea35a44f0402b91ee262c4b58987070617544a28215129900a632d852b0fe61ff46a687a1005223cc45080e912d100a601488a112fa3db451c402991420352001c01b02aa055c23b80f10cee118425a8041008a008c091887902a604540f381f1037e408c00085cb052a228401780cb0ed20e541f28e9d00ba0124712822901660a3c737825f029a2f9c001815d181d000e0f881d9008200a403387310e720274001817103361d543c1815d05710076479891d125e08d4493401b8a3a043407890230082006c21a83db003a12ec23b867708c2213425a813b0cd9007600d80f1204601041ed83ef086a043425d816702d2222c079805500c200ec1368143020a0b0c313802b0abe361c38980f7003a0c8479a401b8036011401d84bb02d1006e0789023028e12ec00d811f0dc61b547b783b50d0a144208fc121023d006e00f801b0689051e25d867708ee01cc0b4410d8a3a0434084804501e2408c02084bb08ee118433b8879096a048403b813b8ad20a4a090c045008200043428f0302d604ec1ca410d81e2048425d8e8f021a0d320a1c1690d0a19da086ce8f0219048625d8121060a222a090c041038e38a401d83be81e3147425d847301e1047e342816881e305a434284710ced028e13a80a281db0d841ba8c2081bf004c29f40dd8352228405782cd06a503567048a408193037424e8d21093e18f40e283c2816708440a3885310f2050c1e882630eed028e2b385650dce266a041c1290e4101ce7d985bb010611b40398283000e0104051844b0d4a0692051c3f9010611b4232845300e63e041f184e90ea5020e3428f8100e6020c02086a504d1020e2dd8fb280e7020c248847708d63ecc7c08685027202cc0518d870c4616f471280730192099c450800681933ecc13a810e81473ecc7c0846b08ee04e405980830b7a026c314860500e5020e7028fb304ea3fba039c01d0dca0c72035c8a314e100761b0801c80a7020c442404d808229c44bc892d147e29d406a89c0805f02c40c2402b8b0a1984026802b0b4e03b2016c62906ea181418e402b815a1a14333846b0b2209342e6402390f208e407c4021869e359a009cf81002500562d1825b174e3f4a009c02b002a3ecc2de8f810026005423b8041066e0c142358d8107f20fd40a5845f04be087c010802305b60f8c04d86291bca17f4302802d063a0dd4017818509161292016c26f1d4100761ba8006802b008c02080130042046c6b981d50d6e03c41fe4013843e00840208337045209440168faf1f6608cc11e8e6f1af600040098c1917a630a45f78c230ab2028a009c041043e09440168fb31cde004c253823b0905004e0208023043e09440108337000208cc08d8d690412004c7da8747052a00b46bd8fb31cde21047d7823d064608a416d8053003a1a840e18015071607ec1258be917d62f542ac83a50ac21e9430a8396803b2474494892b0e02079448f826509ae064c1fe88f30b42007200ac0010d42238c06f855b074600545f9405393aa24244ed837f13b100b610f804104a23ecc19b823d066e08fc02080210046087c1288001052a1d1c19b822900a631ec6448bdd105a00b400a812080a70af4006819e80430cdc11e8337047e087c0398023008219c421a80c907fe0f7c1f683f300422f845e7822f0f4a1ec479c867d17ad008602080230ce201cc21a802101a615fa010c0730046010421a83ff07be19c41f981af0f6200846008f39163a2fda010c041004619c403988e1133610d406483df07da107c19b822905b600a40c082310f5e1cd40d08021094e014c38d86f500c20be43e48efb00d6190c1b28c3d0092089a010c0ab00421ef42e28a3b123a078c08f402193aa00844ec41af8082008c338843501920fb41f987a5035e08c40c0c3ed0ce20fc403983f3034231ec1b287d7030108c64168fd1197906be604882d17f901ce01180410ce210d406483ff07be0fb41f9807310220e6c1188c0917fa2f3c0d787a5105908c61188c59197a32a45f48c971e7200a42ad83cc846306bc3d2822f105a323c6278c8d00f616641ee422f97d63f445ef41af8e3e1ec41178f51035e2f82117cc9b1e7231420c5cc8917ba31ec0c58c7c80e7008c02085b10ce210d4064821f07da0fcc1f8841f081a08bc0068e5505ce39bc37381f7055201cc20583a0845f16c474e85750bb10326064865c804701041178231004619c41fa846b19dd08c609b865d045f08bc1fa83ed1d62179c7d942198a9608642bb422f8972008c73788ba843f0bfc19b42179366270c72c89ba835b25a44bd8e5912e5069e02c8328833b187c508411f8156047c7ca418f8d161a243bb877482df049c0f38217106201c43b640ff86ca259a05ec60b00db39641c68230809f079c339806d009d00ae015891480db3f4c0c783e707d21dea015c02b03ce03fc3ea800d0b7635cc28081a7110634ea015c5b7005617d438a83050faa0b6c02084a5114202f2015c30505f21f5416d80410056184c37085cf0bde2ef400088a100da22c425280bd8b760d946b9896680db228402084a7097212943058ed303c20dec36281ac805716ac07f87d50bbe228405e822919162f746448c210056155c0368121846630f207fc5bb1cdd02f62dd836480b7087c02d80bc80a7) (q (ReplayFast.packedGroup 6 0x28f471c89db06da02e413d825d01ca039c13e804b01fa025404b85c9073101960578b13147a027c4bb81dd155a29d401a8a6909ba0d0406c861713fd00d601a84e5015209c452b809912ee076c0588a77015628f44be879f11a21a9425c8e570e861b44421806500260f7c04640b1826e00d2057c13714ed02ae21880348133027c01ac0a901ae046c275803514ee02a4537809902561b044bb809da05628aa01ac0a90132000401a8a3d0e1a1a34009809d038e07140dd84ed0152035c21a8449079e174c7a9841d0886069c0b184571aed027605480d7127a046a049c33b13fd00d601a832307ee027201ac0a914de02644b28e0909ae024c0558a77079e3d4c2218035039d02ae04980a914de078c382837d0f3e1fe404c893f025625da049c0a914de078c382837d0f3e1d0c3fc809914ae3b9c04980ab14ee24fc21f89768157003453780a903c61c141be879f0e86295c77385bd0c69026606b80991e0502a6020892a813b27fc19c89768133035c20f84eb08920f3c75780b11d463d4c34684c708860342047c34713fd016e12783df00b5022600a83e109a901de479842712ed01c61ff80710e7e3cac12f861a80e301ec3d787c50a7a2a02015c015005501b61b789a080cf267c4cb889b1156382202fc25f1d19010e03881f300de041201ec0391f4100d60208377125629bc0f189ff007a25dc01a800d024e079c51580af14ee02ac70484a709b23a3c5348a1302da1e5c530403d94de0ddc0c683390156382425384df1eca29dc3468707002610e4463403b9ad2046a014c0411cae00540da82eb0529009e020890e802b009c20f8015007640741f483e7002600a42d58027083e00ec00a85cf0836350c092901d0b7617dc38483bd1cb610cc1e78185003a019c603403b8052009c20f88b10052004c2d58027083e3fec7b585bb086616b40c48ed3008e1534021803f06561aec01e82290866009c2dd80290b56004c20f8ffb1ed63b4c2a686130312011c021860b0c061bcc00a85df033a0b941bc8799103a1a8c1b5867f0d02135c3e786bf0bd60f8c1f4803a807b009c21985bb005216ac009841f1ff63dac769854d0312011c021803f065616b410086830d760dbc6f28daa805316ec6b985ab1f66129c0148e0500da00f43ea8027083e00542db87491c46017c1ff83650315017e0138433058a12fc301860b03d21be44be879f0ff21bb403b403d8faa009c20f801507ce407426b806d00263ecc0148e05007a16ac2db84a70d36023c044871510e2139c3f587611b36017c14c814481131d240138433058a12fc301860b03d20222047c5b700da009c20f80150faa1d241f3901d09ae129c21981d90a5e0b1425f86030c16022637c8db900ef24a404c819080db004c2538077110201b203bc01300523814030c127087500a62538061005101b669f85b7004e107c00a843309ae0f9c279901d0f9e12fc301860b008601b2030c013110234fc013841f002a16dc21981bd09ae0f9c279816f203a1f3c19184bf017a180a01dcbf918d200c401d40298b56009c20f80290e2a018472f81bb00ee35043b040778052009c20f80611f660ff41de8015085e16dc00983890e9210cc27e801d011203fa030c5b7004e004c01483890e9210cc26b84e700ee019c030407791e6247449785e9124d01861c4874906ca2fea014c5ab004e107c00a85b7094e10cc01484d707ce407416284bf0c060d24725860b03d216946dc879f0f32295449487430ee602ec04c80e3032a068a014ce4b004e16ac03b85cf0052018203bc027083e16ac2c5811900c33ecc013841f07fa08a42d585b7094e10cc03083cf058a180c3058ed303d20aec2104061802a177c0c2806080cf1d2407081ad0132085a030cc95180e32ec39d8ca080bb0fb40394027817e009a02ac6ad05b1009e2dd8001122a004c2f985ef002a16dc3f583df07e208246b982290bbe009c0de805d00aa32ea02ec0b7030a0d8c7f5405599421d9464a40458026082c2f840158b760052021c0430c05005610185ab002a004c1db885c802b005402a8044809f113c088815e808b013c0228e04809f004c02785ab048a3a742ba85ad0bb101562578e9c809f0054009804f132a00f423683e30856166c7e9404f802a004c45f80cf1ad212641d78cff05aa10ac2dd8d950532214200ac5bb002600540bd4043836e12fa00ac013009e0ecc021842b0029010e74e8044802b004c02783b30b5616ec1098015008608646908d2710be183c2aa85a11fa6071c73482a2809f010c2dd80450aea3a741db8f31050a034c2d1842b1fa63654047842b0b563fec34d8d830026214440a844d063a23bc6bb40458b56004c2dd885c8087010c02a875f0b16016400982751cde011431c888b0272013c1b24055802609d443540438086406402a40438086004c2dd82008087004c021882280ab004c2d58245009309d474640458dba1b4446c403b98d631dc3b28c6880573ecc72b83e3083e004c78185b500e600ac46e87250ed23a7436a85d70882041c122836f105100ae20f8f0311ba105a014c41f0976004c33b8d870c4600a438780a910a100a668981d280370dbc122803d1051000e00d81e703e206ec0ec80f12046010408a804502aa055c23b867710f208e42bc84610246008c25a84d10006107c21a80771d3a) (ReplayFast.packedGroup 6 0x31f201cc00507e20002019c4bb001100be114816f114200ca016c4ff0009002e1fd8005802a1a140048161000e00f4016803f001631d465d8c2701de00143d78a9a800b309c0fb8c8705620012005c03f001200b4003803d0d0a03bc0fb88c9001630845f78c29183a156413080788017002470288c9000e00b401e80ef03ee010401c806f00ba00fc42085a90d0a058400583df0002395c45a802f0b7a012c040400b80162fe46048bfb15360ac4474400b80922a6c02187af00163d6a024cc8918ee32a415888890141010e2ac805f020100fe01c8e0500de017401680070b52325401c8f8b000e308c5fe8193000e308c004816118d231ec1588954805b38140048161000e00e46bd81b904ee00b201ecd7300ba0094702806f0012058400380390922010425c84af0976120408d803d007e012402188208093044c30787c70519010e6e0849a807f3cbc207854b02be061c027403d8082046c0b083fd0b420f3c4788f7909362082016c04100fe02d2012c0391c0a3e2c7f740098092001c02086851f02222c004802d200e1fd401e811b007e402c01280350835009602080071f02222c0048685005a401c0128e8d0fea012401e811b007e402c1ff80390116097c2488d871c4a3bf41ef841d1e5a152c02183ed04d60fc44208abf03ee0dd463f8c7b00e22fea021c3a907de2afc087837501da18ec62e884918f500fe3ad8b8901f500f63428e8d111600e40f980431a2612f40b3875b04ae35cc1c240258d0a3e040168677001201bc003813f004a12d2016c0071f0200e4024803d1d1a022c004806f1dfa04e4248803f1c2a3d1c6f2809b0bb20ee401683c4807f01740038f810072012401e8e8d01163bf409c866b0936319c0fc84ff08f500f60248f81000e1a1430640099f020022003cf75007a056477e81270a7601bc4508006807b056477e8127007214ec0378007064a021c44b4007800e31ec4618bfb0062056c0ac8491187a00e403a82290482322401f8af4806b010401e823d1dfa09040398491006a056c09388a1040d00d62488041007a090411e805900720b7c77e822900e6014c01988a107f60dc2019cc2118f600cc01a4053808200f400a811b007208f40dc805304ee0fa444f88e103e9014e020803d048208f40dc849105be3bf411480731082228401a404b8922010401e823d048201cc114805900723bf416f8841006a0dc400a8e21007616f427f8053112e288201acc89187a319c63d85611572191424d4025913a111c258890d008200e46b9867d004a04e444580910a6a16bc08d402b808200aa010c041120224ec4cf81991321003e4ff806d12ee012c007807d00420d1c53b84ef0a250086010803500ca01b47b2800f190d01f6010803500ca01b47b28977001e28ac1968c86804300d4534806d12ee05d40328a6f03be3d940258323008224ac0f880210c6a0d641a5808f14ee28ac4ff80db06d2024c50c8d090f26045403e812d0119024e0258041125601b4010863513fe0d2c515828f052206cc5094021806a01b40328f65001e00844df8273180d00864ff806514de0104495803514d201b44bb83230a8e1d5c3a08ee714ae1d443f0878d009607c47b2809314ee00845158687061e09240608d371c5a091c4ed8a13051e0ef417a8d27018d024e01a8a6900da25dc191806514de077c37b8b1a811f01b44bb804b00ca29bc1ac834b013a29da036c06d001a29da036c06514de010449581e300da26fc02581eb001e049c38c817d14560ccc4ff808d80ca29bc01a8a6909b219fc025808d02ce129c25d8b091d75023618182f510d101b602581eb001e0194537803514d20d5c6cb8a2b13fe003453b84d9065e321a025c04b14ee28f4049806514de00d453484d9147a079472c404b808224ac0328a6f147a1c1401a8a69001a25dc7b28175091216f44df400f80820194537892b03c613fc53b84d7006a29a4280800f147a221c72c400f806a29a4280897700ca29bc49584ff14ee1bdc0078839137d003e03284ff14ee24ac025850112ee0004781803514d229bc0f186f709ae01b40078b1b12ee13fc0478a7680db38e420c8df914560ef4123833502ed003e27f8a771256012c28089770002036c04b809504be019453784231e0600d4534817503c6276c1b6800f0dda129c046825d0fce386c7aa83bd086e02640f8813f1b0603243718769109a01b2046c06514de14044bb84ff14ee24ac0f1804b0002108c12f8095012e036c4ed800f0dda023404cc597039d02360f8806514de14044bb84ff14ee24ac0f1804b0002108c12f8095012e036c4ed800f0dda129c04c812d1e0622dc45c8485011a284c097871d0f4a1f741cf84ab013e089425080c907621b8c036812302520e52036c1f102ca030c3c2824300d9027e253808d03e2117422d845902ca030c3c28f0b0486268410686bc813304d40998a6114260236423813c801f0db401a8a690a0225dc0ba806514de13fc53b86f709ae22dc45c87f10fe635443f082af103a386c7aa80fd086e003c09a813314c2284c11284af1b06190469c400f801e1a9c3e2876f0792172413e404b80ca29bc49581e3006a29a427f8a770cfe1bdc26b88b71172107c21a8eed0a020ffc3f887f30fee1ff44bb8d510fc235343a087a102ea3ea4265902b1eaa25f44df8a2b0ede))) (q (ReplayFast.packedGroup 6 0x2e0018007002a002c140400980060054140801d00120fcc401802e801300541408003000e0024005c2550b7d002600a828107fe000c00383f107be002465d8c07194e32542ac803107461e943d88f39163a315a004c003000e00541f8828111c2266c0c280150096071c1eb40078006003400a82810012001c7a58211009e033401784010ad6004c11181cd05ae00ec2d88ba70db23edc27f800b09362262005c02f128a39bc0fb4007800a0054140801f0082004c003805d0b62002c35786b505b200640278867038e06fc1e1401980161abc009800700ba1ad416c8f750646007c7188018803b00ac05f40198b8200540078281008200240038229001a000c0098169009a029c25381d900320074709857b005600a46348bdb105e31aa005c0150502007c0208013000e017400584ff0b620024006800302623edc02781c7174e24f46cc8a211912319c6458693190d007e00a82810026001c02e800b09fe16c4004800d00063a742ba86510a4e155400f81d10dce008c37881c9064e236a011c5b10026001c02e8003001615d440a802307da39bc6f140238b62004c003805d1d3a149c001800d09fe002c00a8281003e1b9c011800109fe003400180151cde07dc029897480470214017401f802601742ba855500c63a7400a86d50262007c69382991a2e0d72005c003002a004c35c80690442182414085db01020bbc0bf4009800e004c383800900ba16c410780551055002600380130006005414b818f01f20a042ed84ff0046161c19185c1094e15e4006800f003a195c28981d9037624f40048b4108fa014c21384db0015002600489d914ce28a427c89bc803b00647ab802d0a3225d200cc9d5004a35b451d4007801a000c00a8013050213fc0038707109e0064466802303823dfc70281fd084a0b24347868d1442319c643825905e5006631086ad061a0202003c0150b22001c009800f00320004028857d18ee0bb40d84019800e00542c88003001a004c1f9801918ee302400e82ed0085007601a89c08033005400183f307be003c00384ff050200340f7857d00721e3c603810310ca27742788df8800f00542c88003001a004c1aa89a300020fcc0198bf90306302432988cb111d000e00982790032000c00a8013003a0a042da85bd0e36001c00081b1007a126c35d80450136174c2da863f00261cbc000802b04ea09dc0ff84e90a0611a476c403d802600f4237809b04ea195201ec0010056097c009826b04ee00142b94007802a0a04003826b1bf1001e00a83ed07be0fc42de85b50502007400c8003002600f45e585d30bae104402e80070d760a6c2a98815023a12040ab812704ea09ac06e82fa800f004c00a801907be107c2de828107fe000c253825f04ea09ac24d88930c76026c003403d802a0fcc1f880190b7a1c6c2da801d0006129c00986e1008a001c0de849b0a29001e00a83f1083e16f400c8003094e00f40038057062603140b980491215015e0098c7518f209d434f8c66800f001c54a8a9304560dfc527403d87da0fcc1ef83f10b7a006412f8013007a186430b822b18d22fe46368c75007f09d403d819718cd00f600c8013093631e201bc01300ba01b4798401d8032007420f8957003200542c88003094e004c075401d803200542c8801300020d54174800f1066014200cc4bb0007001400a85bd050200642cb801302d225240018127007a19dc803804f003a00dc231805d096a3a7200ec015003a0a0201ec01302d2049c00a8019129216f41408597007e02b443c803d003b1da47ee8185077a0f9c1f485ff003900f600a83df07e20a040098949003200fc0568879009e16142bc8169024e000c6bb85bd0b6a165c10e84791d3a0a2c149859d03b209d4135831903920dd401e401980ae005400c85910b7a005402d836f06aa011c009800107e20fcc41e806680b7005467f82810082016a00cc01900ae004c2de804704ea09ac0d4888c8033015c00a8013003201747f9821100be012c67c888a8033005400c8280803f176c37540198b6a015c0098d3312c23a740208f3d0032007c037821b1aee167c13a8286803f010400a80130dd601c200cc019003e0cc202bc0150026019414085b50b7a1aec31f88f100ae07fc0f6872f01be06ac14c80cd0a9a05e4028806a80af005400985b511e21aec14080570a7605a202bc0130b6a029402080150f52015c3e58071809e020c445406d802601741b38e9c80cb0054200820b0b2100fe00a80131de2072c140804b038e222c01f894880bf0054140405d800a0912020c5db01a6010202cc5550ba603ea020c0410111014e0208076803b010400e403b808200ea00dc0410035014602081b4809f010426a404b80820a32024c0410459010e02086b0807f0104085403d8082045a01cc04104a500d6020877c806701040a7402f80823f32016c04103d10096020891c801701044934009808224a2003c04112710016004815102c2001c2a880050a0200bc01c841f002a010408d802d002a010408d83ff0066002c004800508ca0094342816109362fe463b8c69070e1e943d883e7119203d2016c02d004a381400481610922052417b880311de05041b0402f8072107c70280150082046c1ff802d001600240028465004a08a43428161000e12440b78035005e228415f8c3d00a2) (q (ReplayFast.packedGroup 4 0x15341b940078026186a002c00516260002002c0050d6e0eb40004005802a004c002800710ea18a412f8ff300120fb41f883f307be126c6348c7718ea31b45fc8559007d00263528000800f2ab400040058006004c00285b50d75001600a80130d5221d46ae81d711aa0002001c0010026001411b80130c3616f40028013002a19f40018275000e152c004829d1aee13ea004c005021205a2003c005002633e40b44003802a23843f740018006001c00a80010dfe3ec2000c0050006001c0058015000235743548317002621aa000c0031cde000c003800d000200541f8899b0012004c0058677003a1204193849500ba0ee40088204801b0014009800b0cee007400487b90035002e004800d00060054003899b1cd6034c00981bf001601740028e6f014d00360048003000e0054009800d00ba0edc00b80470e360064009805d002a2c042bf8036802f0024009800d00ba0edc0018007002e006600a85bf1aba400a00bc003000e00740048013001a017419383f1002e056c240801510e9005e00a80090026003402e8e9d092e000c003867d0dea39bc142853707a500360018007002a23844cd80170017000c0038015001226541b7835500020fcc1f880131c0a018401089a48013000c003801511c2266c004800b060e0fc41f986cf00b1) (ReplayFast.packedGroup 2 0x109720004002801300063bd431886330f22001a001c009002a100405180011ad6000c13584f68007002400a830b001615e400180131fe6088c36582d3001e27c424d89cf004e078440c400b8026001400181c904ea186a004c0050006004c00382750cee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21608 : (runProg 6 (evenMask 217) (s21608,get4 s21608 0) p21608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h100 h102 h106 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R (R Z5549 u36 36) u90 90) u100 100),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1978,(R (R Z6951 u24 24) u88 88),Z1978,Z1978⟩,(R u49 Z2932 49)⟩,⟨⟨(R u65 Z225 65),(R Z4400 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,Z5833,Z1171,Z1171⟩,⟨(R u106 Z2187 106),(R (R Z7515 u24 24) u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z4774 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1438,(R (R Z6240 u24 24) u88 88),Z1438,Z1438⟩,(R u106 (R u102 Z2392 102) 106),(R u63 Z3272 63)⟩,⟨⟨(R u79 Z656 79),Z5170,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1653 u88 88),Z6503,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2671 u36 36),Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z965 u81 81),(R (R Z5653 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2038,(R (R Z7084 u24 24) u88 88),Z2038,Z2038⟩,Z2992⟩,⟨⟨(R Z272 u38 38),Z4496,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5960,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2238,(R (R Z7535 u24 24) u88 88),Z2238,Z2238⟩,(R Z3198 u54 54)⟩,⟨⟨(R u76 Z486 76),Z4857,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1499,Z6312,Z1499,Z1499⟩,Z2469,Z3319⟩,⟨⟨Z705,(R (R Z5274 u36 36) u100 100),Z705,Z705⟩,⟨(R (R Z1735 u36 36) u38 38),Z6572,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u118 (R u113 Z2732 113) 118),Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1012 82),(R (R Z5716 u36 36) u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2108 u42 42),(R (R Z7317 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z320 15),Z4628,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z6043,Z1343,Z1343⟩,⟨Z2300,Z7634,Z2300,Z2300⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z550 79),(R Z5074 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R (R Z6368 u24 24) u88 88),Z1516,Z1516⟩,(R u49 Z2515 49),Z3395⟩,⟨⟨(R u79 Z745 79),(R (R Z5380 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,Z6656,Z1886,Z1886⟩,Z2806,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4176,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1084,(R (R Z5776 u36 36) u100 100),Z1084,Z1084⟩,⟨(R u106 Z2171 106),(R (R Z7494 u24 24) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3108⟩,⟨⟨Z368,Z4724,Z368,Z368⟩,⟨Z1398,(R (R Z6115 u24 24) u88 88),Z1398,Z1398⟩,⟨(R (R Z2369 u38 38) u42 42),Z7748,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z611 76),Z5127,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1549 u90 90),Z6408,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u49 Z2598 49),Z3467⟩,⟨⟨(R u15 Z766 15),Z5499,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1954 102),(R (R Z6798 u24 24) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z2880 u54 54),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z5604,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z2001,(R (R Z6956 u24 24) u88 88),Z2001,Z2001⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z233 65),Z4424,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),Z5863,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2192,(R (R Z7519 u24 24) u88 88),Z2192,Z2192⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4803 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6264,Z1447,Z1447⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3292 127)⟩,⟨⟨(R u79 Z660 79),Z5188,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1657 u88 88),Z6534,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2694 u100 100) u114 114),Z3581⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R (R Z5668 u36 36) u100 100),Z970,Z970⟩,⟨(R u102 Z2058 102),(R (R Z7092 u24 24) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z287,Z4512,Z287,Z287⟩,⟨Z1292,Z5984,Z1292,Z1292⟩,⟨Z2248,(R (R Z7543 u24 24) u88 88),Z2248,Z2248⟩,(R Z3202 u54 54)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z4864 u36 36) u100 100),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1503,Z6338,Z1503,Z1503⟩,Z2477,Z3327⟩,⟨⟨Z720,(R (R (R Z5330 u36 36) u90 90) u100 100),Z720,Z720⟩,⟨Z1783,Z6588,Z1783,Z1783⟩,(R u113 Z2745 113),Z3635⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,⟨Z1025,Z5749,Z1025,Z1025⟩,⟨(R u106 Z2115 106),Z7377,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3082⟩,⟨⟨(R u79 Z335 79),Z4648,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,Z6051,Z1375,Z1375⟩,⟨Z2318,Z7642,Z2318,Z2318⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z557 79),Z5087,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,(R (R Z6374 u24 24) u88 88),Z1520,Z1520⟩,(R u113 Z2530 113),Z3413⟩,⟨⟨(R u79 Z749 79),Z5412,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),Z6676,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z2821 63),Z3686⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4240,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z1108 82),(R (R Z5780 u36 36) u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u106 Z2175 106),(R (R Z7502 u24 24) u88 88),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3112⟩,⟨⟨(R Z379 u24 24),Z4753,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1405,Z6132,Z1405,Z1405⟩,⟨Z2378,Z7820,Z2378,Z2378⟩,(R u127 Z3260 127)⟩,⟨⟨(R u76 Z615 76),(R (R Z5138 u36 36) u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6428,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2623 113),Z3506⟩,⟨⟨(R u79 Z786 79),(R Z5518 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R (R Z6803 u24 24) u88 88),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,(R Z2884 u24 24),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R Z5613 u36 36) u100 100),Z941,Z941⟩,⟨Z2013,Z6979,Z2013,Z2013⟩,Z2961⟩,⟨⟨Z244,Z4452,Z244,Z244⟩,⟨Z1236,Z5870,Z1236,Z1236⟩,⟨Z2210,(R (R Z7524 u24 24) u88 88),Z2210,Z2210⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z450 65),(R Z4822 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,Z6280,Z1478,Z1478⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3296 127)⟩,⟨⟨Z688,(R (R Z5198 u36 36) u100 100),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6543,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2699 u100 100) u114 114),Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z5694,Z990,Z990⟩,⟨(R u102 Z2070 102),Z7138,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u102 Z292 102),(R (R Z4568 u36 36) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1300,Z5996,Z1300,Z1300⟩,⟨Z2274,(R (R Z7549 u24 24) u88 88),Z2274,Z2274⟩,Z3213⟩,⟨⟨(R u15 Z525 15),Z4879,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1508,(R (R Z6354 u24 24) u88 88),Z1508,Z1508⟩,Z2497,Z3353⟩,⟨⟨(R u15 Z728 15),Z5359,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,Z6608,Z1809,Z1809⟩,(R u118 (R u102 Z2787 102) 118),Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1052,(R (R Z5762 u36 36) u100 100),Z1052,Z1052⟩,⟨(R u106 Z2163 106),(R (R Z7402 u24 24) u88 88),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3088⟩,⟨⟨(R u79 Z344 79),Z4692,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,Z6063,Z1388,Z1388⟩,⟨Z2344,Z7705,Z2344,Z2344⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z600 76),(R Z5103 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1534,(R (R Z6384 u24 24) u88 88),Z1534,Z1534⟩,(R u113 Z2535 113),Z3451⟩,⟨⟨(R u79 Z753 79),Z5432,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1900 102),Z6719,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z2841 127),Z3703⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4304,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u118 Z1112 118),(R (R Z5784 u36 36) u100 100),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u106 Z2179 106),(R (R Z7506 u24 24) u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3118⟩,⟨⟨(R Z403 u88 88),Z4757,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1418 u12 12),Z6143,(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R u102 Z2382 102),Z3264⟩,⟨⟨(R u15 Z620 15),(R (R Z5151 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6452,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2634 113),Z3525⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6894,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,(R u118 Z2896 118),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,Z5645,Z952,Z952⟩,⟨Z2027,(R (R Z7054 u24 24) u88 88),Z2027,Z2027⟩,Z2980⟩,⟨⟨Z261,Z4468,Z261,Z261⟩,⟨Z1274,Z5890,Z1274,Z1274⟩,⟨Z2224,(R (R Z7530 u24 24) u88 88),Z2224,Z2224⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4836,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1494,(R (R Z6295 u24 24) u88 88),Z1494,Z1494⟩,Z2454,(R u127 Z3300 127)⟩,⟨⟨Z692,(R (R Z5269 u36 36) u100 100),Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6555,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2719 49),Z3615⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3878,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1004,(R (R Z5712 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2096,(R (R Z7307 u24 24) u88 88),Z2096,Z2096⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4579 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1309 u18 18),Z6012,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z7560 u24 24) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,(R u118 Z3221 118)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4903,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1512,(R (R Z6362 u24 24) u88 88),Z1512,Z1512⟩,Z2504,Z3375⟩,⟨⟨(R u15 Z741 15),(R (R Z5374 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1815 u100 100),Z6628,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u118 Z2794 118),Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4152 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u81 81),(R (R Z5766 u36 36) u100 100),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u106 Z2167 106),(R (R Z7408 u24 24) u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3099⟩,⟨⟨Z354,Z4708,Z354,Z354⟩,⟨Z1393,Z6091,Z1393,Z1393⟩,⟨Z2351,Z7724,Z2351,Z2351⟩,(R u127 Z3252 127)⟩,⟨⟨(R u76 Z605 76),(R Z5111 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1541,(R (R Z6398 u24 24) u88 88),Z1541,Z1541⟩,(R u49 Z2544 49),Z3456⟩,⟨⟨Z758,(R (R Z5469 u36 36) u100 100),Z758,Z758⟩,⟨Z1923,(R (R Z6793 u24 24) u88 88),Z1923,Z1923⟩,(R u127 Z2850 127),Z3722⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4376 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5788 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u106 Z2183 106),(R (R Z7511 u24 24) u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3122⟩,⟨⟨(R u1 Z414 1),Z4765,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1428 76),Z6156,(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u102 Z2388 102),(R u63 Z3268 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5155 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z6482,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2647,Z3538⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R (R Z6947 u24 24) u88 88),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,Z2912,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R Z5550 u36 36) u90 90) u100 100),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1983,(R (R Z6952 u24 24) u88 88),Z1983,Z1983⟩,(R u113 Z2940 113)⟩,⟨⟨(R u65 Z226 65),(R Z4408 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,Z5853,Z1174,Z1174⟩,⟨(R u106 Z2188 106),(R (R Z7516 u24 24) u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u63 Z3136 63)⟩,⟨⟨(R u1 Z426 1),Z4783,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1439 76),Z6244,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u106 Z2393 106),(R u63 Z3273 63)⟩,⟨⟨(R u79 Z657 79),Z5179,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1654 u88 88),Z6512,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2680,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u81 81),Z5659,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2039,(R (R Z7085 u24 24) u88 88),Z2039,Z2039⟩,(R u106 Z2994 106)⟩,⟨⟨(R Z273 u38 38),Z4500,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5974 u24 24) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2240,(R (R Z7539 u24 24) u88 88),Z2240,Z2240⟩,(R Z3199 u54 54)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4858,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1500,Z6320,Z1500,Z1500⟩,Z2470,Z3320⟩,⟨⟨Z708,(R (R Z5275 u36 36) u100 100),Z708,Z708⟩,⟨(R (R Z1736 u36 36) u42 42),Z6574,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u118 (R u113 Z2733 113) 118),Z3620⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3883,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1016,Z5739,Z1016,Z1016⟩,⟨(R u106 Z2110 106),(R (R Z7319 u24 24) u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3068⟩,⟨⟨(R u79 Z328 79),Z4636,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R (R Z6046 u24 24) u88 88),Z1364,Z1364⟩,⟨Z2302,Z7637,Z2302,Z2302⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z551 79),Z5077,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1517,(R (R Z6370 u24 24) u88 88),Z1517,Z1517⟩,(R u49 Z2518 49),Z3397⟩,⟨⟨(R u79 Z746 79),(R (R Z5381 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1887,Z6659,Z1887,Z1887⟩,(R u63 Z2814 63),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4180,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5777 u36 36) u100 100),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u106 Z2172 106),(R (R Z7496 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3109⟩,⟨⟨(R Z374 u24 24),Z4728,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1399,(R (R Z6116 u24 24) u88 88),Z1399,Z1399⟩,⟨(R (R Z2370 u38 38) u42 42),Z7749,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z612 76),(R (R Z5128 u36 36) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1551 u90 90),Z6412,(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u49 Z2610 49),Z3498⟩,⟨⟨(R u15 Z767 15),(R Z5509 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z6799 u24 24) u88 88),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,(R (R Z2881 u24 24) u54 54),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5605,Z917,Z917⟩,⟨Z2003,(R (R Z6958 u24 24) u88 88),Z2003,Z2003⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4432 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),Z5864,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2197,(R (R Z7521 u24 24) u88 88),Z2197,Z2197⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z441 65),(R Z4813 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z6268,Z1452,Z1452⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3293 127)⟩,⟨⟨Z669,Z5189,Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2695 u114 114),Z3586⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R (R Z5669 u36 36) u100 100),Z978,Z978⟩,⟨(R u102 Z2059 102),(R (R Z7094 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u102 Z288 102),(R (R Z4516 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1294,Z5988,Z1294,Z1294⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R Z7546 u24 24) u88 88),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,(R Z3203 u54 54)⟩,⟨⟨(R u106 Z503 106),(R (R Z4865 u36 36) u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1504,Z6348,Z1504,Z1504⟩,Z2478,Z3328⟩,⟨⟨Z721,(R Z5336 u90 90),Z721,Z721⟩,⟨(R Z1788 u36 36),Z6600,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u118 Z2781 118),Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4012 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z5750,Z1027,Z1027⟩,⟨(R u106 Z2116 106),(R (R Z7399 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3085⟩,⟨⟨(R u79 Z340 79),Z4676,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,Z6052,Z1376,Z1376⟩,⟨Z2319,Z7645,Z2319,Z2319⟩,(R u63 Z3241 63)⟩,⟨⟨(R u76 Z593 76),(R (R Z5092 u36 36) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1528,(R (R Z6375 u24 24) u88 88),Z1528,Z1528⟩,(R u113 Z2531 113),Z3417⟩,⟨⟨(R u79 Z750 79),(R Z5418 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),Z6688,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z2834 127),Z3688⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4276 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u118 (R u82 Z1109 82) 118),(R (R Z5781 u36 36) u100 100),(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨(R u106 Z2176 106),(R (R Z7503 u24 24) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3113⟩,⟨⟨(R Z400 u88 88),(R Z4754 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1407,Z6136,Z1407,Z1407⟩,⟨(R u106 (R u102 Z2379 102) 106),Z7824,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u76 Z616 76),Z5144,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6436,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2624 113),Z3517⟩,⟨⟨(R u79 Z787 79),(R Z5520 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1961 102),(R (R Z6805 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R (R Z2885 u24 24) u54 54),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R (R Z5614 u36 36) u100 100),Z948,Z948⟩,⟨Z2015,Z6985,Z2015,Z2015⟩,Z2965⟩,⟨⟨Z247,Z4456,Z247,Z247⟩,⟨Z1259,Z5871,Z1259,Z1259⟩,⟨Z2212,(R (R Z7526 u24 24) u88 88),Z2212,Z2212⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z452 65),(R Z4823 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z6284,Z1482,Z1482⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3297 127)⟩,⟨⟨Z689,(R (R (R Z5225 u36 36) u90 90) u100 100),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6544,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2700,Z3595⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z998 82),Z5704,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z2072 102),Z7152,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u102 Z293 102),(R (R Z4572 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1301,Z6000,Z1301,Z1301⟩,⟨(R u76 Z2275 76),(R (R Z7551 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u118 Z3214 118)⟩,⟨⟨(R u15 Z529 15),Z4890,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1509,(R (R Z6356 u24 24) u88 88),Z1509,Z1509⟩,Z2501,Z3357⟩,⟨⟨(R u15 Z731 15),(R (R Z5363 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),Z6612,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u118 Z2788 118),Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4136 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1057,(R (R Z5763 u36 36) u100 100),Z1057,Z1057⟩,⟨(R u106 Z2164 106),(R (R Z7404 u24 24) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3091⟩,⟨⟨(R u79 Z346 79),Z4696,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,Z6071,Z1389,Z1389⟩,⟨Z2345,Z7712,Z2345,Z2345⟩,(R u127 Z3249 127)⟩,⟨⟨(R u76 Z602 76),(R Z5104 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1535,(R (R Z6388 u24 24) u88 88),Z1535,Z1535⟩,(R u113 Z2537 113),Z3452⟩,⟨⟨(R u79 Z754 79),Z5441,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),(R (R Z6734 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z2846 127),Z3704⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4332 u36 36) u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u82 Z1119 82),(R (R Z5785 u36 36) u100 100),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u106 Z2180 106),(R (R Z7507 u24 24) u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3119⟩,⟨⟨(R Z404 u88 88),(R (R Z4758 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1425,Z6144,Z1425,Z1425⟩,(R u102 Z2383 102),(R u63 Z3265 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5152 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6456,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2635 113),Z3528⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5539 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u118 (R u102 Z1966 102) 118),(R (R Z6918 u24 24) u88 88),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,(R u118 Z2897 118),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,Z5648,Z953,Z953⟩,⟨Z2028,Z7061,Z2028,Z2028⟩,(R Z2986 u42 42)⟩,⟨⟨(R Z269 u38 38),(R (R Z4476 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1277,Z5914,Z1277,Z1277⟩,⟨Z2235,(R (R Z7531 u24 24) u88 88),Z2235,Z2235⟩,Z3175⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4839 u36 36) u100 100),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1495,(R (R Z6296 u24 24) u88 88),Z1495,Z1495⟩,Z2465,Z3316⟩,⟨⟨Z694,(R (R Z5271 u36 36) u100 100),Z694,Z694⟩,⟨Z1712,Z6556,Z1712,Z1712⟩,(R Z2724 u54 54),Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R (R Z5713 u36 36) u100 100),Z1005,Z1005⟩,⟨(R Z2104 u42 42),(R (R Z7308 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4580 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1310 u18 18),Z6016,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z7561 u24 24) u88 88),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,(R u118 Z3223 118)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5063 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1513,(R (R Z6363 u24 24) u88 88),Z1513,Z1513⟩,Z2505,Z3376⟩,⟨⟨(R u79 Z742 79),(R (R Z5377 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z6631,Z1817,Z1817⟩,(R u118 (R u102 Z2795 102) 118),Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u81 81),(R (R Z5767 u36 36) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u106 Z2168 106),(R (R Z7489 u24 24) u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3100⟩,⟨⟨Z357,Z4712,Z357,Z357⟩,⟨Z1394,Z6100,Z1394,Z1394⟩,⟨Z2352,Z7726,Z2352,Z2352⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z606 76),(R Z5112 u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1542,(R (R Z6399 u24 24) u88 88),Z1542,Z1542⟩,(R u49 Z2549 49),Z3458⟩,⟨⟨(R u15 Z760 15),(R (R Z5470 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1951 102),(R (R Z6794 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z2852 127),Z3724⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),Z5823,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2184 106),(R (R Z7512 u24 24) u88 88),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3123⟩,⟨⟨(R u1 Z415 1),Z4766,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1429,Z6168,Z1429,Z1429⟩,(R u102 Z2389 102),(R u63 Z3269 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5156 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z6492,Z1629,Z1629⟩,Z2658,Z3553⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R (R Z6948 u24 24) u88 88),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,(R u49 Z2920 49),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R Z5577 u90 90),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1989,(R (R Z6954 u24 24) u88 88),Z1989,Z1989⟩,(R u113 Z2943 113)⟩,⟨⟨(R u65 Z227 65),(R Z4412 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),Z5857,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R (R Z7517 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3138 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z4789 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1440 76),Z6252,(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u102 Z2394 102),(R u63 Z3274 63)⟩,⟨⟨(R u79 Z658 79),Z5185,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1655,Z6522,Z1655,Z1655⟩,Z2682,Z3572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3860,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z967 u81 81),(R (R Z5664 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2040,(R (R Z7088 u24 24) u88 88),Z2040,Z2040⟩,(R u106 Z2997 106)⟩,⟨⟨Z281,Z4504,Z281,Z281⟩,⟨Z1289,(R (R Z5976 u24 24) u88 88),Z1289,Z1289⟩,⟨Z2241,(R (R Z7541 u24 24) u88 88),Z2241,Z2241⟩,Z3200⟩,⟨⟨(R u76 Z496 76),(R (R Z4860 u36 36) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1501,Z6328,Z1501,Z1501⟩,Z2472,Z3324⟩,⟨⟨Z718,(R (R Z5276 u36 36) u100 100),Z718,Z718⟩,⟨(R (R Z1737 u38 38) u42 42),Z6580,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2739 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1021 u88 88),Z5747,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u106 Z2112 106),Z7359,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3071⟩,⟨⟨(R u79 Z331 79),Z4640,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R (R Z6047 u24 24) u88 88),Z1369,Z1369⟩,⟨Z2303,Z7638,Z2303,Z2303⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5078 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1518,(R (R Z6371 u24 24) u88 88),Z1518,Z1518⟩,(R u49 Z2520 49),Z3399⟩,⟨⟨(R u79 Z747 79),Z5393,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),Z6660,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z2815 63),Z3670⟩⟩,⟨⟨⟨Z141,Z4184,Z141,Z141⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R Z5778 u36 36) u100 100),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨(R u106 Z2173 106),(R (R Z7500 u24 24) u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3110⟩,⟨⟨(R Z377 u24 24),Z4732,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1401,Z6120,Z1401,Z1401⟩,⟨(R u106 Z2375 106),Z7779,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u76 Z613 76),Z5134,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1552 u90 90),Z6416,(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u113 Z2621 113),Z3500⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1957 102),(R (R Z6801 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z2882 u24 24) u54 54),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,Z5607,Z922,Z922⟩,⟨Z2009,Z6972,Z2009,Z2009⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z238 65),Z4440,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,Z5865,Z1181,Z1181⟩,⟨Z2198,(R (R Z7522 u24 24) u88 88),Z2198,Z2198⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z446 65),(R Z4815 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,Z6272,Z1470,Z1470⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3294 127)⟩,⟨⟨Z671,Z5190,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6539,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2696 u100 100) u114 114),Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R Z5670 u36 36) u100 100),Z979,Z979⟩,⟨(R u102 Z2060 102),Z7100,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u102 Z289 102),(R (R Z4560 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1295,Z5990,Z1295,Z1295⟩,⟨(R u106 Z2271 106),(R (R Z7547 u24 24) u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u118 Z3208 118)⟩,⟨⟨Z512,(R (R Z4866 u36 36) u100 100),Z512,Z512⟩,⟨Z1506,(R (R Z6350 u24 24) u88 88),Z1506,Z1506⟩,Z2479,Z3351⟩,⟨⟨Z722,(R Z5339 u90 90),Z722,Z722⟩,⟨(R Z1789 u36 36),Z6603,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u118 (R u102 Z2782 102) 118),Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1048,Z5751,Z1048,Z1048⟩,⟨Z2125,(R (R Z7400 u24 24) u88 88),Z2125,Z2125⟩,Z3086⟩,⟨⟨(R u79 Z341 79),Z4680,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,Z6056,Z1381,Z1381⟩,⟨Z2342,Z7667,Z2342,Z2342⟩,(R u63 Z3244 63)⟩,⟨⟨(R u76 Z594 76),Z5098,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1529,(R (R Z6376 u24 24) u88 88),Z1529,Z1529⟩,(R u113 Z2532 113),Z3418⟩,⟨⟨(R u79 Z751 79),(R Z5420 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z6706,Z1897,Z1897⟩,(R u127 Z2837 127),Z3697⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4284,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1110,(R (R Z5782 u36 36) u100 100),Z1110,Z1110⟩,⟨(R u106 Z2177 106),(R (R Z7504 u24 24) u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3114⟩,⟨⟨Z401,Z4755,Z401,Z401⟩,⟨Z1409,Z6139,Z1409,Z1409⟩,(R u106 Z2380 106),(R u127 Z3262 127)⟩,⟨⟨(R u76 Z617 76),Z5147,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6438,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2632 113),Z3521⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z6835,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,(R u118 Z2886 118),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,(R (R Z5615 u36 36) u100 100),Z949,Z949⟩,⟨Z2024,Z6988,Z2024,Z2024⟩,Z2969⟩,⟨⟨Z249,Z4460,Z249,Z249⟩,⟨Z1260,Z5872,Z1260,Z1260⟩,⟨Z2217,(R (R Z7527 u24 24) u88 88),Z2217,Z2217⟩,(R u127 Z3164 127)⟩,⟨⟨Z459,(R Z4825 u90 90),Z459,Z459⟩,⟨Z1490,Z6292,Z1490,Z1490⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3298 127)⟩,⟨⟨Z690,(R (R Z5237 u36 36) u100 100),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6548,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2712 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z999 82),(R (R Z5709 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2081 u100 100),Z7153,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3050 127)⟩,⟨⟨Z294,(R (R Z4576 u36 36) u100 100),Z294,Z294⟩,⟨Z1304,Z6004,Z1304,Z1304⟩,⟨(R u76 Z2278 76),(R (R Z7552 u24 24) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u118 Z3218 118)⟩,⟨⟨(R u15 Z530 15),Z4896,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1510,(R (R Z6358 u24 24) u88 88),Z1510,Z1510⟩,Z2502,Z3359⟩,⟨⟨(R u15 Z732 15),Z5369,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),Z6615,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u118 (R u102 Z2789 102) 118),Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1058,(R (R Z5764 u36 36) u100 100),Z1058,Z1058⟩,⟨(R u106 Z2165 106),(R (R Z7406 u24 24) u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3094⟩,⟨⟨Z349,Z4700,Z349,Z349⟩,⟨Z1390,Z6075,Z1390,Z1390⟩,⟨Z2347,Z7714,Z2347,Z2347⟩,(R u127 Z3250 127)⟩,⟨⟨(R u76 Z603 76),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1536,(R (R Z6390 u24 24) u88 88),Z1536,Z1536⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3454⟩,⟨⟨(R u79 Z755 79),(R (R Z5454 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1906 102),(R (R Z6765 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z2847 127),Z3706⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4356,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u118 (R u82 Z1120 82) 118),(R (R Z5786 u36 36) u100 100),(R u118 (R u82 Z1120 82) 118),(R u118 (R u82 Z1120 82) 118)⟩,⟨(R u106 Z2181 106),(R (R Z7508 u24 24) u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3120⟩,⟨⟨(R Z405 u88 88),Z4760,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u76 Z1426 76),Z6148,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u106 (R u102 Z2385 102) 106),(R u63 Z3266 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5153 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6460,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2636 113),Z3531⟩,⟨⟨(R u79 Z792 79),(R Z5541 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6920,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,(R u118 Z2899 118),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z5650,Z961,Z961⟩,⟨Z2029,(R (R Z7068 u24 24) u88 88),Z2029,Z2029⟩,(R Z2989 u42 42)⟩,⟨⟨(R Z270 u38 38),Z4484,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5922,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2236,(R (R Z7532 u24 24) u88 88),Z2236,Z2236⟩,Z3177⟩,⟨⟨(R Z484 u42 42),(R (R Z4849 u36 36) u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1496,Z6300,Z1496,Z1496⟩,Z2466,Z3317⟩,⟨⟨Z695,(R (R Z5272 u36 36) u100 100),Z695,Z695⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6558,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u118 (R u113 Z2727 113) 118),Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1010 82),(R (R Z5714 u36 36) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2105 u42 42),(R (R Z7309 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z4584 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1311,Z6028,Z1311,Z1311⟩,⟨(R u76 Z2287 76),(R (R Z7565 u24 24) u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3226⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5065,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1514,(R (R Z6364 u24 24) u88 88),Z1514,Z1514⟩,(R u49 Z2510 49),Z3378⟩,⟨⟨(R u79 Z743 79),(R (R Z5378 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6636,Z1871,Z1871⟩,(R u118 (R u102 Z2799 102) 118),Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4168,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u81 81),(R (R Z5774 u36 36) u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u106 Z2169 106),(R (R Z7490 u24 24) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3101⟩,⟨⟨Z364,Z4716,Z364,Z364⟩,⟨Z1395,Z6108,Z1395,Z1395⟩,⟨Z2358,Z7731,Z2358,Z2358⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z607 76),(R Z5114 u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1547 u90 90),(R (R Z6400 u24 24) u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2594,Z3460⟩,⟨⟨(R u15 Z761 15),(R (R Z5471 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1952 102),(R (R Z6795 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2855,Z3725⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z5824,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2185 106),(R (R Z7513 u24 24) u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3124⟩,⟨⟨(R u1 Z421 1),Z4767,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1430 76),Z6236,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2390,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z647 79),Z5166,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z6496,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2665,Z3557⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1972 102),(R (R Z6949 u24 24) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u49 Z2921 49),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R Z5598 u36 36) u100 100),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z1990,(R (R Z6955 u24 24) u88 88),Z1990,Z1990⟩,(R u113 Z2946 113)⟩,⟨⟨(R u65 Z232 65),(R Z4420 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),Z5859,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,(R (R Z7518 u24 24) u88 88),Z2191,Z2191⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z437 65),Z4795,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1442 u90 90),Z6256,(R Z1442 u90 90),(R Z1442 u90 90)⟩,Z2401,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z659 79),Z5187,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1656 u88 88),Z6532,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2691,Z3578⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R Z969 u81 81),(R (R Z5667 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2050,(R (R Z7091 u24 24) u88 88),Z2050,Z2050⟩,(R u106 Z3003 106)⟩,⟨⟨(R u102 Z282 102),Z4508,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1291,Z5980,Z1291,Z1291⟩,⟨Z2242,(R (R Z7542 u24 24) u88 88),Z2242,Z2242⟩,(R Z3201 u54 54)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z4863 u36 36) u100 100),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1502,Z6336,Z1502,Z1502⟩,Z2475,Z3326⟩,⟨⟨Z719,(R Z5329 u90 90),Z719,Z719⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6584,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u113 Z2744 113),Z3633⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3885,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1023,Z5748,Z1023,Z1023⟩,⟨(R u106 Z2113 106),Z7361,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3073⟩,⟨⟨(R u79 Z334 79),Z4644,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R (R Z6048 u24 24) u88 88),Z1371,Z1371⟩,⟨Z2304,Z7640,Z2304,Z2304⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z556 79),Z5084,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,(R (R Z6372 u24 24) u88 88),Z1519,Z1519⟩,(R u49 Z2524 49),Z3412⟩,⟨⟨(R u79 Z748 79),Z5404,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),Z6672,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z2820 63),Z3684⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4188,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u82 Z1107 82),(R (R Z5779 u36 36) u100 100),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u106 Z2174 106),(R (R Z7501 u24 24) u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3111⟩,⟨⟨(R Z378 u24 24),Z4751,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1403,Z6128,Z1403,Z1403⟩,⟨(R u102 Z2376 102),Z7818,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u76 Z614 76),Z5137,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6420,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2622 113),Z3505⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5517 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R (R Z6802 u24 24) u88 88),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,(R (R Z2883 u24 24) u54 54),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z5609 u36 36) u100 100),Z940,Z940⟩,⟨Z2010,Z6978,Z2010,Z2010⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z239 65),Z4448,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,Z5868,Z1235,Z1235⟩,⟨Z2204,(R (R Z7523 u24 24) u88 88),Z2204,Z2204⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z6276,Z1471,Z1471⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3295 127)⟩,⟨⟨Z686,Z5192,Z686,Z686⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6540,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2697 u100 100) u114 114),Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5671 u36 36) u100 100),Z980,Z980⟩,⟨Z2064,Z7121,Z2064,Z2064⟩,(R u63 Z3037 63)⟩,⟨⟨(R u102 Z291 102),(R (R Z4565 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1298,Z5992,Z1298,Z1298⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z7548 u24 24) u88 88),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,(R u118 Z3212 118)⟩,⟨⟨(R u15 Z524 15),(R (R Z4867 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1507,(R (R Z6352 u24 24) u88 88),Z1507,Z1507⟩,Z2493,Z3352⟩,⟨⟨Z723,(R (R Z5353 u36 36) u100 100),Z723,Z723⟩,⟨Z1808,Z6607,Z1808,Z1808⟩,(R u118 Z2783 118),Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1051,Z5752,Z1051,Z1051⟩,⟨Z2135,(R (R Z7401 u24 24) u88 88),Z2135,Z2135⟩,Z3087⟩,⟨⟨(R u79 Z343 79),Z4688,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z6059,Z1382,Z1382⟩,⟨Z2343,Z7670,Z2343,Z2343⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z595 76),(R Z5102 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1530,(R (R Z6380 u24 24) u88 88),Z1530,Z1530⟩,(R u113 Z2534 113),Z3420⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1899 102),(R (R Z6717 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z2840 127),Z3701⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4300,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u118 Z1111 118),(R (R Z5783 u36 36) u100 100),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u106 Z2178 106),(R (R Z7505 u24 24) u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3117⟩,⟨⟨(R Z402 u88 88),Z4756,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1412,Z6140,Z1412,Z1412⟩,(R u106 Z2381 106),(R u127 Z3263 127)⟩,⟨⟨Z618,(R (R Z5149 u36 36) u100 100),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6448,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2633 113),Z3524⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5531 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1963 102),(R (R Z6887 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u118 Z2888 118),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z5642,Z951,Z951⟩,⟨Z2025,Z7018,Z2025,Z2025⟩,Z2978⟩,⟨⟨Z258,Z4464,Z258,Z258⟩,⟨Z1273,Z5882,Z1273,Z1273⟩,⟨Z2223,(R (R Z7528 u24 24) u88 88),Z2223,Z2223⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4828 u36 36) u100 100),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1492,(R (R Z6294 u24 24) u88 88),Z1492,Z1492⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3299 127)⟩,⟨⟨Z691,(R (R Z5258 u36 36) u100 100),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6552,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2717 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1000 82),(R (R Z5711 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2083,Z7154,Z2083,Z2083⟩,(R u127 Z3051 127)⟩,⟨⟨Z300,(R (R Z4577 u36 36) u100 100),Z300,Z300⟩,⟨Z1307,Z6008,Z1307,Z1307⟩,⟨(R u106 Z2280 106),(R (R Z7558 u24 24) u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u118 Z3220 118)⟩,⟨⟨(R u15 Z531 15),Z4902,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1511,(R (R Z6360 u24 24) u88 88),Z1511,Z1511⟩,Z2503,Z3372⟩,⟨⟨(R u15 Z734 15),Z5372,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),Z6616,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u118 (R u102 Z2793 102) 118),Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1059,(R (R Z5765 u36 36) u100 100),Z1059,Z1059⟩,⟨(R u106 Z2166 106),(R (R Z7407 u24 24) u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3096⟩,⟨⟨Z353,Z4704,Z353,Z353⟩,⟨Z1392,Z6087,Z1392,Z1392⟩,⟨Z2348,Z7723,Z2348,Z2348⟩,(R u127 Z3251 127)⟩,⟨⟨(R u76 Z604 76),(R Z5110 u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1540,(R (R Z6392 u24 24) u88 88),Z1540,Z1540⟩,(R u49 Z2543 49),Z3455⟩,⟨⟨(R u79 Z757 79),Z5462,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R (R Z6779 u24 24) u88 88),Z1911,Z1911⟩,(R u127 Z2849 127),Z3719⟩⟩,⟨⟨⟨Z194,(R Z4372 u90 90),Z194,Z194⟩,⟨(R u118 (R u82 Z1121 82) 118),(R (R Z5787 u36 36) u100 100),(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨(R u106 Z2182 106),(R (R Z7509 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3121⟩,⟨⟨Z406,Z4764,Z406,Z406⟩,⟨Z1427,Z6152,Z1427,Z1427⟩,(R u106 Z2386 106),(R u63 Z3267 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5154 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z6464,Z1606,Z1606⟩,Z2645,Z3536⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1968 102),(R (R Z6932 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2910 u88 88),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u81 81),Z5652,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2030,(R (R Z7083 u24 24) u88 88),Z2030,Z2030⟩,(R Z2990 u42 42)⟩,⟨⟨(R Z271 u38 38),Z4492,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5956,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2237,(R (R Z7534 u24 24) u88 88),Z2237,Z2237⟩,Z3196⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4855,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1497,Z6304,Z1497,Z1497⟩,Z2467,Z3318⟩,⟨⟨Z702,(R (R Z5273 u36 36) u100 100),Z702,Z702⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6568,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u118 (R u113 Z2731 113) 118),Z3618⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3881,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1011 82),(R (R Z5715 u36 36) u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2107 u42 42),(R (R Z7313 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z4588 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,Z6040,Z1341,Z1341⟩,⟨Z2295,Z7567,Z2295,Z2295⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5069,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1515,(R (R Z6366 u24 24) u88 88),Z1515,Z1515⟩,(R u49 Z2514 49),Z3380⟩,⟨⟨(R u79 Z744 79),(R (R Z5379 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z6639,Z1885,Z1885⟩,(R u118 (R Z2801 u114 114) 118),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R (R Z5775 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u106 Z2170 106),(R (R Z7491 u24 24) u88 88),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3105⟩,⟨⟨Z366,Z4720,Z366,Z366⟩,⟨Z1396,(R (R Z6114 u24 24) u88 88),Z1396,Z1396⟩,⟨Z2364,Z7734,Z2364,Z2364⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z609 76),(R (R Z5117 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1548 u90 90),Z6404,(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u49 Z2597 49),Z3465⟩,⟨⟨(R u15 Z762 15),Z5495,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R (R Z6796 u24 24) u88 88),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,Z2859,Z3729⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4392 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z5828,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2186 106),(R (R Z7514 u24 24) u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z423 1),(R Z4770 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u76 Z1437 76),(R (R Z6238 u24 24) u88 88),(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u106 (R u102 Z2391 102) 106),(R u63 Z3271 63)⟩,⟨⟨(R u79 Z648 79),Z5168,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z6500,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2670 u36 36),Z3560⟩,⟨⟨(R u82 Z902 82),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1977,(R (R Z6950 u24 24) u88 88),Z1977,Z1977⟩,(R u49 Z2926 49),Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21608 ok21608)

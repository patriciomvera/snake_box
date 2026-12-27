import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35092 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490073) (lf 115455701016658) (lf 90117)) (node (lf 1826977) (lf 117658683621420) (lf 1098971775351947306) (lf 1826977)) (node (lf 565315) (lf 1116978477548273692) (lf 565315) (lf 565315)) (node (lf 8255266891) (lf 122604941836296) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3227975) (lf 1062947375842476040) (lf 11476770955)) (node (lf 31339370061861) (lf 15033983072) (lf 9003002010946742485066) (lf 31339370061861)) (node (lf 8043744303020015894674) (lf 13825065000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 1098983321835044876) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3449251) (lf 81368424153108) (lf 5570453523)) (node (lf 35737416572945) (lf 981863889644093456) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733439179) (lf 954876376337989676) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130745) (lf 6980100132) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715631349909) (lf 1008913529116033048) (lf 990885382684229668) (lf 101715631349909)) (node (lf 4362543145) (lf 1008889885857480728) (lf 4362543145) (lf 4362543145)) (node (lf 843877) (lf 8855401031261475225664) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 990896933328093234) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1204363) (lf 3309861) (lf 134155384815720) (lf 1204363)) (node (lf 2214797329) (lf 981891932828155950) (lf 1098979471933243440) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 7896161312436369653788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792429613) (lf 6375899144) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887652997285959254020) (lf 3342675) (lf 6272559594774731063308) (lf 9887652997285959254020)) (node (lf 837765199679471754) (lf 1080980471888609364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832804051) (lf 1008926169741606952) (lf 14832804051) (lf 14832804051)) (node (lf 66528306159701) (lf 122605479165972) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677893637) (lf 3473791) (lf 9002776801278559600660) (lf 1677893637)) (node (lf 1089971177395601554) (lf 1116971880478507024) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057755) (lf 1135026961187029036) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 1062972118746890278) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 981874339434151964) (lf 97861232902180) (lf 14698127515)) (node (lf 1116998273120780440) (lf 95667712540696) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 119861129461846) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 1004423675531460664) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 81370839941128) (lf 4630814725)) (node (lf 319523) (lf 954870335869190202) (lf 120953259130928) (lf 319523)) (node (lf 61028197556295) (lf 136347495268392) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 134148203733000) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3408225) (lf 765688905688498188) (lf 5301985295)) (node (lf 1433647) (lf 1117015865977405536) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 1116988373152940076) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 1062930883168428052) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 837759150552727568) (lf 8707664924895688933396) (lf 1237015)) (node (lf 1499191) (lf 9298023783451228373008) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 8265105211006091182126) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824900700) (lf 1062972119015325738) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10478164982626875817996) (lf 102265520603176) (lf 990907372917112868) (lf 10478164982626875817996)) (node (lf 138001260109979) (lf 136349643374616) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 8043744299713359953998) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 120952655151172) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13745036271621) (lf 3350935) (lf 91266444738568) (lf 13745036271621)) (node (lf 100617059360903) (lf 1080971125838446656) (lf 9002956965054864048184) (lf 100617059360903)) (node (lf 131956429406352) (lf 1080963973643681832) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 1004403881369075724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175837705) (lf 3309933) (lf 828739304229896204) (lf 26939175837705)) (node (lf 26941189365801) (lf 702640709660016656) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745049) (lf 1116994970222805036) (lf 1745049) (lf 1745049)) (node (lf 16577880247) (lf 122607894986788) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 1134996725959720976) (lf 990873288862040084) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 9298239956233342550032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 9150666024534118629430) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 12818645040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 131954482479144) (lf 8707664934791293583398) (lf 270363)) (node (lf 516143) (lf 954848888546983964) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 9150593986731289870426) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 6980100166) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 1098993770618060882) (lf 155659)) (node (lf 1826971) (lf 123156241842220) (lf 97861098684464) (lf 1826971)) (node (lf 1663171) (lf 100066027552796) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 6375637000) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3244363) (lf 115454224400392) (lf 11476885643)) (node (lf 57728185999397) (lf 16644595832) (lf 1098999263142936668) (lf 57728185999397)) (node (lf 1744981) (lf 15033172008) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 860278798225293332) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 3187075) (lf 990873288056274964) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 1134986279256391696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510733373595) (lf 1117005965339246636) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018041) (lf 134153237332004) (lf 17249018041) (lf 17249018041))) (node (node (lf 828750302635278484) (lf 89620666974236) (lf 97859890708516) (lf 828750302635278484)) (node (lf 8120639529) (lf 783709901133545496) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 9150666030031676768320) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 1062954527366152242) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3227943) (lf 76968229961736) (lf 1597587)) (node (lf 6509830161) (lf 12215148598) (lf 120952453627952) (lf 6509830161)) (node (lf 58829979607051) (lf 8855446047466539712540) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788191944845590572) (lf 111063492804616) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 702640716170477700) (lf 3424599) (lf 765688905285795852) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 1135030259721961512) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306045013) (lf 909808494965243924) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 83418980732527781374738436) (lf 10939293740) (lf 81368558469140) (lf 83418980732527781374738436)) (node (lf 3825623061) (lf 95667175669776) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605853) (lf 1117024657037197356) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 122606955397162) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 1080971123422527516) (lf 1062950674377408548) (lf 14698373275)) (node (lf 1531963) (lf 9150404799263056248856) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 123159932829786) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 1062972119954849848) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 93461307228168) (lf 1006706695)) (node (lf 1400995) (lf 1008908582051905594) (lf 134148204068912) (lf 1400995)) (node (lf 16040714443) (lf 927837185984806952) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 1004384090159480844) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3514795) (lf 8707628891700623392780) (lf 13892722831)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101255893) (lf 12214255660) (lf 15101255893) (lf 15101255893)) (node (lf 1135041812513980628) (lf 105014500835364) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838675991) (lf 9664225296) (lf 828743702276407316) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 123154966773776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218709) (lf 105565330604086) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180253) (lf 105015708942384) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361557) (lf 1335336) (lf 1098999263142838308) (lf 10537361557)) (node (lf 16980074653) (lf 8043735262827291246616) (lf 16980074653) (lf 16980074653)) (node (lf 7852564517) (lf 9150593980134220103758) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 14966128708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098481635332) (lf 3473729) (lf 1062942977795899400) (lf 9740061028098481635332)) (node (lf 1035923583015338118) (lf 13826023502) (lf 120952453644356) (lf 1035923583015338118)) (node (lf 63228026216531) (lf 12482723880) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084153393) (lf 105012756267020) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10035244966473436872712) (lf 3408241) (lf 1062926485121695756) (lf 10035244966473436872712)) (node (lf 35737416622121) (lf 7822122127965194256400) (lf 35737416622121) (lf 35737416622121)) (node (lf 2039961) (lf 963875879145439276) (lf 2039961) (lf 2039961)) (node (lf 2039929) (lf 12818366500) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 107212584583192) (lf 1098959680724336660) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 7084252369413516525592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 8043735281518988918842) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 129749620613168) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 107214061027372) (lf 1098969576328691750) (lf 778273)) (node (lf 1564847) (lf 1080949679992406044) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 122605479125012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 129757338239046) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1062970465587028060) (lf 1138821)) (node (lf 1564815) (lf 136347495268387) (lf 1098976173398310960) (lf 1564815)) (node (lf 1459221259480481796) (lf 113260167282716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 4228251656) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3359055) (lf 1098989367538040840) (lf 1155085)) (node (lf 57727649128457) (lf 954876383787122766) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 1008919572671741992) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 81370236190740) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 3416479) (lf 747678905225494548) (lf 14161240211)) (node (lf 7718002739) (lf 864770297587662864) (lf 7718002739) (lf 7718002739)) (node (lf 138003407855771) (lf 1080980466318344236) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 1004400584578973734) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 111055640854564) (lf 6107144219)) (node (lf 66524816023577) (lf 927825091356885016) (lf 66524816023577) (lf 66524816023577)) (node (lf 876579) (lf 119860592590926) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 101161445654584) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 81366276538376) (lf 1409359877)) (node (lf 12953329821) (lf 1008913531129298998) (lf 120952453644336) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 105557411594280) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 120952655151112) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798148) (lf 3359067) (lf 76970377641996) (lf 85771571798148)) (node (lf 24741897609229) (lf 1135024766928781398) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443416725) (lf 819750793317302316) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 1004418175557320724) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525703317) (lf 79167521841168) (lf 81370840170516) (lf 117108525703317)) (node (lf 7852154901) (lf 8855220860888101011472) (lf 7852154901) (lf 7852154901)) (node (lf 68725718556701) (lf 8855301942174068244526) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558109) (lf 93464864260138) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129237069845) (lf 2953117731) (lf 6979878948) (lf 51129237069845)) (node (lf 11585104751532957843482) (lf 8855301930079440338968) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990819) (lf 131956428636256) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 6375915588) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4563697672) (lf 4764852231)) (node (lf 6778363941) (lf 12885426211) (lf 1098976173398458418) (lf 6778363941)) (node (lf 1843407) (lf 1080959575597105192) (lf 1843407) (lf 1843407)) (node (lf 16175194287) (lf 1004393985764278284) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3309923) (lf 76970377740300) (lf 13892706439)) (node (lf 131403384971431) (lf 684626311150501904) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 1008906378532012076) (lf 16711950551) (lf 16711950551)) (node (lf 8121147495) (lf 4228251684) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893319) (lf 963877532305375248) (lf 990873288056537108) (lf 10268893319)) (node (lf 135802102669491) (lf 8855391997673941401616) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520916) (lf 8855301946572114755638) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050869) (lf 14965833776) (lf 17249050869) (lf 17249050869))) (node (node (lf 10805813389) (lf 116561319460904) (lf 765703199339659302) (lf 10805813389)) (node (lf 138551351525532) (lf 9150566928849641881624) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892455) (lf 8855419056655101018196) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 134153237332036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 3178821) (lf 111055640854536) (lf 2885787659)) (node (lf 31338833174565) (lf 14362632278) (lf 120953259130948) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 12885426216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242032) (lf 945832893937762316) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 87970662170764) (lf 3506545) (lf 990868890815528972) (lf 87970662170764)) (node (lf 62126769446959) (lf 783705503087001616) (lf 62126769446959) (lf 62126769446959)) (node (lf 67626206978131) (lf 13825065004) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710259515496) (lf 122609103093796) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330320810210796666888) (lf 878307490654584856) (lf 801731996492808228) (lf 10330320810210796666888)) (node (lf 3825655833) (lf 8264843990133075312664) (lf 3825655833) (lf 3825655833)) (node (lf 1585337444088922204) (lf 119859653066816) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 974959) (lf 860288695843356722) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 107214866432044) (lf 93463052156970) (lf 188431)) (node (lf 11806492703664705568800) (lf 819740897712635932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044840) (lf 14965833791) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490065) (lf 1004423676739420234) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 129755190755432) (lf 1138823)) (node (lf 2214830105) (lf 138551552344108) (lf 945857082320945200) (lf 2214830105)) (node (lf 47834057990151) (lf 123155772080156) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 122607492284424) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957888517) (lf 3162451) (lf 1098999263142838280) (lf 24740957888517)) (node (lf 32438747504683) (lf 963886881576763476) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 1080980466318344232) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 860288693830090772) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677893651) (lf 3359103) (lf 9002758786880050085908) (lf 1677893651)) (node (lf 102816619585683) (lf 963849490866208784) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 1080981565829988396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 122606687125542) (lf 16980599027) (lf 16980599027))) (node (node (lf 85232590957988797898440714) (lf 13087506460) (lf 129749620228132) (lf 85232590957988797898440714)) (node (lf 136901614297241) (lf 1008889885857513496) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925349) (lf 123159530176596) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 909828286174543928) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 828743699054886920) (lf 2483134469)) (node (lf 12953329809) (lf 864793393975787578) (lf 1098989367538040880) (lf 12953329809)) (node (lf 1053955576127045770) (lf 117653515894824) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554371817700) (lf 14966128648) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154255887) (lf 3244381) (lf 1098955282677268492) (lf 3154255887)) (node (lf 59926672416805) (lf 1135026963804553306) (lf 59926672416805) (lf 59926672416805)) (node (lf 65426781003847) (lf 954858784151683116) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028069) (lf 105013293416468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 954848893111279762) (lf 89619861700624) (lf 801722102096216084) (lf 954848893111279762)) (node (lf 7852040213) (lf 9150404794865009737744) (lf 7852040213) (lf 7852040213)) (node (lf 12839492372788973043740) (lf 131953073193006) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227619436) (lf 1004418177033715754) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 51129237020685) (lf 95668450738216) (lf 129749620408356) (lf 51129237020685)) (node (lf 12550758555) (lf 117657945423896) (lf 12550758555) (lf 12550758555)) (node (lf 7315726437) (lf 138554572243056) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 122609103093828) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 134148203511816) (lf 11208417415)) (node (lf 30239321546759) (lf 927847087293972544) (lf 1098976173398753330) (lf 30239321546759)) (node (lf 1974497) (lf 12214255656) (lf 1974497) (lf 1974497)) (node (lf 16040911023) (lf 122604942131212) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3309929) (lf 1062926485121531916) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 7822104113566684741648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711868569) (lf 864793387331960876) (lf 16711868569) (lf 16711868569)) (node (lf 16712130803) (lf 105015306240036) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 1008913528579162128) (lf 1098959680724058132) (lf 14429642899)) (node (lf 100617327796375) (lf 9298140877041540218896) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763703452) (lf 123157516910646) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 115455096930352) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 119859854393384) (lf 91264163119142) (lf 121506572181645)) (node (lf 1564735) (lf 85764860084252) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 9298167936022699835476) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 115455096930374) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033385995) (lf 3293509) (lf 134148203610120) (lf 5033385995)) (node (lf 57727649128487) (lf 14631329882) (lf 134148204068932) (lf 57727649128487)) (node (lf 133605361361107) (lf 1008911876090232872) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952557) (lf 76972794044428) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570207763) (lf 3252619) (lf 747678904554389524) (lf 5570207763)) (node (lf 62125695672361) (lf 9664004112) (lf 62125695672361) (lf 62125695672361)) (node (lf 50033349713947) (lf 15033172012) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710259417144) (lf 120959097602084) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345582600) (lf 954870333587488792) (lf 1098969576328445988) (lf 10330428900450345582600)) (node (lf 66524816023607) (lf 819738698689347608) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585337444088922144) (lf 138551351017536) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105595) (lf 122607492431922) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 113260637044780) (lf 1098971775351783466) (lf 1319067)) (node (lf 17248559289) (lf 954848888547016732) (lf 17248559289) (lf 17248559289)) (node (lf 8255283307) (lf 122609640030271) (lf 8255283307) (lf 8255283307)) (node (lf 3375385) (lf 1098989372571549770) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 122609640210514) (lf 155653)) (node (lf 1269911) (lf 117660831105068) (lf 9003001993354556440618) (lf 1269911)) (node (lf 581699) (lf 1134992876326191132) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 81370235961352) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3293511) (lf 1098976173398310920) (lf 13624254603)) (node (lf 26940786647049) (lf 16107462768) (lf 990907373722501202) (lf 26940786647049)) (node (lf 8929188018558074372242) (lf 14227767336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896947) (lf 1099000914021089292) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 3473785) (lf 81368558370836) (lf 10134659219)) (node (lf 62126769446953) (lf 1008885487810969616) (lf 62126769446953) (lf 62126769446953)) (node (lf 138003542139091) (lf 963883575726948396) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 14966128676) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805780629) (lf 1080971123154092056) (lf 93465468026916) (lf 10805780629)) (node (lf 4362543129) (lf 1080947480969150488) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 8855446067257749012544) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 1004423675128807474) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3326245) (lf 1099008064269221996) (lf 1335435)) (node (lf 4362346521) (lf 1008913530592428078) (lf 4698177584) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 8265096193911231774748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 14965833736) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720907) (lf 3424597) (lf 666609713886167052) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 1117009268907638868) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443416787) (lf 1080983764853276712) (lf 16443416787) (lf 16443416787)) (node (lf 8389566579) (lf 105013293137940) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704458261) (lf 3506559) (lf 801722100888240148) (lf 5704458261)) (node (lf 1089973376418857106) (lf 1134986279256424464) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555816989) (lf 1080987063388209196) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 1098983323579875366) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 97863514603556) (lf 12550627475)) (node (lf 136351858475160) (lf 7084369463003828371480) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990887) (lf 123159664394326) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 101162049855544) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 1062930883167813640) (lf 10000375941)) (node (lf 352291) (lf 963872585778118714) (lf 1062970465587003440) (lf 352291)) (node (lf 43435743043599) (lf 138546786959400) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 134155384815624) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3440993) (lf 6789167508031340363788) (lf 9731956875)) (node (lf 26941189349415) (lf 1135030262339436640) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650839) (lf 1135002771930857516) (lf 16577650839) (lf 16577650839)) (node (lf 1135043461982863588) (lf 1062972117538930708) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910035) (lf 864780748316999696) (lf 9002812830075578630164) (lf 1677910035)) (node (lf 31339772796967) (lf 116557896908816) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766869) (lf 9298167915131978907694) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245805) (lf 1098983323848310826) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164980977407000588) (lf 107214866432040) (lf 1098993765584617508) (lf 10478164980977407000588)) (node (lf 9224227823600260169882) (lf 138548666662936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 8265105228598277226574) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 122610311200836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 1062940778772611080) (lf 22541666230281)) (node (lf 127005875364007) (lf 1116999922857476160) (lf 9003002001051137835064) (lf 127005875364007)) (node (lf 1728595) (lf 1116992771199516712) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 105012756250636) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 26940249612297) (lf 3342701) (lf 8707691942095406694412) (lf 26940249612297)) (node (lf 35737416622125) (lf 6420169578360718196752) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852185) (lf 1135009369000722476) (lf 16711852185) (lf 16711852185)) (node (lf 16577781943) (lf 12818350116) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 1135014318145765392) (lf 8707854076080038838292) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9298275985030361579536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 116560715481146) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 14966128688) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 136352529055784) (lf 828753597881057318) (lf 270359)) (node (lf 1581247) (lf 963856087935942684) (lf 1581247) (lf 1581247)) (node (lf 62129454243881) (lf 9150666047623862812768) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244301) (lf 14966128710) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3473693) (lf 1099000918718709842) (lf 286739)) (node (lf 1237135) (lf 123158389325868) (lf 990889780730806320) (lf 1237135)) (node (lf 1728707) (lf 102265050841116) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 14965571592) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3260747) (lf 120952453627912) (lf 13624369291)) (node (lf 57727112224777) (lf 16912769148) (lf 9003074078436385194076) (lf 57727112224777)) (node (lf 51132995625029) (lf 16107044904) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 860280997248581652) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 3219847) (lf 81370840072212) (lf 12013723795)) (node (lf 1466419) (lf 783705503087034384) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 963886874261880876) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315284664) (lf 134155384815652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 107212853018652) (lf 101158828245028) (lf 1269787)) (node (lf 8120639513) (lf 819738698689380376) (lf 8120639513) (lf 8120639513)) (node (lf 843843) (lf 9298239982621621616704) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 1062972119552196658) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 76969035268104) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 13087719478) (lf 6979878960) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 95660598984744) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 122609103093768) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 79174300680324) (lf 3473751) (lf 76969035464716) (lf 79174300680324)) (node (lf 26941055131685) (lf 1008923977362178134) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704470319253) (lf 1117024657037197352) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131109) (lf 1004413777510744084) (lf 8121131109) (lf 8121131109))) (node (node (lf 86321931657363) (lf 123156241842243) (lf 909808493555744788) (lf 86321931657363)) (node (lf 7852204083) (lf 7822203192758487072784) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057749) (lf 1135039055815114796) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 860285396771553322) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 1098979471933243428) (lf 8043618171440365453450)) (node (lf 11584834533905444192282) (lf 102264782405656) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925315) (lf 131956025983066) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 1098983324787834936) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 3221520392) (lf 1543577607)) (node (lf 1466531) (lf 1008913531397734458) (lf 1099008059235991600) (lf 1466531)) (node (lf 13893197967) (lf 954858784151683112) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 105012755988492) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3539297) (lf 9002776796880513089548) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 1135043458626453624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761493) (lf 927841584031383596) (lf 1761493) (lf 1761493)) (node (lf 1135043461982748884) (lf 122606686879780) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5838659603) (lf 13087408144) (lf 9002839851673342902292) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 131951059927056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890928797) (lf 7822284278442500816950) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599021) (lf 122607894986800) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361549) (lf 1597480) (lf 129749620686884) (lf 10537361549)) (node (lf 16980123805) (lf 8265096191712208519192) (lf 16980123805) (lf 16980123805)) (node (lf 6778560549) (lf 8265105231896812109908) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 129755190755396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061028098951421956) (lf 3506497) (lf 97859890708488) (lf 9740061028098951421956)) (node (lf 1035927981061849222) (lf 14227767331) (lf 990907372917112900) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 1008908577555300392) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 76972189859852) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035244966473436856328) (lf 3441009) (lf 1098955282677530636) (lf 10035244966473436856328)) (node (lf 26941189333009) (lf 8855139796094808195088) (lf 26941189333009) (lf 26941189333009)) (node (lf 1117015867253227672) (lf 1008911876090232876) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 66528440393833) (lf 6375915556) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759285257) (lf 89620398571544) (lf 9003074038853966594068) (lf 31337759285257)) (node (lf 1515577) (lf 85772107743256) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 113262583201856) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 129757338239024) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 100066497314860) (lf 9002956955159259398182) (lf 221207)) (node (lf 1581121) (lf 1116978477548240924) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 14965792804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408145) (lf 134155384815686) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1062972122370768988) (lf 1204357)) (node (lf 1826959) (lf 136350381572140) (lf 101159633616944) (lf 1826959)) (node (lf 11953940565910645915652) (lf 116558702215196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 6375735304) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740152582155) (lf 3457359) (lf 990907372917112840) (lf 24740152582155)) (node (lf 57728185999369) (lf 1008919577168183374) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 1080977167783411752) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 122605479002132) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 3441021) (lf 747678906567671828) (lf 14161436819)) (node (lf 63225610002451) (lf 9664036880) (lf 63225610002451) (lf 63225610002451)) (node (lf 9224371956933029675210) (lf 1117009263874179116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 860288695038050342) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644171) (lf 837759151358033948) (lf 115454224236580) (lf 3959644171)) (node (lf 66524279021593) (lf 954846689523761176) (lf 66524279021593) (lf 66524279021593)) (node (lf 942115) (lf 123159127523406) (lf 942115) (lf 942115)) (node (lf 1958079) (lf 122607895085112) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 747678904554258440) (lf 2483101701)) (node (lf 10805780625) (lf 1080963977066709046) (lf 129749620408368) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 360488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 122610311200776) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3391835) (lf 990868890009763852) (lf 1171471)) (node (lf 59926403964965) (lf 1008926174237950042) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206549) (lf 837765192095219756) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187077582389332) (lf 990896931314827284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108525670533) (lf 89619861667856) (lf 1062930883168043028) (lf 117108525670533)) (node (lf 3825508373) (lf 9150368766067990708240) (lf 3825508373) (lf 3825508373)) (node (lf 12839492374438441861204) (lf 116559910174766) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 122606955561002) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129237069837) (lf 10939105320) (lf 129749620391972) (lf 51129237069837)) (node (lf 12550824107) (lf 9150449835259330035736) (lf 12550824107) (lf 12550824107)) (node (lf 1597603) (lf 136354475212896) (lf 1597603) (lf 1597603)) (node (lf 17249050849) (lf 14965850180) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 120952453365768) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 12886237248) (lf 1098976173398474802) (lf 88255274378863047984037892)) (node (lf 1974479) (lf 1116988373152940072) (lf 1974479) (lf 1974479)) (node (lf 16040943823) (lf 1004396184787566604) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3342691) (lf 909804095509233676) (lf 13892968591)) (node (lf 131403384971407) (lf 6715299469142098378768) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101255833) (lf 1080963973643681836) (lf 15101255833) (lf 15101255833)) (node (lf 8121147479) (lf 12818186276) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 981874338628845584) (lf 81370840334356) (lf 12282175639)) (node (lf 101717107859607) (lf 9150539902853831098384) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008927827197329564) (lf 9150449851752004452406) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653533) (lf 14965850160) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682637) (lf 117658683621416) (lf 765703203097755686) (lf 121506840682637)) (node (lf 138551351525532) (lf 8855446045267516456984) (lf 138551351525532) (lf 138551351525532)) (node (lf 7449944167) (lf 9150566961834990714964) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 134155384815684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033271307) (lf 3195205) (lf 120952453464072) (lf 5033271307)) (node (lf 22542605918217) (lf 14362894422) (lf 1062970465587003460) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 954868679756480552) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209264) (lf 1004418175020449804) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1204243) (lf 3539313) (lf 9003001976861882023948) (lf 1204243)) (node (lf 62125695688721) (lf 819734300642836496) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398278171) (lf 14227767340) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950943288) (lf 115461539381284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598996) (lf 10200834072) (lf 828753594659684388) (lf 10330428900450345598996)) (node (lf 8120639543) (lf 8855139800492854706200) (lf 8120639543) (lf 8120639543)) (node (lf 1585320401457348640) (lf 123158187999296) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 974943) (lf 1004403883919212594) (lf 974943) (lf 974943))) (node (node (lf 516119) (lf 105564055535660) (lf 990885382684278826) (lf 516119)) (node (lf 11806492703664705503264) (lf 837755296490553372) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196226605860028456) (lf 12818571332) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522833) (lf 122609103339594) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 129749620686943) (lf 1204359)) (node (lf 2214830097) (lf 11678277678) (lf 990893079265738800) (lf 2214830097)) (node (lf 56630687883271) (lf 131951865233436) (lf 56630687883271) (lf 56630687883271)) (node (lf 68726792478765) (lf 101161445556232) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 80999653353768227677749252) (lf 3195219) (lf 129749620686856) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 981901280086278228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045589) (lf 1117009263874179112) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 1004403881905946644) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946329107) (lf 3383707) (lf 765693303735009300) (lf 1946329107)) (node (lf 133603213631667) (lf 981863889644126224) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 1117010363385823276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 1004413778718703654) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 927831143905607708) (lf 134148203610148) (lf 10537361555)) (node (lf 136902151184537) (lf 1080947480969183256) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990885) (lf 131955623329876) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 945857083193573432) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 81368424022024) (lf 4630618117)) (node (lf 15101075617) (lf 12483584058) (lf 990907372917112880) (lf 15101075617)) (node (lf 1053962173196812426) (lf 119852807585832) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573168868) (lf 129755190755336) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301739535) (lf 3277149) (lf 747674507178983436) (lf 5301739535)) (node (lf 59926672416781) (lf 1135026965952036954) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834326425623) (lf 963865983540641836) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028053) (lf 81370840555540) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954846693886673028) (lf 107212047745040) (lf 801722102230433812) (lf 954846693886673028)) (node (lf 1387139474911428628) (lf 105562780467216) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 12839492374438441811996) (lf 136351119769646) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14020102025499227619420) (lf 990896932791222314) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10477894764999764770828) (lf 107214061027368) (lf 134148203790372) (lf 10477894764999764770828)) (node (lf 16845856939) (lf 119856968712216) (lf 16845856939) (lf 16845856939)) (node (lf 7852597349) (lf 138555109113976) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 115461539381316) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 91269532598407) (lf 3440955) (lf 765703198936973320) (lf 91269532598407)) (node (lf 56628540153895) (lf 981890282822516800) (lf 9003074055346641010738) (lf 56628540153895)) (node (lf 1843345) (lf 954863182198259752) (lf 1843345) (lf 1843345)) (node (lf 16040714415) (lf 860285394758287372) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175854093) (lf 3342697) (lf 1098955282677366796) (lf 26939175854093)) (node (lf 1071961176664260750) (lf 8855121781696298680336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843413) (lf 954865381221548076) (lf 1843413) (lf 1843413)) (node (lf 16712130791) (lf 122607492284452) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 8117477200926966628372) (lf 12282159239)) (node (lf 135801968418983) (lf 8855446040869469945872) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232471708) (lf 9150539923744552026166) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980549869) (lf 122609640030256) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345237) (lf 123156241842216) (lf 91266444820518) (lf 14832345237)) (node (lf 532543) (lf 783712100156768284) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 9150666041026793046100) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 122609640030278) (lf 3227913) (lf 3227913)))) (node (node (node (lf 5033517067) (lf 3342661) (lf 828760191729549320) (lf 5033517067)) (node (lf 31338833174537) (lf 15033172003) (lf 1099008059235991620) (lf 31338833174537)) (node (lf 120410819158163) (lf 1080969471201902632) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541484) (lf 122604942589964) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570224147) (lf 3375481) (lf 765693303332306964) (lf 5570224147)) (node (lf 35737416605713) (lf 927820693310341136) (lf 35737416605713) (lf 35737416605713)) (node (lf 67626072694811) (lf 16107044908) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710125199416) (lf 122610311200804) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 101715094462613) (lf 963859940656201752) (lf 93461709930532) (lf 101715094462613)) (node (lf 31339772715033) (lf 864774695634141208) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843421) (lf 7822347334334842257472) (lf 1843421) (lf 1843421)) (node (lf 2105591) (lf 122607492448306) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 113262784528428) (lf 8707664936990316838954) (lf 1319063)) (node (lf 17248559265) (lf 981870486713892892) (lf 17248559265) (lf 17248559265)) (node (lf 7315742795) (lf 14966128703) (lf 7315742795) (lf 7315742795)) (node (lf 3408153) (lf 1099000918181838922) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 1062964968028889170) (lf 90119)) (node (lf 1269903) (lf 119857706909740) (lf 9003074050948594499626) (lf 1269903)) (node (lf 614467) (lf 95667980976156) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 122605478772744) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3342663) (lf 101162049536008) (lf 11476787339)) (node (lf 57727649128485) (lf 16107724912) (lf 9003002015344788996178) (lf 57727649128485)) (node (lf 8929206032956583854226) (lf 14362001448) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332435) (lf 105013292859412) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403094675) (lf 3506553) (lf 909808493555646484) (lf 10403094675)) (node (lf 62125695639569) (lf 1080943082922639376) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733439131) (lf 1008919572671741996) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 129755190755364) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416393365) (lf 1116999920173121560) (lf 1062942977795899428) (lf 12416393365)) (node (lf 8120705081) (lf 1116976278524985368) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 9150593972437638709312) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 105015306682418) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1099008066416705644) (lf 1597579)) (node (lf 6509830169) (lf 1135014320159031342) (lf 111055641018416) (lf 6509830169)) (node (lf 1663051) (lf 8855392004271011168284) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 12818366472) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720901) (lf 3359063) (lf 8707529812508821061644) (lf 86321394720901)) (node (lf 1053937981793255562) (lf 1135023667417153620) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916693) (lf 1080987063388209192) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867093) (lf 81370236370964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946329093) (lf 3539327) (lf 828743699055116308) (lf 1946329093)) (node (lf 8929061901273685835922) (lf 6862972500923845558288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 1117015860944044076) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 1099000915765919782) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 1008895937198424092) (lf 1098976173398310948) (lf 14698111123)) (node (lf 1116998273120780440) (lf 100065759117336) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892547) (lf 131955757547606) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 122607895380024) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9933258885) (lf 3277107) (lf 1098959680723648520) (lf 9933258885)) (node (lf 417827) (lf 981886984287633466) (lf 1098999263142838320) (lf 417827)) (node (lf 12322920488879339945998) (lf 864786790262095912) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 860268902083624972) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3473761) (lf 765688907030675468) (lf 9731956871)) (node (lf 61026184060971) (lf 1135030264486920288) (lf 61026184060971) (lf 61026184060971)) (node (lf 135804116164759) (lf 837769590141796396) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863572) (lf 1098983322371915796) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1677910023) (lf 878307490117713936) (lf 828743699860488212) (lf 1677910023)) (node (lf 93694038668630720082395158) (lf 117657408552976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733455517) (lf 9150666020136072118318) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245789) (lf 105015306240048) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164982626875768844) (lf 105564055535656) (lf 120953259130916) (lf 10478164982626875768844)) (node (lf 12953542813) (lf 8043708241229526974488) (lf 12953542813) (lf 12953542813)) (node (lf 7315693605) (lf 8265123242996786741326) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 12818645060) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3408193) (lf 1098969576328445960) (lf 9739988966106397196292)) (node (lf 819750800901554310) (lf 1135012670153392192) (lf 1098979471933636664) (lf 819750800901554310)) (node (lf 50033618231379) (lf 1135007169977434152) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 76972189843468) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 9002839847275296391180) (lf 10035172900632860393480)) (node (lf 26941189365777) (lf 7084252365015470014480) (lf 26941189365777) (lf 26941189365777)) (node (lf 2040033) (lf 12885426220) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 6375899172) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 878287699444989976) (lf 9003001981259928535060) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 702645107438092312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 119859250413626) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 129749620351024) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 138551552344104) (lf 9002839861568947552294) (lf 270351)) (node (lf 1564859) (lf 981870486713860124) (lf 1564859) (lf 1564859)) (node (lf 66527500754985) (lf 9298240000213807661152) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293453) (lf 129755190755398) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 120953259155548) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 131952334995500) (lf 97863514603568) (lf 1564823)) (node (lf 1459221260487139394) (lf 105563585773596) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943819) (lf 122606686879752) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3293515) (lf 134148203773960) (lf 13624500363)) (node (lf 31339370061833) (lf 16913031292) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045651) (lf 16643981352) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1004396185324437524) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 3375485) (lf 1062930883167944724) (lf 14161207443)) (node (lf 3959873587) (lf 819734300642869264) (lf 3959873587) (lf 3959873587)) (node (lf 138003407855819) (lf 981901273039798316) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 1004396186532397094) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 89620667007004) (lf 4563796004) (lf 1946378259)) (node (lf 35737953443865) (lf 864774695634173976) (lf 35737953443865) (lf 35737953443865)) (node (lf 843811) (lf 116562057658446) (lf 843811) (lf 843811)) (node (lf 2023647) (lf 1098983324385181746) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1089541) (lf 3326247) (lf 828739301008310280) (lf 1089541)) (node (lf 10805813401) (lf 954870335600754742) (lf 129749620391984) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 100059182366760) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 115455096930312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85771571798154) (lf 3490135) (lf 801717702841630732) (lf 85771571798154)) (node (lf 26941055131661) (lf 1080981571400237142) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443482325) (lf 1135039055815114792) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 945860935041040404) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108525670547) (lf 878285499884830736) (lf 945837291111579668) (lf 117108525670547)) (node (lf 3422855189) (lf 8043564121643404345360) (lf 3422855189) (lf 3422855189)) (node (lf 53332555767837) (lf 1135043453861691436) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084829) (lf 1004403883382341674) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 115454224400420) (lf 1286173)) (node (lf 11585104751532957909034) (lf 105563317338136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925283) (lf 136354072559706) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 1099000916973879352) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 97859890610184) (lf 2617319431)) (node (lf 3020234789) (lf 1116994973108994106) (lf 9002839868166017318962) (lf 3020234789)) (node (lf 16040714383) (lf 981880382318559272) (lf 16040714383) (lf 16040714383)) (node (lf 16175194343) (lf 76972189581324) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3162467) (lf 801717702841729036) (lf 13892706443)) (node (lf 91277957943850287122137102) (lf 5756068777307456864272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711868629) (lf 954863182198259756) (lf 16711868629) (lf 16711868629)) (node (lf 2023543) (lf 105014769303588) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 927831143100301328) (lf 909808493555908628) (lf 5838921751)) (node (lf 101717107957927) (lf 136349106503696) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 8043645207327418089526) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599005) (lf 4563918896) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345243) (lf 113262784528424) (lf 134148204068900) (lf 14832345243)) (node (lf 12886425756) (lf 8265123213309972791320) (lf 12886425756) (lf 12886425756)) (node (lf 16443613413) (lf 9298122900026426048596) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 129749620613188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 3522881) (lf 101158828245000) (lf 1138699)) (node (lf 8486322024707295297670) (lf 14228414548) (lf 115455700910148) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 1080966172666970152) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184944) (lf 122604942311436) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9731956877) (lf 3457393) (lf 9002920912068589207564) (lf 9731956877)) (node (lf 62125695688745) (lf 9150287701274697891856) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794139) (lf 1080969471201902636) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 14965850148) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31338296188937) (lf 107212584615960) (lf 765703198936973348) (lf 31338296188937)) (node (lf 4362543159) (lf 7600761203478323494936) (lf 4362543159) (lf 4362543159)) (node (lf 1827023) (lf 116561118134336) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 134153237332016) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 107214597963820) (lf 801734195516145706) (lf 221199)) (node (lf 11806208975238511067168) (lf 1134992876326158364) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13282160193960349040680) (lf 12818571300) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440913) (lf 1004418179181199434) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1098999263142838335) (lf 1335429)) (node (lf 8191210140627507527822) (lf 136352529055788) (lf 101159767834672) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 117658213859356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 14965669896) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957888523) (lf 3490127) (lf 1098993765584617480) (lf 24740957888523)) (node (lf 89464347826477860678582308) (lf 1008919579315667022) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 64327135158293) (lf 981901273039798312) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 860285395295158292) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748380189865518874644) (lf 7748434236364146507923)) (node (lf 63225878437907) (lf 927820693310373904) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191345281055680184474) (lf 1135023662652096556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266907) (lf 1004403883113906214) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127819) (lf 878304192388087836) (lf 120952453464100) (lf 6107127819)) (node (lf 106115288719513) (lf 963853888912719896) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 117661971955796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1827007) (lf 101161445670968) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 81367081844744) (lf 4630585349)) (node (lf 12953329817) (lf 1080971125167358006) (lf 134148203790384) (lf 12953329817)) (node (lf 1053962173398212802) (lf 113254932512808) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957302051044) (lf 12818645000) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1140973579) (lf 3539291) (lf 76972793561100) (lf 1140973579)) (node (lf 59926403964941) (lf 1008926176385433690) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653364884) (lf 864786790262095916) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028083) (lf 990873288258060308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702645114753925252) (lf 79169333821456) (lf 1098959680723877908) (lf 702645114753925252)) (node (lf 7852204069) (lf 9297942718657935556624) (lf 7852204069) (lf 7852204069)) (node (lf 12839366271999406669852) (lf 119858445107246) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366109) (lf 122606955577386) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521685) (lf 4496654376) (lf 134148203773988) (lf 51129505521685)) (node (lf 12550824091) (lf 113259898847256) (lf 12550824091) (lf 12550824091)) (node (lf 8929278100447367282850) (lf 138553498501216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 111063492804676) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 6979616776) (lf 4765048839)) (node (lf 1368103) (lf 12885450816) (lf 9002956961756329164850) (lf 1368103)) (node (lf 1695889) (lf 1135002771930857512) (lf 1695889) (lf 1695889)) (node (lf 16040943791) (lf 105012756086796) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 990868890009862156) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 7084234350616960499728) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040023) (lf 1116992771199516716) (lf 2040023) (lf 2040023)) (node (lf 8121147447) (lf 6375735332) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 981891930814890000) (lf 1098959680724041748) (lf 14429659287)) (node (lf 135802102669479) (lf 9298113855443775946768) (lf 135802102669479) (lf 135802102669479)) (node (lf 9298167940976811344028) (lf 116560447045686) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050861) (lf 111057050353712) (lf 17249050861) (lf 17249050861))) (node (node (lf 14832378013) (lf 117660831105064) (lf 801731996492890150) (lf 14832378013)) (node (lf 16912957596) (lf 9150593950447406153752) (lf 16912957596) (lf 16912957596)) (node (lf 7986815079) (lf 8855446078252865290324) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 111057050353734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885804043) (lf 3227973) (lf 6979715080) (lf 2885804043)) (node (lf 57727112241189) (lf 14630469667) (lf 1098999263142838340) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 963875879145439272) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132188991536) (lf 990868890211549196) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1812111379) (lf 3277173) (lf 1062926485121990668) (lf 1812111379)) (node (lf 35737416605737) (lf 837748699420753936) (lf 35737416605737) (lf 35737416605737)) (node (lf 67626206978123) (lf 14362001452) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515448) (lf 115455096930340) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428896601853558792) (lf 10939990040) (lf 91266444738596) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 83565836828696) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695200) (lf 131954281152576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 105015306387506) (lf 909407) (lf 909407))) (node (node (lf 778263) (lf 1335340) (lf 93465468076074) (lf 778263)) (node (lf 96718788228421268019740704) (lf 864776894657429532) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925227) (lf 14965850175) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 1062960569982378058) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 129757338239080) (lf 1335431)) (node (lf 4362346525) (lf 13087653934) (lf 101162049536048) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 136349911810076) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930661) (lf 122607894986760) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 134148204068872) (lf 9887580933094851559428)) (node (lf 90068884532266470469812234) (lf 1008922871206674467) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 1135023662652096552) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 105013293121556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946361877) (lf 3408255) (lf 8117333085738890510356) (lf 1946361877)) (node (lf 837769598262853778) (lf 1008885487811002384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810525) (lf 1008926169741606956) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 1004418176765280294) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 954870333855924252) (lf 828760191729549348) (lf 10537361547)) (node (lf 105565532897432) (lf 1116976278525018136) (lf 105565532897432) (lf 105565532897432)) (node (lf 1876163) (lf 136353669906516) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 1004418177973239864) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 945837291111350280) (lf 2483200005)) (node (lf 1335331) (lf 13087752250) (lf 1062964968028782640) (lf 1335331)) (node (lf 8634058124478159274122) (lf 123151745122344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 129749620613128) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3318163) (lf 6789149493632830849036) (lf 5301723147)) (node (lf 59926403915789) (lf 1080987068958376032) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672278) (lf 1008901980485435436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641205973) (lf 122605479460884) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954848892909928580) (lf 783715955024183312) (lf 7748434233061047418900) (lf 954848892909928580)) (node (lf 1387172460663029780) (lf 8855301925681393827856) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 123709890978005) (lf 8265069182209072152622) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227553884) (lf 1004423674591936554) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85837127537679366701088780) (lf 100066497314856) (lf 111057654333476) (lf 85837127537679366701088780)) (node (lf 16845856923) (lf 123155503644696) (lf 16845856923) (lf 16845856923)) (node (lf 7047258181) (lf 7896161339924160348238) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 115455096930372) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13745036271623) (lf 3506491) (lf 91262686642184) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 1008911880586788928) (lf 945857082321043512) (lf 88859811084653856798556166)) (node (lf 1974417) (lf 963870381587218472) (lf 1974417) (lf 1974417)) (node (lf 8855513644349823500462) (lf 1004400582834143244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175854089) (lf 3178861) (lf 8707664920497642422284) (lf 26939175854089)) (node (lf 1071961176664227982) (lf 9150269686876188377104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950549) (lf 1008908577555300396) (lf 16711950549) (lf 16711950549)) (node (lf 16712130775) (lf 105015708942372) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 1080971122617221136) (lf 8117513229723985657876) (lf 14429642887)) (node (lf 135801968418967) (lf 9150593946049359642640) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 8265123229802647207990) (lf 1826911) (lf 1826911)) (node (lf 16980549853) (lf 120952655151152) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832345229) (lf 123158389325864) (lf 1062940778772693030) (lf 14832345229)) (node (lf 516155) (lf 864776894657396764) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 9298239993616737894484) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 120952655151174) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597722763) (lf 3162439) (lf 990889780730806280) (lf 9597722763)) (node (lf 57728185999399) (lf 15033720928) (lf 990907372917112902) (lf 57728185999399)) (node (lf 133605361377491) (lf 1116998268757737512) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 1062926485121916940) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 3408249) (lf 81367081975828) (lf 3422773267)) (node (lf 62126769446957) (lf 954842291477217296) (lf 62126769446957) (lf 62126769446957)) (node (lf 104576584825608357357961242) (lf 16643981356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 6979837988) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893333) (lf 963877532842246168) (lf 828755793682972708) (lf 10268893333)) (node (lf 66524279136297) (lf 10200875032) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248821469) (lf 8855392024062220468288) (lf 17248821469) (lf 17248821469)) (node (lf 2105583) (lf 1004413779524010034) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 116559171977260) (lf 9002839863767970807850) (lf 1319055)) (node (lf 1153027620231119008) (lf 1008892084880769052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 129757338239039) (lf 7315742763) (lf 7315742763)) (node (lf 3424537) (lf 990907373118521426) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 1062972121699680338) (lf 155655)) (node (lf 1564827) (lf 119859854393388) (lf 828760191729549360) (lf 1564827)) (node (lf 680003) (lf 7084369465202851627036) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 12818087944) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3162443) (lf 1098979471933243400) (lf 13624270987)) (node (lf 31338833158153) (lf 16644333688) (lf 1098993765584797778) (lf 31338833158153)) (node (lf 8929206034056095482002) (lf 14630469672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 122605478903828) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 3539321) (lf 945837291111481364) (lf 12013707411)) (node (lf 62126769446929) (lf 1116971880478474256) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003542139083) (lf 1080977167783411756) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114361) (lf 129757338239012) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416458905) (lf 1135014318682636312) (lf 1098971775351734308) (lf 12416458905)) (node (lf 3825541145) (lf 1134990677302902808) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 9298167925027583557696) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 122607492726834) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3211559) (lf 666609712007053320) (lf 1335443)) (node (lf 4362346513) (lf 837769597188259894) (lf 115454224400432) (lf 4362346513)) (node (lf 50033081278475) (lf 9150566931048665137180) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314407980) (lf 14965850120) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 702640716170477700) (lf 3408215) (lf 747674506507878412) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 981902379597906006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134705007206611) (lf 1117015860944044072) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389599349) (lf 122605479182356) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704491029) (lf 89619861889040) (lf 81368424251412) (lf 5704491029)) (node (lf 3825623077) (lf 7084333429808762830864) (lf 3825623077) (lf 3825623077)) (node (lf 51133398294557) (lf 1135030259721961516) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 105014769352746) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 1008913529384468508) (lf 101162049536036) (lf 14698111115)) (node (lf 136352328261784) (lf 8855256894083166552088) (lf 136352328261784) (lf 136352328261784)) (node (lf 1892515) (lf 138552827412566) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 1062950674377728056) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3391797) (lf 91262015537160) (lf 1105927)) (node (lf 1368227) (lf 981891933633462330) (lf 129749620686896) (lf 1368227)) (node (lf 12322920488879339913230) (lf 11677319208) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 666609717040283660) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745239183) (lf 3490145) (lf 765688909446594572) (lf 11745239183)) (node (lf 25841409253391) (lf 1117024662070427760) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951382) (lf 864791188308672556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117027414004498644) (lf 1099000914557960212) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3691192343) (lf 10939924496) (lf 7748461254658811691028) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 119856431841296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766813) (lf 102266795671606) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599029) (lf 122607492284464) (lf 16980599029) (lf 16980599029))) (node (node (lf 86322065875085) (lf 107215269134376) (lf 1062970465587003428) (lf 86322065875085)) (node (lf 16980123835) (lf 8265069170114444247064) (lf 16980123835) (lf 16980123835)) (node (lf 7852564549) (lf 9150566958536455831630) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 6980100164) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061023700435124228) (lf 3440961) (lf 93465468026888) (lf 9740061023700435124228)) (node (lf 1035927981531652258) (lf 13825761358) (lf 9003074058645175894072) (lf 1035927981531652258)) (node (lf 63227757764691) (lf 864793387331960872) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926084186161) (lf 122604942295052) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10035244966473436872716) (lf 3375473) (lf 990868890010025996) (lf 10035244966473436872716)) (node (lf 62125695688749) (lf 85771570872336) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843353) (lf 954868679756480556) (lf 1843353) (lf 1843353)) (node (lf 9150697582724241866934) (lf 14965833764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759301641) (lf 89620398538776) (lf 1062930883168501780) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 702645107706527768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 123157785346106) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 129755190755376) (lf 1056879) (lf 1056879))) (node (node (lf 516129) (lf 95668450738220) (lf 945847186716393510) (lf 516129)) (node (lf 1564855) (lf 1008892084880736284) (lf 1564855) (lf 1564855)) (node (lf 62129454227497) (lf 9298276037806919712880) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326221) (lf 129749620613190) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 122610311299164) (lf 1106053)) (node (lf 1826967) (lf 131954482479148) (lf 1062947375842476080) (lf 1826967)) (node (lf 1459212463387459588) (lf 7822284264148849655836) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943787) (lf 122606955347976) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 134148203790344) (lf 7453250302387237781643)) (node (lf 57728186064937) (lf 954876376337989667) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995624981) (lf 16912449576) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 105013292957716) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 3391869) (lf 1098959680723779604) (lf 12013756563)) (node (lf 7717969971) (lf 837748699420786704) (lf 7717969971) (lf 7717969971)) (node (lf 120410684874907) (lf 1008922871206674476) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 860285396503117862) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959660571) (lf 107212853051420) (lf 4698013732) (lf 3959660571)) (node (lf 66524816023593) (lf 10200907800) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 117661569302606) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 1099000916571226162) (lf 2023615) (lf 2023615)))) (node (node (node (lf 872488965) (lf 3522857) (lf 1062926485121237000) (lf 872488965)) (node (lf 10805813393) (lf 1008906383028650038) (lf 134148203774000) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 102258474057768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 122609640030216) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771370446980) (lf 3539287) (lf 828739301008506892) (lf 85771370446980)) (node (lf 59926672416811) (lf 1117010368419266646) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832803989) (lf 1135043453861691432) (lf 14832803989) (lf 14832803989)) (node (lf 8389566565) (lf 945837291984273428) (lf 8389566565) (lf 8389566565))) (node (node (lf 86321931657349) (lf 734172510832263184) (lf 990873288056373268) (lf 86321931657349)) (node (lf 7852154917) (lf 8264925050528321617936) (lf 7852154917) (lf 7852154917)) (node (lf 68725987057693) (lf 105564793733166) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 105014769516586) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 120952453627940) (lf 15944730714125)) (node (lf 11585104751532957909018) (lf 7822284261949826400280) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990851) (lf 138553095848026) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 12818366532) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 101158828146696) (lf 4764803079)) (node (lf 3020201989) (lf 1135014320964337722) (lf 990889780730953778) (lf 3020201989)) (node (lf 1071978770998050958) (lf 1008901980485435432) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 122604942032908) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3260771) (lf 828739301008605196) (lf 11745222791)) (node (lf 96218744414351) (lf 684626310882066448) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843415) (lf 963870381587218476) (lf 1843415) (lf 1843415)) (node (lf 8121147507) (lf 122606955348004) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893331) (lf 954870333050617872) (lf 945837291111743508) (lf 10268893331)) (node (lf 101717107957911) (lf 138548129792016) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053717661) (lf 8265006136212335362102) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 6375899184) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805813397) (lf 116559171977256) (lf 1099008059235991588) (lf 10805813397)) (node (lf 16913006778) (lf 8855419023669752184856) (lf 16913006778) (lf 16913006778)) (node (lf 16376496357) (lf 8265123246295321624660) (lf 16376496357) (lf 16376496357)) (node (lf 3293443) (lf 129757338239044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812045835) (lf 3547567) (lf 4563795976) (lf 1812045835)) (node (lf 26940786663461) (lf 14228676692) (lf 1098993765584617540) (lf 26940786663461)) (node (lf 102157552558725185994768402) (lf 1135009369000722472) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577312605488510992432) (lf 1004413776973873164) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 3482023) (lf 9002956940865608237068) (lf 10805715085)) (node (lf 35737416622097) (lf 79167790317584) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398278219) (lf 1116998268757737516) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 111063492804644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 878301993096364056) (lf 91262686642212) (lf 84626873552489231146975240)) (node (lf 3825655849) (lf 7822122132363240767512) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 117660629778496) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 134148203995184) (lf 1007711) (lf 1007711))) (node (node (lf 778267) (lf 102265520603180) (lf 828755793683021866) (lf 778267)) (node (lf 11806492703664705568816) (lf 783712100156801052) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13282196222757368004648) (lf 122606687084582) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457297) (lf 990902975072010314) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1099000919389798492) (lf 1597573)) (node (lf 1318945) (lf 138549404860460) (lf 909828284765110320) (lf 1318945)) (node (lf 56630687948871) (lf 119857237147676) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 105015306240008) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 3539279) (lf 120953259130888) (lf 24740957921293)) (node (lf 1400875) (lf 1135020368882270286) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 1008922871206674472) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 1004400583371014164) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 3539325) (lf 8707610881700160389140) (lf 1220629)) (node (lf 92487031319406406267060242) (lf 954842291477250064) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956933029675162) (lf 1008923970718318636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 91265841004582) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 10940022812) (lf 6979715108) (lf 6107389979)) (node (lf 136902151184567) (lf 981868287690637336) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 119860995244116) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 122607895101496) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 801722100888010760) (lf 1409392645)) (node (lf 15100813465) (lf 1135014320695902262) (lf 1062960569982206000) (lf 15100813465)) (node (lf 981897982089117834) (lf 116553870049320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168874) (lf 6980100104) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1140973575) (lf 3178845) (lf 1062926485121433612) (lf 1140973575)) (node (lf 26941055082509) (lf 1117012567442522202) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 11677319212) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 1004423673115541524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822122132367603810436) (lf 107212047712272) (lf 6789203541226405904404) (lf 7822122132367603810436)) (node (lf 7852204053) (lf 100065222246416) (lf 7852204053) (lf 7852204053)) (node (lf 105181121531399715726983196) (lf 123156980039726) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658419804) (lf 1004413778987139114) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129505521677) (lf 13086588968) (lf 6979895332) (lf 51129505521677)) (node (lf 16845856947) (lf 116558433779736) (lf 16845856947) (lf 16845856947)) (node (lf 1876069) (lf 136355548954736) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 111057050353732) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 129749620129800) (lf 11208351879)) (node (lf 30239724216359) (lf 13087801408) (lf 1062947375842918450) (lf 30239724216359)) (node (lf 15101190289) (lf 864791188308672552) (lf 15101190289) (lf 15101190289)) (node (lf 16040911055) (lf 76972189679628) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3211625) (lf 76972793659404) (lf 1187857)) (node (lf 855780147877691534) (lf 83572547584016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761433) (lf 1135007169977434156) (lf 1761433) (lf 1761433)) (node (lf 7986667575) (lf 14965669924) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 1008895936393117712) (lf 990873288056553492) (lf 12282159251)) (node (lf 135802102669463) (lf 8855401004873196158992) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520860) (lf 117659958689846) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050845) (lf 122609103093808) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537312397) (lf 119857706909736) (lf 828753594659766310) (lf 10537312397)) (node (lf 16913006748) (lf 9150666008041444212760) (lf 16913006748) (lf 16913006748)) (node (lf 7047274567) (lf 9150593983432754987092) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 122609103093830) (lf 3178761) (lf 3178761)))) (node (node (node (lf 5033287691) (lf 3260741) (lf 129749620228104) (lf 5033287691)) (node (lf 26940786663433) (lf 14631067738) (lf 129749620686916) (lf 26940786663433)) (node (lf 120410953392339) (lf 981890277923356712) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194349) (lf 1004423672578670604) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422724115) (lf 3309941) (lf 9003074034455920082956) (lf 3422724115)) (node (lf 26941055115281) (lf 864770297587630096) (lf 26941055115281) (lf 26941055115281)) (node (lf 67626072694859) (lf 14630469676) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872496543863466164280) (lf 122609640030244) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428900450345598984) (lf 13087473688) (lf 1062940778772611108) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 783709901133512728) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695200) (lf 136352327729216) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 97862910771250) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 1597484) (lf 1062942977795948586) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 10469343260) (lf 12953526433) (lf 12953526433)) (node (lf 7449976939) (lf 122609103093823) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 1062972121162809418) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 134153237332072) (lf 1597575)) (node (lf 6509830173) (lf 954870335063883822) (lf 1062950674377408560) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 138548935098396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 12818350088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652990688889487364) (lf 3277139) (lf 666609713080860684) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 1008922877850550356) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509879316) (lf 1080981565829988392) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 81370236354580) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 3441023) (lf 8707628896098669903892) (lf 46731190542357)) (node (lf 1089973376620322978) (lf 1080943082922672144) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555817045) (lf 1080983764853276716) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 1004423674323501094) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 97861098684452) (lf 12550643867)) (node (lf 136352328261814) (lf 1134990677302935576) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876131) (lf 138552693194836) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 990893079467360312) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 990873288056143880) (lf 4630683653)) (node (lf 303139) (lf 927843788759089210) (lf 1098993765584617520) (lf 303139)) (node (lf 1695823) (lf 131948911886376) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 129757338238984) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 3375457) (lf 8707610877302113878028) (lf 5301723143)) (node (lf 11068532857727317475340) (lf 1117015863829921888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104422856248573974) (lf 1080959575597105196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461525) (lf 1062954525352886292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954848893111279748) (lf 878297594512916496) (lf 801722104512135188) (lf 954848893111279748)) (node (lf 1387172460662915092) (lf 9150449830861283524624) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 139103322218715) (lf 8043735274921919152174) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675347548) (lf 122606955855914) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164982626875818004) (lf 107214597963816) (lf 1062960569982205988) (lf 10478164982626875818004)) (node (lf 102816351084699) (lf 131951596797976) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 8265096221399022469198) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 122609640030276) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 22541129293831) (lf 3522875) (lf 828753594659684360) (lf 22541129293831)) (node (lf 88859811120682653817520134) (lf 1080969474624847936) (lf 1098979471933341752) (lf 88859811120682653817520134)) (node (lf 16175079569) (lf 1008906378532012072) (lf 16175079569) (lf 16175079569)) (node (lf 1974385) (lf 828739303625916428) (lf 1974385) (lf 1974385))) (node (node (lf 18143082815497) (lf 3244397) (lf 828739301813977100) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 702640709391581200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2040021) (lf 1080966172666970156) (lf 2040021) (lf 2040021)) (node (lf 16712130743) (lf 101161445556260) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 1116999919636250640) (lf 9002956945263654748180) (lf 14429905047)) (node (lf 135801968320663) (lf 9150666003643397701648) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 9150593966940080570422) (lf 794719) (lf 794719)) (node (lf 16980484317) (lf 122610311200816) (lf 16980484317) (lf 16980484317))) (node (node (lf 8117288054694580748428) (lf 131952334995496) (lf 1098969576328527910) (lf 8117288054694580748428)) (node (lf 516151) (lf 10469310492) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 8265123247394833252438) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 122610311200838) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10403029131) (lf 3211591) (lf 97863514603528) (lf 10403029131)) (node (lf 57727112241161) (lf 15033172035) (lf 1098999263142838342) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 1135012667535654952) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 1062972117002059788) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570256915) (lf 3424633) (lf 828743699055018004) (lf 5570256915)) (node (lf 62125695672337) (lf 963849490866176016) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584825608357357895706) (lf 16912449580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 12818645028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416393367) (lf 1008895936929988632) (lf 93463052107812) (lf 12416393367)) (node (lf 66524279136281) (lf 981868287690604568) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843361) (lf 9150539929242110165056) (lf 1843361) (lf 1843361)) (node (lf 2105567) (lf 1004418177570586674) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 116561319460908) (lf 990885382684442666) (lf 1564833)) (node (lf 1597507) (lf 1080949679992438812) (lf 1597507) (lf 1597507)) (node (lf 7449960523) (lf 76972189384712) (lf 7449960523) (lf 7449960523)) (node (lf 3473689) (lf 1004423677276291154) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p35092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14662b48518a6ef102c9bb536784924d9a2d9c5b326f94c061259300a5b30f9c96c53c382e64f0646187fd92021ff216dc26504d6177c16d53bfa3361cd48ca53bd84261e5a409c81303ed444e9b69112a77714ac9bf53b9839208529dbc03f08254ed69a48412a76712c436253b18b461b0a456c8c9115921464808850a75f015c10a53ad8ca219ea9d5c185074d47a643c88f6a227444c8f453a9895e04e29d3c79705aa08529d2c0cf019600aa209c40108254e8e2d2801f04d1479e2af87ad0ae9445617b82f91679120e2058482a227444c88a849d23cd444e24a849122254e86296937ea73f0fa406392c0a73b1254935539b8f4a158c9ca8465116222cc48d8911117e229c2ba81e309794e663d2852d27124e5e10f88cb037e203e437880ea6ff08ac9bf5395832e1c5c23284fca6df4dbc8d69101091e46ba2bcc55f0af14e4e326864b0b694e461f3815306c14e3e10f852d271b157c3d285750de24e2e46188ff920223fa9c4c55f043e14b42ba4ba397464e245bd837916f14e261c8837f18ad2e8e1c9837d071e2e8a4b8c97112d20e444e3497187260e3c4b85387a2ca49d42499284a3d71dec3c1876089071a6c24151e9a23247ac24991e8a70b3b1c80584931fa54e0e9179135092648fa241c1130905257e4f1898500c6257a9c0cc1d0a5a36ca982c7b1260a4dd42da4a6393c6298c1c68984a6ff157c3d68575261a0fca9bec5a5003e09aa469c1f90406062241ac5fd00e2165414d88d310c220d29bdc10909094de62b5856709d54dde2b4856b08fd4dd62f085df0f2d4dce1168188a6e3102c0848482a6df4dbc883848b22114dbe24c849323814c163d89304a6db102c241536b8bae013c2f78069256f23643eec8bd0fb920e695b8838a6d302e416653678c2a023415353658f361a9c39d42dd87d20b729b1c5bd0bdd4d8632c86550b69103e200840e853b090c038829c90630ad441843fd8f7e0ff29afc5bd08254d766d58db90a4236c29add06320ee09e484d53598f3a1cea9abc3e50d1a1a441e15355807610562e184149063170c2fe8401048601c401d829d1062105243cc8bd10f14d4e38384b1030a04e4362935187960e9a9a7c5cd0eb61b0a9a6c75d269712b4362534990f61fde43087f6a68f424c84c849121154d162d085a30e514d0e09381bea68319141f082f301720b2a474c90f122223a299fc6450c3e19c299ec7a107e14cee2af87a90aed4ce620085c308214cde38d87af0f2d4cd603d829aa66733e430f8db4a6634cc42e485c524f54cc68d985c123694cbe089848686930f7c1a4532d806a104403287d98fb221ca985c3db26154cae01a8410a653020c21b53278342067421b532590c64c8e48d8838a64343f41399110837b157c2bb81bd263f230498ec911100d1c6e38d87190b6902c65fb852319ed02b60568011016109a61238268a637020c21c531987c61ee41cb83fca62f0f8c1fe53158c8a0bb433953138c8a095c1665311810610ea987c72108f2145a986c86b118f2324463530b84560fd2984c043256600aa983c717032e0eba392c3e50e4a4c163258796a60715a41f287270f2d4c0634d811306414bfe063823901e14bf62778da0a5f71a2c2da86db0d8d23762ca88dd0c514be61c6837b1a914bde2ee805508454bd694b92f380ce242e40e87d992161f62978c87111aa104c35685eea5df1c7c3cb52ed8f621d82975c8df103d4ba61459296a5cf1cd431452e58f8a21c2971c75f0c6d4b8614282ab252d237646e890911994b7e1dc8214a5bb104496dc62925af21d446fc8f911bd20c696b8830a5b31b940af8364910f221c96bc90910e14b560dc80a0a5a7221c484881a84a700ec12182b10b96094a968c5c7007e127420a52cf8d321c9c19152cd843e07dc2ba8811123622fa3fac8e50fe94b2e27f81f71166244440952c982921b4c0bb86f9258f20044648904a58b12c409c52c383fa07ec16e878b06cd4b0632882dca57f213448d88fa827f1c7428b4139827e004c09c52bba5760ae415b902ea57740a415d90568c570204053462788124aea2c1c62b0b06189a95ec5fb0c514aee30a808d08714ace0828103042920969598824a5730fa416d52998ada196c227482d84964a623eac7d51059220e45e8882a56f246c473487d9212221a3e2c7c510f94ad643e92b392122352958c9091061227e0aa82148f9b1f3444f48d78bae10823e4c7c911ad21163e6884490ff1f2443f488d910e242446e48279216209a16bc3e905ad1f463e8888ca55f061409a52ad921220923f7c109094a04f2075c0eb0c7723140aec8ef0fdd05660ac815d005518de31d85990c6d4aae0ad815700554aa60a8814f00554a9e38e81a10a2d4a9605c82ef01d11b2e42b891b12190fce1ed83f28d8b1b2c2cd86c4a547354c1c2836d0702318a6a9d2a31aa60dbc63e52a386e60e2462b4bb3a5462ecc1c5837317452ece9518d5306e22eca951c38506da0e0c5d451f7a192430415e91f6a1930ae415b82ab21914a868559199056a45ea94fc247059e0a8294ed1cf23360aec85c529b857a0ae486d5299820e1a441905297847e094a94aca7908ca29ca949c4ef14f14a463c0877f00ae016410a528f808604f2813d28f204e00bc019909ea04f4a3c8188039204d4a3e0188037007a40a2946c22b07e1) (ReplayFast.packedGroup 6 0x4f1c462876d25cd517603193c0a8b7203c39d45778a5e15da9e6c0d3279951663f3887a831b046c0c654578bde51563e48872a8a74f149be54518ffa219c1fa53c1843e047c9e09388a89f16642d486c6a89b22cc460544b87e60704406886aa89302ec073532d81764cb2a23c8a5117e15e2a22c19b033a00aaa0ec177283a03a2a21c57927834f040bc54358c8a02e445f88c5264605744769341286a039aa20c0a1287f18a4a1ec7e711c550ee4488444a873192422246958d2a1e5aa1bc649059550d615a8670a8671f2440e5431828e0d2aa17c79f26f950b60c78713076150ae30582a2913f15ac44f542991ea2192a13c12f025600aaa12c2990761508e40c88a9097d19d605981ed0ce950862bc93c102ed4f1e3d493c72675505604b9414a83f0b5c16e8655054d50763fe87eca8374c744608572a833208c43d54178c7615e2a0ac2ff01720a64073934128274c8c3f4541184160622a07c0c1088d5036393851a831b06340df53d5843e0bfc04b933b27aa23140f6815d01cd502e36b814d097d502611980f0a80f054c1b25405808602a2a01c3f327de039a48bc8f30ce1203e4078916a803065c38b83b0a7ff070440580e6a7fb054c1b353e983421462975d2eb0c514f5610f93e892434f6433848e78e262484322829911ce4c8c42b93d505954fee0d487270a314fe608f81be8ceb0ec414b92b88cdf19d43b3866ea7ef08749f853f5a7d64fce43588c70af14fc63d583f2a7df1fc443553ed818e4ae29f5c7ad07e54fa699d93e7a63e07029f2c0c7279d4f8e4768672a7c3063c0e053df810602ba9eec71d0a3123ce43688f2a7b74c743fd53d9a7a215e29ebc80110d54f560f683b089fb0644388846509f94f4e3218672a7a3231c47853cf8ca24ae29e6c65b25710b3632482cc8fe703a43f986729017057440553cb8f9a21da9e4d37d278f1cf49e2c8f511814e9e13f919687fb0f8c1fe539b90d6231c8f35395a43e47bc9098831219d4da640b88bea6bf1f4c45f533f84624c5a3e7c7cf10214cf611a931681d703ac99d533583ee2332996c0e70ce21fce3f988f2a65702ec0745313a31a171c8cd53058f3e14bc9be52f18922449a973c8ed0ce14b8632882d8a5bb044c966c69b06454b0e007801b02794a961239304a51b171c978511587d24e9a41ac2431069298e2af92cc92e3100496e42db848e0b6a492c6d3273506f610f81bc9247100499645758f4a15d2490c79d267d247e2e092e6923b0bb4989491b85ea445248cc5612729244601a935e921f25c4531490987c24da2480c3db26791056200841491f3100499548ef8c064cd246bc1ff2585232620188d6917b16fc97043f587b60fd2165c3e105950a6e121829a886710142194895844e4a9220ec4030839108e201842286970f7c1a5425f8482097a12ec24104b90b361f082cc885f1014217434787be0d1a1a2c3df06890eb61ee83ac862f091418b486f87b64a321f8c3db07e10fbe1ed83ee87db0f6c1f6441188021042206c401081911c62038470883f100c20f442188061082236c40708d911d6203847488df101c23744ff8ac213fa222c5650889201e437880690db21bc436485f90de217a42ac86f10a920be437882e8fe721bc3f941f7919207da406c8c91019218646488948fe323243f8480191922002006c8610019208e43088228fcf21843f347df90c21f7a3e7c8bd0f9d1f9645e87e491db23bc476489391de224a451c9011145212648088489153240445448f59222243a459c911116521664888858908f24444234837922220da40bc91b102d1f4e48d87d29163246c45848a592362292448c91b1121215e48d8856909b246c42648e591ca23d245dc8e51175066647c8198917323e445c488991f22222420c8f910811f8e47c87e2902b242440a47c392121f0a44cc90911311dde490877691a324943bb48cf923a1dda466c9230eed206648f8776902f24643bb4595919e165240ac8cd0b292046468859483ef205c0fb4807903207da401c81503ed1f4e40881f68333200c0cc400d8fa600323e7c7cf00191f2e3e5800c8f8f1f1c00647c38f8600322bbc21f0abe15dc4608911100e063c0df890f0e261cec45f891b10ae0cc41d743ab87ba0eaa1d7c3dd075d0ec61ee83b089fb158427e44bd8ac612f225fc563097d111e2b28446885b10142164431880a10c2215c405085511ce2038472a6fb157c2ba45718abe15c22b9c55f0ae5479e11591e6827f15a409f43fd84760ff29bdc40b26f54cee114933aa6171eb4985532788124c9a994c40926514cbe34d932ea623102498852d188024b42967c24b259d4c1e1ee9306a637102498d52f788064bda987c569261d4b061f492c0a54f151c95342d987d20b6216fc3e905bd113e2b6844e8543092415042a584920a92151c2490545144e2b48512887b102421e4437881210da21ac40908690d8e1f3836286cf0f9c1b3436987ce0da223fc40b08fd0f0e1f283c284d7091c1354267848e099a136c24704d90a9e12482a6a53f021494f431d84960c72190c24b0641121e20584868903102c2404265848e0992263c56b098d0d861f3836086cb0f9c1b2432584960c9218fc24b063d0c8e1258322855309241544439881210e221dc4090875121620584848a3715a428d45178ad2145a28ac5690a29)) (q (ReplayFast.packedGroup 6 0xc7c18e85a3003609b2341c3e507ce3f44a998f74862b0f941f3901f2a663e12187c30f1f8a0c5471a43d981020aa218aceff008240647b0828305721a0a189c071013d0c3e18983151c3e38ec187804107b21f146a3c87108210c4694b831110410f661f383e904ca099c02380190b4238947148439087e2322187c04108020f6412285fb061e0c4440843d98bae3892188c87908210c3e1f283e706220c3c6a343159c0e0c4e1f283e707d20f64145826504ce3b8c7748f05008e00642d085d1006a0aa476683131dde10e421f88c90f8a21c447c43138bfa100412283e507ce01ec2088871102a1f0c18a83131a8d0f661f283e307b23ebc7748fe50082104443d8823252e0cb415e8ea32a6a39a2343c2b30d073cbc94b43d987b237cc7718ded1e0a1a1c3418eee8d0f00d42eb804f080609142fd841110e221ec43987c5102a1f7caa64683806a37b42eb804f080609141ec95531d9a17f473188d9102217b42f786890d0e1a0c3d18661119a22b4208887110f61f143ef842329ee01a2797c8211cc721e447c4df38bae013c20182450f121e4c10883d9040e00ccaaa8df31f96398caa7881b1042207479787c50fba1f24aa9842300ce17b42278fb5096e035c32f85fb102a118433e868909b615ec7dd851908fd398e1f283e3252e0cb474e83cd057a075c731555591f200cc2eb804f07ce0f8c43d88730fbe208c3e4806900ce4a5c2f685ef02c60c9c17f86e907423d22aa9c3e507d2185404682a8aaa319942f6554f8bae013c12285fd05664a5c40d8821103a1f1440a87dd2a9b1f2446484230d121a1c34180690bda17bc32194f70f46552e45688cc9217242c94b55498b42006413653118c124c42aa3c07310421f94050441d8bae1072aa2c5012621550e03d8603086155064008172aa7f06141d2553d87ca0f9c089869b064954ee1f283e92a4954e61f283e9285554de3328624aa6b075c1e655338d220c7aa98c071014154be2e18970aa5b15ec2ad552b87ce0f8c0c295298e0e0e82a93c1d9251d549604082a0aa47175ca90c04f0845547e2eb93629e47042409d4ec99d920e7a789c75b079d3c3e347937a9d931e041f3878f07c654843854e899d123c3c1f383e31d920c9c1978f132a3e3c8aa90c1850739547e383839e9d130f941f3831f28fe1a447448f2306723b22a48c645292154761ee8713102d546e3d58227060e500aa8cc04128331034a0c9296aa2f092412382d88d2b1a6434a55158daa0c341b983468e7b1c4c39e55138d6e1afc9b05511a7161beaa1cc0c12871543e3bd878b0cf554363698149097d542e29087112a131e7c10f94772609522611480bb291215e2a83c04d006a01a43ec840eaa0b05243d29503844a54060b987fd118615e2a7fc1a90e4e145aa3cc79f28f153f606180c500554fbe9f783f4a5231df494882dca89308a4a2454fb8dae05341a554f9878a507aa7bc1490da612f242dc85110b553d642c88cea9e70e4ca74509ba48e426c14191caa9e30a1c8cb54efa78a1d02a76c7b9262d53ae2908daca9d353a4a7591a705064872a75c2910516462aa74d06d210a0a1482754e38af2538ca73c85511954c2604082492611539610f81910a464f9e9f3937c82230dfc08854e386fe051c36a834aa9c3538415e82bb232d538686b82b92169537ea6f90cf057242baa6fc2bd0576462aa6ed0e3056e46a287ad1cb248e0adc87a5333a66636c2a6dc6d329a2241446388ad0af2078c25e53d38bd24f4aa6cc61f0e81535e0af84c6a9ab1c449e454d3844a05daa68c6d30de9533e0a38149199d04460a394c8821b04440868214a99b0524a6454cb8576471a6abc1470292355a614cbe717fa0be461454c98f4a50861129420a98f003c00c80aea98b1c442929358a987088c3d0838307e153061f2819f042952fe3d4861f0e22148439e51e9a3d21acaa5ec2b11da5519e0a69466a8030a64a0054bb839e4acaa5cc3b1296e0fca9f5c2990e2e065c9f583b1296f216443254b5810252caa2bd457082152ce30582a4a96308ac9f55341844e4d043d5932310c60fd2a57c2f7012e42aaa56c1910a4e4d0aa2fc71728bd52ae05d821b260a18ec0734853829a1b5c0fb88530691505e067826105b94d7e1148809a82e03a206ec55f02924d7c2bc40db831e0f7410d80dd0376036c07088030ffa05ba06ec809100a1ff43e980dd02dd5236a4681a506395286a508db6a953173436154a7809a097aa35c65b28d5529616b820b06d15236980948d063d528e30982a6a9431cac31b8cfd05fe187c67e8c8d293f09348cc549d88c2526e9e680d30cb64d9c227549983d60ec2a4bc1bf03d605baa4ac11d043206faa49c7110e7952461798670a91f0cbc83c45778f3e15daa46c6990a2d522e3c192cf06c952262229487912623121b0c3610dc20c8aa42c30d260d520e295822528f151d60a69474a9030cf442387faa8ff041c18e547d8a564b9aa3dc30505fe3102a3cd37d28ef4f1439d54758ac60f7436b830d069251ce42a88d0a8e3121c25a53c98f3e4f22a37d3a505b951b620584090a2951ae06982dca8bf0a649a0945f076151a6348934ea8cf1b5c1a45465803604d2a31c6b1024e45929edd3db0375225e4038896a8c3203c0e0545f90b220ea9e3c7fd10054cee0c28138a5cf187c17f879f2676) (q (ReplayFast.packedGroup 6 0x55ce2d48638a65b4cb4712557185860972ab7c109090d55b61968e5caab3556473d556b8eb21542ab3c56b0ad2559aab4c68f26ed559e0848480aacb102c9975559aab2393c1428e58aac3076c2aa5559aac216f4208887110e622643e495590dd2559472495671d060ce472755678ad215b43ad934f269a1b142d4868f0d2239dc2448e731cba3b6427784351cdd5596ab085bd082221cc3e495590ace15ac374887b0fbe559c27584b11d061bb441186171c9e4a5cab28e011cda4cb643987c910f61f7c43887c50bae3a5402785ed00ce190c17f8221265955962de841110f61f7cab2556782c655967008e251cd9558e257955aaac30104727555f8ad215b4aaec6090869556e2b385690ebe1542aacd51f1cd9555e3cf8740aa9f08d41cd9316aa7b157c29586a50aea54ee9c586f4a5df1ec49775535a8aa17b27d7c10d1f5d54ae1489550aa53015412e54d780e654a2a25c859075d41361589068a06f40dc1978331206140de81b83392099407e2c784729ff3182c7ba4f8d869a0b727c4c3b326cd3e161d98f81869a0c7279dc4630a3a3cea7bac3b3054d3d0e38e85129e77144c795c4ef1b2d3c4e30586389e0b182c31a4ef98c1210e2779c2a50b4209a2777c61508753b8ea1992969dbb0a448cd4ec5880e03fc037c06f0f853afe0bf82149d7315440d0855a9d67068428d4ead87660c8a74ac5d7009e1082745c5fd056a0a7272dc34d04d537ce2ec94a6904f175c2f747c7904e1f1a420c34d064120a637294d68d07210441443d9804202ba1e8d3cb0825096e34183d904b61a0c72d83d107b23a2c6f98e949d3b1e9c1f88e998fde1bd274acef31e093a2ea9d84891dde172c020841310f6208c74a8e8b05663ae274ac32d1e560acc76e4e5b8d060f6472d43d18d060f641e88e5b9eea0cb474e4e45804202aa1e8c68307b20f4412dce5b065a391212cc24104b2096c3e749718e0e4d321e8cee312e23a5424c849d1f020f447c649719dc63be419689711d660cbc1e88ec492e3125c2458ec51d5a1a3c4b883271d3125c62e580410e0e1b149a7872b1d7e0acc2fe89709e130874a254ef9aa763a2c24c849d1e760f447a14ee3aa763b8c795832d1d153b8e7718ef91e0b3a5419c8f8c9df33b8c779c32f065a3b12771c5cb00820f941f18ee3082621ec4118eb905660f3c3ad8ebe9dc73b8c19683e507c63c4c7c44eef9d7e0cb47c44ed982023b6275cc5cb00820c3c94b82751d713b8e159832d1dbb172c020830f082621ec411929704ea3e121e8c3e507c607743ae83d09db31a242394e858b9a1b22740c7070d89392e3d386f511c30fd43f7c86d120d1a0e1ec8ed91dc61a0c76e8e4b07ca0f8c1e783cd03ae077474287ef1e0a1d6c74047ef807e1fbc3c487810c2e170c3b0841310f22382766c4af26753a061988f0891c323841f283e32a760f3c766872b0eb63c142e185fd0c520abc76947ef9d023bcc24483e507c61fbc77c81dd07a21d74784849d1d0a04249474e8189261244742952b1e111fbe24c8e850086075c3f746839c961a0c7428d6987ca0f8ca9a4d3f8faa21ea341c3291db10f661ec8e4b2a7a0f941f383e907c60c74a3f831f004216a434882a91d9a0f3c7798ee31d0a124c3c483e50f2a1e041f483e3079a07749538ef9096a1d849888eef09de35a469f82991a190f6618583d90b96172434143d99ff24024aa783d9203e408c740501faa9e40247fc83d9067239121ecc3d90672408c80f5555803202aaaa9c0132833008405443d987ca0f9c18f953d1d5a408c76284911d1e16a41ec8e8b00820c3c13782ab2831408e1f283e72a6540261f283e728fd0f661f283e907b13fe61f283e728fe553ca9e83e507ce3fe47569009092254cc762500980820f941f383e9063a0c7c01085a905523a2c209887b104622f47474ff9aa9e010418785d92a7a0f941f383e906720c7418f80f3004219f42d4869105523a047a1900909263fe445e8f6c9ff3100418782411036226440a84730bfa180c276902326223fe2aa7c30b07ca0f9ca3f868306723a72aa6c2bd252d55262fe891eaa5313bc21852bd814214a495e53eb85c64faa80cc2e505f634c27f2c5d70bd93f46347936c9f97075c0574fc58fb2104a7ddc03508261f640334fb583b604f27d7c4a326d93eae44188109ee321ec2084eff8b4218e2744c3e507ce0fa4151954905410c3e1878e890b7e16f47714e899f8a172c77f430f861e3a22774cc2b05de30c2455c5a10c61224e44988aa9d9316a43184ea382925344734d2c702e5398e32f85ec9ab70dd46ad4e3b8c124c6a71ac5cd0eb21b0218ac4db08c10c3e18a830e9c5312c43ad86c49c4b013c0344e1f82c654a270bc6310d0f16a436143159bda1a1c76c8e171dba37cc7848331062a3a1270bc3e507c60cac7898f088d0f0f941f186871c2e0cb41938f131d8a0c547d54e179bda3e346f9c3e507c63c4a343cded0d3e0cbc19c83351ee23a5418ac3e707c63b22187c30f1bda0c543438eff065e3e12343cded0d3e0f9c1f186871db20cac1988edd1d923a12343cded07ce0fa41978686862b3b8c1978f74861f0c3c6f983149c0f013c0b580689be70f9c1f486831bda3b64343cf8904ca37cc2d0804107ca0fa400c82a91c2e3cac14586869be70f9c1f482669bdb0f941f383e904db) (ReplayFast.packedGroup 6 0x226405f81630cfe11b423980f91d7a06c48079441184e1acc3748dc6a88302fc0b1877f0f1a0dac3858dc7895e4de2613d00f1d7a02fc2b38569184e12bc6e74c27829208943cf8bcda7864df20d8c5691b2e06c4810431387264b220d8c5c7082621c444c867f08e603e475e80ff001202fc236814910ee21ec3f38dfb0ace15742b4856d2b0206c435384df1bc2371c112852f02e6309c3fc81d70fa639ec05d809c836322ec47285c70a66541435940bf86263fcc5e685fb1f9202fc8079441200613bc245959b0362408433f84730012000c218959d910e10520d8c1b11e05566e2fd889d0f9a222443b8431000210520d8c1b11d7a3f2405f900f2882400c24583131fe613bc5e685fb00821054438887d113210c476c807b1f0e3cfcac6c691020e3ab20d8cfc9017e403ca20900309160c4c7f984ef179a17ec0d8803f01f21054438887b10fa22643fb84311db211cc094807b1f0e19f40d68f3f07660f3418f8f03072a0ccc7d254418ad615a4205932f1f0e3a2c75e832d1e053a2e2529566817f510405f48e3893a12447458ebc817f159c2b48553017e15a42b385530aa214745e68fc90b860c4c7f985fb0c2e01cc01d88e30576076c1e58ebd2af236649bf8d6caad70a1c7814eff8b2e3bfa5e6d4410ad615a4ab5900308164cbcab39569179955ae80e956b2ab6403aab5d56b20420c4c7f984ef091a5522ab5d01d2ad65634807556b8ace15a4ab5558d86263fcc277954909163f22aa4c5691b2d510627081b08fc31d6425687e0a693563478143138626247c8014f63856a552248fc56b0ad215b421b8435004216a424343138ad215b418993291cf50c4e1898f0291c71cac80e81ad28811f862b385690aa10c4e01c81b126923af4aaf901d057a1714acb8f3f00e217f418981ad0262076c050900f0fce1f9447188210c52247c94b872b20421b143838fa5050e38e2189c0392abe407415e85c52b2e3cfc03885fd06261f843f387e52562238c410829b0c4a4a5c1768f62ab2f15a42b6808d0c2a10f2189c0392abe407415e83131f92101c2b385692b2e12242458491201e4084accc75d0aa9565e03885fd00720af42e2935510e221ec958882305364a5c1758f62ab2b1a441915349a6925626aaf901ca69356247e4803701f2101c249934926a956262b38569035a06e48079589204256463ae8556ab1306e480781ad092a562496d8fc8ab13159c2b4872b0aad4ed625d84b90886110499a4e8baace400a5b6c3311d7906c62b481b10ace2db43958557035a154424484af094212b475e8fc92006408401f85c7177303e49da812896db159c5de81b117722f0c2a78b6b043e15a45dd819109122db480e851d0eba408425785731d7a3f2445f88c1007e105442b931d066221c40e08f87260e4ac45d58e8b2b0f0ecc79f4bb9977215ac2b48bbb176e119480193770906559c3478bcd9f0e3af41989020817f077473d40bd817a02fc3e14bc591fe1be25b6cbc30ebe06c60d8958891ef0ecc1e741b19e0623dc75e900f007a06c40d683c916da1d6c80e832d0b8a3e1c34895930646400c079848f02521fd443b959096df4ca47f94b6d91ee2db475e41b191ee3af40d88b6d867240820d8c8f71d7a00f411f958706d6403c5dc8dfb0ace15742b4856d0d3e1d6c80e832d0b8a3e1cac99003080e03e42478b6f0d763f8c25d8fc9082621c443d87f7025206d40d88b6d179a2f145e884190f4a1bec3e18905017a07da5b6c8f71d7a0cb47c395932006403c5b6959496df159c2b48b6eab2715ac2b4956496db403c5b688f71d7a0cb47c3875b203a171401e823f177215ac2b48409265e400c07c846508d23f8c20385690ada106420b8fc9082621c440a87c30bea01b421e4b6d8ace15b45b68523178d23de47b92c52b2556562778ff2ab2723dc78190212b2639ec0218135020e0cbc7c3559391ee3c0c80785672b265654291958d173156562b4958d172d564eac68b66ab1f0ecc1e652cd8a462eea47bcf0311ee3e1c0eb8e7b201e159c2b4832f20421d6c966901d057a2e6428f8b96a59b075c73d875b203a0af42588b9291ef075c73d83cb07921cac807810706464b3433e8691200640842468f030b9200e4ac786e90d6623dc43c959188263f22ac7c3a72b0d563615b8f62ab0f561c81095811f49562680785672b122ef4ac5c521178556262b48bba96df2f245e5852316dd561e7d2900f0ace15a4ac395891e060ccc1938ebd1f0e075c34881071cf60c8c1d98f3f05622e645cb8521173d562678195891f49561e7d295871e06562619992c51d79561e7d2900f0ace15a43ad901d2b0e55fc0eb8e7b1e060af45cc8b970a3e2e4aac3c3cb07923e94107878d0d761adc5d9957f06ca04b4191557fab0e3af25dcc56b2afe2ee296dc5690ada4ca421a86272abe39ec2fa8f3f203a0ad47f184030b864b6c9aa5437818250daac3c3331e0555fe270957eab0b15ac2b48da10a42369aac0c3351e0555fe2b3856b2b0255fc6d1900f0ad615a428f8da0aaff56047e4957f2b0715a42b381db0aa556062b58d94aaff55e475e5349a69204a2abec4351fe555ee2b3856b1b4555e624e8493204255a480147db8fc61f6a9f1d3e307e955de9e88672a9eb1c5ca7a9484aaeb1eac1f753e3a7c621a2a14d4290e754cb643d87df2659)))) (q (q (ReplayFast.packedGroup 6 0x1cb435985ef0e621f343e8870b09be0dac5e48dcf06760894aa0884a8fa3159c2b48de117a214bc1c3942100c602723e6c4e109d2374a396c00d0dde1cb43bbc1851dc11cb600686ed0dde1bac374858f18423b6c6f58ee11c161cb413f85d387460d34765400b9d1600347dc8fd31f7e16ec33f848d0ba6228400587771dcd002e277840529ae222c3e887cd1022002c23948a18bae3eca3bbc55d1be217fc00686eb0dda18043bb88ed0bf6161c01c848d0cfe16ec711828b0e5a228444d88230f924a5c2f682b70ce11cb62ff855d0c02233445688c709de01cc2b385690ada11b42398007029603fc25f81710af24ed46e24171836e037c0b8809c8ba73f4c7458fbf001a37c42ae8a6b1ef2041c773823f0ba617d43018f330f22084c19a8f9307660c747c682a28ba71234277867f0b761014a6b888b0fa223943e688110d6611b423985d30baa175c39687310296508a535c32f1dcd1cce2b585692add164e0288593001a1ccc2448e3314d6003402890170b76094c7e1841310e61f247198fdf009e351e2b3856d1f7617b45fdc0d70cbe1182535c2911ebd164e2c9873380723bea2c9cff100e6101480b800d2ace3ffc2dd856b0ad23f0c719849111f236546cb8a6b17f621c2129c5d71fbd014600682530e6601442c98fc297f711ac3e18fdf009e38ca2c9c03b001a16f4ab48fff00e610142b585690ada164c6ca8d971b1a29ac209846b10e21f0c20c8fde8fc721f46a34593aad23ffc2c9856b0ad233dc2328cf48b273bec15e82b1202606c479e40518e6601ccab487871b9a16f401d8dfb0fc6104443d88750fce164c80385cd153a028477b82b100a23ce254ec5670ad2149c5fd47e3aad22a743f190069bf7122c79d4dcdaad21e1c2b385691f7e13bc79d8da90a5636bc3ad8fcf19ee0af47734dc7807602843f38f709b7b4f443384733aad23fb47f88fb909161ccc7fb87e38ace15a46cb8d990a421d6c6cf4733aad23fb47f88fb909161ccc679459391121f8c2c94bfb8a5a36a2129c091001a0804104848909623adc75581df04a63b0c75085bd0076104c5fd88709af70a147494c2189de3b625fdc75b113221f424483d509463ac427794d71db2180c74b83b31d19094e0398489001a16e42fd8ea10076104c438887b10ea21f43f388df0862094c5b7c2bd1d0d2a7601d841310e221ec43a887d0fce164e46f8592951f1a44471c10706451cce15e8ef08b2701cc2fd94d70862094c15e8ef684a701cc95e41b18b9a01463ad8f12801b003473d934900a206c425685930e66094c0068201041215a40ef8bfa8e67014425881b08b2701440d8859309623af22c9c00d1cf601440d881b9095a403a129cfc9001a39ec01d8051091206c425184ad0962400c8078ebd09de06e47f995972abe3cfc80e80bf856a54c4a2c8414801b01440d884ad201e128c80180771fe613bc03b8ff3001a3f8a03bc5690ada4ca2006c051091206c425190031f9212c475e803f095a403c2078871113203e42398593080221ec12987db0832003403686850b0a163c76c8f87017e37ec2ae807b00f23cfc03b8ff9203901de43a88df10ee22ec03b85350a66086439993b480ef089403b93b48fb715a42b68d9084a715a42b6825316dd106e47f881884a706c402884ad201e128c801856b0ad24bf20b8c7db00cd01460288fc882cf1d742a84051836255a480185670ad20144abc848b1d7a403c3ae956080a3059ca20805082cf06c42db85c3203a1d6cab986c880a71d6c3644051836255a480180bf02c6159c2b5841310f6208c27587071f4a014407980f902023af47c38691064604ec0218e7b1c723c0cab582532b0d0146aa4841310e23f8c0d895692006159c2b4805100a613cc27c900f1fe64b6c05ac72b0aa1014e05f8a9d044a06c42b3856b02c613ac3838fa52ad2400c6fd855d00a613bc2218573117e38e40b387d280a702fc11288990f8a06c4ab49003080e37ec2ae8ff32b2e3cfc12180bd016a11c42c4867d0d12108c7c381710d0a014c96541718ad614842918dcd18420f2419181072afd02d6203846911c5014605f81b10ace15ac0b184eb0e0e3e940288ebd02d638e203bc7a90f3e188a028c1b12ad2400c2b6856b1b7a11a405f8149151e104c4388a9d1fc608942038dfb0aba15a408b807700a2013c20d8171102a1fe42fa87d309f255f203bc117017e15b42b58dbd02922a3c2098871153a08940d8856702c613ac38395692006101c6fd855d0f86065405a81710ff21f4c03b80751b8e3fca05ac56d0ad636f405f82251f4a37ec3bf82012ad63eec05a80dd0f5a4c5c6bd4dcb80aa17742104a9d8362159c2b595692006101c2b4856d1b9e372c6df8a9d08d611a47f188e38ad215b420c84170f86205403684270bea10f47f941b19f9240840d8848911c506c60d8944180823c0a0d8d02103620ce47814dc7ab2e3cfa613c22526fa230c45f87fd11621f4c0bb84ff00ee036404e4b6da7161be20d8cc271d7a40845b681b10d4e371c80784ef25b63fca6e3c1db017e058c9d44c27a0422db433f81b10b8e104c43b88e50d66309c75e872b201e159c2b484af0aa1309e27787352b123fca5b6d0210ad615a45b641b1a04215ac2b481b116db400c205932f1f0e3a2c5b648039152200a0d8d0210b8e104c43b88e510e2) (ReplayFast.packedGroup 6 0x10c6fcc1d70269225e00588969be316a42cd86389bd302047ba4de1820e075c9574ddd81020a9245ec8bd09622f247ce83271efe374e0838dcd83ae4a3a5e4c707179135ee142828b1c29309e445800b112e309c27481d72589309e714888a97f71f7c4424bd189163caa5e4c18509624de245ec4ab2acd225eaac8e669117003474388971d8622f44454a6b869a0c7a45ec5bf1d42010420888730f9221ec41185cd17923a3445e8e9291173b1c44585690016392444b8ec326223aac202800d1d0e16fc11f81b71d4201045e885990b362fec209887114d620525fdc48909224ddc7584bd19d0e0104763888b0b7e10442b493111d5610142df823f036e21c443988150f92180c7468bc98b7e06dc3058d7b1cc618d2535c6031d1a0204153832f07663a5a531c041082125ce2b4856d010610f244bce87001a3a842df8041082221ec4118d7b252e0ae4749488b8ad615a433f86811d62559474b4887895e154a3f2c6651cb11f6e72995971cdd1f460838fb481d708a407547cd87061bb60b993d707e10a76ac98f5a81373fdc277900680a3128cab4400b8016557c028809b1d0d0286253956880a30a7404d800b001a565c76780511df63b9c2fe82b500e216e4200803b0dda3c2c7458ef709164d54418887110f621d41d488990fce237c54780a10c523b6c2948ed880a3565c7678ee7007616e425784110bfa0ad4038803b00a11cc6a2a93628e5b1cd435946ed8802125c7b192d726a9188e3568ddc853b3c1c04dc00b001a188c376809b1d861cb414e891f200d1cb62eb8fe8853b1cb4acb86470b7e08fc2b4856d053a17d421a472dab2e191c01c881b0b0e38fa235c02102690a7620392b1102a0a74344867f07523e2c547902481371bb42fe80710016565c3118647013600e400685bf047e247c7ad8f530bae101c2b585690ada33dc6788cf508d6106423487ce8ddb002cacb809b1e51191e15e82b11e81188eaaf800a8137002caaf800d0bfe20743e482850b7e002c04d81b72aa23b0a04dc00d0136188cab385ff103e237c4108879056e00e42df85690ada10d42fa95372026401c7e7848b0825188e2ff881f11be0adc2df85690ada10d42fa95370912208443c80390b7e104c7e7409b8f221dfc33d800d095e17fc41087e5056e00e42b385690ada10dc2a9806d035a026c06b84608c0312bcac145ff807216fc15b8285252d164ea2a841280a3159c2b4887b10ea1f9c2c9400b8bfe0144ac1800a8bff002c25780508b27237c0508629035a1cac2aa45918bb2013413f825c8b0f16fc97444f5809e3fa2259c1db0ace15a425995988887182c153442f8952559a0b8c5d71dd9027611587ad27360fd2028c00b1d563a9c750803b001a16f4208887511be21ec3f380730ace15a42b680510aa61544aad81ad0e563b0c04e85fb17f6188a028cea1007600342de841110e61f2443b88e510f61f9c03981b70a3a159c2b4856d091212b42508ec71d6219fc02885eb0d66197c39584610aae035c0d6809c80a33a8401d85bd082221ec3f388710f8a01cc20281b71bd2159c2ae86ef0dda38140278e950846110c25d84e10e6205c427c84f714f625cc5318c26801701440058eab1d8e3adc27a842f1d8e3adc75084970ad2118c25a8d96885f15ac2b4842e89eb15ac2b484ef085f3ac4205932f01ff03fc74b41b78bae3a9a07fc32f1d0d03ee60e85231b65002e2c98051001a3a2c00584010b7a00ec07d80ff1fda3fec245867f082621c40a58815047e3bc20a5c5d71fad03fe01d800d0b7a1004745855d00e6161c6fc900b0296125c488887110f621cc3e2887d0fbe1f24218842f09ea03fc7ed85d7009e11040db84228b0f00ec24594d7110e104a0a5ce8b1c5d03ee2c9805100160034745858701f63fb480580730bfe18047178e8b029603847ad41b78bde01a437586ed2a9653da0a5c497029600ec2de841310f61f9c0db88730f9237e42ae809d03663bdc145884b1f761bac376804b2669052e2de804901b23eec07fc28b1ded03ee2c7859300a2002c01d800d0b7a1574245841310e221ec44c87e7029637dc7fd8e2b0b2211cc004800701f603fc3ed8647036e1c5406c8fbb05163bc238ac897088906de01d81b701be02722c8c03b0b7a122c20988710f8a164474a8fd68b231c546fb803b0b7a122c20988710b2210042ae87cd2af611ac05e86471bee159c2ae8d9909be36cc37586ed0e5a23323e6c6470e2a00ec2de848b082621dc472858f0a421acc37586ed102e233445f872d03ca15e2396c861088905c623584190f85052e2c98051001600ec00685bd0916104c43888990b1e161c03984ef08da11cc003814b1e16390c43987c910f61f7c01d85bd0516212c2f6817100d21e8c1c58ea28297163c02885930016122c01d800d0b7a104c438889909de11cc23680f3000e21f4039842d1842180c43987c910ee22ec472887b0fce17d42c3814b0fa21f344258e191c1e1cb41d98011054d212e2de828b0bdd1f362b487cc8fa316f4209887b0fbe1bbc3e88163030a387414580688fa31bbc398c5670ad236a4a828bba8e5b1acc3988135035a028404e8535056e0cee05d935e829701442c9800b0916163c01d800d0b7a104c438889909de11b4239814b00e6308443987c910ee239443d87e70b0e1dfc2b3878d0ad2)) (q (ReplayFast.packedGroup 6 0x12e63d294d088471e94112944729ed094e19c83311db509162b585690a4636820dbc56b182905962b585690d1e121a03ac30501d101b603680751f9e309c03680751f9e1734773875b06660cb47c98f790e0e01de34886c280eb01b477380491c4613cc7a8406d80da01dc03a81650b7a00d40db800b1116309c7278e7f1e5e4a5c19382b31cba563472941b7806a094c2de858d1f8a381a0b2ce011c160ccc005407580da0a240db80770b7a393c00580370b1a03e4209887b0fee01d41c3812880eb159c2b481ad2b22108a036c06d02ca091403a8bc9111617ac76b82911c15108e72781b91df501d6348834d06420c7c00d8074848b3b840b282851e95059603b85bd02ca01041228e6100161634209887b104617fc7a5424582ca010403b85bd0e0e2f24445858d082621ec411832d048a3804aa68e1928d238fa122c165008216f41298bc911161634209887b1046012443987c90bda4a5c43881b701f208fc03b8403009e3eec3e182ff012639620b2c0771c9e094c02485bd001600dc2c6841310e61f242f785ed0f4621ec3ef887111321f140db80f90d3e15746f58e0b009e3a5471284231f76190c0b281690972534405d88fb120e201c40b84fb0d0a11ca0dbc0770b7a0144739800b006e1634209887b10463bdc2ff8f5a80ef094c03b81b7007e163402882451c5e16f420988730f92012402782911a8d09160288f5a836f222c74588bd1ded01de03b81b71116309c5e484b11e0e3ea41938dd31f1506de03b82450bca06dc78345e5807e094c2de858d082621c444c887d01f217942fa87e11df517d62b493111de237ac27788a11b2d179603b8d7b048b00fc2de858d082621cc3e48091009217bc2f686e90cbe091412980490b7a00fc2c6841310e61f242f785ed0f4621ec4118f07252e4cb471f42458b9a4d3c3ad8ec8836f0a147b54077836e2f24445803f04a616f42c6841310e61f2443b88bb10f61fdc438889901f21c1c048806d080601249a685e50252058c03b85ed07460d342f58efb1db6308412286891de220542fa89728bd70a141968f4680ef16f43328ed71ebe01dc7ab8d7b2a3213bc30f85388bcb185c3c8877f0cf600fc2de841310e61f2443d87df023a17ac3328ed71af617922f5c0490ace15a42f587e70f2a37442708bce8fcf2f4c2708dd48f2b1e94a7241b7836e1e54144828f1dad1e567a582851dc106de12985bd009206dc3ca888b007e104c43987c90bda199476b83331e951e562de80490f2a3b84206887b10e61f7c3e485ef0716382c01a8e248f2b12c42de80490082104c43d88730fbe208c3e492970bde0ae4374937902c617967128e14836f12242c6848b1116010c2f284b31f420c9c0db8f828bcb12cc77d406d80da002c4458e511d96010c2f28f25065e0cd47888de11e291796107878d17923c541b383271ccd01b6129858d1e3216f42f2841310f61f7c0368ecb1c1a3814712406d8f2a3c94036858d04a63c642f285bd082621cc3e4816326f21ba4383951f070e3c52036c06d1e3e12b4792879586723b2a036c58d04a63c642f285bd082621ec3f38871113221f44018f1d0f2a37bc2b4856d11423c6cacb84372abe4ca4786806d1e42394415a92d49143159c2ae85690ada13bc2378da908e636442c7868509c2137c2188bbb1b5a01e411287a52769225e277901f29ad200e2b5856908164cbc78888972ad2200a44bc56b0ad2102c9978f110946200e1988f248f2b15ac2b480f901ee3c74ab28f108bcb01047654075869a1e5410980748b1b094c2f2858d0666048c40184892ad212642498fff12e23e72401c4892ad200f42df8fbf1c46123c145936b1f861ba49a6458d8bca163419c8fd28b1b179408b856b0ad212749c2840b265e16322f2c5e51dce127478545e58bca1224ab48ef68bcb124c77345d59e1616361968f8e8b1700c470342539dda094c7f58f531c4e01242798fe9065e0ce419a8f7b112e3e5a279c0330b7e54ac15c88db1046161a129c2530016222c73684b1179238ac7cb425384a63f6c27984931f6513ce279832d1ef513ce71383331f2e1c1c1298fdb080e16fc02486911f66244443987c9269e3d4ca958fe884a7094c0288fea84a715ac2b4840b265e0cbc7bd41b783ae05c6083813c82970d341cf407587660b6a025c1d7280901262eb8e270bae38a40248feb0096002c4458e6d02e20614021832f1ef6041c6fc404b8bae012470e8fea809338a42eb88a1006a37d42ea85810b12162c2c6855d179206dc4018489095a128c20982531fb621c407c889908e211cc27784f30296565c025816902ca12fc457880700921f0c03a8f34809738e42eb880309463f6c25682530b1212247148bc9036e03e445080350b02104c438889908e613cc238887b0fbe1fdc3838df50baa159c2ae81290a46012c2f28bd49c731384401c5d71c522f240db8707114200d46fa85d50b0216242b3856b0aba55a42758fdb02c6124c07c841310e221ec44c87f70fbe11c423981290322012c1458170809701ac034821b0096012440184be9c53175c7cb8e291fd6398c44584b11c71399e4168f109cc7175c7cb833302e138e62eb800b111639b40b88e2b864e374c7bd4e29866a05c270ec33902e1225e4458185112d383e95687d69c0b09d41458e0c912f222c08388971bf7) (q (ReplayFast.packedGroup 6 0x1e443be878b18620e141c1836d20064de49b5870b0d7208cc0a983cf29820f5a023c0471f1920ce58e830518791cbe19891708d070bcc32d86ad062a30da333cc3705370c1458b4061815a0f2c26d86c50b9d011e1fb85990b2e1e4c3c882f3058201842c68395008e3e9406380e31ee217ac1dc8ebe81c71e4c3c287910efa054497b826a808f058c97780470536199482a917504ee2bbc61680e30daa13842738185186e46c461e910b0d5a12649c6429ba396415c8bb86831f721644026882b0fba01a4018910d00cb075c056404782c6165c3c987850f221df4786815104d6003c02380190cce1a0c3329055230642d4070802f053601943ee88328d07472c82b90b71f8a3c92333c1cb014d0bce2cc85970cba1154121c2f305da0c14585406187ee0fac160824300c2199482a917504ee30ca030c5b72396415c8bb8fb90bb216440268b750d0620ac06b80e100c221e485b8fdb221a46cc091841284870b042cc85b70c7a3c3441f866520aa460c1218fa51e4246f4477883310f223e48d842438bfa090c3328efd1e02199c1b585b7236e173c8d892b108061a7c383934d1fd23dd48e286fb0e5e23ec47c881710f21b3c3688810907f0b042cc91cb20ae0a44a2380d71f4a0c247908f1b107d511e8e5829115de0384a2390b69fb7010c7ed544796ea1e143c8877d0f16173c3839353074644341a9811d222a072c5ec5443a5ae105297bc00f2869220e415888325ed1a0e12e8683061151061a9826a85e72bbc1798c2aa5631cac8e591b1237f00d4a974f1ba37e4ac478d543580fe072c057542390a253eaa0cc04f1f75500e8d48665234d4fde146828ea76f0ee4044941ea76b0ee41534b6d8f4a2db295ec7850efa4af29d7c22320494e6e568830516e94de65ba830317194dde1c8839318614dae663830318594d561b98385198d3f8e7f18fa4a693048c751534183b604e2997c08105ad333e0a48147199e13446685325823a5402982c57902464f0a97ec3c706454bbea3d8b20a5d34ba4178830318554ba661882ed19694b6e36a86f4a5ab07ac0dd52cb8bb217b295ec6ad0d4e344480e8d2aa55f1e6c69583cb01594a9e1159024a5230e14672528d846202b289fc7850efa44fa929c1d7027145663c9879103ae4acc09a513f8d4e1ab46958d110ec2153c0564fa59f4a44ee10580f0a1eb479c986886ea04b1eb49f9886ea0434adc033501f9a560f2c5ff501d8a921d82807c239262d400e677830318813ffe0278f869ff3196c2304ff3a62e07440564ff18a9611827f4cd2d29422c827f1c5990b2e3ccc2cc8f710bd602041e280ae9fbf34543538d129fb7075ca0c81349faf3f5c17982f116213f5e65a830716153f3e0ee80ac9f9304342434fc5860a17a45904fb985224d6a5b6cb6d0af13ed60918bf89f6711243134faf860a2b827d2c5990b2e1e4c79780f1115e031c32e4fa18daa1be27cbc6d519ad3e1e01a8f869f1f0bec17b8c7a9f173e2c588830315dd3e36672830318653e2e182830718613e1e0338f838fb223e27bdd38b0af13dd6621830516453dc606382d69ea72314476866a9ea321e46f74f4785de32fa7a0ccab05fa31f279fc2d10cb93cee04080aa9e7321347874f358d621ab46964f3388aa1972797c1f9040a03c2795c10b06413ca601a8e0f809a164470780669e4b03845774f2188924c6a78fc14928413c76a9a84109e370b0416888ef23093c362cc85971e193c662bd85549e2b08bc0784f11860233b2787c8fb0de93c36168826900320a92781c2d105453b662cd8597069a396c00d83249d9710049464ec980a23eba429c56310a53af6112944281bb089406e4e9785fe50d2749c227280520d615a8834979f089c5e747e189161f82396c5c10e593a363cd953c9d1716e4a954e7b8b863cba736c52129a9399ea7090f49cc71e74a6c4e598f3e520a729c53128c538067038e009007087c40144f38a4613ca728c0392a9938e62de93b69c5f0f949774e2b8076104a714c3072681389e067929089fb149c27e45758abe15d248ec3e11239298e2e58a6285370ad414d4e238f7a4c5a2c3c0330b0d37ce13f8df29c3b087c9824e1988024d52488c401122123be12188ee90df1eb44374e1589563c3a706c569254d381e17582e51365381670282e305d226ca702c9c505c227ca700c93305c224e26fcc3cf1beb0f5c0cf83c29bdf16f447c428fa9d20a041479054853701c42fe829a9bd7507c1504de18a3e479a6bdc5451af5374e36a83489ba3020403e92b8888f4df4a4384469af711dc6a341d38042004c07781d30151351e0d08516984f0ccc19b9058981f1e2c3c2869d27252f5610181fb03bd2f4e146829329e12f3e17783ed264a24225e4c22f018a08525d7c497093a45824bec5d904b925ee4bd832f065a45624bdd13b0672494a4b9c97324b20ce489f4973865e0cb48b44151a6ea09ac0a893ae917b1a5419148af8ada032410a48a1844605ca401c52326f91fde4bd897d0b691f9e10e822704462b323f0c4ef184214e445c889c8f2b1e54093811d175d1e565b48123181d1a16232852722b9194e186833c8bff194c2da45f58c3e1e74338450985fa4fda21dc0bb0c86111a045c08b0a1210ea2f5c081054d17963be87850ec116363dc954e89e7064427944fb843e06fa279c21f0381) (ReplayFast.packedGroup 6 0x3dd498b87130f3a438c9cd85cf240a2c7494683971f1d41fe196907ea51b2c3c586831f061a41fa902c69f0f3a089472c8b170d7a3fcc97750e387ba16341ca92ef161a437636a8fffa8e654520bcc6fb120a20040bac17903c605d27f9d5110af135ee1218ad30efa35ec86e8ff3187e0ae486482b71e1a01e47ff931721c6235c11a94829fff0b4c3c9879107ee08540bf8be9170604747ff4ff39fe6090a8dcc127273146a62678c38a283086c2978e1d1e22230c46080e10ffa4c74a4b513f83d606fa86ecd7b04862b4c2cd85990efa0f1411893171fe630fc15c90c9056e0a9c010832321ba0cb47ffd35321493fce1608c330572432415b82ff1cce43a478690bf1e524aea7f4d30718753e3e26d86c49af730cc15c90c9056e35ec1d990f7065e43726bdc59b0b320ae486482b7054e43dc010832f064643726b0c15f18710d1e569877d1fe6011c048824315a60dac1fb8f8f1ac20a1413782831af61a7c89f824d1fd22ffc7ff858d072a34a466986d5068e1bda7ffcfff173544fe34f828304de0a141fb8f8f06d6024417c83051fd22b7489f858d072a4bbc58687a3228144fe9cd8fff823a41027f4c3f70b2e072c8308faf8f0a1e443be878b236e44526bdcd61050609bc142824315a60fdc7c7836b012235ec1268faf17fe3fa469492af227e3ffc1ca8cd322831b541a386f29fff2e6c08e90449fd32c7c10d836b072e0e6c6698b9b028e04740b790450ff20cbc42683449f5f0fdc7c7859b07963ebc7f4913f21393ebe1e28397063e40dc84e4d7b9ac20a0c142859b05f20c146bd80ac868f241447d880d109a0d1c1a5832d03c64b526bdc24315a60f2c1e28f751af64bbc353909c9af72c3c1fb8f8f072e2c3418f830d206e420a6b0c24315a60fdc7c785cf1ac230fc15c82ab015a1a7c2cc83cb078a32b42f58c6d223e1c4c8dc832d075a32ac42b879b121a1ce26b0c5cf0d3e090c56983f71f1e16646b082b905560bfc6bd80ac9cc714bc70e93c51cc535ee1e583c5161217ac57a879d223e1c4c19687390d960eb26b0c5cf04862b4c056865b186a1594577869f06d61e1431e83cb078a072c0ee8f75185e1e741ee87130e0e51ec3628d61072a30b436a947511a230e442f8d7b290a30ea6b0c79d0cb630d4577939b1ac2136c61e4f8f8f261e447ed81d7280a05ec065807f04293e2e7c58339065a48146f4925a9f1745ac88f832f0bd60ecc8a04f118a5e387498f81c49ac308843c2863d291251e421285210a3230ea5ebcadd05f20c149cd92ef163a04743d18ebc9673528461b4add95ba0be47d74add95be0bfc5ec42439662090c61f8b1f05d632fa569c91b1f1630fc7888b1e80c32b4c17f8bd6808f01840238d611f1d2b4e56e838b06e62b4a56ecb3906e22b727c7c77d251a403c59882c10b6e4aec8548e6723520a347868f8f0b22176495688d50bda0bfc3328ffea8072c1c17f8caaa353537c8d4528d92363e941198d3121523c3446b94029ac301843be9469262e403c9464bd797ae0e2c1b98ba697af35841b88bd6a9430bfc17c8afca90731841b88b82a033406417e82ff05ce2c9aa34c04728c74fdc9db545985f231c2a01d3b705fa0be4a018c5706e22dea8ddc26b1ee1468602c826a9e833d0417a82f91b1142de17e82f90c3e31fa854d0a9216d440e8dd91030662468297bc083015545de5af82fb1b11429e8d982bb21613e3e8bb82bb214d2cc659882ff05ce0be4578491b9f1e246c97b47cb8f962d2aa2acd9b0c3e367a5b6c6d516d9511e30f8d78a6ab14bc87a4d319a620bf417382f9188919a60d483c280c319a403080470b32165c799845b0b321e1432d93b725fe4c6c2e7869f12e2322c6d893551e1a17ac03c83c7078a14646dc8c1b2a1636aa9dbcc8b05ea35d29aad35505224edc8e54d319a6231ec1718c50a883411c13c90548fb31c1c1d3406b8fb201aa8dbc05928813ffe79491b28cd3011c17c806101ae16642db859708aa19749fb92ff012219a4332905523623ffc8db53f785f24cb617e8c70a38f187c6474669a0ae16dc2e7897126a619a2030c061008d46e61cd86bd1706048c64c40618b9e1c1c8c28f8f1662196c3e58b0508c2018473382912575461617f82f915f119a617c91cb236646e48e3910d0cd200d424c932d1c713e1e0268f86a16f461415690b6a76f0abc8c1538d908e213a997c0cb265d4dae64c82f716a120962ec8591104a17b29aad057055e4122854c2bb055e42a299ad03720b14bde17f82fd15ed4ac69538dd4a03b1e143be901c8f970bdc64541998d4e0662311c6d50d5a0666a9d857881eb1a9c3114079840a4edc16b405d8d4e1e6c05d856504421bd448288fb100221840fb951d102e05cc0bb844501ea01e4388811d024201740cc87caa38b06a40d083d49663471458282e11661471617282f718a146f61da8322a2e308948b85019a0322cf41718b30a2e31b540a387a522e134c617a82e11a613e3e7c7891b160945c62bc88c322d31ff442888ff22d1383e0188e0ea2d3374c0b983310de9454e08e8684975f454c5d791689f73048c356833e9e4b1e6c35386f49e371b540a393349dfb1e94112857885e7134468c404799f6011c17948efa6aa33541b68cee907f0e1c1c18c3085e720fc3be900f07fa3fe4179483fa8064fdc7c592e9018e))))) (q (q (q (ReplayFast.packedGroup 6 0x70e3c2863d187e2c146528cab19262fa404b87a5023a53942bc9489194623042128519263a14740e152d58efa1e2c969c3970e154b1e8c382ad21712bae5ff82f715d54af632d8bfb08c12bee57d82ff18694abe58182ff187946ee112822116053f5e97782f928052fee22d85990b2e2fec7eb51a3818e1df411c900f0b32165c3c986371f4a0f2c1e391a297f716642cb8f33018e011c8a486370efa08e41e3900f17f6058c2e685991f4a418c2f58f71069a2f5c7a98c8aa2fb1e946554f5385220a0c7a94bfb8efa45248078bfb072e16642cb8fd79e661df48a48239201e011c2cc85970c6e4bfc1e583c719be17ac00791ba92e725cc7a9cfd7110647325fdc5990b2e3ccc063804722921df48078163074618dc11c83c70796173430b85990c7a2fec97f90630bd63dc41a68f5317ae0a446464f1f9a4a346c3d48f1e97f7031c023877d229208e48078163074618dc3af83c707960dac06b85cd0c2e16642cb87850c7a4bfc0488f2120c617ac66f8f710022004c016834d1f5e062c0d5851308c63d4c2f48bd722fa25ec027952317f6019a8bec1490846445c6144bd797ae4cd27a9cf531fae047461450c38e721dac37a4b5f99560bdc5af50afa2fa42bc15590c2a2fb0adc156917ca1630ab4858528d85c234e28d1ccdf0bd6003c16d8f7091070cc419c91a281cb220c07252578d5a4e1a8f0c1230d5a34c28a4d2572292478467d5257a29235d2902c22f115d47ee1c893aea2934524a2c8f8c9ea708947a951e185ea322a0dec1eb0379459e0a38dd2a2b34a9c61e514985fa3e328a0c5190a2606949b651218f4a440a88bc11d1e8d440e11294e2a1c71ea42bc50dd828e05ca85fc225175940663d485709faf25cc885497b92f6440a7a3c21927b605ca698d1210556443a65fd0191fae2c7c7a38cec92fb25f469892e919da0ba465f508380f20852840d32f29f202ba83fc041082541a68108fe4a0c7010c8ac4f538f523d4c2bc5043a78e05ca81bc10f042940ce0198587009e4bca7f9c177258e1bd27f1c15f06cd3e3e10c811d1e213c3625793409af7139c23043478d4a1bea188c041062103962ee9528808f03941a3804704723e92179c10f2379011e1a3804705e60ae486482b71e1a42fc1378c8b04de4cb2683cc3107062dd24becd3125d230fa1a3c047068e0ae4155897d04de0a0c6bd497d92fa322a1a2c0a303960d124becd07008e0d1c15582b901ca0b9c623877d0472403c06b85991f1e3dc47f185eb076600b40218ff312fa410c196908092fb013403387d7255a25f492b832d22cd3fce88b832d23c13e3e2cb8f0d1f5e50d400780431cb6447c19691fa9db30644a3094929a0f0d1c023824d1a0d35ee8348f0d20c5341e1a393f719150d1e072845b068d337e057943501023ebc7b8434799f60bcc072804718660a0c14282ed068e32dc2cc877d04720f1c2f5900f0b2e3dc47d78ed9286a010c2534bd7a06e41141969082894f41fc820434798660bb41798047050609bc14280e50b2e0d1c65b877d0472403c5fb8cff0b32196c98d85970f0a2f5c2ad8557238a146c7d784a9094e40cc19c906497af33e4297909696db471428c43478146072c65b834584721df480780c71f5e53e2179cf8d19f5071696984308387070c0f081c483670e74274839e81cb011c1a38d7b04de039415c90c9056e3c3485f40e5868a35ec141826f050a0a04121865b15a6166c3be878b163e341c2b280bb03660ff498b8d2303f608d41188b9b17fe04748a080e51a56334c1e3836511c645220d9c345163e090c32d8d071af60a0c137828505022b4c5eb8bff0366348c179858d072a34a46698b6d0daa1bdc47d884d29f6134c68c42f395a62c7c121865b1a0e06cc6918b9b023a0bcc6948b6d19be1d940ba92c70ded337e0bc8b6d8d3e4af2179c11d04360e5c669814702de1fe442694fb05e506ce10d80bb0aca06cc5cd858d072a34a45b68cd2836704740728cd3072e34a43d28ebc81cb086c1ef814702de1fe43ff87fd109a1f4c0ae88c3069603943b281b326f92f5e121865b1a0e1594141826f050a0a04569863d078a0f2c66f8d2b07ba1c4c5eb8b9b0b1a0e546948cd30f3643725ebccdf0e262c7c1108bd71a46173c3cf869f1cb2344435e8ff31a512f5e5eb8d290d4e1e6c9648d1909923444091817897af0e5c26e8cd31a22051c18686b1024652040b743459af60a0c1408ad30efa0be41828f8f15ba0d141fe9317163a08d43d4939b023a3af21a2cadd05f20c14141826f050a0a042cd8bd70d3e0d142c6839525de2c3494687a30daa0f1c3798f75120a4abc4638e1d16390d1634f830505f22b74141826f050a0a049cd811d068a2c341cb92ef0f4605e25ebc30505f20a141378add05022f5c2c6839525de2c343d186d5240a2c7495790e30de54abe47d884d29f6134c58c52058daa1e8c3c2877d043e48147ba83c70ec22c3c28e951529ce4df2902c6a71c3a4e2c3794bd7860a0be4142826f15ba0a0c140939b023a0d14586839717ae4bbc3d1817921c71a9c3568f75203a2c5a1a2c219023a051c0b787f90ff6213447a834529f60d2c197830d16321dac58783c71eea4d6428e85290a622c6c58b847729fd3e3e6bd82f90486196c1828b150aca0a0c137828505022b4c2cd877d0c7a0f141e58231161e) (ReplayFast.packedGroup 6 0x48c75e87dd2a0205040a292ff042a019c016943481cb1944072834709ce20ca1a3c77d046a4c5c1ca836b0ca216341a384e10ccd0d1e14787a508762c7c1a38cd288770a3c21d87a5060a3f145868fa10d5a1b54482938f118e2b7480c83cb0a563dd221dc7a515de30b41a3c2290c45039607284db01ca1394328866701ca0ff41b592ef051e10ec1a38b1f00c61ab409181750ff6200442389051f720a1424fc6fb0eca1bda1a3c6510876199c977828f07fa127c50687a3060a0ff41b586550cb61e143c584cf068e2c6448286d3029222b425e846308ca2c6c34e89710a2e069e28981a70871283614787a31f8a4bbc1b583a3069a1ab409190c902f110ee14783fd06d64bbc8d48aef044230fc3d1866708763dd41e58baf0d5a3a8a21dc6a52691039607284df087524eea1088c304ee508a21dc0e50ca210ec41948a3844a0dac1cb8cd30246051c77494690a5a407a24fc6510caa1964023849f09f60c145068a0f26c113ee49d89390b69127e4d989b726c110ee32892ef186608941479397118623fc3d28393099653341a3c3051f8a2c640dec6d30df1039607283cb0ca24bbc4198667044a195432c80470efa1e2c0de84d5068e10ec5068a0f1a322ffc2da8149023e14b435a95291dd110ee32a8659008e0c1449d8b19127216d40a486b5093d0d1e32a8659008e26cc4db83470d6a16d20dec3cb0ca2199c41992ef051e1e940de839308762c7ca2e8bfe88770f2c1828add023e14b499a41bd8ca206f441940e58ca24bbc419866701ca135421d84fb163e3464695806302920e1ca3444fb8caa1964023877d0f163dd4182852b12762c6449c85b50292127c3838691262e07ec118838702460d9427d449f8f5208943be878b0e160dac982443b8ca24bbc4198667044a196c32a8659008e1e143be863d136630fc57d8aef136e310c3d490e3291216d4460842511ea0d1c34f87070d1e4c5c0fc94c50a3630ea1a3c6510efa1e2c96a870b06d62ce2072c65125de20cc33382250cb60b04275828f0f4a4e5c46188ff01ca0e4c1a3941b1a550d1e7ba8fc5068d03961129397117e224446188a30f4a12dc61f8afb15de310c21d852b0d4a0394a718c2d1052118c24f5559808e18d2a66cb1f1a32018ca6652efa5e62e6a0dec3cb16ea2bbc0de8bd8906720cc6914b39987e2ce45ba428fa5de34a2146c28f051a53a2333c6671a2155460d081deaa9f035410a554d85ca0b8c59d4c5385f634ba599cc5305ee0b845994c5398a60b94583554b8d5a1a9c64e4c93992630f2aa4c6ad1fbd54de3d286a72a6d550661982eb16253e5e46188ff0d5a1bd4a9a8f96aa7b14ac67f553b8f4a1ab42959537aa6a15c2570cae117b154d646188c111fe23d437a876b26c954be58b82eb186d1a0e3418c429987157c31e8cb9198232c435687a507be1b5437a890511f6231c40b938917de0f141e58cb30e26330aa95c085054954a61b5870aaa3f1ab46dd55118a36080c26354fb82462f82a7ac123190513ee1128ee90ae607ac0a388c117e24c7427d54f18e7653be40781be9027216440954e785c22df2a6cc2e105c631c21d6c7130759535e1c88900a9ab34bca41c2f5188d52061708c88a8f7132c642547591fe23d4861c6a7218551ce142826f20c151a63cf9420a12f414c1429096a8c30e141c58b8ca8a730cc1748cb6a347137c6204047a3461174023541f899633d2864c29104ee0a0c8ba50a9a19242a2a0dc2251d1a1a943b58e58a7b72cec1718b28a75f0e0c9d7449f8246127a9e3c2fb05ca34ba9e2c54727d139a673486f4a7370ecc15153978f4a15e2787d51d1e1d4e2e010801b01a94ba63fc81729dd34f0c2b94b2787161e9497441bd8a5a08841c587a5037a03849e041bd823a0e2c3d281bd2a012c2e774938b16160bd41708b2696172c441748b0aa7173ba45778af105c62bda774cee905ee0c041758cb49dd33ba417d82e518894cbe0af8368a347011c8d18c33265e2c4a9acc28322154cd611283c7161e063ca0d84faa65f011c32882eb196d468e32891a305ee0b8459451a38ca22be41728c46a29331541728b0899272c741758cbc9713514caab4ad195a20bac5c44ae195c20bac5f7468396460bac6614047992616642cb8f3322921a0c11a877d262e0e5464991a3008d324e34184e71925398e353879b1f491a0e3418e63177d4bce9cd82f905fe2b3a7dac14d09793e9629794ef1c39398e731868309ce3e9417c82ff08b62b3a7d2ce6309ce1a0c22d939a9cc71df48a48c930472403c34185990b2e3ed417c8e63078e3e945be5185a65e507a7dac77d2292324c11c900f0d0616642cb8e63078e2e3c7d2c455072a3e9432e80e30bd63dc2731c637008d32b63538e6299273fe41214aeb95d62fa2612ccad05ee2d825fdc11d17f51a0e34192f297f7048c6124683992613945fd86831fad2ebe08e8fb48d072fec8c280470c6e1ba48a48c9317f6058c02385cd0796136c3af8add02720864267811d0d060c147e28baf162d1a0e3d1914919260ff41b58bfb18721a0c751532d828e1ff447f817705223e82707ce0f2a014bce5fd87cb19f54ba6112857911824c7408e95011d7a07ac07081baa57b0f7ca7a4c5da72e4df259cd1bb18ba048c59c4c5da55e1ea42bc88c30ffa05cc0a3814918b9324e5fd92bd0485)) (q (ReplayFast.packedGroup 6 0xdac27b8bfd17de2f645f887a504ae1b5435686f511f62134a8a834b17e6078c1e38e8d180513de1ca836b0d5a049c27b83c7178a32f461e8cd119ba095c329938d2a292f1635687a5271246e4461818f11fe4b6c66244f7824e1ab41b586c509ee30f434ec1851a5513de3d293890a5a3e5a161c2350efa4c5c1ca802d0c7a343c65c8c37199a157c3d283e104ae1b5416183cb078a345466d87131ffd0b0e0168cb9046a1df498b8395199a30dc12b864f1a020304023864d0c9613dc1b58bf9043e333436a802d19720f843d2855f0f0a18f43c58baf1a2a0f1c66d818f257a0c34a8a82c310a63434426937d1a1623ec28e847d0dea523434e4b198a5643d24f3c5a30b521972406c11d04320fc4433886b0ffa20345e244fb808e192c32684fb005a381c4f3480f963230e41758cba837f06fc407936497ff2ffc22c8ccea03b051c36a8e6893cf1934325802d008e13ec4f39392a033118c1858c0ea007102c4148a02999f333c67d4fc58a5a30a25ffcbff1f433394016945282b70d941b1815b04d12ffe5ff8b8e979b1e7c5e64bff97fe33f2694c79f023a34a2695d10f04de44625ffccf91f422ffc68fc77d0746403a68cd1c5261d2ffe3be8fa1201e0dac22e87a5199e30fc37b8d19105208949cb88c1263a3f145ff83cb1a56506ca9b8d110a42347a7e2cb970a5a148c6888d1f88ee347a74cc39129861a9c74c4fa1805a3e36aa08cb69c0f27a417589b693cf381c4f34f758a6253c27a9d52f19712b465688b7487571e6c7a942c3861a230c45f885110ae545416183aa9ea7087c5d74f1f831e4d0a5e6c225024614ac5e64ebd8f0a1df42a786b70ec139661128e8c9c1f0644a7794929a5314bc6144d23808604d2676c6050c6533a635887131cb1334e123824b06c5333e0168c3305da32da614c21926fa230c46087fd263a2f1689f8172975f14bc5cdc6a7173354d49be4b97844a04740df81eb1dd12e56a8e87131723243439d4b678c0a18d232bc37f22e117fe32b85fe8df715e437d88c296731e6c35286f4963f005c01280ae94270e0c3764a0f88f2351a506d51320391bb611186ec8df723fc37d869f29a1282e09186ad1cd127f60a3822506e24c924b5c40b140620a44f646ed823a1bb234ec69f0d3924ee1b692a69147440c7078fa09107092c205869b0b69210e1129304907f284c50a85b49067282450585b489ef27f44ff85b481cb3d4c5eb402d81ca139c328802d01ca13dc61f8d2319da20cc2748d2890670e3c95346fb8dae05343c2878b1152214437d4819870a43d2072c651005a2b4c22d80e489ef00b47c640e589ee039426f8651005a33b45cd8c3f071a0e9ca7446f78da6052411285792842230c1488bc4837b08949cb932d11850396016937909ee03941818ceb044a1ea42658ce921c6230c47f81bd09be33ba0ded3770bd206f2072c02d26f213dc61e80e5234513de32884f719f5188e112811f27864e2227bc6f709ee00b49bc830319d6339c3d4822509aa188c67446f78ca233ec27b802d26f20c0c8018ceb19ce4ddc2f4822521c6230c47f86ad093d13de328802d187e2dd46188c3d186e1eac27b8c310446135461c8623829220fc98244f7805a30f43288c3f20062dd4072d1fb186100b6072802d068f1df480783950472031c32c87930f220c2697f80e381c601e475f402d805a136c184865119f50c2601680e506121df4807836b0cb61e1431e84df09960d1c5c88b9d17322e542b285e90f461b4c37c890511fe231c45688610af240640f281e303ce087c28e8445097a20645b3842509ee0f2c5b68b96887709241238f70868f19443be900f06d6196c31e84cb068e34146928d170aca17a43d186d30df223fc21d92c903ce086440c8c29078a0f2c66e87131a4d10ee32886590c464bfc08e834518510d1e3be900f074608e41b580c70f261e443d48225068e3c7c2bc8ebd284217a4461814111fe085424f8079069a220a1a3c6590c464bfc1a2811d17ed0c26016877d01ca403c06b83eb0cb60b0461e8c350612210c3ee84df16ea0dac6208179099630e20bcc225272e230c45487fd0da6052425f94c902e61064018806682eb048c2f487a30d5a05e20a2cbaf1726049c5b3402d805a116c072402d81ca00b432881451736348c688812302ea188c328877d1146403a0bac6511736048c3be900f06d634a4311941b0f4a4f0480f41458efa403c0a2839706d6011c32a86590f0a1e2c26a870708760d1c5048a0b1732334468b85b5199e048c36b862302ea1fe442688a50df5188e11c80c70c450d1e3d4877d201e0dac32a86590f0a1e2c1a388c31152214437b896b12da2e2c5ca85b50dae053437dc4bd28ce118c185869c8def1df4807836b0cb20894a679501175e199e1a292fe88772e4c6878ccd1a160894a6787a9127615e20a2c77d201e0e8c3be8239201e0dac06387930f2213ac0af821500f20d340a2843b173a349409187a91d7a188e141829125fe418c885443b8efa403c1b581450f4617a4356849f120a23f44638801108e0d1c5cc81231f720a0c0ba4347a1c640649c482250a562d9c1e58b9e828b2e4c6878d13044a1e942f48579118623fc24f869f1fbe25cc1e58138805b1df40728239201e0dac06380d707d6194416087930f2230fc5ba8c3d186e0c243d482251086) (q (ReplayFast.packedGroup 6 0x220e08887cb805a1bde17382f9188d05e6625941b18a90446016865102f204443e58bb105ea2e0a088c6f708b61f2c08888908def24c43e5817902221944016917712a200b432888830dee011c46b802d0ca2256c17d82230f4e2d44267894516ad256e3288d7492a3360c17d8b5a926324c422d89310ca21f2c0bc802d22ee0e2c4a882fb16c2088ca6b886711fe256c26d8b5092b71e9c35294d1099e2d5a4a8c93109b619443e581791b1600b48bb89311afa25442678d8092a32cf4110879b128b052436989358716282a498c7cb02f204443288de31bca360c3cd839104460fc4433886511ea4ccc47f879b2185235e5b38a0c8f9700b40bc93f68833473c15582b71f1643da0bcc65102f22efc016817905f22df20bcc1790832235c22d87ca91af05e401682f90222329a3e5c1790ca23f5a0bcc7cb08b6044432881791b61228e15c82b7214922463288db08f9705e432887cb00591aae15c916a8cfb11e4a7f417982f2044422d802d05f23222333c0ab215105e601682f902221944957802d07fa0dac3d182ff05f205e41e583c5101e2bd430f86a70e261ce448988ff29a2133c57f4179805a0ff41b587a305fe0be456e8219099e2bfc36981491416136c0f14111822205e43288bbe82f305e40888651276e00b2311c2d111ad13dea6f94dc82f305e408884198ca236da0bcc17902224bfc3be900f06d6194432c8345183608949cb88c1263a1e9420c41bd8f5227f2088c1110379070e15c82ab223d06f601682f91919044601682fd0222070c5d6411182f20b0406b802d05f20bf40de81c3022112fe31181eb097d10a62a28a0e822308949cb88c311fe1ea462b8ba30222051c45141c382f2347c0dec02d05f22df40e182250f5200b417e82f9037a194402393970716230c46088ff263a23d427b8bdd0cce0f24633867d085231ca33ec225272e22fc42b88c311fe21241c586ad02463ee437a950105561daca4c466785fa0be463f90b7218513de112811d172e5404296814918e6132c63a41c382f2196433381c2897f047c9cc41c382f206f40e1877d04720f1c807836b044a1ea401682f9018e194432a8659008e1e149cb88c1263a106425f950102464bfc5f085eb0d6e2d9c66f8f710ec200440098faf0a8606aa25fc02d0f261e440a08149042a2f8c03c84cb10520b445f081390d1e478220cc225023a54040f581bb01224bfa0e1c77d201e0dac01682f9044a1ea49cb88c3118223fc47a81c317da187c86141c3995a323a0bcc651005a05e40e18b5e882f0dfc11287a5097e13da0e1c179082e194401684190ade194401682251236194432d877d262e07e411894f3038505e6328802d05f2500c979838b02f112fe0a386d522d110a65b38ebc882f19441b5802d02f2105c20ccadb05ee2e0a20bc02d0ca20dac0bc8a33082e078c2658b4b0f4a2b4c17b82c3164e327c4618aeb0da623fc1e586f50d4e203a20bca330f4a2b4c3418123101e0f2c7e28aea82f300b43288a330f4a06f433e865b0c7a0be417f8afb25e624c449a8225272e230c45f88a911fe22444a281e309962bfc3698149084605e425f94d12992540407c87d7082e10643558031113202f440a87c308e610a42224945946608949cb88c1263a2b4c341880f07962b742968b969107220c4ad82fb14bd220e17e82ff12851bde37b8a6105f6257237bc2fd05fe25120dec651005a011c3be81bd08764d844a8900f06d6271c1d188830ded271e56382f913c525464a88a6105ea27824a8c2f905fa271a37bc02d0ca22b443d28951155a1bdc4f049bd8a3a12d24a8c7a5044a196401682f913aa0524a80811d0cce262a0dec0470ca200b451987a512a226f45f7936115a22e241bf81bc97df1944569877d0492091c16b81fd178b0e8c98b49518f4a19443c5888315c24d84568895117120e4c37b4b89926e0bfc4f0495192a20bfc5564ae18492091c12594a495a3260c17c8968946b2b745754a339fae2d7a4dec651137a4d8451a82f9137d26f651982f91379220e0af88290caa19643c5840b11064d841238368901f309417c82ff16111a0e112879f0a564df446088f51186212409186b12aae0ae419f41e3a9424daa016c1e309d2333c22e802c89f71e7c2958b8889ef219c437402d83c600b427b84e5192513de0168ad103c62f1427b84df1ea513de01684f7199e13ec58581e30efa1e2c40793170e1608c435a8ae10d060dc4694480f805a13dc0a3822506d6048c0b987f9109a22941b58ccf09f616c42d781e3005a011c38384d5101e1b5ca33901909792f160168ccf09f62c2c32681e30efa1e2c1cb815b0d221c2a34ec86110d5078e5ff84e103c513de6588c2d05d62c320f1c1e309ce2ffa161c2290af1078e7d08ccf0c9a193c5ff802d0efa08d498b839504ce078c6928d091982310411a9317072a335412b80c107c2344c1618c01079634b436286b122f20a0c83242c3872a3354689836b043e049c16183c719c2063c186885309ae346a161cd131a5a1b14358869c83c72ffc11a877d262e078c1e59549078a333c161839506d6193c31e84f71a0a33446938cdd0aca1b543cd8f0e89ef2ffc11a877d262e00b41e283cb2a920e541b587a5198654ec6218cd719c61b5412b8f392a29078e5ff8ccf058608d43be9317005a19341ca8267072a) (ReplayFast.packedGroup 6 0x40f424890449a7734ec24e8493212934ee8468495211134e6159911a9a3334d483a8d19209534d669a93a722dd34d6145827323b534ae83a82892095347e68f93829a4f44ac897912717a244b268fc495093a489a1ecc01307b13466145827520b93426833827520b5338e03f80ae99c3338413f828b22d933868c1827323a5337e817904d20ad33761688a0a80d723e401a806a8f8f03e43e34ccf809e01348ec4cc5857a4baa5a8c69b16a1027e2fe82b500e250fc04f4cc38b864cc2660d19723ea0acc9234cbba3e20acc8c64cab87222ef2649c7a92aed31d62918d9698c30dfc80e4c53821a1202625c015004602ba612c299286d300e8ae849122a130063d583f497ff172c1884bf9a1ae1bbc86d46718f5619c25f9d2f122592fc69f9930a92431ea44904bef9b7a15ca5f4c22b17bb1eb49fa4afb91da19b23f7c7ef120106663d281988d071b4c34148d18f4a3dec25c485f8f261e4430782a915f6021410a485587ba1b541b9830d11a2215442f8baf9ba62e8e0f583ae9733150c3b04b978d4a14aca3c4b95899e35ba3f7c7ef1e4901761c586d30292017212fc05504bd2dc69b482c296c314c49fc484fa896213a5afc54127d12cae3d38b2a96b71fbca684ae5844608645724b5991f63c925abc229272d2d56aa98d2296a3044c2424b3d8a7e1d82223c79f088d2cd635386ad16a92cc646382c29217242c0344b2fa62e07ec1b34b2d8f0a1e2ca884b2b8f36361a594c7930f221e2c1b48215164a46f2593c5cd0c612c963c98791021640da57dc08914bd2bae2918d7095c71a441904add8f4a1e9c6c14ad18bae3a2a563c03325e929861c583aa94bf183c1544a0f80420c8a498c1fb227519762cb865c8f97211c43246ed82921bb232ec5990cb91bee3068438861301fc03e8214822353e405640e38612194432d811101c635ea20cc7930f220b441699082876b24c41728afc868f1e4c3c888912a564b7a1a2c10f076a0c72184c77d0222038c5858235262e00b4598864d072a099c3258b330cee0c241a28ddd015a0f2c0eb84e108310d160168b310efa2c2c11a93170cee192c3c987912152224415283b9010a3afa071c02d01c60bf417a83450ca2322a1a2c02d01c60b8ca4140e38222139c0714309a1924d6c15c944081c7044407187cb068e516401640e3822208cc01687930f221df422e80e31b1232ac807839505c2351432c80c70611038e023811108ba283c1a2828d0466031c07886590f261e446ba839501c50d16063823301e210ec32c877d18f62784652900f068a4d841b5839517d2135c63086fb193d283e0168a0da51a322a505c60f05491066362954b08320abc15c918693fb03c4063897c8df71e9410f86fa938f022410a49b9843e3c424aec6d3172905e60e380ae822300b4088817929ce2e8233ec12716e111e6306931a82f305e4016867d08f124f6084813482f305e4016847905c232320bcc179005a536423c4883808602bc0d3c021026d05e60bc81a6897f09241258a5b0cd228e223cc883022234e425f84789267047c298879f185112fe0d384bf02f3117c0bc44bf8222535401641a7834e00b425f82e515ad12fe08881a7174111e60888d3a834f044401681a708f2314c23c8111165111e6016954d034f04440d38b330059069e0bc8111005a11645984179834e24cc0bc41a788f2257449e81790efa403c1b583cb005a0b840238bdf0f4a0b843c284bf023a30a428e85231906069c4dc840b0812144c4ec41a78c9e192c3c281a7190d26e64e4939292bb05e401682e505c22be249ec02d02f219f6441867c88f305e423c8932837f1c442948191037d24cea40802c8d074da42bc44798222220c0bc8479127a192c326868312660f5401682e1008e323c3be900f06d6506c326864b044a1e144a8851d0a42320c4e4895d0816351c4ec495d8b6a283c6434933805a0b8449949518d4e1e945cc4933878a2f7a341c02d008e1e143be895112ba0dac11282e505c2452434186a71265257698b823107a924ce56f893315fa24dc57a85b50e2610a4a3c85211601254617282e1078a2b7a49ec02d0cfb0b84645447982f2220c023877d08f2403c1b584bf127a06b43be83d5201e0dac3d282250f0a04745d78c290a3a148c4a8895d2726367c33e8dae92bb092412586691571254620594ff157524f63be900f06d61e941128baf1b7111e601682e5110611e41c5802d05ca011c25f87a5044a04745d78c2916aa25844b1851d0a464e4c68c8b5888f31e941128b6107162eba0bcc1111a6e05e41e58111180a044444180470efa2544807836b1a7212fc3d28785023a30a428e85231a6611e44ae893c92b7256c87d495d881610242898a2088f3193c32587851a6a069e9878479034d256e157910c92a300b459482f7188d24f650d939282f30444441817908ba34e20bcc38b022205e4016895d048624f459782f7189d24f6112802d008e25441e2895b0f0a1a9c4dc893f127a2c949c98713085251e42908b2c93731e1417b89bb13724e4c21495370a4231324a8c9510059257610c895d1a861e6c353811d1d46132c6a0495d843200b43d28baf12b7315417b8b3482f30444016893102f20bdc5978683166905e60bc8c4e92a32b8c17b8bda92632cac17b8c4a897f1e9425f48d7a63e06ea448c60f0545)))) (q (q (ReplayFast.packedGroup 6 0xd9275bd3930cf539de2fe86289c67304c6cf852f1b3106c60d88efa80ab090402a431181c23f8a0d8cfc31c66172c0d8831105063d7a0d8d0131d6e06c473b8eb79e7a0aac7af4e77a02e0ce475b8f5f056e39dc7e5c08100863f2a809d01305723d7a480c7a1070a2404433947510c944f692a9143092244f292ac49d092649525acc5bf0516161ca198826909b0dcc18686d50e2621345ac4baf8f7a19ea426c84d10ae2eba6f0c52f2a11213e39c876d0cd90c1e48e930d060d1d9628f8de1289a24621a4c525123105060a0931318e105060a08c8d0f460d220a0c7650282323a3b2c79d06934c3c64541418f3207ec98b814106d60e5c62c87650ec60f1c1e58c6917be063c186884f06914c3e22c8c890f4a3234987932589be320a987d31318e21164644879f191e4c3c1e58bdea6271eb43d39312a61f4c3c64587a90f464c4e64484e519194c3e9878b7d26264c5622c8c88a627047c10c81410f3e14b4647931306d605cc3fd931d1e3e0f1c634531383f61e6498b530f89ce32243d284e9191922ce0fd9316914f22cc453530587d219643cb52f5843e4f9a979c5650abe364a611c11d18454bc680284931f994bbe26a86c496c314c4a2d8b60a51b10242e6928ca5d7082c26352df840a146a96dc5630abe368a96ac1a928194b2623b85431e851c8639087230b694b1e01a91f78b8e47da95ec55f1b314abe00a8027026d069e00881a6a54315842af8da89d173a2c7a740018aca1584000528d8c1216d23f1c03b0fc647628f0d1e11dc901ee2b2856100f6180c21952878b4218d28e0d1db238214ca93bc1070275468e02191a2885b21dc206400191021f144448871085a000420851d98aca15848ec5261892e14ce2b0855f0a65497619c8e90a3ef124420993cb23c715842b1867f08d9478619c8e9e8a671cd4299441f8f8a107a8edc5650ac217ec215441d8aca158c20e51d980e610b28e9d3cb239715842b180f908dd470643e88b6a37b1f14a9151ad809e107a8d4c8230b0d468e0eb93de886317ec2184e178b9a385a8cfc24d1905461e35a86b90bfd45e61f386df0f2d0c4e110806306253bbe0468eeea2ef4b1c15b82ab219539160098e44a2eb005401180aaa27316ac2ce8638a203440419c832f227145c61dd94a2a2034404198919ea2771944960913b05b145b634a831e954b45b455286ad159545b635886a7154545ae16c92b9019e09aa8b4c019019609ac96046938d2e1a4c3cb5167891a46b28acc4912381451e6cf86a71b394516a9192b51fc944fe77c862701964ae2876d0ed21e643ac5e890eea277032c153512b8c0e18e288fd155065a4942365c79b0e2650b4365873a8d1b1a34345879696b7089c3d38b5b07e9070610d809703814466096813327490fce11382fb07e50b3606082cc8db7192412b89088db31b6c36c85b4a1870e348615103844e440a885c22700c60c04881d3ef01d10c1e1838c00a187018c18094d327ae4c2a85bc1490da61e9c1fa88670ffa22a447f88a129ee125437a50ad8f72403a852d3d7180124763d482c291c31e941c288e1097120e62f487a301724c5441c891ca12b1e8c16188c3118a23fc47686f10ee219ca842c3912615420e84f8331215914e668f8538a0cf552c8335075a436487c39a9220a0d3122c24b9286833b04bc09583e9274a08540ce9426a0cf326c3588cae84df09bc14091e285bf091c16f5065865a452a831c22707e5418629284652509417e9f780e6a0bb054c0c4505b8d1e11fa82acf3f2452491424e912ea09b126491348ab8b2e22aa823c5250d4a4e1a81ed2292476124c8974ed98436025c76c503b8f4250a4a6150378c2210d2817c6070c652e8e433886310a2215c5d18348a03f1e143bc867a97e308ac5f8501d8a3a15d280cc153074d079617182990f56191480c82cb03ca07b4a5c501990764c8c42c8863076207849f84fffa86e50e4430883c80db01b400649178f56245c1f74fe3809e19942dc829120d1362e3d4879f1b153f5e86b82b123e93f1611593ea91cf0b9c47349258a3e24927c5d0a91f153c463078f109b07172c6c14cc38c2e330a595c7a516552b961108ae495bb1e8c56e4fb986fe459a7d7c649281d3c0e3078f029ca3171472844298e4210a27d0c71d27893e5e3728fe29e43183479047158aca1c52649cc9321c536266c48fa11f2e35da7d0c38f07262eb207dc0fb1b593e5e1c68bc09f174a8477491f70562436265ccccd04ae32e27bdc4131ea714cc68fc8b910e92fce68f8bf327053cfe79f9135092e449a79fc49b093248ba79cc37918b53ca606380f09ba7177c1334bef8f522fba68ccdd31a313c462ef8f3e9e1f2df4638837718b13ba695082b323ed3afe84d8ebda0ee0a2c8cc4e8d844a3ba2338c67127e12d9e32e8b669c0f4564618467191e619c23e7c4970916425202ac0550f9d374e8649473288136f62e391cc9b132df4646839118e1361e8a2914b0922451a6bdc28720b909f62e4924a84f709ec6bd9055208e09f48274d7b9af60a2413890609af735ec842427b9b0e0a4c13d828722e9361e6c3917304fe469a6c3c28b04e6478a6c1c5c30b7a472a6c0c5bf0b8a172c93b4d7d8bbe09a26bdc27520bd351698985c90b9648ba6a1c27f1e5135066a0849d092649826a0d25f092a497269dcd3b2076) (ReplayFast.packedGroup 6 0x58c4a5851d127e278c031895f139a262c4db89bf072e08c471183c5171227844e1879d0c86290439e49e38b3a00942d58a15131626dc4f189bf04620e5c71181dd078a18cc54c89e0942b0e1c50a82f7269128562d78029131e27b450a8397209e076c1e2903906460cb483d4a99854e187c66f44f38d562a6427953b986462f5a9b2c235072a054c9fc8364a46f0e540a9948a89e727dc0d68025002e029c4a5893f246e1164279949913b913ce0d68025002e029c28e84f329322732279c097043613cc17b94ab151913ce204840b13ca3874460931d27c213cc4e192d513b148de4a581ad004a005c053859d0b5618cc04b923705fe42ac86c861f049a279291bd49913c12a6652b86ab153206b491b92df927e1182405c80b09e54a4e3d48191023a317291bc7b5004a16ac204840b078e1d3415394b725be4f3a555c40b028e0524518ca3110522aaa876ca7326ca2a6e4148a2a9533252c49f845913ee2a1404b853f0436147417f8a7914d2064405d93fe948323a42fa473d8c3e1cf2516c7a50ae11aae4a58a5729420f2c355485b8b3a00942d583c503ae0a9c51646ab8d5652041f485af003e00942d585a510b619443de83c5054e1ca489d92b904d60d549de485b951a2a14a40885b0b3a16ac31983051482187c4fb4a418812102c91b923d2526490a42dc59d0b5618cc204840b13c227944ec89b71712187c91b923d09de490a355c6ab0462388c2d7859d004a16ac20583c5054e216c36184b503ae28b63198f8b13ed216e11894ec8d57520411885af003e00942d585a507961aac32887bd078a4c5c1538729227646dc95c826b040a084ca5746ab87965204118801f0b4a1aac135931921d91aae012859d0b560f2c319885b290216bc01486c9078a0a9c19182d90d5652e40eb93b913ed216ea66836b0d3e0f2ca408029004a16ac00b840b154a16341cb83c5027616cc15394f922760b64105878b098e52e482a8a41153628b442d8a98a97352e401654cd879608c498b87b915491aae91c840b299a4dbc9c386ab1432149450354cd93fe0bfc55052398812102c82a9239248a48fc2778a9aa1db16bc2ce86c1004a16ac00b8409081602ac31c8a6f14f22a3454489f70a4a1a9494590ed05764912a50c025002e02a4a5054c5812e52aaa60c7a30bd20c4aa5cc2f7171152de014801f004a16ac2d2913b054e06ac13593cf03fa084c1059317295f0d5488a54a58812102c7a154a38c862482a50c999139627dca4cc24d295d524e0fe93cea9135224298852f153d52264ce852b134d43ce879909901c24912a43c1d7096915062a09480a90708a4074815d118a247249fc65b0812034c22742e9a9060c04174893ea90724dc17789baa9030684a365475a892504ca1b4a91881202e405d8a90a533034c94c4a9195224a6450f5473a96e4c1a5c8c3970dbe0d940fd93189163165c2d18eb689fb1c4427e879b0d4a22c45c854698d2e11fa9aad3551911503ea078b02a8bb1ef48d99316a8b708b4a60545985ee0bd459d5453846a1ef4a28c395262d51361169550a89714c460c5441a36a497c1999154a87f1e5c28693448ea71d4c3a48796a85b08e498c53458d2612128e2d1c5077a4d129aacbdf26aa323aa14c3952721509e7c589b298bb087c2918c5c85db32dc61982ed19f5508e297821f27910aa630983bb0551140e2818728a837320c6478e5317bd440628684b49ebf44047af5415960624cc56f46058c0a181c3cb540f85f631e2a06c3092a9d28ce2e5951889f71ac427d428f94660a3aa01cc3305f631c29fcc77b262d2cfe59f8b0705ea2c825b9cbfb024e2dca9fbc6050c164fb25d8d46b0df62ec2343c5990d0d46ce8b883f90f2d2ec631382d8974f2e9c1b88bb096330e0c58c4d838d1e12126c0cd811b0646cc2dc91b0a7eb1ad435c85b497630db45d853f3a8d6189a6a8d4f516f92e9e5d383831aa14fc616e92c127df011c67653df8c164f7a9f5c03f0821469e06480c3087145ce2de85d91e3909e68b98279234d4f9e6198ce506022c4a137c28504dd4f7e22182a3010a0b729ebc0c705b94f2ea43891ca78b182c2f553c38f624eb2449c6d30292190c05d8445112612f2336c73711d219b29e0c02d0cf54cbe372932ea4b7484419691348d57496c19686ab2269496e90882b924b51cc63988dee9ebf3d7c8da53b9a496436c15a91f8a76f08d482e485b861a521442d9466862300bc18853a7810e112c21b50378a0e40da9ccc43f1d294e5e296809ca71f16642d486c8a0670a2c8194e2b892e38aa9c6c5011c294e0e036868c864b1a541925379891204e482a53778b9a18d223dc3a725b106960d2847b0a294dae959813b027a05f49dc53698916172c715536587be051c403535b8176546a27fd37d289a13fa9a4c24d20954d0e17280b901cd4cd6198919aa65b3a1c1298f0aa4ab0a84151802124a94c4e2de8fbaa61f031c7b892b9042a19648d049c7854202144e3427184e209cc8364d7b9af6475a74bc7a91d2e24726c3c21b282935066a08d86a4ab16842d4832302b5451e1c3838b1919447e8a386b12a3d25de52b8a53005525d64bb8975005542de1c283831781405e23294f6a027088ca284fe3844642da7e1c2491f1627d27afd101223d36f62de8dbc9e7b16b42cf863085bf092416f4efb8dbe)) (q (ReplayFast.packedGroup 6 0x28aa24fc51f14dd0de61bc90f488d311947da445f8daa28aa1ffc4090816146c75c851287e74ad441340af815e2a2218bc36b262d02be2658a7309c202ba170c22b070a2342163c40919bd09463d28802849f269c5c48959032224fc3e941438f6a403a057ca4102920e2c36980af028613cc3d386ed04461e9c1c5840b07e21f34433886b022e23fc46386f50d3e12d428e854f0a92479c4d34143815e0f2c0a4838b0da602bc0148017026a0b1c170824f0432050a127c6d30716052400b8029026a0b841f58175004a16ac1528489081605cc3fc87fb10022294423890529ee543418b84b5294a1a7c751849f0f460fcc4fb833f04a20934127833d08123f9446a88d9113221e4610841322990fce2eb83ff081245448ad9109223a16f411f80410c06104c4388873102a1f2423485ed049a281a18bc54915010b8620587a5044a39a40b9869f0ffa12d4461901c858f04744cc40af815e28640578acb09c2261c1c589770b5e1674361840b058e13cc3d38317044626bc1f887cd10d6045c46384b50a3a152c8f38ac4858f0fcc01285ab07d605d415280af144a167456584e1130e0e2c2d786c313ca0e8c170824d22f60fac0ba8a25002e261c0148299149e0b1c1e28134858f102c20483eb02ea289414c8a4f25aa2aec4148ab10ac6279412693a312ee12d422f82c7023a0f144d742c787c21024205910521f2441c27c82c72085117e1128219158a152c4d743f3804a16ac1f58175054a005c0578acb09c2261c1c583f30f7a388c8078231014e0b2685782c887e700942d583eb02ea0a94512859d159218cc17383b1a3de462c159921e858b08a474b41bf8812102c40b951d0e222c7a0a1c4db134d02be27080af09e606fc3d0890f0b3a16bc3618143130a530c433886b0ffa231c18b89ab058a3e0c5608ab70a42479a18bc029002e102c0d6880d026a26f2162c48908162a5c25a84c9022e2abc0a488a082871e840a182c51e4a241c43683ef10de0fcc17e898108be260a162c5af0b3a16ac2d2840b0da61b543fb882912dd050e35387a107fe102ca6182231d32219c43189010ed61b3c36886d50ffa212442b861b198640ec28e84b5022e228419f833d03d6050c11f82b30b2a0ec44228316837f1e842d7859d0b5616944b6883f12d63a62057c4e10b5e167436180290b56169400b840b058a04d425a80af12da20fc4c78a610432047441981bf0a7a281a057c2c5004a16ac1f58175054a167400b8639015e3e2a164d1ef23160ac486742c5858a16741188f8309c216bc361908f004a16ac1f58175054a16742d785a507fa4c5c3cc87bd0c663e2c552896d107e281c112852107162e6a162c59d004a16ac1f58175054a3e0c2d786c30b4a0dac1e28a47211e44e47c5883f13d2281c4f8879b0d4e1584426819713da400c9d186d329a223ec42b951d07620b1416491dea11f102c0ee948685871e7c1f9930d058541ee3bd93fc9f071514a404a3188161b4c36a8a30954f158c2b08aa688bf117c496493f817602e449f496b8da61b544b54977881605240a3897689731e9420586f509721b544bb4de18e221cea4b2cde128f208944b24ee984d60b72720d18b17fe484a66fc0c9089d291e3898711148d2e261ed83e102ea288a58fcab525aa292a552c5af0b3a00942d585a510662a8e1528f8a95331eac1788672952b190c322893f952a24fc5114a979546152c4d54a579332153c5464a418052007c012801712e9287e104879687a301042e583d118410d0e1b5830b04aa0d0c4df83638dbe0d8a50ac175143d11d62b1856108e927ee967851293c3172c94b49cd8c8a190c50e893f14d126a62e182b50c4a4b5c47c49959f0601a212fc5dd04bd25de51b88291561257e30b8ee88b6708a45f744f38052007c012801712ed05d627981750b66295a42dc995135e21344c846ab87664d922d9cb1f25fd14fe29f94a489e705d452b80c7004a53e42d984f329020f2c2d7859d004a16ac205942d0d860f1415393e527da216c07184b5154a48e2279c1dd25fd05d652b86ab09e605d44af857b25bd257e1a0895f131616ac1e285b32275257e00f89458b4a09ac68c40758442018c03a47f38f461fca0bac4f314ae05d435547f38176190c18285e90fe505d64a5859d004a16ac0ba894512be26a40ee83c5054e27344f049e386aa09aa4f0c9ed072a25b24d4c2310b3a16ac71186330b5e00a401285ab03ba0f1415383231f1627b49b2896c92bf25944c88235072a388c4d489af0a3a263c973857b134d25160ba87b5079625944c8873d846a51420bac94b0e7a05d44af89e1072e25124f0c01702c600a41e581351316018c1c39039209e0ce43ae908692bf0f2c4d541758e7a252c110851d0816251441483cb133e262c1c5814900c605dc3fe88c30aea269c22c8549135205d44ce49458796264239ec94b127e16bc2ce873d0dd21b0c4a2895e939b18e47c5494587161ba40b1894513da26fc1d18063049a413a4a2c79b0716088428e840b10522734031898b13aa25144a889d10a9627724e6c6a70b5e00a42048e412122423c82c823f139a09344c581db078a4ee24e6c3ff13f6400c220805c92bf0e2c110893f08162a5c50c8a37017620a455889e50292018c17b941c8e7b252c39e8a19146e2794565824d00c60e1c1cb904e8e7b) (q (ReplayFast.packedGroup 6 0x20a40128983155a2af4550814902461eb4a81445f815e0ba41bc870708be34641a684df0052005c09d8bd688bf02bc01480170816137c09d8d3b13a110263d68bf082ef102c4ee8a9f12b2018c69d4173804a05dc0b9812307ff2744031894e85d32a141ff80af0dbe0f9c2d7859d0f6e1174174813704aa4e8c32884df0e164eb403684090f2d0ba610780af0f6e1b7c1f385af0b3a0ba43cb84df0e1619ec204c7430d910ba6012865127460ba48eb8025242a17748369213015e1ba490e827f0e610ffe05784f30f7205d49d188b3026d047e2328f5a804b047c0578029003e009400b84e912e90de627480ae858f0bf45ee411f823e0dac05790ad058d0d0e26a80ae858f0e0c279427181762022128c0970532430208fc0af09ca137c26a8251023e00942d582a70816270c49b89b713aa27444ee827102ea0bec9d087650586262c4ec8e0d13c909c64e180af0b5e00a49d189bb05320b948e88343064647b2128c38d02ea4e8c68c424f84e235ea08fc383023d06fe17782cc827b139405741378dbe0d9a08fc4f3078a2664205840925aa05d4279836b058e0f1408f813710522a9c00b802502c600a409a8219023a04f4053824f032206fc4bb8a251432258c1f080b9012e1f4c40281ba849f28844aa8a0705ca025c85141bf843206442949495100a4c74460942f037e052453941bf815e093c26e853f129e0ffc3e9413da15a02ba09bc371070e26fa08fc0290912058c00b8137058e102c20492d50b5e1674364811f1052048c09e89af1346267c358846522bd04f60148489002e04dc2d7859d0d92102c09e8abb15621564342413d89123c64729411f86e216bc0148321058e12242ce86c902c6005c09b8a3713221ac408f9143064e443a057c0af037e2662057c13d147a00a4057825102c6005c0d6813708be089454487a506f2102420592d514de154c08f852d22ba4544275849110523184515445f86f22a02220c6ad070a2d6a1ffc0b315210dfe01a899484a30de454480af0052007c012801714de2a042a58975093e135c53983ff0da609444a582290aea230c45481bf097a26640f5837e84a309440dfc13d147a0f240df4251803e005c014802512ea035c54484d714e61b4c1ff80af06f22a042a5849f0f4a102c204813d147a4b544cc855304a249f493590931186013c49188ff0b8e16f43784379899e0de41ffc0af08be29ba1bcc1bf027a28f41bc83c913310de62bd80af14de152c29381ad0052007c01280170816139c4ba8137023e45720dfca8d037e13e4292854a837f15042d7859d015e1b0427c8a890d4a06fc25c83ff0a7a11a4220879b0aca102c39d890d06f2205a25cc57b202911a62bd927e837f13e454486a50f3611a429e8565027a10242058a4b171228c496a8ab50e221cec489890d11fe06fc59c864914460e140ba4469897211a42a0c7110a9511a654484b909f214ac51687a508d251da25cc4690ade13e42d7859d015e1b0409e8a890812102c52792d51576147c51688c311fe12e41b98385146e13cc4148ab1078a11942aa928488d32a2423484f88a7b13e454484690a7a2a0454685410a9704f4204840b147a4b5453c4541951213e42958a2d118223d43d28de088bf117c94a453f87b60f8450a450b892249f2234c6a51519117e09e840908164b5451e43ff881215ec940437fa3722a22163c3c709e504f6544850b0b5e1674057813d0d82102c1bf82c70a8229bc53c86a50a7e20a4539857b20c10b1e163899886ff142c38982c7027a0ea454480af0b5e00a41bf89a7133a522435283ff09e60c8c42d936512c90dfe540837f2902142c0578a89081629bc53c892514e620a4234437f8a1604f454480af0812102c5378a810aa23acc3c1854b1052117c1bf454b8812102c057813d0aa23acc544850b14de2a041ff84f3005214fc91b80af09d514fe544850b08d32134515437f8052007c0128017081620a42638a2b02aa25d41bf8e5887ff1c4c1158b96869311a44538348858f06b42d7859d015e04f43608a890052005c20583ff058e1564285871314f229bc29f904709fa04dc2698a728a1704f454642c7827a0b1c3898a8c87ff2a342988a6e858f0ffc204840b0a160b1c3c1857b0a25142e204840b0ef215f428942c787fe04f41ee8a89015e1024205850b28da146c28e87850a960b1c5468a6f14d21e6c35285650d961cec14b88f527da28743248595119e20a422f454b831e02bc09e8a890052007c0128017151a29bc4a5879b0d4a086c5b084e712e9142e0d685af0b3a02bc09e86c11512009400b854b0152142c5468a6f129614c435290f28a17102c10184c7040e15a428e850b0f2e18f42cac13d151202bc5468a6f14e61e6c352856312b9152e22d83ff827a02bc1ff870d0a9514fe54480af0a7d152e057813d151214fe5408a6f043e2e5c546413d827a102c7068999027a529428e853f151213e454087a5043e4e24460931d1e3d15262af840b01ba43b227cc0af14dd04f653c8717027a0f7454480af14de11642b08029003e009400b8a8509f2139c26788ad12ea405c539453d88a229a227cc7a30816273446683798da61b5454d8a72827b29e454480af0b5e00a42ce801708162a0424f837909e629bc1e585530d8e04f492b4379815e127c544840b14de2494539882906f2) (ReplayFast.packedGroup 6 0x9441e389611c3a1e7c7368711088e542c45f84ff18ba188430d881700ab1a8c3978427024a046c2ed805484a30b8c9bf8942847b180c11e81e1121e0074497894d12ae24e410f818f053250dc41e883b118e2164a1287630af108f60f0890f003a08f45498a09134a0a6410d8097286e504c9a1423d8046078400a80a7047a0074124899b04a227e211ec9f5003a0a64a3a8097132d078613883cb151609c41e28603121e00741f0824b047a091c0f082eb152624ac5048a490c920a64a1b883b10b20eb41868a2f265e13742798aa912fe017455f42eb878a0074125824705d627bc2a48a43265e289c4e08257049a45ba2a4c3c505d628fc2d88027004616b425b87a10a921c343888a4508724fa4759854526d91e8636986d7149a13cc5134549803a19243cf855f07c22dc2175ca670e261e7c2af801d07c2092c12386490a9220f4466943705321e84500932f13d60bac4d947a18b62167c2d685a70da61b5c41f84f313d515263cf8b3083c300744a68957127225043cf8713053250dc41e883b118e2164a1281e10af109c6301890f04e2255c5f4894284e30074138854917d22b0c54983c91492282414c8fff286e109441d8fa110b250045594549803a296453283c9147227cc14c8fff286e109441d8fa110b2500452d42718f4229f4114879f10c229644e28271048e1522430c01d29624dfc43588630a421fc44309323112a299c00e824728723ebca1b82cd2a86223c3ea854904bd1e8600e891914ba2a4c3d0906310c64c8c17589da92332fa4529490f88b22a0a029c5cd00a524362948ed892030bf433848fb85f63a4a45ac85303bd02360468615054919d642b86748ecf039c3b3943b0fd10346068802a916708a45cb48b1a98e03c2298c0a3014a1fea27fc191043e13fa210cfab084111ce07c847282f314c46da407f80fe05e2456c5f30cf5229e98d92d48be71e2c3be870a895312a49b845f18c2616d22c0c5f30b0217c23f7c3850fdd005e00b93f4914b005c458486f802e51ba390c0170e41219600b8eb690b7005c88c4853802e511236cc0170db1067600b819c908f005c8c345ff802e17fa422c017181d210e00b95129067005ca7e4815802e4c22406c01726c1202600b9392900f005c9524805802e4cda401c01725f51c6e00b871a9003005c95547fb802e4aa20acc01702b100ae00b802a8b6b005c2da47418e824a723fbd0a10672432a3ccd08321711d9615b82b921d11d0615b82b921ed1cfe99a91888e77091c68c472f8496091c19c872e8deb19245e746f199c2342482446ed840e287a1e8c48b07a11b6e3228a988da30c3c9c145958e3a2e62183c22b060d0bae17586da88331e9c2ca434788320d1a1a1c1a306851b3e02089e08d97171c71546858b9636f2339c395276d196e3d68d8a8c07380400e45af9c0a00722d5c08122e1169600b82c1003a4e922cec0411d9516561c886ec868f183c1a3457d870620322bac79f1f4915663478ec887bf0f7c429454b8f4a536a2a4d0c91a69150610e94ac8a7f095c18691d48a7b065ca2f42e3803a0b8c172894289f314f429784f88a7b268429089a489f314a455944f38496091c1cb836289bb092c1239428897b1e7c2bc401d9436091c1248f7100390b7e2f48672803b286c16f801d08c2091c12492e0897302ec881402984460e34014449f871a442a16fc0d30cb60b7a00eca1b0496009c00e8023048e092400a843b2a2e51ac97082d70f1618f43c280b3040a2b841e1849f09722d7c27384e514ce28ec4a38a83145229dc4ba8a870aca0f7438b819704421e8c78d44b9848e008c5d8449f9436091c0118bb11436545c123824905ae08143c2849f143610eca8b824728d6092416b80b30f162b8426d82050f0a147425c43498dae0d2225cc24b04920f0c53389971476251c5148565031e086c25c84cf14e112e61258249078628ec1ee8a6d0b62009c25b814d26da201c28d88b5123229da24fc5b1004e091c28c84db09ce133c24292af1a32275c4e789d312ce454c4c44469a2664664196920e88cb16b42cf8635049245d47c5445f8c2e3e2a205d31d10ca0fb21ffc79d0c3e1ce20b7c22100c605ba09ec1a902790fbe3d082f507dd0de63a087630e7d0d0e18c83c285d31bf438187968107020ca0241f38cee19e434641778bb216fc13a85ee82eb172c2de919682e700fc5dc413d8496092439383c2815f146c28a871d0ab500a63d593e2804b088c85288a0803f171c2094017815e13a4520813d003e0d0c0ba84f3002e089487188cb0f5200940f881eb03e61522012c225004a540409181172842007c87188c30ffa02bc01484df02e500a69d180d7015e1ee42d78029285a403c190870712f63d7c4b98d19009e4c4a00bc13d068605d40bb801f14460b9c1748016868705dc00f8025015e102c3d582fd254e088c54a8aab0f9a19c450981170246187c54f8ac514ae1aec25a42e989be02ba0bbc0af09ca16bc2ce85ab0b4a20cc057834309be13a400f87a9004a280c4ff896d0292210a00bc017005204ec01280af0816260454f8bf302461c1c892401f9396007c4a282e9015e117c383839709e60de426f84e508ca11740bb83ff12f105de00b80290276102c5f9817712d20c044964177804a088c812817688cb0ba405784e509be0e5c27983790816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c42908d78823f323c2908c8680a3047c0d6847109c2014408b8567036e36c420d84f91ae5106e0db811f00a2045c20d44f1865e3b8220dc567177a0c5c2b585671b4605242b48da90322002c7a341b7823e06b402881170efe08042b482450a46087c6d58cf717761ea417090e306d6232c4368509262e35c208fc051022e15a40db841b023e0b1c09884f10cb6079cac281490ad213d49d78d7889eb089429087cd1ae113c631b81170ace13d2163c5670ad213c46d48db50a4a366208fc1b7023e0b1a0dac5691dee3b9c5e88ef0823f0144098841b023e14e46798d9b036a35b229cc5690a3e36ac67b81b51ae10b1e0db8051058e12c428e8051036e0b1c09684890e561e1c3bf85690ada1d84aae84ff03ae0f2439983230a723bdc76d8ee70fc23bc229cc539065e402c7e983d11ff514e672e8f7f1efa3de49b484ef0a710b1e028841b023e045c2b585690a92147c6d58cf7177635c411282c68a93366c6ca8bb71ada1ea40a482250f99047e08b85671b6235cc08f84f98ace2ef4111856b1b4605243d587cc823f159c67c82fd0ad236a42b58da30262559c08f8d988837159c20d8051022e0f2c31b84f5a666075c0058e7e8837106c2b3856907964d7220dc7a9083513c6278852b0a3e36ba278cd9f0a42365a20dc0510efe080498b836b0ad20f2cac2811705c206140f342e18292540a0f3d58b177506de028811708e22fdc60d81b709c22daa0dbc56718321ea40db81492a060c5c0da8c0c80a314743c3877f0402082402881df09e6109c27a84f917ee306c32187a903ce1d8430b82e116d6089449082f917bd0b863c384270efe147427986430f52079c3b086170ad2305c12284710aba0b844808c0d078e302c1ee871709c61a0c60e42e18ad2305c21384710aba08ac60683c718161c5c17084e318390b8642a86731811079e2b48c17048a109c238855d0d3e1aec60e86d305c2303418b854b11a2534427881e708350c5e3bf8201062d13e628e8209040201440ef84f50ad2222c2388523023a13845dd44f58a3a0824100805103be109c44585670ad215b46d48c19037213d4aae875b1cde3a0c2778e732b260cc472e44f591161474104820100a2077c2b38c19037236c473f87e50019109e2b38569080b064c6da8da90a5230620c9c193183e148460b40dd96de3b0a028c88b01ba0144ac98252836b0bf45f441938a4614bc6d740dd89f215a42b693290a3a1e1c3bf85670ad615742a485d501ba37dc7fb81930ec21aec77881b51b4633e46c98da91b6236cc15984f10f46190c369832d1e6e233c7be885907664c1c6b341b581ba15a42b693290f0e13e43bf851d0a923fdc0c987611de21aec35b869f080a0f641968f7d25fa06d2202c0dd0ad215b4994878709f21dfc28e85491fee064c3b08ef10d761a7c1e581b58ad215b4994856b1eae0ae42138cf505c233920c9c5690ada4ca42b3935d0c363d5a06ec4f90a92175407c85670ad615a42b6840509de36846d58da91b2233dc53a87a9036a36bc297861f182e37f423080d709c238fc7b58bbb09ea00c417c82fd00ce35c43eb83c5017a1f0c6b2819301b906d62b385691b5215ac6d0851d0f0e1dfc3b0869f0d7636b41708d710796305c0da88d10712321a2eac51d0f0e1dfc80386210ec21a7c35d8ef70c92159c19985d519f215ac67a8ce519fa08ac46840b1816233e2324c7870efe14743b08ef707960f641e39595065a3dfa310c5670ad24d747ad861b8cca00322edccf70a4233fa2a4c4f90ad215242ed90070ad2176c77b861b09323efa30dccf30bab0ae47ad454988e215a42b693290ace3fb42478d9719e636646cd85211b3e0f2c6b682fd1ead13e62b4856d265215ac27c80ff2aca15242ea86030bb63fec19c8ef08c07402c19c8ef68bb713bc2478d968bab15a47558eb117a23a8207fc25301fe3b1a129c2530ba9152628e84f9096911c62b484710a0f141c2968c748a0f305c28f8c1289ff16a42cd863489f31d6c31b44f38ace15a42b68d911b26148c60844dd801e555225fc5bb0b7e3c2a238c5671832159c54e8d98848b09140db44658a0e4402223c6d71f69109e7a08cfc87e7089408e852f292d0bbe0e8862a85d7041c6fd42e3aa460a4c1f942cb81f2124c2384271a6024b52128c2cb0eda5092092d01906d1005600a8453024908f619c913683c342ac866832f21b50706910918b065e481a09ec73b1391049623289f481cf08a4073411ba096523c83540a7823a428a02ace77111a550a00ac01513ea197c2324023a26a448c19790fc802b046c11e81e1121e005453e899704520074011825105ca025c9a1815d118a21a470e94b114ca28e438f84be80470074291812513e60bbc9bf4015823608f40f0890f003a00545048a49134a025c09e83c704364d0c5598ac30fd6064427c931d0381005601181e1002a029c00e811b047a09241148055131a264c172813d078e26844d6895f1cd90156114801d00aa094404b934302ba231470e8a3b027a0f1c55c425193de04f450240558452157c00e80b907c20644291812513de27e449483c70c92285c70e879f1cda1c44223950b117e13fc62e85fb102e1abc02a41258452007404b880b2685046e11e81e1121e00741f0892f129a249c4ab8941043e15940608649027a254c0c885231272) (ReplayFast.packedGroup 6 0x2c71743db80161a52165c00b29750a760058814821b002c08642458016445210ac00b100d080600593748363002c402419780161c920cac00b25650646005879682d3002c10a416786d62f4c1468d2a82cb0874205854081ff002c3498fc8816b182c151808d27f502863488eac81271f247f2406d83223172024c5a30d8d00361a0829c8017080400581b1041e059c0cb80491e163a1c036800d097e1ba426f8ee7092a059400581b10ace15a471c887711ca02d4359406d80923a1c0b381971e1612541ee8e0b009e00c476b806d01261f7c43d801f1dcd024e0348291001901b60248ed71d0e382c01883dd02ce065c07c8f0b092a059420380ff04020914036816302d23b9c2e3841310e221ec44c87df08e60b2c2e992ad0f8a013c12085dd04ee372c3e18067294e02ec0ca83de8093012419c888a8093059c1ed800d1d8e02849c28e3910e221ec3ef882310e61f2472183dd0092172c0b38ec7007a065c07c823f080e002c0d885670ad615b4027828b00ce161c42587c31c4a17b406b86e90126058c32f84eb1d063fc405643dd9dda059c75383391fd50f6e0b38fd306723a8218bc2bd17fd06d62e681b4858f00cc026827300d1028600581b108c602842178196853b058c37483a2840301b47c9806d062e3ea43bf8201262e0b1c796800b0362059c7d68ee106723a6c0ed85690ad609147b995651f3a124414e8e6110620ea41e6429d80da3b841228f7302ce3eb419c8e9b020e002c14e81b0862f01b400581b102ce3eb477083392ac63a6a163c06d02ce3eb477083391d3609147b983b3001606c40ed877f04024c5c1e6429d895e549a122c245053a01b419881671f590a7612281170616002c14e81b0848b0c2c036800b0362091474d829d92e203fa129c00f28c9091600581b1096601b412284f11f59091600581b1041f076c7664167801606c42b38569095a059a036c06d048a094a036c06d06d6083c3c6825506ce091400581b104a61d7405085670ad212b42aa888b035a077419983291c9e3bdc76d80370d223a1418f8f0707663b9c7678493017d094e1298f0b066e3a1a129c333066a3b1a122c00b0c0206c2109c2b31ced08261a683a2836f14845f241b58c161d6c31941978ad215ac07f95650c063ac20b2c67f0d023bdcac98eda82430e7c271839c82330e3c6ad40dd84561b4c3f740bd8a56147c690409b918a057407340538dae0db41868ba307e101461788670801715a42b580512aca002c2b381b51b5233e42b680dd2652026c05e82b9053a13bc7ab40518016159c2b481b51b5233e428e87870efe15b40298761058e0464028932901b90466005877f0f0e14740298761058e247c02840538ad215ac02984a320b5014e00585670ad206d46d48cf900a6037606e81192b2e191c78382b51d9d046604d82bd0179014e02985670ad206d46d4856d265202f408c84ef1efe075c1968eb082333df40eb832d1d55037673f8e4f1ce60acc27787da80a7159c0da800b19f215a42b680dd00a6565c9948f8a81bb06d42b38c1908e2002c67c84ab02ca0f6406e81191c9d03760dc80dc823355b472440538ace15a40da8da919f2048405e400b836a002c2e68053032e08242b381b702323562104c78704120f2478983c2836f083c3c6836904aa01b208cc56719f2359c18681211db5014e00586910232014a0cbc00b0eb6109a08cc00b0d22137c9a740bd9de213bc77b40518ace15a40da80511b51002e0da85670ad215b4aae800b058e02f4644405180a203fc252811909de3fec1978f7c8233402c1978f7e817b159c2b481b51b5233e412680519de213bc77b9593094a03fa005c567036a0144100800b06d602f47118d72817b159c1c08c88801706d42b3800b177a02f408c4121849a322208cc567036a33e4644824d0eee3a1a05ec1b50ace15a42b6955d1b5233e42b58c89049a094c778956509de180a005c72b0ace15a40da8da914fe29ec2b68d9319f215ac6d1855d0292002c60c83cb079235cc6b383db04460e0c38b819707ba34dc0db81210232094c091830b0a764c1c45b885d017a07da0dbc5670ad236a40cb871704460f6c2b58da302921e442ae88a1208619d43fc400b8ad6159c0da8da3029215a46d4811d0322002c88b8383062e35ca0dac1b5084e09142b48509036e4ebc20d8213182e04740a4877f040215a41e38d65262e002c0c7836b222d084e0288509036a13cc2138569036e09149d7841b0a462fdc11281490f22084c3bf82010aba4c5c1e38c0b0e2e065c33d875b07ba30149e782dd0886004401081351f0203fa1eec3dd0182204ca12441b95d630320dbd2cd16d506d628480510ad2106c0da81e706d608042b483831c4606da0dac41b0a120f2c6c484df0369106e29285690a72106c26f82c68a4b06d41e584df0a72142467e83a70a4a323229cc5390ad2047c1e58549a54e31c229cc5690a720f2c2ed8051049a3b5c17b845d169e14845a3453980a2142437485390ad61ba41d3854919ea2e3c0a490c308ba2c4a2a4c2f51e9514e62848ce5074e14961268ee08a1313840dac5690ada14247738525036a3bdcaaf95972652122c7838ecf1c9e0ad467945258ad615a4ab3959320b64cb2284c5090a3e33dc1268c868a13467c67944f98932541a27aceff04d5106ea758dba836f)) (q (ReplayFast.packedGroup 6 0x468206ec0950e96518c317860b129a0e9c146845d128631c204cc3d91a45025630583e901ba18dc31c8eff0ca2166c04c83d5012a0a7c355858d046a0bec25f418d815a323c23d890d194e12dc5f540998ca220ec1f48231078a388c22193df236e251204ac0dd0c6e194422e860b0c7217342cd85b70f7a116441d8617052e0fa41ea83b3053e0eec0c886cd06f20bdc27d83f1169e2d2417b8ae7049a087c297857528463874351870f11862304428931d106e063415f8099012a2b5c59b894904b20e1ca1844fb85ee02b45a784fb0f322f041c387968f331a9c1c4886106aa346227dc3a305190de631b845d08b2185c1bc8c8f191202b457c8229096e13ec26f8be0896f025c4dc8575022e0ce43cc43798c6e19443de83e90322117405684591dfe185c647847b096e0de464689478d4e21841c58b811cc62d921bcc6cd06d60d545d883791782329c6948bea86f31a9c4868f250a3223f428e88f506f112de32887bd07d2064432f83a30dce388c25b81fd27e225041298bd712e645144bd4945819605a2486c79b128a2f9c4868ca0928b398c1148e6d17c911ee5818adf1cc62c1a17fcacf05fe2e0a0ccc061074621848d5924d1fb6419206ec83b079e0f5c1dd86371dfe253ca2c883b07ae0f3c1dd86371dfe253c1d980dd09ce18dc33c883b07ae0f3c1dd86371dfe253c1d980dd09d218dc32883cf07760fa40c886cd10760f5c77f894f281e08b449f860b0c72166c1d9847b0c920b3c9c8836b254e2bdc63e8229033111ee31b865107d2064477f82fb89ae1b9a06ec93f0c6e1164a0789450f6e252c23d8c7105f62bfc06e8b3e928b503c328894507e2251a4a2c61712a60bec9538945159d254e4a58af7045213ec26f8c72929f19441f480c7045e4e7c0b4860104d60d7c33c8190929b1944160801d07d21edc36c81909297105c5bd8c7d0cae315a20bc2fb159e2cfc20b8af2926f0b0400e83e90ca218bc49b913a928f31c417d8acf23f62cfa4a2c37715e5250e17d8af892830804135493f98fe0bec584493996060bfc652493783220804370826a919742c48bf42b98572232c155893723fe126c90049378932127490148cb919646bc24d91b49197126424e91c88573447c69842af855e126c24c927b057246d2157c2af11964a2a349c693213d24be24c856c925b15b424e93869257228c494cf5f26de15b4196913c8b2725cc7af85930b011c963928d84924f16a41534925844a13ea487c3bb079d21669b7856d056e243c42c90ea9247106c25a491fa7da1df480749198582007407186550be7005c2f942e38dde0b8a411c7b507a90bf63ca82fd16e6208a487c493093a43ba480c10d26d91b8637186e10b69233e26f88cc902b20540e140f58d8a03d43a048cd902a04e415d48a397ae25cc4bd8f5f0127013c4888fbb10e60bfc04941c38386256a308c61103211d963b290a68577228c84f82bb22191c1637f87050321232e24e849b24e522f625a84ea912b181c174488f8c0e2012446c6e70321222e9ef82d890db00840b04861a1ca0adc8d5485da3060ab485a48598936439a42ad1ab055647f23fbc2ab056e1fda368c6d1269d0f0e0c883c307b61b9a3cbcb6316ba34a457640f58f2e03d45a982ff1bb51e5e35886ad16c60bfc6f340f5966a0bfc07a42cb8596073c0e4879690a70ee41e6483f81a6118241dc3b90112110a418c3b902d12096261816090470bf495848158e660bfc409cbfb16e62eda405c74b0eaa0642403c3a1100b1c0438481908ff30fa43fd86208f27021406a47818f021e4c33d477782fa060c0b445418a4a13bc31c42e78a820b9c3bb47ef99c63cba3f5c5e113c51f963d8867b008e038c40486b50be51f869e393da8fb7132c26080af0aa51f361358853100205a23e1c7830ef21c2a3d0c3dd2606154203fc0ef00fd15063bb82ff1a8501fe021854100fe18023cbc16102d11e46a018af88e7f18bc3d8800b0e861cfa3c6c5d70efd1e1e9fb955927d91dfe2de8f1c8eef01342ec8291006a16f441285ed05ca40823a9c30901551cfe10085b48e77173431c46af8d5e1cfa399c7330246049c566473395b20474574472f86660cdc8cd472586e6353a388d19b2536492a359d0b329964652357c33924b50abe15c82af23011a6e8ca91f30566490a34ac4f729be487a349c2ab214107162fd81c48d1b0f6c19045118a221bb2341c7210a3119fe38e81aa8ceb4b749fd9564822b055c08a465b83fa5042324c3e702a605a2323cefd261a4212310c233018e05a230dc55505060a1484e460587664b72301c5cb20fd180602c805702d117c6089869b1081176e010813a8bab1e8c1be85e928ce4afc379456d8ada174c8af8497229d174e245848d22a915b660191648ad71d2c31c456987c60d541a984e30acf02240b4455d8dbe4b4a2aad19b24920a2c83c454b887210dc30885168a8303bc14e41f387c62e441f883db0be1002e00581f285d3002c174453b801645b229cc00b2819149600586048a13002ca1f44f380164d12278c00b28b513be005875289c7002c8d944bf80165172259c00b26d512ae00589c6864b002c192447380164c3a238c00b260910be0058c52884f002c45e419d80160672184c00b0611106e00586928817002c34643f1801645e20a8c00b02a10f7e0058bc887bb) (q (ReplayFast.packedGroup 6 0x2f5c4b98f5f05220374244809312f5037615c8c8281a703d402c81e301a6038c1cb80dc81a7016407a81e3052e0f2c3da806127da4ae451a81fd01964c5c1ca80d3023a42a402581c2852f1ed403083e90e961d6c2ae80e305b24ae40c881fd06aa4c5a0f1c0f500b2018431b81e326ca163433980e3020e4ae42d280432151078e31b80f500b201840f187b9285a157498c823109be4b1440a41e380c2038c9f680d301c6018495c93ed019618dc9e690a90096070c091831503c50a3e32882c1003a0fa410ac62d0f6218bc3a581998dc20642088c783076e0d9207ac06101ea4f9414f40f580b20184160801d15a64fb43be8785008e038c32c8655101a139407a811101ba005c1b5876109be13a403090a903ba4ea417e81c282230f3c18d8df481eb01843c38ad280b3018402c81110b1a038c16c92b900ae03d43de8baf03320a3a07ac05900c204442c680e325720b6402b826b0b2e168c06580f5042a42a402581c309c2078c3638127146a0774157421585ee1ed40ccc74b05f1044602c84e900b2018407a891b279e4b8402b826b0b2e17842d183e9033242a4088806100b203d448d92e1279e015c27a419980b2018407a891b279e032c10581fd00960e7c0c440f587d2031c7b8823301ea502202cc06100b208540cc87b9052e42a417f865125c24f3c17c80570e9613d217fc0612152034c17b83cb0eb628d408e84df02721a4c3fb82ad21f50be61f482d92572015c4a042f791564fbc8b542bf80ae09aa14bc06100b2085414b8651175e4b849e78057015a0f2c27a429780c2016410a81991fb6034c05683cb0c6e070c09184df03c50666030805901c60b6495c81fd00ae0bbc135828f11560664854428f89ea2eba0ccc29700c2038c16c92b900ae09ac2cb85a300b207f41778215051e203c361831f0d4e066214bc06100b2085412cc3c5015908561f480c71ee208e497f80f585b611cc00781cb0fdd0166030805912364b849e7805704d6165c2d080f50f6e25342b593ac81eb018402c891b25c24f3c02b826b0bc2168c2cb83a501ea0f3c03092e1058200741f487e502231d2c10a40f580b2246c328806125c24f3c02b826b0bc20f7415f8bb3074a168c2cb8459051a503c361841710aa1a9c63e405980c20b0400e83e9018e4fb47b882db0f161df402380e3001e016440680f5079a0f7c0e58f1481eb03d40cf87ee81eb4d5c1ce870a81a70bfc17b82f915b502565be811d17bd01e68d5919d066243fa030c29705820074030858d046a038c03c86ab072a19cc0a99417262e06744114079852e0254030858d01c62ebc03c92ff01ea0f2c06940f5852e0254030858d01c62ebc03c92ff146a08d407a87b5262e13840c281e3024e0aea07ac58d25fe034e27080f480f3020403c804b0b560a5c030858d01c608d41f480d3078a072c2f585a10b52135c373819109c6389c32d8ee881a702b403cc29700c2163407180c705ba020412c85ab07d2116c03f94c7128209ac1fc87b50b2e168c14686c309c2156ca0d4061852e025403080d301c62ebc14b806100f2034e3dc8b910aba4c641fd83b304621d1c1ea4079852e01e497f828f01c6018404a8e6725760a4417f8111079603d41c584f701a60c52088c2ff051e28d4466838b023a136c49c950528f5034ea3580d3090d018604a829700f24bfc03087b9275a044411883cb262e203c26f870703c61ac43a04111812a0a5c3dc93ad119d01860718baf00c20e8c27b4079852e16ac03c811107f71ee498c83970c460fc2088c1110102012c03c85ab052e02541f480e3175e0fec05683c5079607749b385eb16da1a1c41f87bf07fa136c0c883511c8a078c279892887f7044414b809501c62ebc14780790b560b741fd8487051a0bfc49c91bb015a0f141e581dd26ce203c5b6838b023e2542243c3f70ad10fee11d856907f904461f482c1003a02040638297047201e4a1680e305ba505c131811106f302943e64111852e08e403c80c7285a038c16e8569201e1ed414683fd08ba02440888b8317822e1c5c08cad16c904466478c891f1e2f7a03cc5ab052e02541f48079022207f41698baf06f21ee4402931686f30bbc056880f051e0f142f586a70b521a1c18f819885df1ed45e2411185de01e40408111052d01e6177807901020a5c1f480c704720b74a7c816901c60f64a6384d502c10bbe2d58091052e02541f482cf05a22ebc1bc82ef001e25041fc83fb0f6a1efc1468487101e24e417f8f8f14690bbe31582ef090d0de616785ab052e0fa411c848706f21ee4a63894086f30fa414b82cf04720de4243c3c5039617ac0b485a123410de614b80951b020fa4167807f08aa189c1d1900f0f6a0a341fe823907b2531c1ea826b07660ee42cb85a302d21b0c0b084c10fb624aa17ac55b0aae128496a42bf927e0bd417b8b40852f0a5c14fd4590f210a5e22e946284b30b0400e81cb014a1fe20a8c7af07e1037632c8918812b0fa4305883b012a1d543a5875f0eb603741e383cb26ce110c28c80110032008449b84ff1e0a4bf4023819127be25043f58b9126ca1b941fe8135090e22f206ec0950eaa1d2c41d80dd04b218bc160801d0c160fa432881910dc225341cf828d02a24a8c2a484e7281d05461f4939f0466054212cc3e91e0a2b4c2cb8047018e08cc31082dd0c92) (ReplayFast.packedGroup 6 0x95c5e7483798e20e0c5be4831986633e45898ce506030c0420448239aee35e43528d6c902b2c5c1808ce6901f463491682bd21a1201600590fd22660af485141198232352c1be8d7e8ff31ef499e47f7a45e463419c912686eb4be41ba47ef87060e045c047e186ca334c40047db8fb60e141c08c8c8fb731c41c48d768f9b123c497926e8d07006413444a98a3612a4341479999363ce46394797821e05a21bacbad06ea2e920d1c1a300c11e463db870a8f0f323c62c8c69109a32321dec3bd0dd91d9662f8ca9194e213463547298a5635e238dd387125a4e742b6470f8ade1c3a279c10d09e51c3e719852b0a5a307a37cd461173a0e0c67746f798622dd46218c37163230f2377c7b711491b467d08d1c8d9f138461b46af822e1aba2f6cb25063909e62f694330d9d093e1278279231509be3288dd2849f09bc12746cd876e0c7a361c60104d1108e67e8cf9171e108c67a46558caa343a360c65519f11ac61db8426803b068400e46ab99a2095c65e46a3871a0dd45c542078e3a064200ec2070dda067c00e469399f22fa46724669a5ea2fd21bbcc3116ea0ddc6164667a9fe120c023465984aa099c100c30f0401065e2d085a90dce065a32ad53d19e5023e101808f1001047e08f8c888ad31c9c2b4462b80423be2311c339249118866b68be91b31184e296852b17d9141e2838da91b32149c60c45cb97be164e2968c828b03059ca74439187223f8a2bac40b0d8115ae5be8c8d1912541464245698a32146c250936c87a3484c90b921b240e48641e8918a8abb436c2a4d19b056247e2239d1d7243a462c239921289f74d5463844f7a31a48bc197920889eb0f940b444bf9f8a358a25bc00b21a2463415891f088e701042ec847282c30d3c0b0447384ea1dfa1dac00b0769105e6548be918fd0ee66448be918e10bee0058e551ece0af476942f785ee0f9c06e83b905f50bde1f382a30956184c17b43b5876a48b21fdd16905450c96a9c832487bf18b4317871b03310f763a5912a876b002c65d43b180160ec2192c00b1e4e52f472a431b8b7a16e491642ff807e43f217ecd99013a35b213ec5c504f9012e184804a85df1b84a0342e781124ed2172c40b124508361188e2283ff07fc10681888577196ca0442b983ae026215bc7a30df10ab63d2879b1bc90aae2e385cb1986473a14fc97b1ebe50645eb41c38bca06c2071c8310955037630982b8808f1c9c334401d8a4a1ca200bc7b10cf5002e005804703861ec433d864d01c60a7c00a864b002e179427484df26823f3c00e87410eca4aec73382bb093a0a441da40478386002c14f8015003a116406e87b7114a19ec023864b10120aac58582690b1a34648a484df076a0ab43488b91056e08c43839316855b007414f81c30f6e002c00a88a50cf6192c15582691a32137c1da8b0b0b1a1e2c22c84530f021c2c0c684d506d60fdc15686b10e8239140e581610a710aae0078019054a199a06ec01d053e070c00580e3175e1f82005c1c3001618b400e829f16160f1c151862f079602b406e874b0eb61ef41f1801505561b6433b81908557007458583c7054645dc1f1801501c62ccc0c882fd0d5a1b841fb83b509c20bba005c2ab0b9a007414f8b0b0016070c1f186390cee225215bc2ad056e0b945ed8c4f16ee025c7c742b795e60dc456742ad855a0b945ed8c4f12662dda156d415159d0aae15b81c3003a0a7c585800b031a3bfc13386e90cbe346417382ad0b02236443c914922ee1ac415585bb08190b9e00e829f1616002c0c68eff04ce34640e184d50cee1ba43de83e30cbe02b472281d1078a075c192931712e62f5c2c088d910f2223c31c859b1ebe137c173911312210ade0e1800b09aa007414f8b0b08b2063477f82670b1a1ba432f94b52966182c789939b0546004401085b70b360f1409a8d19204e137c2c9936d0ab62162049c01910d9002e0e1801d053e2c2c1f1809300164d3a049c1c3003a0a7c58587bd01264c5c118823508b2185c14682b685fb45dc15686ef05910ade0568b33128e323a049c1c3003a0a7c58587bd16660f8c15b839505fa3c4c31c852506aa0d4468c82ff053e3f6c04983158d0a3d7a17ec01d053e2c2c15b839507ee038c0e187bd16660f8c2db859905fa024c06e82ffa2ee1a9c8a44093803a0a7c0e18b0b01c61ef41f18fcf1fb602b472283c5084e024a17ec83b2a560ae417dc16905ef0d5c0c842b7803a0a7c58581c30f7a3bfc1f183a3056e18e42d482fb0a490ade07181c3003a0a7c58587bd1dfe099c68c83a307ee114c59983e30b32166c26b817f09c21b9caa58191057245dc055c0ad03960c2429c800f01550aae46582ab056e431215cc3bb05450abe20d936c855b217415582b7218d061e0c3818503bd0a7e22e81c2852f1edc45641e383fe084407841c3803a283400e86f6831b1ee42ae40f580420352069c60104c9032e11781de80c303bc076816880b3450423f401d80c20fa402c80f501a6194422c87bd175e4b849f293cf0c2e0a3c12a81fd2632388c1aa834d0da2149431c85b7019645dc06e9067003a122445140dd849a21741489029055a412200ec2c1003a419c42d83d526060632065c0f501a619445d7806127ca3f3c9e780cb00b20a3c1f487bd25c207f471183550a4a18e402585b726320954368834d0127)))) (q (q (ReplayFast.packedGroup 6 0x1fe41eb44fd960e2c2456f8aff15fa13f4580488f9692025c60c47818e1e512c6da441798661b8c20b477faa1e4ff4951476d8ff2036a392c7810eed1b86790867a8d7b487c909918b062e433a11bc23720b90e16392836d070a357a2dac6e127f9110667e8b1319ea33942208cf28b07510c2c14567810a159a2a8d29119f914be4c8899281c754ac0714473861250121efc107084d0f76023808d25a90d266388c8d16fa133c26d8c851fc6320a06dc45901b50b0e6168c43185e30dc61d83491871036e161800b07be117406d871b041604dc1bb824f1c0d036e3db892d262e08c4297800b08ba093c6168c3d16ea2bbc5ec81470abe047469480db132e310a161c3df07ba0d8c3db86df0e161a4409b820b258207ec7cb888f08ba005416186a30b9a20242da896d1dfd0b0e3db86df0e161a441f3855908ba005433d88650c96193c2f989810d7a160437b89531bba229c1d885510eda0b0c34d43dd8cbe0f741ba847287bb25642c083df0f6e4c5c118877f130a0f8c22e80ad07ba1b8c86d833521550f7633b85cd07ba0ba24acc3df0dd216044d98375243a484c836895923ad26ce1ef87b70b02117433d85f30c9e4c5c118877f136626123bfc5810cbe1dfc13c49c38e8e0ba24decc5916fa32246478147179a4c922f9c45d002a192c32685f28dc72f7c04b8af88a5f002c4c242e5899a0b94a3843df937a36244de881313861ef498b823107c626f422e80150cee114c2978b2f0dc60f7c00585811365270e4de8d890f7a26f4a878b2f0a5d27060058c32937f093c32f921320da475c90e90cf005e45ca13cd21323ae48748c581750bb209e246dc8db1fc9215683690cf10aa47ba4dec77f049e30ca3bfc65f001611ca20bc41721c1148696b8410811f082c0474417a05a437c01a90bd0bb243843bf90de8587105c2908b01058631da4ddc71f079926de93291e504fe421a4d9cc8115f232245ef94c5191d25868a3896107122f024d7c7a5067526b66b98cab1b6526ae61b8c9d18e6325c1618afc935330c45f48c3c92b731cc04e8c968fdf08a410f8acc8a5f256c3f741b78a5e06da02dc20500b518ee2b9863b01cf039ca2480b91891164e5f08c73192e164c04e48dba352236a4d3cc8918e22f7c6438523013902a618480a8934b0d8c1ba49a3a10e0ce481c49a1883611fa430c65110c106ae00d81aa933f33ec3f98cf0933b304c04b8b429337080436144c5898a24024cccc5b06da31ca4cbc3c7185d265635688d0932731041b98c2c80db1ea4036499187120dbc66a482b99e23bf49e8852689e713cc0b445918b223d44415498f88ba02b24c6c063169106ae00c81ab0c01262e83b904b057a40aa4c4d4471ae91fce03182210fe525662ec87308fdf1fbc5c2837316f11fbe1c589588edb1fbc63c45f5839218021ffc5f50eda0ffa4c3c6451241204e409838707122e72195c32b231126164c2838706de2e2a4c2cb7506e230b24c1c0c72a5526063cb832292ab2554683497fa38e322a4adc3870712256a4bdc4ad0ab525e660083f515ba378a319c5a90c6525de6388409191125d63cf833a92e746bc93a832f249d25be093812316d525b63a78743033121b66b6886d1b3125ae0ea81cd02d10c4e3d1831292d311744be802d27ad259e0e881cb02d125962cb93b092c70c8c4f384268f2f042c3cb47cd88ba18da38dcad325822c2a0cac195027515b638d856d09361f32243c48727ad06f662d8c97193206f45f04961a28e2df24afc00b050a28ca21ac60d08691446893848b225913ce28884f292bb4fec96e4937a25224dc91a44f595c61a44087c10f021613d418f483b8e5e20ea4adc36f175125661c3837118c5255e89292210662481a05fc0bf23dd25561c383811719254e1d98f8a902731041c58b748e671ccc18288128503002c140495190e2298a140c28117fd253e3d7870a929b13946c4494b870e0e045d64741a3161d0489242078f6a081a4a4c3e3128f00b4405461193ce102a306c60d0c2125161f1802d0d19250e01693ed12f900de01b803f0076428a49fcdb11b7234a460d472f8e5e43f419a913492730a847c549378672463a0bbc1770b7e3b8a499cbf30906008a311c623232d24be9c78b2688e311c48db824485db002c176492d8f721b7c447490d80162432495cc33070e2e3a1f8c3f10739188e31191308d470f9c36f852480471abc011419987ce06621bbc6a306ed233602088cc9253116c56946a38d46331c1bd8b8c855306449eb82a8924733f45c78ce50c8e33e248dcc370bd2344a48cc08d1f1524365898c33060a33ea1bac3751e1d2386192880a8c67166c31948cf901a0b7201bd0d1006e449a466c03b2155232e60d85e9183922f66ce8c830bd2366a456c597250d229667d8c330bd233f2451d131232e0cb4906489580164f9a447c397165d1d0619692068e231d04388469b80161a6a2eac6d70ba905ce2498172833b08b40ce486f80163302436c00b17d1084e2e2821290c3545c437485d80164f0205fc03b017d17d600585f48d9b002c9d046998d321b32156c7a3055910ee21d801490b30ecc2cd8599141e0a9a100c255040119b63ce866c89c70f8c27148558bfa26a2293c7a327a513f629384fc907f08ac470483ba24a462c19c9220856343f488d82b1214500b6005802c84af) (ReplayFast.packedGroup 6 0x77c02d88b4832f0e8c26b81870dce0072071c2670d860d5400e40b59be24d3c1fb83e31dfe0dac1ea81b71a32038c1ca80db016a065a06dc617080a036c4ec800b26f1065e02383512605038e1ea83a309ae05fc27e819701c506de13386c306aa0ef206dc1b7080a002c06d411586d6147408a897107ae0f3c1d3839f03b613843d0835106aa34644ec83258016008a08ac3e3022a17342568574822b0f8c77f8df107ee0f0c89f8115078a0bd208ac3d5111607340ed91b70c0229ac022896b04d61fac2d28191064a04521e1c3f707c63bfc1b589db078a0bd42ad85570c12023481b808b0996011c98183510785276e28e8eff1be20f54a1581cd03b61b0c68c89d900160ac43578427271626024eccc3d188254dc62147e78fce2da24ebd05321320cbc83e49d58abe158c2b28dc2913f176c21c447b88f62c2227ec4e109ae156c3338405113e13f2467c6511af904ee021813a901f13842b8c4e90d8906de2028571036d1e4e26f83a681c3215484b82830522038485a4625a476124492245b5850a0a44818450b859e1e4a20bc4170cfe047a20bc4170b6a18945ac92690a1649fa158c00b05611cfe005880e8d6318b439f46078876233a281c7790d610c96303850281a315bc068420787c6081a17dc32505f51bbe2d386ee85a7183c1694721802a117454143e5802a11744ef4379845e0de21e1c3e5078512a639084a880ff3a2403f41f38f7207ca210c40308411cfe123873e8d631e143584569835215a2370c6e11ad92486897833124151c6e3218d3c8e2f414c82c849720a111ae008846a805704cc096802a8cff105c38b871b0cfd1fbe65b8cf919f619143f7892093a726fc8ef47ef844a1fba4e8cd0f199a448468949cfa7e60232169c2d32a55273614992408b6b16d49a3431386262eda4e5c7970639271e19c904a8f9f4a643e749c585e6077a4dfd111067245ba24ad23b225e125492246859082168c72d45c98b921a148da85bb236126de1f2831c9367447c8cd41a387ca068a4d0c3f90f8106ae0d58268932f2bcc57a884d161106de5678b0916062b7c58091bb023a06dc3cf8e0e84e309c418f461b9a320d3407245ed8c36473476e905884db09b429d82d50bd90396072802293270d3468c49178b4a0b5a2b8c9171326422c5ff90528137026c2b8499381c242cc878895f21cd26461708da6931f0f9c1ce448da44e48bc2469228930b4f34777929892eb40f4247904c862b0d3413641039a462d54081810500c10a7e18a829e92db2ffc9114959a3362ffc917491790aa2182453cd3f1be517d612a8265061e17d4961489fa0ce43ca430d19517fe48a242ad19524820a2c839483990665022376c0871df10f061a7835107821bb40b447cf84ca374c02b844e81a30ab43cf87a91bcd033606680d08f3302542b5477f89c20e9a3b6c6d51c950496092839e8c5711fc9b6862b22811d4e322864318911d2632289168e4b05ec0b44697803e171c8f445db8022176a281c7490d2e140a370cd730a3e35c21e0c1690782260232dc71d28d1172634285c90b7e49e220bc65b082e1b8238dc28b0b691c5e9a3865b0516189237ac01b1cb5106e20d93708cff41a433f46e1a2ce46d233fd26d091a49e232dd1c922b246ba312d28924e2124494145b58f9e4224246908c8a9b4b3c6a345218bd219ba27ccbbd21ba3562279c1a10a2912ce6cc8d9b1ada0c1c5a1442f992e10246394417892e122c8e1438588fe279c4d043139b3a22f46cd8b4319060c4c6ca410f821e0c8217ecd33168635546ce8d9b1072320a177cd6b16762eb46bc806312e907fe13081fe84f3057c37284cb09e620a2127cd731a6e2d2437a8d9283ff054c0ce937282e71484312411984ce080438f8118829f165c2d085a311c60bba08cc255061e099c13280d30402006400d867e81b71b8c86a405381b613a406d841708ba005408c83cb00a618bc31685b525460464029862d082e0f2c06d822d08ba197c0a7812b025e04c413d817d02e61d4c25985a52a562c2c164827882e70fa45858f48829f036c20b9373029e117400a811900a618bc31685b50cb60f2418e83cb0e361d02029c41702320f2c06d877f01b6105c08c805303ae04bc095845d002a1f9411681c90792197c3928f4902fa1694255921f10aa484a0a0cce5081233e2029c45d002a04643f284170796036c11688d30cb607fc82e889f00a6077c9a6851d0a9a153c2a3842f02820e149bf8d528283350417e405388ba036c20b937303fe08b4469865b113e417408c83cb0f6209ec1e486e11f4205046388c8515f2321c6348c59044e1c5c029411981b604643fc87da8233036c08c8417026204bc095845d1b9a1fe44308b0b137d046608c80db082e08b482e876d2545046606d84e10232058c362911f136e497c8a591e5210e13e49314119882e076c127876d02e6036c20b81ff045a234c32d889f20ba11742708df11c6a240438d8bf3023105ce06d81ff082e08b4469865b113e093c3b681ad02c6117438d8df1243a484c89284e10b7a05cc4809218849f1db406d877f0eda036c20b81db0cb6036c22e824f0e36256208cc1190f31105e3b68417114e036c22e801512da18bc31685b5254525b63b684170efe036a20bc98f049e105a4accc710812139c644441788ba197c20b48a781b6)) (q (ReplayFast.packedGroup 6 0x138403580af0b0203b4119800b09ce135c1ec928f20ba4a8c07a84f50e8103d6499842e815f139c07a806b02fe02bc1f1823306120e5422e80ed09c2531c26b8455043e062c68c40f589ce01ac0bf80af07c601841198309072a1174076818509c2531c26b845501ea062e3f582db1e22138a07ac00b03160f8c0488d1901ea06ac2a98eb90a0a06a43da8bf3230a0efa0d5c3e320aa073434f86c50b960f1c0d540f5992e326c5f085cb0f4a4bd2057c45d00d603b40bf818501221384273825b00c203d4048836b015e00b44be88532571073682a8559207903d6035817f030a024412d80610466135c27380ed09c203d40e6855281eb0e7c00580f50ab221b481e8507039b06a41e640f580160dac1929055069a346421740af83160f3414781a90a0d023667c8cc912763392035c4e909ce135c07a8931046603c406185810312031c79784e102c6035c0578d8105ea0924a9582a1011a16842cc85a90d8e12a42a985071866254c03540af926208cc0c480f10192030c79784e108ba18dc27f8ef902864dc40e680af0fb6269a17acf8b186503d611980f1018e03d4a9585a90b3203140618ef329660a840c284e102c6035c3638d1909ae0f4c4a982f481eb061411980f1018e0314270845d09ae0f4c0058f8b25c622b407a905504d2346464143d3846603c406380c509c20f7461983d31a32012413443dd846613841ca82091a32087a1e9c1cd073e30cc4c9802285570aac998428f99fa2b74147421f987a30dc5ec8c41187214bc10f8994878726ec3b040498b2e01221dfd34b0c221b1c3a285970cba223207ac4e108ba03d2044c089077e249c4c042f58b920bd21dec5c10c524b5c9684313843e261a035c9d700d625ca17acf5f00d62f5a177cf3d284d09f613e91990b72465a151cdb30a4e364a129d4ff26ce0a9c391851284130f8c79792ff01a5073622e89fc835736c46448db31ab2368c6b3830d0ba9038e3e583ec8117138426f808b094a136c26583a7022e00741b58015175e173c42282091a3215aa045c08b09be1dfa045c01d0f7a022c2ca84df09c2132c22c8baf275a19341fb83cb078e0f8c1b581ab01c5022e3de801d10ba022c05683c51f9e12d406dd2dd0045022e00e84df09c2132c2298459175e192c3de93ad10ba022c23184a1084607341e289190cea4fec20280da839b0a8c7c5408b87462ebc32587bd275a0f8c25a81cd078a0bd42ab86fb01160f74043834f07ee05a20e6c3a306821ef49d6901f10ba0f8c32f848907aa08c40e6899b1a32094a15fc2fb09550a6e3558c3c851f0a3c6758f0917f90a3e04e866884e308a431d417582ea46342df922a84bf3f5c8cb42538b921fdc4e9825311aa2364956887904be180c8c7425393a64b2c31140f58b9a03d2127d035138e41e2121cccf1f7506f66b687291ae506de4db868c833327445c941158a96145200ec01d0e0e00742748114830f125c245923e822b00740c3811509be1394380819915a60ee41ce87af032e34641a6874b01ca04e40e481cf08e2266a0ccc7af072e065c1e58139033206dc4a39379037a2eda0dbc3c7079604e40cb8d1901ca0fdc136419989de154c27f8461005a11241388022830f18dc08ac01d002a19dc0cb8187032e116400e84d509be04520cbc3e3131d04563808df10cee1edc374836b032204541e787a10e4e11fc0cb86210cfe25da0cbc00b0dee105c40a41158f6e1c0433b81911dfe0e5c08a83971dfe0dac1338d191379061e316862f0db2202a08ad16922e24f3c15f82d881eb13fc36340e39a321e62060cccd1a2634544268cda817302e40608b1481ab0c8c07a8b2880fb01f406a40db9242491205ac7132791016e14d8d10803b00740568e4509ba016c31b88ad09fe0f2c569935109ce138426b818508c24db4706898504d234646418bf30b9a1b1a02dc01d09ba3914056809108b2114c33c867700b63f3c0e581d703a2096c1d384e109ae05fc1578539073e0a3c6f8934f06d615b405a800b0046264c64140b599ce4a9c687405b803a19dc33c80ad1c8a0f8c1e583c503ae109c6f8934f0089007602d80b515a600741b580db09ce13840c292e30eb6415425940db874e02d600e805b078e1d6c97180b509ce13841ca818508c2526c121905505f902d602d84ff003a1d2c3ad92e3079602d426d8451099e04e4315856d062502d602d84ff003a0f1c3ad83f707960f8c30b84612936090c05a880b089a26043f7802303c2094c3718d7d1a3102d612183a306d60d441aa86e51a321abc2b5405b803a00543d886770c5a18bc02d874b03320e7a02dc01d0c5e18b433b87b1002a0f8c3ad83c70e9606641d1853b030a0116011800b01ca30ca00ec63706d6116422986790cee045400e8045227e016c1e7819f030e0e9a02dc3d327f6016c27d40459dfe37c41b58b0b07ae1a4c4bb82fb1a320954071824f045a4a9c177401d822a3bfc6f8836b002a0f8c1fb934f008a44fc05a83c5032e222c1a68355236e00740ef816910b64a7c06d90671866002c2a481e081b7036c005824d1365036e36080e1162502d66f8934f0c2e0f549fd840500b611ec06d90f309c2419a02dc40510aa03840058b21164654dc58e40459be204541fb83e31dfe0dac00a80b5078a038c68c8197072a011408b83df265e15aa022c04517aa) (q (ReplayFast.packedGroup 6 0xfa406382d104d64f1438f815101de01ac0cb84eb0eaa09e229cc6370c160a94303806b08d606d4a1583c70c1625f429c46078c6e181c1e4942a8c0f18dc30383c92789181e1178f288b93031c303452985321bc2242c23907c6346497f8f2f0d85074eaa285010b524e9c24281d302190b6e1c5837e838b1724887913505064112039c0731ca207142fd82bd05c214a416d45c9938244d2277c28b009e00cc2779297158e2d642e4822110361e8c75191bc8d1b0c9c2e54675965a3acc227878325d519a610281fd03bd069e25781a68cbb002c35990d5057a490a32ac3490da118ee423846088ff021415043db80d60e9a14fc29f09be136c0a1858100d60bae1dc800b0df2381a14fc4df00d612240cb83a307ce1d543a5845d01ae11541d383f7078e4bfc4cd8b671a3213ec013829e832f137c175806b032e122422e80d7074e0fdc1e383cb01da13fc15c94c713020f6c68c829e87b701ac1d387eb1292008a175c4cb0b020f6c1e383c909be01ac175800b16ea30c45fb8c41083230e2175c4df0ebe0f6c1e3806b1b1220ec17584a523460f421edd3c5028601ac05783a5857220ea13ac06b06aa1fac23f83a5298e4bfa087c3db021d05de01c827502ed18ae08e94fa8c4b0894a5146118eba253a049c0930acd11fe3c1877b040211fa301c4cf183102a6035818302fa02a22eac8271fca3a54a9188931c49173e2e6902f19da1c1470b45cba422002c8d29259050a2ffc92845c98b7e0a2c46d44738b7e0a2c02784ee82e7170c0b941819fb6075c0c0817b08e516e64b48b0a8b2f1ed43d88ad28b2718dc2bcc45d003915ae0c882e9289e200a293c5811c8113d64068a5e835706ac4cc434988b20d22266c0150026006c72288b4891b27147228322877f17ac1df434989ce13944b083cb12520e9c2c0834887bb2edc6cd8d8d1b3a2d0c3f98c82878336244ab43bf85ce077a10fc21f02d10eae70a937b0e321d821c6cd1f08250c4e24681870c4902fe90f90cf017e484a177c7c30ec10b8601c954709e90b0e01c803320550a868b882d30321090ea98943d1ced07ae3de93ac821f0f0408741938b36165c37a8840826b4c04a7f948c81171174045413383e24d7a08ac0630a0904261c68300820b0c0c1c683f482071ea49ec852680db18249bb4027826601ac082806d0212009c41484d5074501b6035823901e2117409a88330796092417740278472041407880c301924bfc797856b0ade090c08b845d021204540138103078e01b4150800b08be0c4a081c56f08ba064c03684230c6e002c921402783d6009c08183be83d704240138239020a03c406480c325fe3cbc121845d072e04541ee810307960f14161863712710416035856b0486045c1b5809103ae37ec09c8105021213341e9856f00d6117417a81eb170a2d941d594e5170e04fc5bf41eb844a0b84a81857917c607ac46b44cd899a20a41d1456b88b632221dfc06b08b613aa17ac2f50f5245f217acca50f46329a121c06b1e1904b62528f22820701ac099823907c604b4419810301e104ce17a8593077e04cc021823907c624c497f8011001e01ac06b84ab1de634646c08c3300161cfc4a98139091215ac1214593877e0f8c0218f2f047224c445792ff08b6010c2bacf8b08ba0bb4298456b80d64b121dfc45d026618dc03581390022010c97f94b307c63cbc11c8931115e004c22e87b5078e1d6c3a592e312c6266c68c8ef927ba116c0218489022e117406b83bf00d90bd61ee813388ba0f2c31b804302660f2c2b582f525fe117436282ed223e155217ac04307c608e41e2843105e915ae02183e304720e5c1e28209086215667c585579a3230ca2a4c31d063e00844934539a736008a298c06b08ba33f467d8b8f186620ac67c4515929620da289c9a51b1101b661f8c3b17b201b461e4505870e534a178c2f10db623cca58422b845635cc1118bbc845708ac85f44fd88ba2be227dc19106a214ea27ac039252d13be019890a896f09243fd82a7054a169427844b3a41a41ac1459188895345a4221447f86aa099a23dd0ab20560a2c86b44718c021faa218c93101e2031c255442392fe30ca20bc4df20aa164a189c45d19122f7c62383131915101e06288b08207075c081406780ce4adc41343dd80d60f4e26f8138877f002c25b8d450487090c08d43bd80d60ae21b7c4070f8d0aee06e834703210aa61a782a882bf4cbc0af82a9811205a2147cdbb0c3e36da12dc7850b564fb210fc4c1120101562dc805483c718348d3406b80d6096c10f81d703c5096e147821f0122096a147c1e3043d08ce0e48724843f13a410f40bd8caa02f467c421f80d6087c0eb828f043f08cc10f806b03120aec29885811391087e0c2821e851f01ac095812f027a20e210fc21f01da01ac0bf8966843f135c22d845d00d63cbc065828f0a3a3c54063836b04664b8c10f8395079608241548d191f16276210fc06b08ba3c541b780c709c2087a1b7cf2f12e2032a154c0c3054a0b4c2d085a90dce0aa2192c76b0de50b6e2e28cc51ca10a3e3ab89a0843f25f44998620839b48a4938866524e506ae1c0836f1a9506a6039843081eb17f41de40af88ba250a035c4e9015e03d403584e10b020f64619814300164a3c0c5c6c5107503d605784e10b0203d46208c3109ce30f42e5881881eb) (ReplayFast.packedGroup 6 0xaa435741998472031c078806b06a60d34130826306120de40a2800b0d5d020611c80c701e201ac48f900f01021df49eb82550332505c13183790b0218aa0ccc3fd0332172e005883a892b11740a180c704720254078423d818e08e422e80f10dee02540a141c5892a1b642e9912c80f301e411e81c5065a172a11ec32f047908765fb821d04362c4237cc56722e11b6624a848f093648fa0e9cb8f19fa267c589417782ee074a2a9c1770aa51b260bb86c88d5705dc35546c382ee48120cac1770329024e0bb8092815305dc054456782ee159a2b5c1770ad50a860bb82a089f705dc27d42a982ee0aa2087c177021d10c60bb8430846705dc119408982ee02221c2c1770709070e0bb81c28d6305dc4e5468582ee1b0a10ac1770429106e0bb841a87bf05dc1ef465982ee270a172c17705c913160bb84c48c5f05dc4cd42af82ee0aba316c177130118360bb87968c0305dc4b545dd82ee24022e4c17712cd15060bb860c886b05dc21a453b82ee202a165c17705950de60bb837880c305dc030452582ee1dda284c1771281034e0bb80d289df05dc35844ab82ee180207fc17701fd0ba60bb82e8890f05dc29d442782ee1492205c1770a11101e0bb84aa87e705dc213430982ee0c22176c17708150ace0bb88ae821b05dc08641b182ee06c20c8c177032105a60bb816884eb2b9c60e8c11135e306210fc177043d09be19a81c4843343f48949131206a0f9c27741bb986243d461e40f5975a018c6384095879601fc056806b013202544518177012a0f2c056806b01320f641e383f70f6a1cac03f959525fa0c74213834f09fe0d1c92391f510de44c492480f5245502561e580ad00d602641ec94c700fe06ec34292fd1a3216a427f8c33012a0aca0ddc177079602b40358099298e0f1c3da807f00461d1c0dd83970d721ad44a085c91a3254946238c3318d2025414c911a83771d1c1e580ad00d60264a638c4b01220f1c3da826f114a116c13a8b7d18d202546468c890432063c0dd931f1df909d60bb806b00fe34641268275040243f40c8826910861bd2137c07f17be232c5fb824d232d081e1128219183107ce27387c082f3137c609407f80fe002c14e407f82f207cc569806b00fe1ba41d341f382f201fc37482ed03e60e8c10380c7005a121c2ee420782f224320f9c17900d624320bcc9c10b0205e43de82ed0ca2117413741738bf605ca0bcc45d11290386328931903e6524a03fc00b19fa0384103806b138201fc27284df07e604e42ad81791832304c38781230cb105e62ad811d0cb238cc387817887e701ac22e82ed177e2f0c5b58bbd06062eb497f86f5012226e203fc1771a320bb4063845d001608bc78a802d0bba33ec03f80a3060633943dc90ad021e138c37f80e4840f0bb40058b13112a30cc67f890d03d616343dc8b8f00c6081c5fb82310b264c5a103c00b0b1a2e3c22c8cf91c3a230c46087fd263a24ac1f940e182ee0bb421d800b005a101c22e87b10cf618b43178b13112a30cc67e86d90a8211641e58207015a02c40704407805a1be448681770f5e0bb400593d719f630cc1818ce5079608e497f942d080e096c4a046f9801633f2176c2ed08ba002c7c646f7a23e1b140e246f5835a04744b78bb68caf195c6a446f182ee183c4e143ab8ec21c741d546e7a6b241022e7c1770b9d1b6e1cf80ab074516fe0c2812c880b2634644424389b6101201cc0390b8a090a192c3250e7116e64ce8cf287d348a42e1924287cf17142df924687c719447fc430f976e049c5b242fba02622820bbc3e902ed09e613c8ae50fcd05de76981771d1e0bec7b69023065a3d1217dced302ee0ce474741779da635a417d81770b723d241f383e32a7d05de1878f611ad2395437481768b7316e47a290230b723d148048e8f066e3db22dcc3271da50fa6187825507d20f8c2dc46d18b7a515a364c5cd10120ba2360c3cb15a513f627e8b048bbb00b49f682ec84ef013c2ee82772ae11ace04584608d5712840e94067809e019a32cd161052240fa2a9c35301a5142e26f855285bf1e8c16f43258ec60c92159d0fd22662014159850a849315ec0ee82488a1737a488d44f5869a2b8a23fc6910eba1b22124c75d12f501ce2e280728423084423f41819ad20602111c24909e90416111810488e31e3c23841e38422078a262c1fb09890aee3d982ba80af015c28545038f12140a303cf3b02bf11740af4379848e0de22b4d30b12f114e64708f8a80ff03b403f41f3849207ca136cded04d9012e6b4804a829f169c0a744c584161312275cb7500d62bba15dc71d167909be00e867a8157514c2758baf04de346411a84eb0ff205fc5d7864f2a1e1ef49d683e308ba0aec61980ab1f1513ae2bc87f8882f1b8c6194377a38a196213cc2190436087456a41b580d60e720afc45b0a7206d497f815f001600b431b83e900d609e400c941708861c7c40383770b02381a13cc6370a72031c0af802d05ba002c13c829d8b0230ca13cc539005a0fa43f5880a836b14e4063815f005a0b7431b8607036a03bc20388ad04f1057e31b815f0a723cbc97f8607036a01ac3af829f26f218820afc6370a72031c1f48607036a01ac9e280ef09fe101c45683d9053a09e44e793d71a321e2c0cb815f129e13541b585690aa60f1c20b415f89d6057c190802284f3))))) (q (q (q (ReplayFast.packedGroup 6 0x36cc63084d7177905562af811725b6000434f81e90ed205545de8c6109aa36ca171c5cd0e9e19e431840118002158c2af882d081e0b8c9c687d100220bec22888291b450bee21c859908fd0b8e000882d151e103c0b8801105c61a449b88e1505f61dcc2b281e903ea1da42af84d509ae133c6e48bc7126a0c4217dc001105a1a44547840f02e2004417193710dca041c08b81f50ed2157c224845109ae135420586c50f6a26b403f8bbd05f61aba171c5610ac6157ca7f82e308a20e32207c4b1000105c6547817124ee0f242b8438d9052377a171c0010aca15842b1855f087a37146e084d1289d0016002841e843f06e429a88bb10ee103a0ecc4cf25b615942b184511b1d071e00f8fb11f8e1074440888923b23edc3e288d50bae38840e38e8b1f99071e00085cd0c121c3c31a412d883a1bdc71b41018d12040423a40ef8ac2157c24c803f0b863dea041c2891c71007e03f8e5680030b8c36c8001003e020c0778e651f82126c0328e9e81df020c00f800105c61b6424b871f00ca39d2041c0ef003e00040418035071a0194000808301de00d436c84a10afe1b6475a81d91d81020e00f800105c615fc36c85610abe39947e68fc10e6a47047db812d116e14dc0d6808323c104b63e280ef0dee3ec2077ce2100021b6407784971c6103be0008e310afe1b64077803f03b238f2077c01f01de019403f8e9081df1b642e3800105c615fc73e8e75092e14cc45d842c803f11dc264806b00020b8c2bf801f1cca3f347e08e9f008603bc0e3812d1f79071e36c87350ac2157c8f1889d117214dc0d68098825b01ac09640ef8002132400f82e31cca3a7c07680ef0912065200fc06b05c61b640e3801f092e124438f8e751ffa010c0eb893c803f00d436c81d91fba1bdc972801e83b3171c0ec41c78afe3b042bf82e31cfa3da400586d92022125c02180ed01de01ac2b085630b3a401449e84a5038e087c686847d1a15167696386d88943181c2508654899311dc22e80010afe1b642ce8fcd1f82126c7a78fc70ac6157c3328291194a32642648c9e8cab15fc7f346078dee4b94968459d80621b6408b871f0b8e15fc20988710f8a1bdc7f384a18db2171c2098877117614cc7ee447780fe384a1c6c6d90b8e0b8c2bf8e7d1cea07661c685328003000423b80a91d3e1b6419c8ee4800311dc00080a98086076425780a91105000623b86d90caa47dc30386d90caa47dc2bd800109421aac75744a1893a4b44365859d10e1000636c865523ee15ec2e38001093a4b4495e8871094216763e2859c8003380c75480010ded181e2bd857f0db23a947ec8fe7093a1b2c3038fd48cab00d401f8e0288ef0b8c73284771c8e0b8c01f86d9093a39ac32a8e788d9715842af84a10a02373a303d59d23b511de1718e4d05c61b6410783351cbd0c462b2855f13aa11dc6df42e38afe0b8c7e68fb11f8e38841888f4e85c71b2c30386d90b8e00ec2bf85630e0a3f9c71e865505c6127424b8fa71d82083c80847058b8e1f8c01d933910e221dc3e288bb083a3f5438292611fb91c162b0855f0a0215ec6d446cb807615fc7f0901b1c6e4ce497286f68c0f1b6401d91f70afe401499c88710f8a3f642cec41d200115fe36c86070e4615fc365803b23ee400477a8fd91c5a175c20e828b0f8a1672365ce7123ee00d46ff457f8db2181c391857f0b8e158c365801d1cbe39e473582e31bfd1b2e2b2855f08b6115438c8d048aff1b6439185c70aca157c382870f0c6e1cac365857f08b611546c9457f89fe158c00e857f08a24a84280900d1fba38c41718f9e8aff118437684db099e15fc2ee470f8aca157c22984591b251c1636c87230b8e1f8c392870f0e091c9636c87230b8e1f8c31b872b0d961d7c7f747238db215942b1855f1f8e3ec471085bb05c63e4400e845b08aa32441458ee48e33002c72b470f80163d52365c5610abe1b2c24b8f528cab007c144d2e508390a1e1438e0905263c02143c289050e38da303c6551c76115430346558c0e1c3c31b806b0e323d3c00586550e46220c0a28e9e8e4715942b1872308ae132468147238ac2158c2af8d172592347238cc6070db21c3c31b806b0aca15842af845b08aa065c6828dc51b7e002c7d0849d11063a42303c70f0c0e1c6431b87231c764f3405683cb197d1c8e00580ad0cab15842af86548e3f125c24e8eb48e331c3c31b80ad06924a847d092f7003a010c41d470f88b21c3c36c845d015a15942b0855f1f9e075c7ae8e910936114c71d89d51b8a36fc23b84f28e1f002c38246078db21b043038ed500864972360c15f001602b438286c10c6d1c162b2855f08b2114c682470180764ce237bc5650ac646b2215c5650ac217ec215887d12a11b6603f8f6e8d5f157c6b985631729174e1ba8efb1b1113369998be913111256116806b025613321bcc13126e10c0e113905e85af1dc415b426198462f2a007c45b1b32003c22e8be9001634441818c36847b349c040c6f51825003e6998d6d047201ac5db80c7032a02040078239018e03c43dc825b26324204a1a819989561422007c239018e03c43dc825b2632065422e800f014a14249eb82d7230a00b40af83c7033234643154199a06a44cc9908422832b01ac0ca804301e102066b6806b176e08f424a86c5018e08e40358081074606649eb82d7005a) (ReplayFast.packedGroup 6 0x383406d822701e6218c42b80ef019620ec30d812081e70fb4a5883811879036e5888b1d161e2c6ca3994b08107036c1a480f30106343a06dc3c901b62fca079c3cb01e6020c67340f3a962218c42b8083004603be1e48cdb06164b749838e0d1a19032e7f48c2e81070f2c3bf883a80f32554274855080d325d4288903c8097020c03484b1009603b42e483cb010601a435d806b00f20e8402580a3014a117440083570ea21d1c2d385ad08763ccc0c84079809603b4117808300d21adc1e4862d0d7601ac1e583490b023624703800b0e8101a6065808300d2012c07683cb03ae172403c85e5036a0f6c0ab81510f5e1c741724079809603b406580690b920f240eb91eb01460294117806b079603bc2d1859b0b62070c4008bb30d6201e2077c0cb00d20f2402581d723d603b405180a5045e01ac1e5862d0fc203ba065c08300961d6c0cb4083809603b4117845d079606541e4808309fe18b43ad815f015e008a041c3cb0106012c05180a501da17241178195019620040da806b07921ac4077c37500f1032e12585af0045020e117804b01da065403583cb0106167c12585b10b5e1b1c0658375073a1d02065c24b048e1c1c1b14083809603b405180a50106032640085c88107012c1e483cb0692020c0e586b50d721ebc02580ed045e01a403583c90d62029405183cb00c205643a385dd1c1a0e740358455086e15ac1ba802d07a1020e035944f07422ecc2f583b1002101a60ee804b8096076c034407b80fe2e3c67c8ce507061022034c07f1e2a0f2411784311e5e012c1e5834900d23e2c3494069869203241e4845d079613fc376875b1f420a7c9bd8313001e33cc6cb8d6d097e3662025c04b1e5e032a025c3cb0692151c2a784551e2a031c1e4875d0eae01fc22e862117e6012c1c284d507b5012e035845d17e64b741c2895709aa3622021cce506da332200fc00b0ab9004603f8922800f362403c400583b6069a001c45d002a000c00286b50e861b22002c0030b9a1edc37e84270c71000e22e84dd0f6e007438587c30dbe1424029400180063ec40018eeb1fc211dc002800700023a9402180a9030a3f742df801f09163f62000c00700063f8423b800100f63f6425180111fba3a04395875b01de3f9a008c0030002128c34780070e0e3bac0028e3502ee3f9c2158fd4800f000c77580051f2a001c7ee80a90021001e0018f951dd6001c008c3331d49001e000801100063f8423b8eeb000a3f64003807b09163a9400f804300d64bda004c06b02fa060c0254007851600d42b285610ac6020c245891110e221ec439887d11321f7c3e4846f08da0024003858f0b1201a4219936307163e62041cf9b05023d6203dc49323a6244200fc5bd006a104c4388899000a15842b1895f1eb211bc0798dfa8007000c00f807f1eb1007e00f8e210dee22143ea8881111201ec7e687c511aa3d3c5688fc680f7000434780051e9e1b04798827700f63c5c7db824726221824946850d05c6080200fc083003e0004251868f000a1b1c3838fa3025a38dc44280350fbe0a1c712858b02c63aec0218f228107007c00084a30d1e16f42eb841d0f8a235436386e90e0e17bc1438edf1096386a00fc5b7025a1f144388a6311f23822001c0030002020c74f84b1003d020e08091cb113621fc00180828203000c00280010912007c74f848f04923f0200fc00308c60014054801f0202226c43f80838dee388200fc117000215842b1855f1eee20b40838a8f1052007ca7f84e71bbd007e002813b1d3d000e001848b0926007c37b87c510e237bc0028ebb0152403200fc0051c0602a47184003800621c43e2812c800715842b1801f08de11b400185850825007e44d887f02590016002857b03b2007c0e3803b0ac2157c0f48083043e0554752408382aa020c75d801f038e00ec2b0855f043d07660e381d9093207a67ee8083201907660aa8ea51d76020e0e385bd003e00ec1448410800b15942af8d930abe020c00f800508aa223a041c55f19f100160aa80010d3e1dcc2b081e90ac6157c0028da91b460684a2681df04621abc26a8db3135a3a72002d2f3000200143ac81d8800b15842af8da925e6114c28e81ad038e007c000869f0eea1dbc2af8547010601fc6d88db5000a3fd433685bd0fc5001600f81c7007615942b185c32672187c3f188711b8e00147ea40838a8e151497984530a3a157c280933302aa071c000869f0eea1dbc3b4855f1d823f9c97880831baa376433588e90e6d0766229863682ab00040ec8011881e055400881ef1f421a3c9b884d7027107be00081d90d1e103c977937083b3103c0aa81d90022045c00085650abe4b6c6c98d9903de07d43a2851b040a2cb422741f5822e00440ec81550abe103c6cc81ef0aca364c96d86750ab507be2af80010d3e1dbc0f781e90ed23d0c2798db51eea30620aac5610abe07646d4401180221144008840f0aca158c0aa813909a6363a0aac001081e00441a484e7271e227a008c5650abe364c96d8011000215842af8449089605540fa8e15105235720fad2db022e000434f877303d207d43b4855f1ab220a496c850d0a1e0ba4292836b1b6639a45de41558896112400081551c2a1434287811700021a7c0f487690abe0ba42928db318c22ef20aad2db022e000434f81e90ed2157c0aa84c70dba)) (q (ReplayFast.packedGroup 6 0x592067c75b00e2254ca994089987a310440988d1187101c600380ac80ab0804134404997fe4662003c349079603bc02480070fb20f24025805500e20054044863b0cb102263ec8581135236241d886bd293a5492038c5812786005c44885f31b120ec44d44055802a1f94569404989c203bc02583cb00922b4c2cb885c80930224003804b00920f24722959480930224003804b002a0f2402480550bd616842cc860f0362513a02ac0490112015411680ef000e0f2c3a88747039601c4067874080e30dac03c84e900e1033e274817f019d0126080808903ba001c345804900aa08b403484c50311040604481cb03ba001c0248055045a0f2c2748471073e4cbc03484951fa1033e067812480930f2c02a822d00921d0482e81aa8093001c38383cb0112024411680ef000e012c1a4839f02a617240598205009211c43bd878b0cf6346461b8afd18e60bd447d4049840a0124092868505aa032a044c055045a03bc003869f07960d24044810109e205a40d0819b021e5654065802d068e3e2c03c87410236336c6868ce71a1e4c2c4318857290a33341cc8d13107e135c685411b800e0154044822d020205a40cd810f019600b43ae81a11b0601a2087c0070eba0154044822d020213c4077810f1f160efc378944e821f001c3ae822d0d160154044810109e218b402583cb0ef603bc3c5867b15a605a40cd81a11b060d2403c87410dfe0e7c1aa8d1900d210ba080c2050eba077a02ac17d025e04ac116800703ae05c402a83c9022e03bc003869f009600541e583490ea21d1c06581c9019e18f4016834702d2245c1b48f8b019a01e4080810f196a336429f8cc6821f043c58e829b179e32f2087d30b10ce212419e833f021e0c346598257161d043e985886326461eb46658b0d196212e41398908820301e461e8c31185a30bc98587cb0ca5015609781d7079205f4095822d02c603bc025801507960d24395877b0f061e2c33d81c915a605a405985a5019a18bc2038d191f1613ac61b8c3d186230fc6158c3500f206ec178851f0ea64f2c3a48e2900aa1112077c75b000d000600081f681bb00043e940db8002205a065c7510e8e0642049c1d71f1502263ae8bd4807b00f417f918c807b010401e9126810708b42b384b6800f020c0448007079601e403f8527000f020c00383cb0196036c1e481d7039e07243aa874b0a760f7c06e816909861494077844327be0d7c04940ef85924ae4317851281bb0f2406d800701061d541ef81d701960f2c10580ef0592174c09580dc81df021422140dd84160f2406d800701061d541ef874b0392076c0e780cb00160f2c2e9812f02621694317939103564a8c26c82af0625036e041878b0196001c1e583c903ae073c0e480db02d203740a980ef0592253c6c440ef8f16002c92a84431e060b042ed84df1b1248748eb906d0b22484a06ec00b28fe0704292837481b7001c0e481cf03ae1e143be878b01960f2c10582d3019e0b241b3894f2545033e122862e8197020c044c04b0039020e00383cb03ae020c1e481cf03b617940448f8b019608cc095812f02f6169415f40cb873a0e9c0a887af0df20d4c0654089800e020c1e5808902621e4a044c00703b6179402583cb01122b4c2cb867a8113001c0ed91eb039e020c025801507960d240448c371a1e339c58b94b110c64c8c42b80ef0236018c5c98233025604bc0bd85a5019a34cc68081bf04aa0da465c4089800e020c0ed83cb27561ebc1d583128107020c1e58079010601fc2934083800e076c8f581c9039e0f240eb804b002a0f2c7c5869501061ebc10885250a29020e6c492a302a6192492a80cf0339001e041800b000e008a038c0890761001e041800b10760f2c04180070efa1ebc1e4875700e24b7406e834906d60c5468c800b038a036a06ec2d90296172a038c07103a20f2c1e48083000e1dec3ab800b069254942f585a900464b7418f862d038a082c1678d1906ce0dac06dc4b5085d02266c49407254501c600387550106002c1e5877b0efa1ebc3ab85390e22201419b8695074e08b40ef82050112008a003c0dd01b6020c00583c900960f2c0388101000e2f5408781210f163c0c00e83668243110c01080190e9614ec0a893df07e61fac1e0410f800e01c406d8083001617943b080f30195001e080807101ba036c04183c900960f2c1a481d50ebe1d3408782bf1122082c0ab815105ee0fcc003410f80164f0c23080f328d5040603880db0792012c1a4822d02a61be42038567068e0404221946b0cf61182038c10f01ba036c041800b04be020c158801f0682002c1e49027004603cc19c89bf25ba42ac8bd904b048217648c98071009a0dbca53410f81b6020c00580f31a3104061e48567059e110c300876081bb020c00580db06920f2c02583c903a2077406e80f380460d3441d40dd8122002c68c80dd0bca1d8433d870d0e3a16ac16c802310761cbc185810f016603cc57b8c6718f631dc29e8c4481e703cc6518ca518da3f1462840f3801655d4431885701e6546c57a40f383ca4c1c62640dd8016007441d40db8106002c1e581b31075032e3c180dd04220b72041c3c9009600541e5808315a62c2c016859710ba1d2c10a853b11160be42f084a88107008c1e492dd17e6020c1e580cb09be339a065c3490796012c1e4830b25ba) (q (ReplayFast.packedGroup 6 0x463c201810f09aa0b2a087d1970b7617441608007253e45ec41a8eff1d790396136824707aa0464072810187a6008a072c6ff01961ad435c880c80b71f3c1e3805b279a02be133837701a5016e30a82e70776066200dc7b900b608e42c6828d072e34641048101003637ec4a2870701c9016e3dc80af051a0e5c08d858d09be13543838d19021e08c41e2802d04da0394107841b0cfe002c02d410fa676043a08dc6ef275a099c68c4113822601844d14113a09e309c818410f8e6616d437341018a12096c13240af851a0e5c2bc88ad005a346413380af003903be1138221171903861b5820d01c21edc077950f203e1bbc14b93ad00060dd40ad869100a6015400d832312a601e2077c36b01c21edc106800706ea1b7c351873b0f2103861b5820d1b1103562e48f8a80eb063c14c8250804b03545b5802500ea11745738bdf00c61ba403f80ef08b201d206ac0d5181a139c60c807f01c2102206ac0ab00eb00943748bdf1196306c0708075182a1b4c15b8905118e040457394c1123a03545b54101983603840128075182a1b4c3748bdf11960adc48288c700d62dac22d8efd18310386012838917bd03562738c1880eb009403f84cf183201d460684d70c8e2daa03ac0d5099e01d457380250dd201fc5ef80e116d6018c077c45304e9038605580d581aa135c5b540d59836133c60c807515ce00940218bde80eb009422e8c1b00d62dac374807f00ea133c60c8efd118623fc5ef80ef05bd01d60358b6b004a23c44638efd0c05009603a8ae7004a01ac5b5402581c2306c06a8c0d004a307206ac0e11836040406a8c1d072e30240a3836b0f52540c091817881ab043c60e80d500eb04040708c1b0ade044c5b5820721c623140ae88c30ffa2f7c031807503e21412012c4df09aa304c60a8149070601fc0918024822713a460e40e18226043c0708bdf08ba2b9c03180ab16d5038660e810f023611745738101045201fc99587e926462f7c0908c091c4601fc0fd81fd026e3bec12a82cd180a4f3c131885901c1048603f8e23046a2dac1bd906c82371174573810f183a2f7c1cd8b6b00c60e5c604814706d60404a6987ff02ba08a403f932b0227114c608410f82023034085c07f17d1040660c84e5183903be60e83930cbe232c16b40e38f3a038c47f83250de624543b88afa81c71e744758913109d03568568ae6819f095468c40bf89063e5c98040af82be4fb2050c1071f09027e1e2814e811b027c11a93170f6a16341fe83c5011a30f46218c41185e1c4c45986ce811b0f1411a93170f6a163400580a118de02bc632808d061a481ca3f9533107502be11a93170f6a02841fe8ca9013e1dec035801527fa0b140ff8c548143002c1e28235262e1ed43be877b0b1a0ff40358015015e1d9463593fd02a6239c0508c4e815f187c1e2809f046a4c5c3da87790ef61634114947d25ce39b428e8787280e4b746a384e11929027e11a93170f6a1df43bd858d07fa01ac00a8b0716062c2404f899715ea4ff40a9857715be2bbc00588e715e20286a0b819d101e03ca04fc3c515de32b456f408d995e0dcc632407d8c560c3a001c003013e11743db885d0e0e02b472284dd08a613542748065011a194403e85c902c2008a04fc45d09ba014c467808c811f1e9c181408d80061edc33d408987f60a9a030c33304dd012e005898a80870c143d28063072604cca644037a5ae084a010c08900861a44179802100c20d64085834f06ba09ec97e80cb005a116c1dc402180fe0224035804b258a035c021869105e61d743a8875b04961cac01b8021011a04fc0348eef011e020435f86bb0142027c60e8b6b071602fc1a880cb0bfe10d2050ceef21b2434486085c3082a17f443a88df1f1618a204fc1b907d247cc04f9242811f00dc899911b2146449c2e1809e811b0084044804b00d6010c34882f30ea21d6c34f811325ba128c9b684c125fa1b940f1808c80431a44179875d27ba00842518b5080431a44179875d27ba0224035804b258a1d6c03480af0d760084009959501424bf41d48d89074e4e52010c089009601ac021869105e61d6c125869f00420ecc1e38319011e20cc046c08d042e05a2010c75d0112012c03592c50d220bcc9ee80af00861d4406783510041033e80783cc80431a4435f80cb06460084111875b14d61562057c069047902263ad8071000e1a7c0578089079a09e4046c95312aa0c2c4a9808c81131d6c00380af258a01c4021875d0ea21d1c348824b078e4bf496e80210036042c04483f714d60d4427d860d054200b42268f8b00d203544218cf281131a4497e801b00420f1c057875b00e2010c3a8869f262e0ff410b81fd019e3e5c4968deb1f1609ec04440cf80860d6c06583e31af902be02187510e7a1d6c0388007079a010c27480af12a61afc067802d0882134c34940cf8eb601c400383cd12a6032c1ad8556815f1a4427086c6811b01fc5fb8b8f19ca0474071833c80871a4419095331e56010c0d18070808754cc1d9875b1f16010c35d84892a660f1c1d983c907521d6c34f88ef011a087403f8ce519921db467e408d80d60e84057939480871a44190953300420f1c1e4875d026a4c04795882d05e61d6c021806b00c2254c0a2808d08ae152c03f8d26808754cc1e383c90eba04d403f80cf17ee339467b8cf30086) (ReplayFast.packedGroup 6 0x654839408d801e02346cf8081800e01fc040408d990600a40468b431b32003c03f879f013e114c19d8d8c801f00a4641805b0136018c5a1800f1ada0236a16801a801f320c68c8c8300b6026c0318b4308ba366c08288632646003c03f8255059a11546c6405b89d200a6641802908ba2d0c22c8d9900b6018c04d80ab1ada0264180405b9b3a01fc22c8d990f4a114c6c6845d06762d0a014c05b0052116c22883dc80b7139c014cd9b117a320c6cc808d00d62d0c0148d6d01320c1a014cc831b3622f4046806b08c200a411a9317072a0bf402d946a8053320c05f8d9b117a00a4046806b017a027c3da8d9e811b36646ce807f0136010c1128c93011a2d0a014c0bf117a366c641807f0f7e35b405e809b0052190c2288d8c817f1eec3de8d991ada026495340bd9ada02646ce87a700fe01ac5a1822707ea21ac46380bd1b3e1ecc5ab8d98817b1cac0f9409f8e56027c5a18c8300fe163404d80630c6e01e603c90768103020409c9034813f22f46ce807f0e56366c04f83fd06d6447c03c80e2813f22f45a18d9b1b323674395807f223e4252049c4e701350226645808909be0f2c1e282310f6e08341cb8093028a01fc74080228113139464583e50112137c1e283cb013e000c7c5409f987a2dd461b8c4319d230ba044c3c504621edc98c86ef011216642d488648127024c243402b845e081406180c50056077a04ccc83071e3672049c31d02c21ac200ec01d00af01fc22e863700ae116c2c08755201e0ee202bc45d115a026408787cd012601fc035875f00ae3cbc24281a726f2320a02bc7cd0132117427f810f012601fc1ec805725fa008a04cc7cd012602640cb8f2f034d0266087806b02721f343af874b02be0e9c1ce83cd068613543338481012601ac1ce845b021e01fc1b585070ada06c44ad40938eb611742e7408d8c8a003a028c64500a1020e149827f069501e6a2a8cf280af01ac04c4039884611a200fcebd05220a1482b4015825604c409784e700d600540be801f030a001c01c84e909e21b1406683c500f2024c02b827b191a26ac0cd81d70e2101e6362807f02aa01e49104039803e05f4095812f045a07240b485a5080e024c095817d030a04bc11681c902d2169400383cf013e02340eb81db080e007c09884e7035a020c05e86c502aa03048fe926723ca498c87291ab053614ac01c40bd800e16341e7408d86c24ff2041c12b025e05f411681c902d216940c28007079e027c2c6933f20f614ba00fc185025604bc0be822d039205a42d2800700d6076c03f813109ce007c31988ab125e1a1468c84d706f20c4c64c808d1355007e095812f02fa08b40e481690b4a001c00f8eff0d09007e09880830256001c27486c5041a075c0ed807f09ce070405f854d017a01e488f801e817b486c16480bc83831b1408c409f839204c411685f5013e1a12041c17d025604bc305808280e3117403841bf806a010482541b98406154a096c6bb025904163d5810482c311740b041b780fe0a8a0d9c07f0a6106c630d8580835701fc34941a78eb60a7a0d1c3eb0ad106861b58512833b1ebc177419b8912552a090c1b706b60482099cbf9219d042e04b8b4b0c3e2d3a05ac28f19f9026e05a8bc301362efc5c7861f0c6e01fca4f8b7c816b042c22d8b8f016a026c0858349004a2b5c04b84510265042e5de80b502162eb20c7c0250272063a05acb7d016a066c1cb801a83372e3c126809b177e2f042f4807f232d02d61fe83cb004a1ed404d8bbf078e2eac5c7900f15ae361ca4e8ba08137066c04d83cb004a117456b8b8f012e02b403f90ab049a2df204dc09b08b22ef204dcbc3033601fc0ce8231078a2e3c5d5809b0a3a14ac0f38bb7034210a405a8b7d049a466c258819b078a2eac5c7823108ba077c26e8003269e259434383bf03d62df45d082690a510406471848c816b066c3538bc116fa4c6400d409b8e26117456b8229033651e43538bc101360c34080409b88ba2b5c114879f26fa22fc42b80b50e2601fc1d783ad03da0ad404d419d978600945c7845d15ae01fc04b94ab08a62ed20cdc19b033a137c6c4419d88b22ef45d6807f176e06749dd8bc2833b11645db8bbd175a01fc00393a10049066e5d68459254e2ef20ccc07f0f7a0ee20cac7811c65063e37a80ae831301fc67e8cf519e633941c88b8e83070f3c00383cc82ff002c612417b97fe48aa087c45d021d05e68cd924b245e436c2aa83168233070408c832b233504463c1811107be0d9202cc68f00b105de328864d0c9e1a0c37d4075a646215c03a417180fe41b20b0c6510c9e4e2a0accec50e29055e003802482ab3cd47ef4151865a40d2079c0f313a5053e0d289fa82971a1c6f44145830a04e40038592827f229c488413b82721e540574137a3320cbc9074077804201da09ac22701761d9c7494133975a2efc56b935b176904b63d7859481930af48c8405580aa3462051c0a30191049638489a0824306441db83f282330cd4346410f800e18da080d31900362de2072c5c5057a0b82057c07f2249006e00d8d1880b702bc02d949a815f02bc0038118803716043dc83f7021e03941e2870700361634080410f8d320d140cc40e587ee006c3dc826d01ca1c1c01140e58e0e0fdc3dc801b0b1a03940e484ab04d609b425980d303ae11ec2aa832f0d02)))) (q (q (ReplayFast.packedGroup 6 0x7404e875f00da055c007852d0d9a435404b80ad0f6a4cf4080406d8ebe001c04e802b09fe043403f801d02064354283871d014613a426b914100da04cc04540a38ebe001c04e807f0eb64de409c80a30246428a086c01d05390406003875b26f103fe01581ea81c725740a740c18136038c05240918bd20ada045d3811bad00e6003809c802301fc04e800703ba024400e8039203e1164229808b07f207ac5d7847902024fa42298055023e0042045c0ff007203043ec808a818300e4001809d000e07740eb80c081ff00e4001809d000e07740eb84e1018101ee02b91dc807302740ee81d70072137c383807a8073027400381dd03ae00e4060c6c500f741540074039813a001c0e581dd03ae136c26584e1024a02cc01c84b500f60304ab28022818314640d28503004501ee04e81d703ba12d427084cb03a23c8422585c9021a03fc232819106ae040441240398166027400381dd06d6026c03d8db71b6636ec0628229254e12f46bb88c1007223d46d694bf19f901ee34f836b00f6368c0608da50086321203dc2ad29a2241447e8903118e23d44768efd1b6236d41ff8cf880930124916400d801a37ca020c13d00810046008807a82170044085412b80221012094c01103a5048e00885b88243004420b411d802213f2087c0110d6501960088064820f00440c040b9802202e2082c0110dc5040e008888e8203004426e40f1802220c2076c01125ed035e008940481ab00447e740cd80222be2065c0111645031e0088b48818b00445a640c180222d1205ec011161102ce0088460815b004459d40a580222c4a022c011168d00e6008825907ee0074003842903ae04040228707094625943438d47077e407c9e6801109ba075c003801d00fe09a468c8038808b00441fb842904b204040eb8044813b0044056408d8246003a020c7b710c900fe01f81290fea21dc71c8415248d00de0208735092e00da02ac02b203e015203dc07f191209c457c406b82a602f2033c6a5028900de01b8414802f00ac00b403b807605ca02bc341027d01460158636806b49049149073006a48c43c692288057007403f86790cee014c015801d0cf219dc02982ed09de3a1426f94a8805720ec08c81070241009e1ba878b02b6177c0d0401188b600ac02880571b66117403f806700d6009c11581a310ce1ff400883db0136031c012811d083202bc6d182b90592563c060405780fe0144204806680570144046806700fe00ac01380570f5e029403d809c814b00ac3d7808d004e015c052807b8a3a01ea052c02b000e019c035809b08ba116c6d887ab0afa0092046c06700d6026c1c1802b014a001c01286bb001e019c03f802708b601ac0c7939700421bfc0b28da90e8e1d741e680cb011a3ecc02340a580ce01fc013845b00d6117405284550456068c43488ed016610240db8c888167029403f802708b611740af40a580ce01ac85b40a3818a098203dc0070785019e013845b1ae601ac04d802b000e029401587af00ae009c033851d0786009429680a280cf02cc3d4807b014a1b7c015802700ae01ac066812d0f2a019c308802506d630a2066c0a508b6142c033c02b0f5e1ba4013805700d6035c1e186bb258a1c1c3ca916122a2458c09d903f0b8600d41c3806722ad031e003802a816711740138d74814b009c22e8d75044a01fc013845b00d611546bb8d6b02060baa03dc02700f6195c6bb40a38d76003a03dc027036a028c013806b06ea00ac013806b00f5028e0158057025a028c013806b08ba001c1b880cd174e4a4c6a640a380561aec3d7802700ae01ac00383c3275204bc057407b800e04ea015c07f00560146013806b0a2900ae013802b021e0f5a015c02700ae116c05983cf033e00ac1de814100a2092c3908a8b0c3e11a2028c0a501da009c05181b4805701ac22d80270456015c22e89311f863c5436180c700a201ec063806b0136009c22d845d01aa14740158155001d01466b98db12666014206ac06b08b6009c115845d21ea26246ba812b17dd02ce01383d6812b44cc8cc8333243d01d601a8412804f08e404a80f1016624c479782b325fe0354013845b00d601fc04d8c8d191230cc0a18c471dfa0f1c1e588bf18d201d40124095820a115406a845b08ba02540a1c06b013601fc22e8c8b1912108c3128c80820b01ac03f80d5004e015c22e81430846258490f40d582c234642c0806b004e0e8c1a9823906120d5406a8cdd09c50356013845b020a01ac04d805700fe058475f80ed1a3216041d1835306d6117406a886f012a02d42f4893e82c3115468c80270472015c22d8f2f01e24bfc34285a1130615d2013c2392632006c85684df0e0e13541b582392632116c035802700fe026c644800f1aa2355c79f8e8c8247048c04d415f9b6210246ba412b8c8a34ba087c007021e487c22d845d025505562668be9124a35e20a2c6d31d390146028871b0ce104c604d812f823a0092095c4cd0355007e00f909a82132394396410588aa06ca071c063186503361c18371180d0316091867c818734e487e40c1a5b213e205fc21b268502f600a9372813f1a741f6408da7f64fa41e640818bb21b4203cc56d001d016e87e828b226100a611d9316801f016c01484e5001e320c03f808d1ada020404f845d00ae01e204fcd99013604245a140998ab6) (ReplayFast.packedGroup 6 0xcbc19a8527030a005c68c84b3069a0e7400d83a2802f001400683350a4e0004728881f11be1a7c18b84f7041e21847b1807323e23e24912400d801a05e49a980010b02005c18b906e802f000c00085811916001416183170002394440e87c9103e237c41087dd103621f425885c52456198400b92250bf6039403981a90c5206b40e684ed0e563c6200bd22b24263d3421292230f8a08fc02795231c4a3a54819814902da02ec0ac85d4801b001416180010b8a40ac23d92971cf64342002c001057a00343889353000a433c19390cc801b000415e800d066a433a006c69f0002538402582bd03c2083c32e800108be254c30280a121a215240c380572175000683b800d2466000490f919907ce007c02782db245900368cc8033003e491c91985d70da248b2002c953151d0006002924700024d4c925800d1f16083c921922d092e04dc4a980a100f61522006c01f009100160328001a48e44cc000924b06724662000cebf233248b4899809517fe11a43488001000a17c4535834d09ea48f400b83d9092606b41e28e1f007d0016899907700620c6c91693eb10f61f7c43892ad012a4774049800d01010006002809520ee43644a9800114d64772002c09520ee44cc8cc8339249611a4348802b000a161c00c895314d500ae008809480330c6c916907723ba34647c3401781f203dc91e9301241d001641088791bde48b2000c5d901b2037c017804d04823d9418d922d08021b4447c917306fe1e8c43892ad1be609740a3949111d623c442880011f7203f4037400388b2005c3db8035023e193c091870706d6043c00784e9000630cc078818d01e9000e03f8003005605e47c5873f092e282c24e865d000a201200bc02b00fe005c001803506d6014c02e840900821ef405580ff024a01543258019054a11ec7c580c10075017602984591b66114c063803506d6364c05d805d01fe04cc0208b2b1b6a089c24f809b09ae13846d18067001d01760638cf91a32095403f8d37059a20f499187f110c60174012813b017d017601a8d19025e33e41b580030056001c6da83ef008204941e2823110be3e2a029c07f18664c5464680cd006a0dac2b7840916ae066402088bf118a048c229932302ba311c0738c8102fe04141e28c68807700ac32f907720e200ec8374035853a014c001802b006a194432588cf00322a8a01ac459023e16040cc401788a6005c01a829c802f00d432f8017264e001c03580ab0462049407f863d02ee1bec68c8087023a30ac4da89b1186a2dd40448c8d188605a41f086db00ba3582035c017000e4c9c313800306d600d408d806b09ce08b400a84e91bf2077c36d834d0a3a34640dd406b823601fc1b58035084a197c035863d0ca205dc68c811d185630d461880ef0172027c22240178c4e01fc01a84250cbe005c03883a7073a1edc36f85410872006404393cf00aa047461a8121026a30c2038c017006a04940bb86fb08d634645fb807f000604840538b7480d70e9c3db806a802f13a4055807f06d600d432f80170ca205dc68c811d185604846188c8d0172023a00bc01707ad01ae1f883a6806b00d4001802b1f1500d62298626801302dc07440038022000c00484e100fe0024244802b0cbe25840b89213243e487490a85c300ea21cc3e485811fc9002601a80712a5a00d403f80091106258490980af243612640074035801201fc038820d01c205c422c81dd243606f404d840902550026056800900a6234c035807f00e2197ca638265046e156c0ca80992436273401a406b80d608b40698052815b19446e880ad00fe01c40c540ad802a035a051c339015d024e83b9199058e4772020c04101260104056834901460092056c12d018a35bc0a480ad18e2018c11080411af203ac6bb86d30f3604547f940a3815a028c6b580bb018a35bc0a48c7100c601fc708812d20da050406e8011205505060568c7100c601fc0518d6b04424caa06ec2210fda1fa43fe80dd035e05ba096c163129a0102051c0ad18e203146b7804108a635d4a6080a2822b136c41140eb89ca0102062c4cf0081028e2728d76808303146bb80410146114c6b580eb001d01062708040818b13a402040a3808213a46bb84e1001e35d40568d7300fe31c42f49095018a208a020c0a3013602b46b9822900fe04546b5932b02ba231477e8d77015a35cc11490e3097a15cc6ba8d790a3a010409684df0e3a1b8208acd73015a31c404d84531aea028c114807f21c6520c46181f10ffa045209fc63f0b6503ae6b987a5015a01fc19d813f014503160568b57118a23b4638872b14a2295403f8d750bd20b7c06290950c7e190435486a11022237443c8007004a0274296809701d623e4868413f8dd202b427387db0d5a35cc11484d711a235ba09dc10319f101f60ce802d8cb2001c35d813b0e0e00b427480210b0201f4057813da1fa0c9c891413b8d76001c274813880831ad435c802b008104063bc810081eb1edc07a413380564f0a097c1fb037104b601592ec824b00ac5d7412380564eb208fc02b0cf5046e015901e82231394036410d899e01b2073c07f01cd04063c2811081eb00ac08d40c5860a1482051c0f50159022e0128cfd012e0312036c0510eb601b400e84df00fe0144003808b191a20ec03281210265022e00e858080db0144086800700fe)) (q (ReplayFast.packedGroup 6 0x26a010c03b1a5a310c00a8cd6801300ec48e88c511da0084114815d0012230c42888a90f5217a42f180111422335468d852b029a111ca0586d70106119c19d84210c3204fa00cc00300fe006427380c10035006603f80030d25004e01e80010036004c71287d70f8a4e6400c40018002465a00fc0010529007600090fc8037000482540178002462a009c001231d004648d803a80030034002800105060a1400840018002004c259828b02a1004e00088a28023129c000c0050002004438380770326006a008c581001900060008011002d00060118017003a01fc000801f049e016c009402380fe1fda00bc0170046044c141883a8047000c5ff401780c2028ca204013862e428a006c0031865001603f80050026000c2c08017005e2ffc720906f16b200342394017800a1604825918b002605d48c6918f0bae013c16d8730801b1ba48a3400580260014001811706d600749a9800d000209f48cd91951da24efc825918d231e06fc00b8497237e175c027887110f621cc2c1858f0bf217ec2fb87c50fbe1f2433186972a4217a437593130baa0dfc06d84bb04424ba2009c003232e00342c0817a800b15ec0368001015200148c7919720964634855804f0e0221c43e288c9087e0062007c4e509ce136c009800308a2008c007807f19fa33fc01986a512b1008e26d84e500261b12010c5e70c3a19ba004c05f0011005636a837d0121004e2bd84db0026007400183fd0222139c086818880270d2400a84db0f66139c09c836b099e004c34f800300fe023410c401b8006155a009c013001d005603e87b309ce005426d8349031e00a45d94015803601f40a980148037136c3d9801b06ca00843b082bb02022d4426d807880371b7c273801589b60d240c787b300523622009c7610cb615b2005c03b0007005401580510036035400980150036000c24492530016000401f869b09320ed2009c0150036000c2449253001601a482a85ab004601647e8801301d9008e001800b002a006c244925320aa00ac977400380060054005801b074a004400d400380360044011801b0016000400a802b0b020ec47e580030c3e32743a084df0295008e00a836b0b02002c000802b0061006e00a802b004e008c34a802d0035008e011801b8e22009400d4023802a00ac7c58023010a009c9d986c512e2128c32e866904a6090a016c02d09121b12016c0150056009c36280150056009c9d9880500161cfc46680011f1612b4251865d082a0ccc43890ab232621f444c832901f2225c01b8f890071008e01380150056008c24480250d8a1c42012c0150016000434f80248047008c40280150056009c9d9801a8047012c00a802700160004015802d02d6537c020803700460cc438889710d8a197425194ff0486136c1e280348047002c000802d02d6537c00a80271f1600ac1ea8117002a00ac0058023030625c43438231077d01067c580150056254c47b83d50a9208c4154402d813600562708041002a003c016804500861c42022c4e90d8a00b40208015100a003c3ae865d09321cfa020c04109c2003a020c0150016122404e80d5000e15c482a403f8016030a00ac065005a002c00290ab030a1a5400a8167024100b6273806c804f00fc38380270e064cfc1fe802d001600042c080030c3e322426f80bd193a2fb430993d4804f00fc01687071f161a54274890f11ee0ba40d082d1004d00fe01f84e9005500fe01f858d0016000426f8025001d00fe01f87111f161ba4005800111ee13a401b80250d021cfc01181e1041e386432e810910ed00fe7c5800b11ee046201bc00b007d0096020861700860104015861700161cfc00284972156197401b81db0049010e402849d0e7d010630b8710807f462415e90cc8073002c06490d2805700ac003813080570104015800b015e00fc2e5802b803a00ac01c88048057001c9a9802a8083001c962802b805604e201fc0210279006e00d800e8007000c645403b800633ea01bc003021500d600184cc8067000c09440318006108a017c96d231d007e19c801e8037136c001802b00a200bc1b5807f00024ccc0188033003602d401a86a7014a08a4468941e806b000c000801b016a4ccc67d80cb0846010c2708b9e8067000c028807f00024ccc1b5840919c900c600180b3087e00bc03f802b00a2000424482ab00221cfc466841329c2012c43887c51d2a24dc006918e8037000c1cb801b084500be001807f1076045c015805100024ccc26f80b501a212bc26584e101360e2c83a8990805701fc26f84db0062001c04e802b0066083c0069195005e42aa019c4db0062001c0158033013a221c270809b0716022c07d90d4806702748678887005e486a018c00309b601b4003809d09120aac813807f0fee104c43887c5016610fc12786231d2a24da017c0b1004a040c2918097008900ae03f802f094a00aa017c71d0a8653fc28b818303f21ed498b801d0b2900ae2a1802b00463e24071402b805e00ac3fb402f803a20ea015c4890a8616543da818329fe011c9808001003e17042068871255a0d0431180f31be6093a00fc83b0bda0074000919b245e0c5c00890da8033000c059401791f21c5c206400d803a041c002c001000a003434f8335002e40ac0f090cf041e434486a8497006e28cc8608273014242ea00bc00d000a) (q (ReplayFast.packedGroup 2 0x840038bf70032000c002858d00fe0074000812709c20042004c0190006003400b807f002a0e54002858d02c6000427084d70012004a00ac0190016000c0068017072a0dac2c6807f187a349466885e9002a241c41780cf003d005e00c8003000a163403f86730a5e005a006c00d004601fc00d402380c6) (ReplayFast.packedGroup 0 0x78003014a002c0018019001a163400b8395002a247446188ff0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35092 : (runProg 6 (evenMask 217) (s35092,get4 s35092 0) p35092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35092 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z6663 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4290 u86 86),(R Z7452 u98 98),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5086 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2717 49),(R Z5956 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,(R Z6816 u68 68),(R u65 Z226 65)⟩,⟨Z981,(R (R Z4608 u38 38) u102 102),Z7814,Z981⟩,⟨Z2131,(R (R (R Z5277 u38 38) u84 84) u102 102),Z2131,Z2131⟩,⟨(R u49 Z2921 49),Z6098,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,(R (R Z7043 u82 82) u98 98),(R u1 Z426 1)⟩,⟨Z1199,(R Z4779 u84 84),Z1199,Z1199⟩,⟨Z2326,(R Z5390 u86 86),Z2326,Z2326⟩,⟨(R u108 Z3107 108),(R (R Z6223 u82 82) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z603,Z4108,(R Z7198 u82 82),Z603⟩,⟨(R u26 Z1405 26),(R Z4933 u84 84),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2509 49),Z5740,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6434,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z6708 u116 116),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4352,(R Z7511 u88 88),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),Z5172,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2771,(R (R Z5991 u68 68) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R Z272 u38 38),Z3706,Z6886,(R Z272 u38 38)⟩,⟨(R Z1070 u86 86),Z4664,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2163 108),(R Z5303 u84 84),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2968,(R Z6132 u98 98),Z2968,Z2968⟩⟩,⟨⟨(R u26 Z473 26),Z3884,Z7081,(R u26 Z473 26)⟩,⟨(R Z1285 u90 90),(R Z4797 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2351,(R Z5411 u86 86),Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z6288,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4170,(R (R Z7218 u82 82) u99 99),(R u79 Z648 79)⟩,⟨(R Z1443 u90 90),(R (R Z4957 u38 38) u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2530 113),(R (R Z5802 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z6480,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R (R Z6745 u68 68) u116 116),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4488,(R (R Z7561 u88 88) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,(R (R Z5206 u84 84) u86 86),Z1989,Z1989⟩,⟨(R u63 Z2811 63),(R Z6025 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R Z6932 u88 88),(R u15 Z320 15)⟩,⟨Z1129,Z4716,Z1129,Z1129⟩,⟨(R u108 Z2219 108),(R Z5325 u86 86),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3012,Z6163,Z3012,Z3012⟩⟩,⟨⟨Z512,Z4002,Z7105,Z512⟩,⟨Z1341,Z4858,Z1341,Z1341⟩,⟨Z2378,Z5495,Z2378,Z2378⟩,⟨(R Z3203 u30 30),Z6344,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4206 u84 84),(R Z7279 u82 82),(R Z695 u30 30)⟩,⟨Z1492,(R (R Z5027 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z5823,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3316,(R Z6555 u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z152,Z3613,(R (R Z6776 u68 68) u116 116),Z152⟩,⟨Z960,Z4544,Z7677,Z960⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5244 u84 84),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2860,Z6056,Z2860,Z2860⟩⟩,⟨⟨Z365,Z3816,(R Z6979 u116 116),Z365⟩,⟨Z1183,(R Z4752 u86 86),Z1183,Z1183⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5361 u86 86),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3057 127),(R Z6188 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z562,Z4046,(R Z7167 u116 116),Z562⟩,⟨Z1388,Z4902,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5650,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R (R Z6390 u88 88) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),(R Z4244 u84 84),Z7330,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5066 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z5864,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,(R (R Z6591 u99 99) u116 116),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z6670,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z4298 u86 86),(R (R Z7491 u88 88) u98 98),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5118 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z5963 u68 68) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3665,(R (R Z6842 u68 68) u98 98),(R u65 Z237 65)⟩,⟨Z985,(R (R Z4616 u38 38) u102 102),(R Z7850 u116 116),Z985⟩,⟨Z2136,(R (R (R Z5281 u38 38) u84 84) u102 102),Z2136,Z2136⟩,⟨(R u49 Z2932 49),Z6106,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R Z7049 u82 82),(R u65 Z441 65)⟩,⟨Z1203,(R Z4783 u84 84),Z1203,Z1203⟩,⟨Z2330,(R Z5395 u86 86),Z2330,Z2330⟩,⟨(R u108 Z3116 108),(R Z6230 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4122 u84 84),(R (R Z7202 u82 82) u88 88),(R Z612 u68 68)⟩,⟨(R u26 Z1409 26),(R Z4937 u86 86),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2515 49),Z5750,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z6442,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R (R Z6714 u68 68) u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R (R Z4434 u38 38) u102 102),(R (R Z7527 u88 88) u98 98),(R u15 Z767 15)⟩,⟨Z1891,Z5187,Z1891,Z1891⟩,⟨(R Z2778 u38 38),(R Z5998 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3719,(R Z6902 u82 82),(R Z295 u102 102)⟩,⟨Z1075,Z4678,Z1075,Z1075⟩,⟨Z2169,(R Z5309 u84 84),Z2169,Z2169⟩,⟨Z2979,Z6139,Z2979,Z2979⟩⟩,⟨⟨Z481,(R Z3911 u86 86),(R (R Z7086 u88 88) u99 99),Z481⟩,⟨(R u26 Z1291 26),(R (R Z4804 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2358,(R Z5415 u86 86),Z2358,Z2358⟩,⟨Z3175,(R Z6296 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4180,(R Z7236 u82 82),(R u79 Z660 79)⟩,⟨Z1447,Z4989,Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z6488,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R (R Z6749 u68 68) u82 82),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4498,(R (R Z7565 u88 88) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5214 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),Z6032,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3763,Z6944,(R u79 Z335 79)⟩,⟨Z1142,Z4728,Z1142,Z1142⟩,⟨(R u108 Z2269 108),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3016 u90 90),(R Z6170 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4015 u38 38) u102 102),(R Z7115 u116 116),(R u15 Z519 15)⟩,⟨Z1364,(R (R Z4872 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2386,(R (R Z5599 u38 38) u102 102),Z2386,Z2386⟩,⟨Z3211,(R Z6354 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z7289 u82 82),(R u94 Z703 94)⟩,⟨(R u94 Z1536 94),Z5037,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2550 49),Z5833,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R (R Z6560 u98 98) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3617,(R Z6791 u68 68),(R Z165 u36 36)⟩,⟨(R Z966 u84 84),(R (R Z4592 u38 38) u102 102),(R (R Z7737 u98 98) u99 99),(R Z966 u84 84)⟩,⟨Z2095,(R (R (R Z5249 u38 38) u84 84) u102 102),Z2095,Z2095⟩,⟨Z2877,(R Z6066 u99 99),Z2877,Z2877⟩⟩,⟨⟨(R Z378 u40 40),Z3827,(R Z6999 u98 98),(R Z378 u40 40)⟩,⟨Z1187,Z4761,Z1187,Z1187⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5367 u86 86),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3071,(R (R Z6198 u82 82) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z576,(R Z4056 u84 84),(R Z7171 u116 116),Z576⟩,⟨Z1393,Z4910,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5688,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6395 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4256 u86 86),(R Z7361 u98 98),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5070 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z5882,Z2665,Z2665⟩,⟨Z3392,(R Z6596 u99 99),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z6695,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4305 u86 86),(R Z7500 u88 88),(R u79 Z754 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5157 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z5973 u68 68) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3680,(R Z6862 u68 68),Z247⟩,⟨Z989,Z4624,Z989,Z989⟩,⟨Z2144,(R Z5288 u84 84),Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R Z6115 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R Z7054 u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1242 26),(R Z4788 u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2340,(R Z5400 u86 86),Z2340,Z2340⟩,⟨(R u63 Z3127 63),Z6244,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4140,(R (R Z7207 u82 82) u88 88),(R u15 Z622 15)⟩,⟨Z1413,(R Z4944 u86 86),Z1413,Z1413⟩,⟨(R u49 Z2520 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),(R Z6455 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R (R Z6731 u68 68) u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4456,(R (R Z7535 u88 88) u99 99),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R (R Z5197 u84 84) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2800 u102 102),(R Z6015 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3733,(R (R Z6907 u82 82) u98 98),(R (R Z299 u86 86) u102 102)⟩,⟨Z1082,Z4692,Z1082,Z1082⟩,⟨(R u108 Z2178 108),(R Z5314 u86 86),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u26 Z2984 26),Z6148,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z498,(R Z3981 u84 84),(R (R Z7092 u88 88) u116 116),Z498⟩,⟨(R u26 Z1298 26),Z4810,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2367,Z5461,Z2367,Z2367⟩,⟨Z3189,(R Z6311 u98 98),Z3189,Z3189⟩⟩,⟨⟨Z678,(R (R Z4189 u84 84) u86 86),(R (R (R Z7254 u82 82) u98 98) u116 116),Z678⟩,⟨(R Z1471 u30 30),Z5009,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2538 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R (R Z6535 u98 98) u99 99),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R (R (R Z6754 u68 68) u82 82) u98 98),(R u1 Z101 1)⟩,⟨(R u26 Z882 26),(R (R Z4517 u38 38) u102 102),(R Z7596 u98 98),(R u26 Z882 26)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5219 u84 84),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z2841 127),Z6040,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3773,(R (R Z6949 u88 88) u98 98),(R u79 Z344 79)⟩,⟨Z1168,(R Z4735 u86 86),Z1168,Z1168⟩,⟨(R u108 Z2274 108),(R Z5348 u86 86),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3023 63),(R (R Z6177 u82 82) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4028,(R Z7133 u98 98),(R u79 Z543 79)⟩,⟨Z1371,Z4886,Z1371,Z1371⟩,⟨(R Z2395 u102 102),Z5605,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u94 Z3216 94),(R (R Z6364 u88 88) u98 98),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4228 u84 84),(R Z7293 u88 88),(R u94 Z711 94)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5049,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2594,Z5844,Z2594,Z2594⟩,⟨Z3326,(R Z6566 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3632,(R (R Z6798 u68 68) u88 88),(R u1 Z200 1)⟩,⟨Z972,(R (R Z4598 u38 38) u102 102),(R (R Z7763 u98 98) u116 116),Z972⟩,⟨Z2107,(R (R (R Z5259 u38 38) u84 84) u102 102),Z2107,Z2107⟩,⟨(R Z2883 u40 40),Z6079,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3831,(R Z7031 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨Z1191,(R Z4769 u84 84),Z1191,Z1191⟩,⟨Z2301,(R (R (R Z5382 u38 38) u86 86) u102 102),Z2301,Z2301⟩,⟨(R Z3092 u44 44),(R Z6204 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4080,(R Z7175 u82 82),(R Z587 u44 44)⟩,⟨(R u26 Z1397 26),Z4917,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5720 u38 38) u102 102),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),Z6402,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4268 u86 86),(R (R Z7401 u88 88) u98 98),(R u15 Z735 15)⟩,⟨(R Z1629 u30 30),(R Z5075 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2672 u36 36),(R Z5914 u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3397,Z6616,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R Z6702 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z4312 u86 86),(R Z7506 u88 88),(R u15 Z759 15)⟩,⟨Z1783,(R (R Z5161 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2755,(R Z5980 u68 68),Z2755,Z2755⟩⟩,⟨⟨Z264,Z3697,(R Z6880 u68 68),Z264⟩,⟨Z1025,Z4652,Z1025,Z1025⟩,⟨Z2154,(R Z5295 u84 84),Z2154,Z2154⟩,⟨(R u113 Z2956 113),Z6122,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3880,Z7067,(R u26 Z462 26)⟩,⟨Z1273,(R Z4793 u86 86),Z1273,Z1273⟩,⟨Z2345,(R Z5405 u86 86),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R Z6256 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z643,(R (R Z4156 u38 38) u102 102),(R (R Z7213 u82 82) u88 88),Z643⟩,⟨Z1430,(R Z4948 u86 86),Z1430,Z1430⟩,⟨(R u113 Z2526 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z6463,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R Z6736 u68 68),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),Z4470,(R Z7545 u88 88),(R u79 Z792 79)⟩,⟨(R Z1920 u102 102),(R (R Z5202 u84 84) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6020 u68 68) u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R Z6916 u82 82),(R u15 Z308 15)⟩,⟨Z1089,Z4706,Z1089,Z1089⟩,⟨Z2203,(R Z5320 u86 86),Z2203,Z2203⟩,⟨Z3002,(R Z6158 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R Z508 u90 90),(R Z3986 u86 86),(R Z7097 u98 98),(R Z508 u90 90)⟩,⟨(R u26 Z1308 26),Z4836,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2373 u38 38),(R (R Z5478 u38 38) u102 102),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3199 u30 30),Z6328,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z689,(R Z4194 u84 84),(R (R Z7263 u82 82) u99 99),Z689⟩,⟨(R u94 Z1481 94),(R (R Z5023 u38 38) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2542 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z6540 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R (R Z6763 u68 68) u82 82),(R u65 Z128 65)⟩,⟨Z925,Z4522,(R Z7631 u116 116),Z925⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2850 127),(R Z6048 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3799,(R Z6957 u88 88),Z354⟩,⟨(R Z1177 u88 88),Z4744,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2278 108),(R Z5352 u86 86),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3045 127),(R Z6182 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4036,(R Z7144 u99 99),(R u79 Z551 79)⟩,⟨Z1381,Z4897,Z1381,Z1381⟩,⟨(R Z2399 u102 102),(R (R Z5621 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3220,(R Z6379 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z715,(R Z4236 u84 84),(R (R Z7311 u88 88) u99 99),Z715⟩,⟨Z1553,(R (R Z5057 u84 84) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2598 49),Z5849,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R Z6579 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3639,(R (R Z6805 u68 68) u88 88),(R u1 Z212 1)⟩,⟨Z977,(R (R Z4604 u38 38) u102 102),(R (R Z7767 u98 98) u116 116),Z977⟩,⟨Z2115,(R Z5264 u84 84),Z2115,Z2115⟩,⟨(R u104 Z2899 104),(R Z6091 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,(R Z7037 u82 82),(R u1 Z415 1)⟩,⟨Z1195,(R (R (R Z4775 u38 38) u84 84) u102 102),Z1195,Z1195⟩,⟨Z2313,(R (R (R Z5386 u38 38) u86 86) u102 102),Z2313,Z2313⟩,⟨(R Z3096 u44 44),(R Z6218 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),Z4096,(R Z7187 u82 82),(R Z591 u44 44)⟩,⟨Z1401,(R Z4924 u84 84),Z1401,Z1401⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5724 u38 38) u102 102),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z6412 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4282 u86 86),(R Z7410 u88 88),(R u79 Z742 79)⟩,⟨(R u94 Z1645 94),(R Z5081 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2705 49),Z5930,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3432,Z6626,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z6664 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4292 u86 86),Z7485,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R Z5959 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R Z6817 u68 68),(R u65 Z227 65)⟩,⟨Z982,(R (R Z4610 u38 38) u102 102),(R Z7837 u116 116),Z982⟩,⟨Z2133,(R (R (R Z5278 u38 38) u84 84) u102 102),Z2133,Z2133⟩,⟨(R u49 Z2927 49),Z6100,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3862,(R (R Z7044 u82 82) u99 99),(R u65 Z434 65)⟩,⟨Z1200,(R Z4780 u84 84),Z1200,Z1200⟩,⟨Z2327,(R Z5391 u86 86),Z2327,Z2327⟩,⟨(R u108 Z3109 108),(R (R Z6224 u82 82) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z604 108),Z4112,(R (R Z7199 u82 82) u116 116),(R u108 Z604 108)⟩,⟨(R u26 Z1406 26),(R Z4934 u84 84),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2510 49),Z5747,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z6436,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z6710,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4356,(R (R (R Z7522 u88 88) u98 98) u99 99),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),Z5174,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2774 u38 38),(R (R Z5992 u68 68) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z275,Z3710,(R Z6887 u88 88),Z275⟩,⟨(R Z1071 u86 86),Z4668,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2165 108),(R Z5304 u84 84),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u26 Z2972 26),(R Z6134 u99 99),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u26 Z475 26),Z3885,(R Z7082 u88 88),(R u26 Z475 26)⟩,⟨(R Z1286 u90 90),(R Z4798 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2352,(R Z5412 u86 86),Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6290,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4172,(R (R Z7224 u82 82) u116 116),(R u79 Z656 79)⟩,⟨(R (R Z1444 u84 84) u90 90),Z4980,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2531 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6483 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R Z6746 u68 68),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4490,(R Z7562 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,(R (R Z5207 u84 84) u86 86),Z1990,Z1990⟩,⟨(R u63 Z2814 63),(R Z6028 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3760,Z6934,(R u79 Z328 79)⟩,⟨Z1130,Z4718,Z1130,Z1130⟩,⟨(R u108 Z2225 108),(R Z5326 u86 86),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3013 u90 90),Z6164,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z513 15),Z4006,Z7106,(R u15 Z513 15)⟩,⟨Z1343,(R (R Z4869 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2380,Z5505,Z2380,Z2380⟩,⟨Z3208,Z6346,Z3208,Z3208⟩⟩,⟨⟨(R Z696 u30 30),(R Z4208 u84 84),(R Z7282 u82 82),(R Z696 u30 30)⟩,⟨Z1499,(R (R Z5028 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z5824,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z6556 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3614,(R Z6777 u68 68),Z158⟩,⟨Z961,Z4548,Z7684,Z961⟩,⟨Z2083,(R Z5245 u84 84),Z2083,Z2083⟩,⟨Z2870,(R Z6062 u98 98),Z2870,Z2870⟩⟩,⟨⟨Z370,Z3817,Z6980,Z370⟩,⟨Z1184,Z4753,Z1184,Z1184⟩,⟨(R u108 Z2284 108),(R Z5362 u86 86),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3062 127),(R (R Z6194 u82 82) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z565,Z4048,Z7168,Z565⟩,⟨Z1389,Z4903,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5673 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z6392 u88 88) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4248 u84 84),(R Z7340 u116 116),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5067 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2654,Z5869,Z2654,Z2654⟩,⟨Z3375,(R (R Z6592 u99 99) u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3455,Z6672,(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R Z4300 u86 86),(R Z7497 u88 88),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5129 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z5964 u68 68) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3666,(R (R Z6844 u68 68) u98 98),(R u65 Z238 65)⟩,⟨Z986,(R (R Z4618 u38 38) u102 102),Z7851,Z986⟩,⟨Z2141,(R (R (R Z5282 u38 38) u84 84) u102 102),Z2141,Z2141⟩,⟨(R u113 Z2940 113),Z6110,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R (R Z7050 u82 82) u116 116),(R u65 Z446 65)⟩,⟨Z1235,(R Z4784 u86 86),Z1235,Z1235⟩,⟨Z2331,(R Z5397 u86 86),Z2331,Z2331⟩,⟨(R Z3119 u116 116),(R Z6232 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z618,(R Z4124 u84 84),(R (R Z7203 u82 82) u88 88),Z618⟩,⟨(R u26 Z1410 26),(R Z4939 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2516 49),Z5751,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),Z6444,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R (R Z6717 u68 68) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R (R Z4436 u38 38) u102 102),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R (R Z5193 u84 84) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6000 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3721,(R (R Z6903 u82 82) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1077,Z4680,Z1077,Z1077⟩,⟨Z2172,(R Z5310 u84 84),Z2172,Z2172⟩,⟨(R u26 Z2980 26),Z6140,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z486,Z3959,(R Z7087 u88 88),Z486⟩,⟨(R u26 Z1292 26),Z4806,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2360,(R Z5416 u86 86),Z2360,Z2360⟩,⟨Z3177,Z6298,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4184,(R Z7237 u82 82),Z669⟩,⟨(R Z1468 u30 30),(R (R Z4993 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2535 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z6490,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,(R (R (R Z6750 u68 68) u82 82) u88 88),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4500,(R Z7566 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5215 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),(R Z6034 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3764,Z6945,(R u79 Z340 79)⟩,⟨Z1153,Z4732,Z1153,Z1153⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5344 u86 86),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3017 u90 90),(R Z6172 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4016 u38 38) u102 102),Z7117,(R u15 Z525 15)⟩,⟨Z1366,(R (R Z4873 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2387,Z5601,Z2387,Z2387⟩,⟨(R u94 Z3212 94),(R Z6356 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4220 u38 38) u84 84) u102 102),(R (R Z7290 u82 82) u116 116),(R u94 Z705 94)⟩,⟨(R u94 Z1542 94),Z5038,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2551 49),Z5839,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,(R Z6562 u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3618,(R (R Z6793 u68 68) u88 88),(R Z167 u36 36)⟩,⟨(R Z967 u84 84),(R (R Z4593 u38 38) u102 102),(R Z7755 u98 98),(R Z967 u84 84)⟩,⟨Z2096,(R Z5254 u84 84),Z2096,Z2096⟩,⟨(R Z2880 u40 40),(R Z6067 u99 99),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z379 u40 40),Z3828,(R Z7000 u98 98),(R Z379 u40 40)⟩,⟨Z1188,Z4765,Z1188,Z1188⟩,⟨(R u108 Z2291 108),(R Z5369 u86 86),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3073,(R (R Z6199 u82 82) u99 99),Z3073,Z3073⟩⟩,⟨⟨Z579,(R Z4058 u86 86),Z7172,Z579⟩,⟨Z1394,(R (R Z4912 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5717 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6396 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4262 u86 86),Z7387,(R u15 Z731 15)⟩,⟨Z1606,(R Z5071 u84 84),Z1606,Z1606⟩,⟨(R Z2668 u36 36),(R Z5886 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3393,(R Z6600 u99 99),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z6696,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z4306 u86 86),(R (R Z7502 u88 88) u98 98),(R u79 Z755 79)⟩,⟨(R Z1736 u36 36),(R (R Z5158 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2744 113),(R (R Z5975 u68 68) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z250,Z3684,(R Z6870 u68 68),Z250⟩,⟨Z990,Z4634,Z990,Z990⟩,⟨Z2145,(R Z5289 u84 84),Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6116 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R Z7058 u98 98),(R u65 Z452 65)⟩,⟨Z1251,(R (R (R Z4790 u38 38) u86 86) u102 102),Z1251,Z1251⟩,⟨Z2342,(R Z5401 u86 86),Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z6246,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4142,(R (R Z7209 u82 82) u88 88),(R u15 Z632 15)⟩,⟨Z1414,(R Z4945 u86 86),Z1414,Z1414⟩,⟨(R u49 Z2522 49),(R (R Z5792 u38 38) u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3261 127),(R Z6456 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R Z6732 u68 68),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z4458,(R (R Z7537 u88 88) u99 99),(R u79 Z789 79)⟩,⟨Z1897,(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102),Z1897,Z1897⟩,⟨(R Z2801 u86 86),(R Z6016 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z300,Z3735,(R Z6913 u82 82),Z300⟩,⟨Z1083,Z4694,Z1083,Z1083⟩,⟨Z2181,(R Z5315 u86 86),Z2181,Z2181⟩,⟨Z2986,Z6154,Z2986,Z2986⟩⟩,⟨⟨Z503,(R Z3982 u84 84),(R Z7093 u88 88),Z503⟩,⟨(R u26 Z1302 26),Z4811,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2369 u38 38),(R (R Z5474 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3191,(R Z6312 u98 98),Z3191,Z3191⟩⟩,⟨⟨Z680,(R (R Z4190 u84 84) u86 86),(R (R Z7255 u82 82) u98 98),Z680⟩,⟨(R u94 Z1478 94),Z5010,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2539 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3293 127),(R (R Z6536 u98 98) u99 99),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R (R Z6760 u68 68) u82 82),(R u1 Z103 1)⟩,⟨Z887,(R (R Z4518 u38 38) u102 102),(R Z7604 u99 99),Z887⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5220 u84 84),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2846 127),Z6044,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3774,(R Z6951 u88 88),(R u79 Z346 79)⟩,⟨Z1171,Z4738,Z1171,Z1171⟩,⟨(R u108 Z2275 108),(R Z5349 u86 86),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3024 63),(R (R Z6178 u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4030,(R (R Z7134 u98 98) u116 116),(R u79 Z544 79)⟩,⟨Z1375,Z4887,Z1375,Z1375⟩,⟨(R Z2396 u102 102),Z5606,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3217,(R (R Z6368 u88 88) u99 99),Z3217,Z3217⟩⟩,⟨⟨Z712,(R Z4230 u84 84),(R Z7304 u116 116),Z712⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5051,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2595 49),Z5845,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,(R Z6568 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3633,(R (R Z6802 u68 68) u88 88),(R u1 Z201 1)⟩,⟨Z973,(R (R Z4600 u38 38) u102 102),(R Z7764 u98 98),Z973⟩,⟨Z2108,(R Z5261 u84 84),Z2108,Z2108⟩,⟨(R Z2884 u40 40),Z6080,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z406,Z3832,Z7033,Z406⟩,⟨Z1192,(R Z4771 u84 84),Z1192,Z1192⟩,⟨Z2302,(R (R (R Z5383 u38 38) u86 86) u102 102),Z2302,Z2302⟩,⟨Z3093,(R Z6210 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4085 u38 38) u102 102),(R Z7176 u82 82),(R Z588 u44 44)⟩,⟨(R u26 Z1398 26),Z4918,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5721 u38 38) u102 102),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3242 63),Z6404,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4270 u86 86),(R Z7407 u88 88),(R u15 Z736 15)⟩,⟨(R Z1630 u30 30),(R Z5076 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2673 u36 36),(R Z5915 u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3399,(R Z6620 u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z6703 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R (R Z4334 u38 38) u102 102),(R Z7508 u88 88),(R u15 Z760 15)⟩,⟨Z1785,(R (R Z5162 u38 38) u102 102),Z1785,Z1785⟩,⟨Z2762,(R Z5983 u68 68),Z2762,Z2762⟩⟩,⟨⟨Z268,Z3699,(R (R Z6881 u68 68) u116 116),Z268⟩,⟨Z1046,Z4656,Z1046,Z1046⟩,⟨Z2155,(R Z5296 u84 84),Z2155,Z2155⟩,⟨(R u113 Z2958 113),Z6124,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3881,(R Z7068 u88 88),(R u26 Z465 26)⟩,⟨Z1274,(R Z4794 u86 86),Z1274,Z1274⟩,⟨Z2347,(R Z5406 u86 86),Z2347,Z2347⟩,⟨(R u127 Z3152 127),Z6264,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4158,(R (R Z7214 u82 82) u88 88),(R u79 Z645 79)⟩,⟨Z1439,(R Z4949 u86 86),Z1439,Z1439⟩,⟨(R u113 Z2527 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z6471,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R (R Z6738 u68 68) u98 98),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R (R Z4478 u38 38) u102 102),(R Z7553 u88 88),(R u79 Z794 79)⟩,⟨(R Z1922 u102 102),(R (R Z5203 u84 84) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6022 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R Z6918 u88 88),(R u15 Z309 15)⟩,⟨Z1092,Z4708,Z1092,Z1092⟩,⟨Z2204,(R Z5321 u86 86),Z2204,Z2204⟩,⟨Z3003,(R Z6159 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R Z509 u90 90),(R Z3988 u86 86),(R Z7098 u99 99),(R Z509 u90 90)⟩,⟨(R (R u26 Z1309 26) u30 30),(R (R Z4850 u38 38) u102 102),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R Z2374 u38 38),(R (R Z5479 u38 38) u102 102),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3200 u30 30),Z6334,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4196 u84 84),(R (R Z7264 u82 82) u99 99),(R Z692 u30 30)⟩,⟨(R u94 Z1482 94),(R (R Z5024 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2543 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z6546 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3593,(R Z6764 u68 68),(R (R Z139 u68 68) u99 99)⟩,⟨Z926,Z4534,Z7632,Z926⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5240 u84 84),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2852 127),Z6050,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z356,Z3800,(R Z6958 u88 88),Z356⟩,⟨(R Z1179 u88 88),Z4748,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5356 u86 86),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3049 127),(R Z6184 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4038,Z7148,(R u79 Z555 79)⟩,⟨Z1382,Z4898,Z1382,Z1382⟩,⟨(R Z2400 u102 102),Z5636,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u94 Z3221 94),(R Z6380 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4238 u84 84),(R (R Z7317 u88 88) u116 116),(R u94 Z716 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5058 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2608 49),Z5850,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3353,(R Z6580 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3641,(R Z6806 u68 68),(R u1 Z213 1)⟩,⟨Z978,(R (R Z4605 u38 38) u102 102),(R Z7768 u98 98),Z978⟩,⟨Z2116,(R Z5265 u84 84),Z2116,Z2116⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6092 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z421 1),Z3858,(R Z7038 u82 82),(R u1 Z421 1)⟩,⟨Z1196,(R Z4776 u84 84),Z1196,Z1196⟩,⟨Z2314,(R (R (R Z5387 u38 38) u86 86) u102 102),Z2314,Z2314⟩,⟨(R Z3097 u44 44),(R Z6220 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z594,Z4098,(R (R Z7188 u82 82) u88 88),Z594⟩,⟨Z1402,(R Z4926 u84 84),Z1402,Z1402⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5725,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3249 127),(R Z6416 u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4284 u86 86),Z7421,(R u79 Z743 79)⟩,⟨(R u94 Z1648 94),(R Z5083 u86 86),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u49 Z2706 49),(R Z5942 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3433,Z6628,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z6667,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4294 u86 86),Z7488,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5093 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),(R Z5960 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R (R Z6826 u68 68) u116 116),(R u65 Z232 65)⟩,⟨Z983,(R (R Z4612 u38 38) u102 102),Z7839,Z983⟩,⟨Z2134,(R (R (R Z5279 u38 38) u84 84) u102 102),Z2134,Z2134⟩,⟨(R u49 Z2929 49),(R Z6102 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,(R Z7045 u82 82),(R u65 Z437 65)⟩,⟨Z1201,(R Z4781 u84 84),Z1201,Z1201⟩,⟨Z2328,(R Z5393 u86 86),Z2328,Z2328⟩,⟨Z3110,(R Z6226 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u108 Z607 108),Z4116,(R Z7200 u82 82),(R u108 Z607 108)⟩,⟨(R u26 Z1407 26),(R Z4935 u84 84),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2511 49),Z5748,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6438 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z6712,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4368,(R (R Z7523 u88 88) u98 98),(R u15 Z765 15)⟩,⟨Z1871,Z5175,Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R (R Z5994 u68 68) u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z284,Z3716,Z6899,Z284⟩,⟨(R Z1072 u86 86),Z4672,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2166 108),(R Z5307 u84 84),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2977,(R Z6135 u99 99),Z2977,Z2977⟩⟩,⟨⟨(R u26 Z476 26),Z3886,(R Z7083 u88 88),(R u26 Z476 26)⟩,⟨Z1287,Z4801,Z1287,Z1287⟩,⟨Z2354,(R Z5413 u86 86),Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6292,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4174,(R Z7226 u82 82),(R u79 Z657 79)⟩,⟨(R Z1445 u84 84),(R (R Z4982 u38 38) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2532 113),(R (R Z5804 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z6484 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z3559,(R Z6747 u68 68),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4494,(R Z7563 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5211 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),Z6030,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3761,(R Z6936 u98 98),(R u79 Z331 79)⟩,⟨Z1133,Z4720,Z1133,Z1133⟩,⟨Z2231,(R Z5340 u86 86),Z2231,Z2231⟩,⟨(R Z3014 u90 90),Z6166,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4008,(R Z7108 u98 98),(R u15 Z517 15)⟩,⟨Z1362,(R (R Z4870 u38 38) u102 102),Z1362,Z1362⟩,⟨Z2381,Z5506,Z2381,Z2381⟩,⟨Z3209,(R Z6350 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z697 u30 30),(R Z4210 u84 84),(R (R Z7287 u82 82) u116 116),(R Z697 u30 30)⟩,⟨(R u94 Z1529 94),Z5031,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2548 49),Z5828,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R (R Z6558 u98 98) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3615,(R Z6778 u68 68),(R Z163 u36 36)⟩,⟨(R Z964 u84 84),Z4550,(R Z7686 u116 116),(R Z964 u84 84)⟩,⟨Z2084,(R Z5246 u84 84),Z2084,Z2084⟩,⟨Z2872,(R Z6063 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R Z375 u40 40),Z3823,Z6981,(R Z375 u40 40)⟩,⟨Z1185,Z4757,Z1185,Z1185⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3063 127),(R (R Z6195 u82 82) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z567,Z4052,Z7169,Z567⟩,⟨Z1390,(R Z4904 u84 84),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5675 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6393 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4252 u84 84),Z7342,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5068 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2656,Z5870,Z2656,Z2656⟩,⟨Z3378,(R Z6594 u99 99),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R Z6691 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4302 u86 86),(R (R Z7498 u88 88) u116 116),(R u79 Z752 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5139 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R Z5968 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,(R (R Z6847 u68 68) u98 98),(R u65 Z239 65)⟩,⟨Z987,(R (R Z4620 u38 38) u102 102),Z987,Z987⟩,⟨Z2142,(R (R (R Z5283 u38 38) u84 84) u102 102),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6112,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R Z7051 u82 82),(R u65 Z447 65)⟩,⟨(R u26 Z1236 26),(R Z4786 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2338,(R Z5398 u86 86),Z2338,Z2338⟩,⟨Z3124,Z6236,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R Z4126 u86 86),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u15 Z619 15)⟩,⟨Z1411,(R Z4941 u86 86),Z1411,Z1411⟩,⟨(R u49 Z2517 49),(R (R Z5789 u38 38) u102 102),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3258 127),Z6446,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z6719 u68 68),Z35⟩,⟨(R u79 Z785 79),Z4444,(R (R Z7529 u88 88) u98 98),(R u79 Z785 79)⟩,⟨(R Z1893 u38 38),(R (R Z5195 u84 84) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z6007 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3722,(R Z6904 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨Z1079,Z4684,Z1079,Z1079⟩,⟨(R u108 Z2174 108),(R Z5311 u84 84),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u26 Z2981 26),Z6146,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z492,Z3976,(R Z7089 u88 88),Z492⟩,⟨(R u26 Z1296 26),Z4808,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2361,(R Z5417 u86 86),Z2361,Z2361⟩,⟨Z3183,Z6304,Z3183,Z3183⟩⟩,⟨⟨Z671,Z4186,(R (R Z7251 u82 82) u98 98),Z671⟩,⟨(R Z1469 u30 30),(R (R Z5003 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2536 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z6492,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R (R Z6751 u68 68) u82 82),(R u1 Z91 1)⟩,⟨(R u26 Z875 26),Z4506,Z7577,(R u26 Z875 26)⟩,⟨(R u104 Z2013 104),(R Z5217 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2837 127),(R Z6035 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3765,(R Z6946 u88 88),(R u79 Z341 79)⟩,⟨Z1154,Z4733,Z1154,Z1154⟩,⟨(R u108 Z2271 108),(R Z5345 u86 86),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3018,(R Z6174 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4018,(R Z7129 u98 98),(R u15 Z531 15)⟩,⟨Z1369,(R (R Z4874 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2390,Z5603,Z2390,Z2390⟩,⟨(R u94 Z3213 94),(R (R Z6361 u88 88) u98 98),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4224 u84 84),(R (R Z7291 u82 82) u116 116),(R u94 Z707 94)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5047,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2572 113),Z5842,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R Z6563 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z194,Z3619,(R (R Z6794 u68 68) u88 88),Z194⟩,⟨Z969,(R (R Z4594 u38 38) u102 102),(R (R Z7756 u98 98) u116 116),Z969⟩,⟨Z2104,(R Z5255 u84 84),Z2104,Z2104⟩,⟨Z2881,(R Z6068 u99 99),Z2881,Z2881⟩⟩,⟨⟨(R u104 Z383 104),Z3829,Z7015,(R u104 Z383 104)⟩,⟨Z1189,Z4766,Z1189,Z1189⟩,⟨Z2295,(R Z5370 u86 86),Z2295,Z2295⟩,⟨Z3082,(R (R Z6200 u82 82) u99 99),Z3082,Z3082⟩⟩,⟨⟨Z582,(R Z4060 u86 86),(R Z7173 u82 82),Z582⟩,⟨(R u26 Z1395 26),Z4913,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5718 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6398 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4264 u86 86),(R Z7398 u88 88),(R u15 Z732 15)⟩,⟨(R Z1627 u30 30),(R Z5072 u84 84),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2670 u36 36),(R Z5887 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3394,Z6608,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z6697,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z4308 u86 86),(R (R Z7503 u88 88) u99 99),(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),(R (R Z5159 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z5976 u68 68) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z255,Z3686,(R Z6873 u68 68),Z255⟩,⟨Z992,Z4636,Z992,Z992⟩,⟨Z2146,(R Z5293 u84 84),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6118,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,Z3877,Z7062,Z455⟩,⟨Z1254,(R Z4791 u86 86),Z1254,Z1254⟩,⟨Z2343,(R Z5402 u86 86),Z2343,Z2343⟩,⟨(R u63 Z3138 63),Z6248,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4144,(R (R Z7211 u82 82) u88 88),(R u15 Z633 15)⟩,⟨Z1426,(R Z4946 u86 86),Z1426,Z1426⟩,⟨(R u49 Z2524 49),(R (R Z5796 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3262 127),(R Z6459 u99 99),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R (R Z6734 u68 68) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),Z4460,(R (R Z7538 u88 88) u99 99),(R u79 Z790 79)⟩,⟨(R Z1918 u102 102),(R (R Z5200 u84 84) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6018 u68 68) u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3741,(R (R Z6914 u82 82) u116 116),(R u15 Z302 15)⟩,⟨Z1086,Z4696,Z1086,Z1086⟩,⟨(R Z2187 u98 98),(R Z5316 u86 86),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2992,Z6155,Z2992,Z2992⟩⟩,⟨⟨(R Z506 u90 90),(R Z3983 u84 84),(R Z7094 u88 88),(R Z506 u90 90)⟩,⟨(R u26 Z1303 26),Z4812,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2370 u38 38),(R (R Z5476 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3194,(R Z6316 u99 99),Z3194,Z3194⟩⟩,⟨⟨Z684,(R (R Z4191 u84 84) u86 86),(R (R Z7256 u82 82) u98 98),Z684⟩,⟨(R u94 Z1479 94),(R (R Z5021 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2540 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R Z6538 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R (R (R Z6761 u68 68) u82 82) u116 116),(R u1 Z104 1)⟩,⟨Z917,(R (R Z4519 u38 38) u102 102),Z7622,Z917⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5221 u84 84),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2847 127),(R Z6046 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3793,(R Z6955 u88 88),Z349⟩,⟨Z1174,Z4740,Z1174,Z1174⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5350 u86 86),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3025 63),(R (R Z6179 u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4032,(R Z7136 u98 98),(R u79 Z545 79)⟩,⟨Z1376,Z4888,Z1376,Z1376⟩,⟨Z2397,(R (R Z5618 u38 38) u102 102),Z2397,Z2397⟩,⟨(R u94 Z3218 94),(R Z6371 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4232 u84 84),(R Z7307 u88 88),(R u94 Z713 94)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5052,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2596 49),Z5847,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,(R Z6571 u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3635,(R (R (R Z6803 u68 68) u88 88) u116 116),(R u1 Z206 1)⟩,⟨Z974,(R (R Z4601 u38 38) u102 102),(R Z7765 u98 98),Z974⟩,⟨Z2109,(R Z5262 u84 84),Z2109,Z2109⟩,⟨(R Z2885 u40 40),Z6087,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3847,(R Z7034 u116 116),(R u1 Z411 1)⟩,⟨Z1193,(R Z4772 u84 84),Z1193,Z1193⟩,⟨Z2303,(R (R (R Z5384 u38 38) u86 86) u102 102),Z2303,Z2303⟩,⟨(R Z3094 u44 44),(R Z6211 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4086 u38 38) u102 102),(R (R Z7185 u82 82) u116 116),(R Z589 u44 44)⟩,⟨Z1399,(R (R Z4921 u84 84) u86 86),Z1399,Z1399⟩,⟨(R Z2477 u44 44),(R (R Z5722 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3244 63),(R Z6410 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4278 u38 38) u86 86) u102 102),(R (R Z7408 u88 88) u116 116),(R u15 Z737 15)⟩,⟨Z1631,(R Z5077 u86 86),Z1631,Z1631⟩,⟨Z2700,(R Z5918 u99 99),Z2700,Z2700⟩,⟨Z3417,Z6623,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z6704 u116 116),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R (R Z4336 u38 38) u102 102),(R (R Z7509 u88 88) u116 116),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R (R Z5163 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,(R Z5984 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R Z269 u38 38),Z3701,(R (R Z6882 u68 68) u116 116),(R Z269 u38 38)⟩,⟨Z1048,Z4657,Z1048,Z1048⟩,⟨Z2156,(R Z5297 u84 84),Z2156,Z2156⟩,⟨Z2961,(R Z6130 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u26 Z471 26),Z3882,Z7078,(R u26 Z471 26)⟩,⟨(R Z1282 u90 90),(R Z4795 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2348,(R Z5408 u86 86),Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z6272,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4164,(R Z7215 u82 82),(R u79 Z646 79)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z4950 u86 86),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2528 113),(R (R Z5800 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z6472,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,(R Z6742 u68 68),(R u1 Z43 1)⟩,⟨Z811,(R (R Z4480 u38 38) u102 102),(R Z7555 u88 88),Z811⟩,⟨Z1923,(R (R Z5204 u84 84) u86 86),Z1923,Z1923⟩,⟨Z2806,(R Z6023 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z3756,Z6920,(R u15 Z315 15)⟩,⟨Z1095,Z4712,Z1095,Z1095⟩,⟨(R Z2212 u44 44),(R Z5323 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3005,(R Z6160 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z510 u90 90),Z3990,Z7101,(R Z510 u90 90)⟩,⟨(R (R u26 Z1311 26) u30 30),Z4856,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2375,Z5484,Z2375,Z2375⟩,⟨(R Z3201 u30 30),Z6336,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z693,(R Z4202 u84 84),(R (R Z7269 u82 82) u116 116),Z693⟩,⟨(R u94 Z1483 94),(R (R Z5025 u38 38) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2544 49),Z5817,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R Z6547 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z146,Z3595,(R (R Z6765 u68 68) u88 88),Z146⟩,⟨Z940,Z4538,(R Z7646 u98 98),Z940⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5241 u84 84),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2855,Z6052,Z2855,Z2855⟩⟩,⟨⟨Z359,Z3810,Z6969,Z359⟩,⟨(R Z1180 u88 88),Z4749,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2280 108),(R Z5359 u86 86),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3050 127),(R Z6186 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4040,Z7159,(R u79 Z556 79)⟩,⟨Z1383,Z4899,Z1383,Z1383⟩,⟨Z2401,Z5643,Z2401,Z2401⟩,⟨(R u94 Z3222 94),(R Z6387 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4240 u84 84),(R Z7318 u88 88),(R u94 Z717 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5062 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z5851,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,(R Z6587 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3642,(R Z6814 u68 68),(R u65 Z221 65)⟩,⟨Z979,(R (R Z4606 u38 38) u102 102),(R Z7783 u99 99),Z979⟩,⟨Z2121,(R Z5266 u84 84),Z2121,Z2121⟩,⟨Z2912,Z6095,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),Z3859,(R (R Z7039 u82 82) u88 88),(R u1 Z423 1)⟩,⟨Z1197,(R Z4777 u84 84),Z1197,Z1197⟩,⟨Z2318,(R (R (R Z5388 u38 38) u86 86) u102 102),Z2318,Z2318⟩,⟨(R u108 Z3100 108),(R (R Z6221 u82 82) u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4100,(R Z7190 u82 82),(R u108 Z595 108)⟩,⟨Z1403,(R (R (R Z4928 u38 38) u84 84) u102 102),Z1403,Z1403⟩,⟨(R u108 Z2492 108),Z5735,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3250 127),Z6420,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4286 u86 86),Z7433,(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),(R Z5084 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2707 49),Z5946,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3434,Z6659,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z6668,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4296 u86 86),(R Z7489 u88 88),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5116,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,(R Z6828 u68 68),(R u65 Z233 65)⟩,⟨Z984,(R (R Z4614 u38 38) u102 102),(R Z7841 u116 116),Z984⟩,⟨Z2135,(R (R (R Z5280 u38 38) u84 84) u102 102),Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R Z6104 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,(R Z7047 u82 82),(R u65 Z440 65)⟩,⟨Z1202,(R Z4782 u84 84),Z1202,Z1202⟩,⟨Z2329,(R Z5394 u86 86),Z2329,Z2329⟩,⟨(R u108 Z3113 108),(R Z6228 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4120,(R Z7201 u82 82),(R u108 Z610 108)⟩,⟨(R u26 Z1408 26),(R Z4936 u84 84),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2514 49),Z5749,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6440 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R Z6713 u68 68),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z4422,(R (R Z7525 u88 88) u98 98),(R u15 Z766 15)⟩,⟨Z1886,Z5185,Z1886,Z1886⟩,⟨(R Z2777 u38 38),(R (R Z5996 u68 68) u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3718,(R Z6901 u82 82),(R Z294 u86 86)⟩,⟨(R Z1074 u86 86),Z4676,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2168,(R Z5308 u84 84),Z2168,Z2168⟩,⟨(R u26 Z2978 26),(R Z6136 u99 99),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z478 26),Z3895,(R (R Z7085 u88 88) u98 98),(R u26 Z478 26)⟩,⟨(R u26 Z1290 26),Z4802,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2355,(R Z5414 u86 86),Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z6294 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4176,(R (R Z7235 u82 82) u116 116),(R u79 Z659 79)⟩,⟨(R (R Z1446 u84 84) u90 90),Z4988,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2533 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z6487,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R (R Z6748 u68 68) u82 82),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4496,(R (R Z7564 u88 88) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),(R (R (R Z5213 u38 38) u84 84) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),Z6031,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3762,(R Z6943 u116 116),(R u79 Z334 79)⟩,⟨Z1141,Z4724,Z1141,Z1141⟩,⟨(R Z2241 u99 99),(R Z5341 u86 86),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3015 u90 90),Z6168,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4014 u38 38) u102 102),Z7112,(R u15 Z518 15)⟩,⟨Z1363,(R (R Z4871 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2384,(R (R Z5589 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u94 Z3210 94),(R Z6352 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z702,(R Z4212 u84 84),(R Z7288 u82 82),Z702⟩,⟨(R u94 Z1530 94),Z5032,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2549 49),Z5830,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R (R Z6559 u98 98) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3616,(R (R Z6790 u68 68) u116 116),(R Z164 u36 36)⟩,⟨(R Z965 u84 84),(R (R Z4590 u38 38) u102 102),Z7687,(R Z965 u84 84)⟩,⟨Z2086,(R Z5247 u84 84),Z2086,Z2086⟩,⟨Z2874,(R Z6064 u98 98),Z2874,Z2874⟩⟩,⟨⟨(R Z377 u40 40),Z3826,(R Z6997 u98 98),(R Z377 u40 40)⟩,⟨Z1186,(R (R Z4759 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5366 u86 86),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3068,(R (R Z6196 u82 82) u98 98),Z3068,Z3068⟩⟩,⟨⟨Z573,(R Z4054 u84 84),(R Z7170 u116 116),Z573⟩,⟨Z1392,(R Z4905 u86 86),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5676 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6394 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4254 u86 86),(R Z7356 u98 98),(R u15 Z729 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5069 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2660,Z5872,Z2660,Z2660⟩,⟨Z3380,(R Z6595 u99 99),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z6692 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4304 u86 86),(R Z7499 u88 88),(R u79 Z753 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5141,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R Z5972 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3670,(R (R Z6855 u68 68) u99 99),Z244⟩,⟨Z988,Z4621,Z988,Z988⟩,⟨Z2143,(R (R (R Z5284 u38 38) u84 84) u102 102),Z2143,Z2143⟩,⟨(R u113 Z2946 113),(R Z6114 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3874,(R Z7052 u82 82),(R u65 Z449 65)⟩,⟨(R u26 Z1239 26),(R Z4787 u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2339,(R Z5399 u86 86),Z2339,Z2339⟩,⟨(R u63 Z3126 63),Z6242,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4128 u86 86),(R (R (R Z7206 u82 82) u88 88) u99 99),(R u15 Z621 15)⟩,⟨Z1412,(R (R (R Z4943 u38 38) u86 86) u102 102),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z6448,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3515,(R Z6729 u68 68),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4454,(R (R Z7530 u88 88) u98 98),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R (R Z5196 u84 84) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,(R Z6008 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3724,(R Z6905 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨Z1080,Z4688,Z1080,Z1080⟩,⟨(R u108 Z2175 108),(R Z5312 u84 84),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u26 Z2983 26),Z6147,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z496,Z3978,(R Z7091 u88 88),Z496⟩,⟨(R u26 Z1297 26),Z4809,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2364,(R (R Z5455 u38 38) u102 102),Z2364,Z2364⟩,⟨Z3185,(R Z6310 u98 98),Z3185,Z3185⟩⟩,⟨⟨Z676,Z4188,(R (R Z7253 u82 82) u98 98),Z676⟩,⟨(R Z1470 u30 30),Z5005,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2537 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R (R Z6534 u98 98) u99 99),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R (R Z6752 u68 68) u82 82),(R u1 Z92 1)⟩,⟨(R u26 Z881 26),Z4512,(R Z7593 u98 98),(R u26 Z881 26)⟩,⟨(R Z2029 u99 99),(R Z5218 u84 84),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z2840 127),(R Z6036 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3771,(R Z6947 u88 88),(R u79 Z343 79)⟩,⟨Z1167,(R Z4734 u84 84),Z1167,Z1167⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5346 u86 86),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3019 63),(R Z6176 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4024,(R Z7131 u98 98),(R u79 Z539 79)⟩,⟨Z1370,(R (R Z4875 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2393,Z5604,Z2393,Z2393⟩,⟨Z3214,(R (R Z6363 u88 88) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u94 Z709 94),(R Z4226 u84 84),(R Z7292 u82 82),(R u94 Z709 94)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5048,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z5843,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3325,(R Z6564 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3620,(R (R (R Z6796 u68 68) u88 88) u98 98),(R u1 Z199 1)⟩,⟨Z971,(R (R Z4596 u38 38) u102 102),(R Z7758 u98 98),Z971⟩,⟨Z2105,(R Z5257 u84 84),Z2105,Z2105⟩,⟨(R Z2882 u40 40),Z6072,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u104 Z394 104),Z3830,Z7026,(R u104 Z394 104)⟩,⟨Z1190,(R (R Z4768 u84 84) u86 86),Z1190,Z1190⟩,⟨Z2300,(R Z5371 u86 86),Z2300,Z2300⟩,⟨Z3086,(R Z6202 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z586,Z4072,(R (R Z7174 u82 82) u88 88),Z586⟩,⟨(R u26 Z1396 26),Z4914,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2454,(R (R Z5719 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R Z6399 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4266 u86 86),(R Z7399 u88 88),(R u15 Z734 15)⟩,⟨(R Z1628 u30 30),(R Z5073 u86 86),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2671 u36 36),Z5890,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3395,Z6615,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z6700,(R u65 Z23 65)⟩,⟨Z758,(R Z4310 u86 86),(R Z7504 u88 88),Z758⟩,⟨Z1782,(R (R Z5160 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2753,(R Z5978 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z261,Z3688,(R (R Z6878 u68 68) u116 116),Z261⟩,⟨Z1023,Z4648,Z1023,Z1023⟩,⟨Z2153,(R Z5294 u84 84),Z2153,Z2153⟩,⟨(R u113 Z2955 113),Z6120,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z3879,Z7066,Z459⟩,⟨Z1261,(R Z4792 u86 86),Z1261,Z1261⟩,⟨Z2344,(R Z5404 u86 86),Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z6255 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4154 u38 38) u102 102),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u15 Z634 15)⟩,⟨Z1427,(R Z4947 u86 86),Z1427,Z1427⟩,⟨(R u113 Z2525 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R Z6460 u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R Z6735 u68 68),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z4468,(R Z7544 u88 88),(R u79 Z791 79)⟩,⟨(R Z1919 u102 102),(R (R Z5201 u84 84) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6019 u68 68) u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3742,(R Z6915 u82 82),(R u15 Z305 15)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z2189,(R (R (R Z5318 u38 38) u86 86) u102 102),Z2189,Z2189⟩,⟨Z2997,Z6156,Z2997,Z2997⟩⟩,⟨⟨Z507,(R Z3984 u84 84),Z7095,Z507⟩,⟨(R u26 Z1304 26),(R (R Z4829 u38 38) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2371,(R (R Z5477 u38 38) u102 102),Z2371,Z2371⟩,⟨Z3198,Z6320,Z3198,Z3198⟩⟩,⟨⟨Z686,(R (R Z4192 u84 84) u86 86),(R (R (R Z7262 u82 82) u99 99) u116 116),Z686⟩,⟨(R u94 Z1480 94),(R (R Z5022 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2541,(R (R Z5814 u38 38) u102 102),Z2541,Z2541⟩,⟨(R u127 Z3295 127),(R Z6539 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R (R Z6762 u68 68) u82 82),(R u65 Z126 65)⟩,⟨Z922,(R (R Z4520 u38 38) u102 102),(R Z7630 u116 116),Z922⟩,⟨(R u104 Z2065 104),(R Z5236 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2849 127),(R Z6047 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3794,(R (R Z6956 u88 88) u116 116),Z353⟩,⟨(R Z1176 u88 88),(R (R Z4742 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5351 u86 86),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3037 63),(R (R Z6180 u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4034,(R Z7141 u99 99),(R u79 Z550 79)⟩,⟨Z1377,Z4891,Z1377,Z1377⟩,⟨(R Z2398 u102 102),(R (R Z5619 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3219 94),(R Z6372 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4234 u84 84),(R Z7308 u88 88),(R u94 Z714 94)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5054,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2597 49),Z5848,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R Z6572 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3637,(R (R Z6804 u68 68) u88 88),(R u1 Z207 1)⟩,⟨Z976,(R (R Z4602 u38 38) u102 102),(R (R Z7766 u98 98) u116 116),Z976⟩,⟨Z2110,(R Z5263 u84 84),Z2110,Z2110⟩,⟨(R u104 Z2888 104),Z6088,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,Z7036,(R u1 Z414 1)⟩,⟨Z1194,(R Z4773 u84 84),Z1194,Z1194⟩,⟨Z2312,(R (R (R Z5385 u38 38) u86 86) u102 102),Z2312,Z2312⟩,⟨(R Z3095 u44 44),(R Z6212 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4088 u38 38) u102 102),(R Z7186 u82 82),(R Z590 u44 44)⟩,⟨Z1400,(R Z4922 u84 84),Z1400,Z1400⟩,⟨(R Z2478 u40 40),(R (R Z5723 u38 38) u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R Z6411 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4280 u38 38) u86 86) u102 102),(R Z7409 u88 88),(R u15 Z741 15)⟩,⟨(R u94 Z1644 94),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2701 49),Z5922,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,Z6624,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z6706 u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4344,(R Z7510 u88 88),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R (R Z5164 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2768,(R (R Z5990 u68 68) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z270 u38 38),Z3703,(R Z6884 u82 82),(R Z270 u38 38)⟩,⟨Z1063,Z4660,Z1063,Z1063⟩,⟨(R Z2159 u44 44),(R Z5300 u84 84),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,(R Z6131 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z472,Z3883,Z7080,Z472⟩,⟨(R Z1283 u90 90),(R Z4796 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2349,(R Z5409 u86 86),Z2349,Z2349⟩,⟨(R u127 Z3154 127),Z6280,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4168,(R (R Z7217 u82 82) u98 98),(R u79 Z647 79)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4951 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2529 113),(R (R Z5801 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z6479,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R Z6744 u68 68),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4482,(R Z7556 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R (R Z5205 u84 84) u86 86),Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R Z6024 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3758,Z6930,(R u15 Z318 15)⟩,⟨(R Z1101 u30 30),Z4714,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2214 u44 44),(R Z5324 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3008,Z6162,Z3008,Z3008⟩⟩,⟨⟨(R Z511 u90 90),Z3992,(R Z7104 u116 116),(R Z511 u90 90)⟩,⟨(R (R u26 Z1314 26) u30 30),Z4857,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2377,Z5489,Z2377,Z2377⟩,⟨(R Z3202 u30 30),(R Z6340 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4204 u84 84),(R Z7270 u82 82),(R Z694 u30 30)⟩,⟨Z1490,(R (R Z5026 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2545 49),Z5819,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),(R Z6548 u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z147,Z3596,(R Z6767 u68 68),Z147⟩,⟨Z941,Z4542,(R Z7651 u98 98),Z941⟩,⟨(R u104 Z2076 104),(R Z5243 u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2859,Z6055,Z2859,Z2859⟩⟩,⟨⟨Z364,Z3813,(R Z6972 u98 98),Z364⟩,⟨Z1181,(R Z4751 u84 84),Z1181,Z1181⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5360 u86 86),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3051 127),(R Z6187 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4044,Z7162,(R u79 Z557 79)⟩,⟨Z1387,Z4901,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5648,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3223 94),(R Z6388 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z719,(R Z4242 u84 84),(R Z7319 u88 88),Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z5853,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R Z6588 u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3644,(R (R Z6815 u68 68) u116 116),(R u65 Z225 65)⟩,⟨Z980,(R (R Z4607 u38 38) u102 102),(R Z7793 u99 99),Z980⟩,⟨Z2130,(R Z5267 u84 84),Z2130,Z2130⟩,⟨(R u49 Z2920 49),Z6096,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R Z7041 u82 82),(R u1 Z424 1)⟩,⟨Z1198,(R Z4778 u84 84),Z1198,Z1198⟩,⟨Z2319,(R (R (R Z5389 u38 38) u86 86) u102 102),Z2319,Z2319⟩,⟨Z3101,(R (R Z6222 u82 82) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u108 Z601 108),Z4106,(R (R Z7192 u82 82) u98 98),(R u108 Z601 108)⟩,⟨Z1404,(R Z4932 u84 84),Z1404,Z1404⟩,⟨(R u108 (R u104 Z2498 104) 108),Z5736,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3251 127),Z6428,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4288 u86 86),(R Z7449 u98 98),(R u79 Z745 79)⟩,⟨Z1659,(R Z5085 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2712 49),(R Z5955 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3436,Z6660,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35092 ok35092)

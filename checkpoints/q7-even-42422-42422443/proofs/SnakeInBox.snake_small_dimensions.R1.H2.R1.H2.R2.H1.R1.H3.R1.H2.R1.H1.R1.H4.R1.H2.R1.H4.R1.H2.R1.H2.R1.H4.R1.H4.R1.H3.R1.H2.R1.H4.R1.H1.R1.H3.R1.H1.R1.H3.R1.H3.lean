import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34405 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 115458116829196) (lf 57349)) (node (lf 131403384971407) (lf 1008923975214694486) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482309) (lf 927837185984856110) (lf 16443482309) (lf 16443482309)) (node (lf 7852679219) (lf 12818939916) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3187075) (lf 129749620555812) (lf 13624500363)) (node (lf 1405189058732654616) (lf 8264961079325340647440) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1810651) (lf 1116998268757737524) (lf 1810651) (lf 1810651)) (node (lf 141303956283625) (lf 1062972119015325738) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1532059) (lf 138549404860440) (lf 1044932977064869938) (lf 1532059)) (node (lf 97926681079912863791333380) (lf 963870381587218456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8265006138411358617658) (lf 7852564517) (lf 7852564517)) (node (lf 2105567) (lf 13556768842) (lf 2105567) (lf 2105567))) (node (node (lf 1466531) (lf 136352529055796) (lf 1062960569982320714) (lf 1466531)) (node (lf 8634058124478226456770) (lf 1008901980485435436) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224444023324234301610) (lf 9150566957436944203852) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178789) (lf 103363220307976) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3178845) (lf 91265370996772) (lf 872488965)) (node (lf 63225878454323) (lf 1135030264486920288) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 8855274920576303972398) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 122607492284452) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 13086654499) (lf 9002857875967457067046) (lf 1140973575)) (node (lf 9224227824150620029098) (lf 8265123208911926280208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 963883575726948404) (lf 778331) (lf 778331)) (node (lf 16980598971) (lf 1044940128856637490) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832607373) (lf 112163272884268) (lf 7748542341442337062972) (lf 14832607373)) (node (lf 127008023060679) (lf 927847081589604376) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 9150485886046581620800) (lf 16040927463) (lf 16040927463)) (node (lf 8658067553) (lf 1826904) (lf 8658067553) (lf 8658067553))) (node (node (lf 127005875364007) (lf 864793393975787578) (lf 1062977062656868440) (lf 127005875364007)) (node (lf 12249124496039062568972) (lf 918834384642424876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824868412175078228012) (lf 9298276019115222040654) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3457325) (lf 846753699786424332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 1062947375842476068) (lf 13355835527)) (node (lf 4094074917) (lf 1008885487810838544) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769369) (lf 8043744282121173909550) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114405) (lf 120959097602084) (lf 16712114405) (lf 16712114405))) (node (node (lf 1224988445433233416) (lf 981874338628845584) (lf 846770194340085802) (lf 1224988445433233416)) (node (lf 12953559227) (lf 136347495268376) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668512) (lf 1135030259721961524) (lf 140752589668512) (lf 140752589668512)) (node (lf 68726792364093) (lf 1098983325056270396) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564833) (lf 864786796906020910) (lf 108864805060676) (lf 1564833)) (node (lf 57730333745221) (lf 1008918473160097816) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 7600977402648716738632) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 17248952513) (lf 1044950575089516626) (lf 17248952513) (lf 17248952513))) (node (node (lf 837765199679471754) (lf 927848738507571264) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097464460) (lf 918844280247222316) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211051) (lf 12818571300) (lf 7584211051) (lf 7584211051)) (node (lf 3178813) (lf 93467883945996) (lf 3178813) (lf 3178813)))) (node (node (node (lf 110510650499207) (lf 3408241) (lf 13288128548) (lf 110510650499207)) (node (lf 1107989974220161174) (lf 7527055287578597376016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 864793387331960884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880247) (lf 1062972118746890278) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 105564055535640) (lf 7305757427780161077298) (lf 3691192343)) (node (lf 12953559201) (lf 102258474123288) (lf 12953559201) (lf 12953559201)) (node (lf 1892515) (lf 8855337975369133785142) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 909835989198389318) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346513) (lf 109964249595956) (lf 8707854102468317904964) (lf 4362346513)) (node (lf 50033081294923) (lf 1080983764853276696) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016073) (lf 8855446071655795523656) (lf 16712016073) (lf 16712016073)) (node (lf 3293449) (lf 76974940848136) (lf 3293449) (lf 3293449))) (node (node (lf 11068532857727317475340) (lf 1008916278633300040) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 63227757748243) (lf 1135020364117164076) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926084186217) (lf 9127583752) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162439) (lf 846753701665669132) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3227987) (lf 129751768203276) (lf 548869)) (node (lf 1974447) (lf 1117010368419266646) (lf 1974447) (lf 1974447)) (node (lf 134155184259268) (lf 1116988373152989230) (lf 134155184259268) (lf 134155184259268)) (node (lf 7718199347) (lf 122604942458892) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740152582149) (lf 3416479) (lf 1099005860212703268) (lf 24740152582149)) (node (lf 67624059232299) (lf 9150422809263519252496) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101305037) (lf 981894675969933364) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437736) (lf 882810542271004722) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14698373275) (lf 10939170860) (lf 7453367414664683094076) (lf 14698373275)) (node (lf 15369576645) (lf 1135007169977434136) (lf 15369576645) (lf 15369576645)) (node (lf 15638241477) (lf 8855337977568157040698) (lf 15638241477) (lf 15638241477)) (node (lf 2056415) (lf 1004423676739420234) (lf 2056415) (lf 2056415))) (node (node (lf 10773348923200854310916) (lf 138551552344116) (lf 134154512400466) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 102258474123308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792478797) (lf 9298167931624653324364) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309861) (lf 108860778528776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 882798990016725028) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 1135043458626453624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 9298023799943902789678) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329300533) (lf 122608700391460) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731956875) (lf 79169333690384) (lf 11140792358) (lf 9731956875)) (node (lf 1548349) (lf 95660598984728) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1135020364117164084) (lf 1827035) (lf 1827035)) (node (lf 16846250171) (lf 1099000916571226162) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 119857706909740) (lf 120958896275516) (lf 270351)) (node (lf 8486466157489772093634) (lf 1080969471201902616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 8855355995265201438784) (lf 16040911047) (lf 16040911047)) (node (lf 8658034753) (lf 15570821224) (lf 8658034753) (lf 8658034753))) (node (node (lf 1908873) (lf 963877535123947578) (lf 1908873) (lf 1908873)) (node (lf 130305886871749) (lf 1080963973643681836) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 8855446079352376918102) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506479) (lf 9395535884) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 103359999082532) (lf 7305658333200028598407)) (node (lf 1499191) (lf 783705503087034384) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 8855446057362144362542) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147507) (lf 129757338239012) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956877) (lf 1134996725959720976) (lf 8707746001783609655338) (lf 9731956877)) (node (lf 138551351550138) (lf 837765192095219736) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 7527109351664846848054) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 1004413780731969604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564827) (lf 963865988708352046) (lf 8707773037675025088580) (lf 1564827)) (node (lf 12101532535098123534344) (lf 963883575726948376) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 132506789404873) (lf 9298077857433082495048) (lf 132506789404873) (lf 132506789404873)) (node (lf 3187075) (lf 127556167467096) (lf 3187075) (lf 3187075))) (node (node (lf 8633913991695749628042) (lf 981891934036115520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339946054) (lf 1080973869248479276) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 105012487553032) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 9002776796880513089548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3506545) (lf 13556596772) (lf 1138699)) (node (lf 3691421721) (lf 864770297587728400) (lf 3691421721) (lf 3691421721)) (node (lf 68725718605901) (lf 981886979388424244) (lf 68725718605901) (lf 68725718605901)) (node (lf 9150697582724241866934) (lf 1004410480452206634) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 112163272884248) (lf 9002857882564526833714) (lf 14429642887)) (node (lf 1597507) (lf 113254932578328) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 9150503894947532996662) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 14966898758) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1581217) (lf 117660831105076) (lf 127556637229126) (lf 1581217)) (node (lf 99739700883462732043010058) (lf 1117015860944044056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 9298239987019668127816) (lf 7315742795) (lf 7315742795)) (node (lf 3293453) (lf 882780298319003656) (lf 3293453) (lf 3293453))) (node (node (lf 25841409253391) (lf 1080973869248479299) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 1135026961187029036) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1657395039200723052) (lf 1044940126038065160) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342663) (lf 9002857861673805905932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 1062926485121859596) (lf 286739)) (node (lf 1581201) (lf 1080983768276009050) (lf 1581201) (lf 1581201)) (node (lf 65426915254343) (lf 8855256906177794457646) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 1062954524816015372) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 6936777503711955402790) (lf 9887797121270128132100)) (node (lf 103916399648939) (lf 9150485859658302554128) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 1135017065582231604) (lf 15101305037) (lf 15101305037)) (node (lf 8389615707) (lf 1004413779524010034) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684845197) (lf 102265520603180) (lf 8117450201319434911804) (lf 12684845197)) (node (lf 47834058006599) (lf 927843783054671896) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008067021611204) (lf 9150512904345811009594) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2023615) (lf 1098989372571549770) (lf 2023615) (lf 2023615))) (node (node (lf 10847144912193109418018) (lf 927841589735833654) (lf 16375513176) (lf 10847144912193109418018)) (node (lf 42336231399437) (lf 117653515960364) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 8265105228598277226574) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227943) (lf 120955406614536) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 990885382684229668) (lf 2617319431)) (node (lf 1089973376620322978) (lf 819734300642705424) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348809) (lf 9150485876150976970798) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724918087124272316468) (lf 122609103093796) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222795) (lf 107212047810576) (lf 134151559610406) (lf 11745222795)) (node (lf 33539064504365) (lf 105557411594264) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 1117010363385823284) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727732084845) (lf 1004413780195098684) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 131952334995500) (lf 945859281747066940) (lf 221199)) (node (lf 8486466157489704943750) (lf 963880277192015896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8265105220901695832128) (lf 15503777959) (lf 15503777959)) (node (lf 17249050873) (lf 15839256684) (lf 17249050873) (lf 17249050873))) (node (node (lf 58827831894059) (lf 1080966176089964602) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 1135009369000722476) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 9298276023513268551766) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227955) (lf 1098955282677268492) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133315338245) (lf 3178861) (lf 1098981670956531748) (lf 40133315338245)) (node (lf 65424633258023) (lf 900799095143497744) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 9298276001523035996206) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986896951) (lf 1004410480183771174) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805715081) (lf 13086588952) (lf 120957688315946) (lf 10805715081)) (node (lf 516151) (lf 927837185984806936) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 7527136373262611120182) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 14966882372) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826967) (lf 1116988376039227438) (lf 127556503011396) (lf 1826967)) (node (lf 128106595131529) (lf 1117005965339246616) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 8043744296414825070664) (lf 15638257865) (lf 15638257865)) (node (lf 3293443) (lf 1044956072647655516) (lf 3293443) (lf 3293443))) (node (node (lf 33538124898317) (lf 1080971125838446656) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071978770998051014) (lf 963882476215304236) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 860285394489851912) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 801717705391882252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033517067) (lf 3195253) (lf 720932) (lf 5033517067)) (node (lf 8120623129) (lf 963849490866274320) (lf 8120623129) (lf 8120623129)) (node (lf 1567320846489067610) (lf 1135009369000722484) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 66528440295513) (lf 12819185706) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5972893705) (lf 123151745048600) (lf 8560172053591711318066) (lf 5972893705)) (node (lf 680003) (lf 131948911951896) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 9298122883533751631926) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 122608834773062) (lf 1007735) (lf 1007735))) (node (node (lf 15101075617) (lf 123158389325876) (lf 1098987168514900038) (lf 15101075617)) (node (lf 120410416455883) (lf 1135043453861691416) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 9150512914241415659596) (lf 16846266603) (lf 16846266603)) (node (lf 3490065) (lf 1044909887320260616) (lf 3490065) (lf 3490065))) (node (node (lf 11142328850567594819598) (lf 963883580894396494) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 1117024657037197356) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194349) (lf 122604942032908) (lf 16175194349) (lf 16175194349)) (node (lf 3244363) (lf 8117450174931155845132) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 9003074034455920082956) (lf 1597575)) (node (lf 1466419) (lf 1080987068958376032) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 7527109347266800336942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315731) (lf 122606686879780) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758505101) (lf 3473791) (lf 7231970444888118886438) (lf 13758505101)) (node (lf 138001394393259) (lf 8265069165716397735952) (lf 138001394393259) (lf 138001394393259)) (node (lf 2072797) (lf 1008918473160097844) (lf 2072797) (lf 2072797)) (node (lf 8255135803) (lf 1004418177570586674) (lf 8255135803) (lf 8255135803))) (node (node (lf 12684894349) (lf 109962102112300) (lf 7453376421863937851452) (lf 12684894349)) (node (lf 98531217821732469624815622) (lf 1116994970222805016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 7527172407557188288576) (lf 7047274567) (lf 7047274567)) (node (lf 9445859000902036996286) (lf 14966997074) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11745419399) (lf 1080963977066709046) (lf 129757942218856) (lf 11745419399)) (node (lf 59929625468997) (lf 136347495333932) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630988) (lf 8855446074954330406990) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244331) (lf 1098953083654438920) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 882803388063301668) (lf 10134560903)) (node (lf 3557187621) (lf 918813493921251344) (lf 3557187621) (lf 3557187621)) (node (lf 48934106505241) (lf 9150503890549486485550) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712114419) (lf 115461539381284) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892968591) (lf 878307490117713936) (lf 8707664936990316838954) (lf 13892968591)) (node (lf 68723839311925) (lf 117653515894808) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668572) (lf 1117012562409111604) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889558109) (lf 1004418178241675324) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 86441664369572614215221262) (lf 95668450787374) (lf 8707854098070271393852) (lf 86441664369572614215221262)) (node (lf 40136939708425) (lf 1117002666804314136) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 9150593972437638709312) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018097) (lf 16375513183) (lf 17249018097) (lf 17249018097))) (node (node (lf 102816082649227) (lf 900827140743299136) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629901) (lf 963875879145439276) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399416012) (lf 9150666047623862812768) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3309881) (lf 6936741460621285212172) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9740205143286557491204) (lf 3309933) (lf 107758045659172) (lf 9740205143286557491204)) (node (lf 135801968418983) (lf 1116971880478507024) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 963870381587218484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 14966636582) (lf 16712130791) (lf 16712130791))) (node (node (lf 10109185075051814371347) (lf 100066497314840) (lf 1062942977796276266) (lf 10109185075051814371347)) (node (lf 1564855) (lf 1080959575597105176) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 9150449851752004452406) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 1044942878508122180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1318945) (lf 107214866432052) (lf 990899676335767620) (lf 1318945)) (node (lf 1044945627757707400) (lf 1080981565829988376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 9298122893429356281928) (lf 15638241481) (lf 15638241481)) (node (lf 3482023) (lf 1099008064269221996) (lf 3482023) (lf 3482023))) (node (node (lf 59927477723173) (lf 1135014321366990912) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 1117004865827602476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 891817738707189768) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 7305757406889440149516) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624254603) (lf 3252619) (lf 16375513124) (lf 13624254603)) (node (lf 8120705049) (lf 1116971880478572560) (lf 8120705049) (lf 8120705049)) (node (lf 139103322218715) (lf 963875879145439284) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121131097) (lf 105014769680426) (lf 8121131097) (lf 8121131097))) (node (node (lf 6107127827) (lf 131952334995480) (lf 120958225186866) (lf 6107127827)) (node (lf 1728707) (lf 864791188308672536) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 9298167919530025418806) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 1062972120894373958) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 352291) (lf 131954482479156) (lf 127556905664586) (lf 352291)) (node (lf 120410282221707) (lf 864786790262095916) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 9150548943038434689100) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 7231925392399170682888) (lf 3359007) (lf 3359007))) (node (node (lf 11745419407) (lf 1117005968225271886) (lf 11745419407) (lf 11745419407)) (node (lf 1810643) (lf 837765192095268910) (lf 1810643) (lf 1810643)) (node (lf 1153054011731837160) (lf 1004410478438940684) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3391821) (lf 111060070252556) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 9395961868) (lf 90117)) (node (lf 8781505959233624260750) (lf 1008923977362178134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810629) (lf 981880382318608430) (lf 1810629) (lf 1810629)) (node (lf 7986896947) (lf 9396019212) (lf 7986896947) (lf 7986896947))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 134148203937828) (lf 7453250302387237781643)) (node (lf 1531963) (lf 8855256889685120040976) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 1135012667535654964) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153058410315284712) (lf 1098983323848310826) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1794203) (lf 138551552344088) (lf 1062947375842787378) (lf 1794203)) (node (lf 11953940559313576148996) (lf 1008906378532012056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778560549) (lf 9150449853951027707962) (lf 6778560549) (lf 6778560549)) (node (lf 2105535) (lf 14966931530) (lf 2105535) (lf 2105535))) (node (node (lf 29140078338053) (lf 138546787024931) (lf 8707854105766852788298) (lf 29140078338053)) (node (lf 8043708269824413548682) (lf 1116988373152940076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 9298140910026889052236) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 846751502642413576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3244381) (lf 1062940778772611108) (lf 2483101701)) (node (lf 32439284424723) (lf 1117024659922944112) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164759) (lf 9150422825756193669166) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867123) (lf 105015977410596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 107215269134371) (lf 107763280150566) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 9150593946049359642640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 981897974504865844) (lf 778327) (lf 778327)) (node (lf 16846315739) (lf 1062954527366152242) (lf 16846315739) (lf 16846315739))) (node (node (lf 990895282853200012) (lf 113260637044780) (lf 8117477222917199183932) (lf 990895282853200012)) (node (lf 118210990497927) (lf 963875879145439256) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 9298059838636526469184) (lf 16577798375) (lf 16577798375)) (node (lf 8658067521) (lf 14765514844) (lf 8658067521) (lf 8658067521))) (node (node (lf 8486322024707295297670) (lf 878307492936286266) (lf 8707908158857985982556) (lf 8486322024707295297670)) (node (lf 12249124504285601153036) (lf 963870381587218476) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824881924623227781164) (lf 8265123247394833252438) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359023) (lf 882782497342259212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1098976173398310948) (lf 11208417415)) (node (lf 7852236853) (lf 1080943082922508304) (lf 7852236853) (lf 7852236853)) (node (lf 66526426767385) (lf 8265105211006091182126) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549861) (lf 122610311200804) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224996691971784716) (lf 1008895936393117712) (lf 8117414162626811232298) (lf 1224996691971784716)) (node (lf 139101174472891) (lf 138546786959384) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 1117024657037197364) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 1099000917242314812) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826977) (lf 878307492130979886) (lf 111063828348996) (lf 1826977)) (node (lf 48933166948361) (lf 1080976068271767576) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 8265060189303468556360) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 17248821441) (lf 1062972121699680338) (lf 17248821441) (lf 17248821441))) (node (node (lf 1053944579064422562) (lf 963875884313002048) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8707854107422429315212) (lf 927851479636181036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 134153237332063) (lf 7584211047) (lf 7584211047)) (node (lf 3277117) (lf 765688908372852748) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13490004103) (lf 3441009) (lf 108857557303332) (lf 13490004103)) (node (lf 1107989974220062870) (lf 9150368766067990708240) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 900822184887795764) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 1099000915765919782) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 107215269134360) (lf 103366038880306) (lf 5838675991)) (node (lf 17248559293) (lf 105557411659800) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 9150485880549023481910) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131196) (lf 1004413780866187334) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830161) (lf 112161125400628) (lf 8707908145663846449220) (lf 6509830161)) (node (lf 50032947060747) (lf 1117012562409111576) (lf 50032947060747) (lf 50032947060747)) (node (lf 9150666052579048063176) (lf 9150593976835685220424) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326217) (lf 630578720528236552) (lf 3326217) (lf 3326217))) (node (node (lf 11068532865973856059404) (lf 1008916280780783688) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 63228026183699) (lf 1008923970718318636) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 14966390792) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211591) (lf 8117414146134136815628) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3277139) (lf 134149814779916) (lf 90119)) (node (lf 12953444497) (lf 1135024766928781398) (lf 12953444497) (lf 12953444497)) (node (lf 1761367) (lf 1135002771930906670) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 1004423672578670604) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 42334217707533) (lf 3441021) (lf 1099008059235991588) (lf 42334217707533)) (node (lf 67623924949035) (lf 8265006115321614434320) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980386013) (lf 1008916274136809524) (lf 16980386013) (lf 16980386013)) (node (lf 140754200477928) (lf 1004410480989077554) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1269901) (lf 4496719916) (lf 107764756545596) (lf 1269901)) (node (lf 15369609413) (lf 864793387331960856) (lf 15369609413) (lf 15369609413)) (node (lf 16443613413) (lf 9150485882748046737466) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 1044946177043005514) (lf 2056383) (lf 2056383))) (node (node (lf 10773348927598900822020) (lf 837769597188259894) (lf 14764703832) (lf 10773348927598900822020)) (node (lf 1679437) (lf 105557411659820) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 9150666036628746534988) (lf 59930564993069) (lf 59930564993069)) (node (lf 3326245) (lf 111059801817096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 891806189405683748) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 79167790186512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 7527172397661583638574) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936103172250681444) (lf 108864469516324) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 107212047581200) (lf 120957419880486) (lf 9731956871)) (node (lf 35738222026805) (lf 3490021400) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 981902372551442484) (lf 1827031) (lf 1827031)) (node (lf 16846119099) (lf 882810542942093372) (lf 16846119099) (lf 16846119099))) (node (node (lf 516129) (lf 119859854393388) (lf 127555966140476) (lf 516129)) (node (lf 7896134315035445444742) (lf 1116998268757737496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 9150503900445091135552) (lf 16040911015) (lf 16040911015)) (node (lf 8657969249) (lf 15570108511) (lf 8657969249) (lf 8657969249))) (node (node (lf 15570616456) (lf 981886984287633466) (lf 15570616456) (lf 15570616456)) (node (lf 112713566560397) (lf 1116992771199516716) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 9150593984532266614870) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522863) (lf 76971719819276) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3260777) (lf 990895278289027108) (lf 1122313)) (node (lf 3691405351) (lf 79168327221264) (lf 3691405351) (lf 3691405351)) (node (lf 51133398278219) (lf 9150593962542034059310) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 134153237332004) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 2953076760) (lf 8707755008982864412714) (lf 9731956873)) (node (lf 1564735) (lf 864786790262095896) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 7896044233139708969014) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 13153894463) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826971) (lf 963877534318641198) (lf 115461874925636) (lf 1826971)) (node (lf 128106595147973) (lf 981897974504865816) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 8855365006862502707272) (lf 16175145191) (lf 16175145191)) (node (lf 3219847) (lf 129757338239064) (lf 3219847) (lf 3219847))) (node (node (lf 33538124898341) (lf 1008911880586788928) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920488879339945998) (lf 1117002666804314156) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 122604673597448) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 6936777489418304241676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 3539313) (lf 111056580591652) (lf 2885787659)) (node (lf 8120623157) (lf 900799095143563280) (lf 8120623157) (lf 8120623157)) (node (lf 68725987057741) (lf 1008908577555300404) (lf 68725987057741) (lf 68725987057741)) (node (lf 2039929) (lf 891817740988891178) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 113260637044760) (lf 7305793456577180106802) (lf 14429905047)) (node (lf 565315) (lf 117653515960344) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 9298077847537477845046) (lf 1990819) (lf 1990819)) (node (lf 9445872510601273245884) (lf 945864786217418822) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1843361) (lf 119857706909748) (lf 129755660517446) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 1135030259721961496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 9298276015816687157320) (lf 7315742763) (lf 7315742763)) (node (lf 3326221) (lf 891787497707962376) (lf 3326221) (lf 3326221))) (node (node (lf 61026049810471) (lf 1080973874818842696) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698602707) (lf 1080987063388209196) (lf 14698602707) (lf 14698602707)) (node (lf 1657395039200723048) (lf 1062954524547579912) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3375433) (lf 7453367388276404027404) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 8707854071681992327180) (lf 77978150488493595035746308)) (node (lf 1974465) (lf 1117012565295038554) (lf 1974465) (lf 1974465)) (node (lf 48934106488855) (lf 9150404811357684154414) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 1062972117002059788) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940491) (lf 3359103) (lf 7231925408891845099558) (lf 9731940491)) (node (lf 103916399648923) (lf 9298059812248247402512) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 927853678659469364) (lf 16980386013) (lf 16980386013)) (node (lf 8389615675) (lf 12819251250) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319053) (lf 107214866432044) (lf 8560172059089269456956) (lf 1319053)) (node (lf 56630687948871) (lf 981886979388424216) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 8043744288718243676218) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 1099000918181838922) (lf 1958111) (lf 1958111))) (node (node (lf 10847144907794593103878) (lf 963870386754863158) (lf 127558113624156) (lf 10847144907794593103878)) (node (lf 59929625469003) (lf 119852807651372) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930605) (lf 9150548944137946316878) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309863) (lf 127552476479496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1044928579017981988) (lf 4764803079)) (node (lf 133053122240674) (lf 837748699420622864) (lf 133053122240674) (lf 133053122240674)) (node (lf 66526963769431) (lf 9298059828740921819182) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936101522781798452) (lf 1564708) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706443) (lf 819744752043212816) (lf 1044926379995103270) (lf 13892706443)) (node (lf 68723570860085) (lf 109955994976280) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695256) (lf 1135024762163740724) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732084829) (lf 12819333180) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 778267) (lf 136350381572140) (lf 1044938474623008828) (lf 778267)) (node (lf 1646665) (lf 981894675969933336) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9150548936441364922432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050865) (lf 15838576735) (lf 17249050865) (lf 17249050865))) (node (node (lf 90068884478223274941366282) (lf 1116994973108994106) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306960629957) (lf 900825483422728236) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 8855446081551400173658) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178809) (lf 6272640659568023879692) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40133852274697) (lf 3195245) (lf 891820483057057828) (lf 40133852274697)) (node (lf 65424633258007) (lf 927820693310373904) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 864791188308672564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 1004413778718703654) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 95668450738200) (lf 127554758180906) (lf 720655664502898824)) (node (lf 516143) (lf 963865983540641816) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 7600923349557583544374) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 1004418178778546244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564815) (lf 1135002774548742190) (lf 129755526299716) (lf 1564815)) (node (lf 127556839325892) (lf 1135020364117164056) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175145189) (lf 8265105225299742343240) (lf 16175145189) (lf 16175145189)) (node (lf 3318163) (lf 1062972122370768988) (lf 3318163) (lf 3318163))) (node (node (lf 59927477723179) (lf 1116998271643877440) (lf 59927477723179) (lf 59927477723179)) (node (lf 999912930287337614) (lf 981896874993221676) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 1004400582565707784) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 8560090967907697573900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3277173) (lf 14764703780) (lf 9597722763)) (node (lf 4362510361) (lf 981863889644191760) (lf 4362510361) (lf 4362510361)) (node (lf 1567320846287716428) (lf 900825483422728244) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 8658034805) (lf 11409285162) (lf 8658034805) (lf 8658034805))) (node (node (lf 10330573015638421454856) (lf 123156241842200) (lf 8707746006181656166450) (lf 10330573015638421454856)) (node (lf 1614019) (lf 136347495333912) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 9150566945342316298294) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 1004423676470984774) (lf 1007727) (lf 1007727))) (node (node (lf 1335331) (lf 131948911951907) (lf 8707854103567829532742) (lf 1335331)) (node (lf 129206509478091) (lf 95661001654316) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 9298086866831360507980) (lf 15906726091) (lf 15906726091)) (node (lf 3522833) (lf 1062924286098178056) (lf 3522833) (lf 3522833))) (node (node (lf 11745452199) (lf 981897979403911246) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 1135039055815114796) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194345) (lf 1004393985764278284) (lf 16175194345) (lf 16175194345)) (node (lf 3260747) (lf 8707745985290935238668) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 765703198936973348) (lf 1335435)) (node (lf 32439284441139) (lf 1117015863829921888) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 7896044228741662457902) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315699) (lf 105014769303588) (lf 16846315699) (lf 16846315699))) (node (node (lf 112159850864778) (lf 3506559) (lf 7305757421183091310630) (lf 112159850864778)) (node (lf 102816351084699) (lf 9150512881256066826256) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 1080976068271767604) (lf 16980353229) (lf 16980353229)) (node (lf 16980599027) (lf 105015306551346) (lf 16980599027) (lf 16980599027))) (node (node (lf 1548429) (lf 109955995164716) (lf 108864268189756) (lf 1548429)) (node (lf 118211393167559) (lf 1135009369000722456) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274535) (lf 7896107289032050409536) (lf 7047274535) (lf 7047274535)) (node (lf 2105473) (lf 720959) (lf 2105473) (lf 2105473))) (node (node (lf 12282290311) (lf 1116992774085738550) (lf 134155988795496) (lf 12282290311)) (node (lf 51132458639373) (lf 138546787024940) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630956) (lf 9150593980134220103758) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309867) (lf 747674506507878412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11945787428) (lf 11208302727)) (node (lf 7852171315) (lf 927820693310210064) (lf 7852171315) (lf 7852171315)) (node (lf 66526426882073) (lf 9298077843139431333934) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549875) (lf 122609640030244) (lf 16980549875) (lf 16980549875))) (node (node (lf 7600842263877932630150) (lf 900827137522073616) (lf 9002812842170206535722) (lf 7600842263877932630150)) (node (lf 68723839311917) (lf 119852807585816) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709958095008) (lf 1135026961187029044) (lf 123709958095008) (lf 123709958095008)) (node (lf 68727329366109) (lf 1004423675799896124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319067) (lf 107214061076526) (lf 8707908141265799938108) (lf 1319067)) (node (lf 57730333745223) (lf 1135017065582231576) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 9298167925027583557696) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249018081) (lf 16376389748) (lf 17249018081) (lf 17249018081))) (node (node (lf 129205167055019) (lf 918839888039215168) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097464516) (lf 1080969471201902636) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135037413930598604) (lf 9298240000213807661152) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359035) (lf 7231889365801174908940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143287027277830) (lf 3342701) (lf 990899676335603748) (lf 9740205143287027277830)) (node (lf 135801968320663) (lf 1134986279256424464) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 1008906378532012084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130775) (lf 1004418176765280294) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 107214597963800) (lf 8707854088174666743850) (lf 1237015)) (node (lf 1564847) (lf 1116988373152940056) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 9298023804341949300790) (lf 1925351) (lf 1925351)) (node (lf 139104664527037) (lf 1062972120760156228) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2214797329) (lf 105564055535668) (lf 1044942872669519940) (lf 2214797329)) (node (lf 127556839325832) (lf 1117010363385823256) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803273) (lf 8265123239698251857992) (lf 136905372803273) (lf 136905372803273)) (node (lf 3383707) (lf 1099008066416705644) (lf 3383707) (lf 3383707))) (node (node (lf 59926403915789) (lf 918844286085726280) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1135019264605519916) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 1004411577682149384) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 7453331359479384997900) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476787339) (lf 3277175) (lf 115454627168292) (lf 11476787339)) (node (lf 1405189058732671028) (lf 1134986279256490000) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15101305051) (lf 981890277923356724) (lf 15101305051) (lf 15101305051)) (node (lf 8121032793) (lf 122606955724842) (lf 8121032793) (lf 8121032793))) (node (node (lf 6107127819) (lf 131954482479128) (lf 127555295051826) (lf 6107127819)) (node (lf 1613893) (lf 900819985864507416) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 9150666024534118629430) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 1098987173548294214) (lf 2105595) (lf 2105595))) (node (node (lf 417827) (lf 136347495333923) (lf 129755928952906) (lf 417827)) (node (lf 120410416439435) (lf 900815587817930796) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 9298122895628379537484) (lf 16846250187) (lf 16846250187)) (node (lf 3473695) (lf 7305712368694143107080) (lf 3473695) (lf 3473695))) (node (node (lf 16040452263) (lf 1135020366734786638) (lf 16040452263) (lf 16040452263)) (node (lf 16443400389) (lf 864786790262145070) (lf 16443400389) (lf 16443400389)) (node (lf 1990771) (lf 891817738975625228) (lf 1990771) (lf 1990771)) (node (lf 3490125) (lf 909804096448970764) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 120955675049996) (lf 155653)) (node (lf 1581231) (lf 1080981569252753494) (lf 1581231) (lf 1581231)) (node (lf 2007261) (lf 1008901980485484590) (lf 2007261) (lf 2007261)) (node (lf 8255332435) (lf 14966423564) (lf 8255332435) (lf 8255332435))) (node (node (lf 1155085) (lf 3375485) (lf 1062970465587003428) (lf 1155085)) (node (lf 33539064487979) (lf 9150404794865009737744) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853197) (lf 918844280247222324) (lf 14832853197) (lf 14832853197)) (node (lf 1153058410315284712) (lf 860290894866645042) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627467) (lf 95668450738220) (lf 8707908135768241799218) (lf 12550627467)) (node (lf 11953940561512599404548) (lf 1080963973643681816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906709733) (lf 9298023806540972556346) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 1004418179181199434) (lf 2056439) (lf 2056439))) (node (node (lf 10773132750418740527108) (lf 138549404860468) (lf 14093582418) (lf 10773132750418740527108)) (node (lf 8634004080183119200394) (lf 1135002771930857516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 8855446073854818779212) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227941) (lf 7305793433487435923464) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 801734195516096548) (lf 4630585349)) (node (lf 63225878437907) (lf 1135039058432458864) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116066455) (lf 9297996778346138517550) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 122608163455012) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301739535) (lf 79167186206736) (lf 882796792335859750) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 9150666003643397701648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 1080977167783411764) (lf 778319) (lf 778319)) (node (lf 16846315707) (lf 1062972119552196658) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 117658683621420) (lf 115461338054716) (lf 270363)) (node (lf 118211393151111) (lf 981890277923356696) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 8043699256020504772672) (lf 15638257863) (lf 15638257863)) (node (lf 8658034801) (lf 14764728412) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368201) (lf 918836589504331834) (lf 9003074078436385194076) (lf 1368201)) (node (lf 12249124504285601103884) (lf 981884780365135916) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091627) (lf 9150566962934502342742) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408175) (lf 891789696731217932) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 882808885621522468) (lf 13355901063)) (node (lf 7852171301) (lf 1116971880478343184) (lf 7852171301) (lf 7852171301)) (node (lf 12691900407449987498056) (lf 9150548926545760272430) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1135043461982863588) (lf 127556167467044) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784712) (lf 1080953530431176720) (lf 8707709972986590625834) (lf 1224996691971784712)) (node (lf 16980091067) (lf 95661001654296) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 1135039055815114804) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 891820491177246788) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269911) (lf 900827139535339566) (lf 909834882774548548) (lf 1269911)) (node (lf 57729259970569) (lf 1117004865827602456) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 8855355999663247949896) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 9482761497348356702400) (lf 1099000918718709842) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1053937981793255562) (lf 963877535526600768) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062970472097415308) (lf 963880277192015916) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211023) (lf 860264503768612872) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 8117333081340843999244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490069641) (lf 3457393) (lf 1044943972181000228) (lf 13490069641)) (node (lf 9076653868811560468630) (lf 819734300642934800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 918836583665713204) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577781943) (lf 860285396771553322) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 109964249595928) (lf 846774592386596914) (lf 3691175955)) (node (lf 17248559265) (lf 109955995041816) (lf 17248559265) (lf 17248559265)) (node (lf 1925315) (lf 8265060179407863906358) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345000124) (lf 13289119814) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6510092321) (lf 112163272884276) (lf 111063962566726) (lf 6510092321)) (node (lf 58829979639883) (lf 1135026961187029016) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 9298167929425630068808) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 8707493781512778776584) (lf 3178765) (lf 3178765))) (node (node (lf 11068532865973856010252) (lf 1080973869248479267) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12470512453668972421186) (lf 1117010363385823276) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13577380161132323242088) (lf 1004418174752014344) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 8560136003903971360780) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 990868890010189836) (lf 155655)) (node (lf 16174817455) (lf 1008926174237950042) (lf 16174817455) (lf 16174817455)) (node (lf 48934106587207) (lf 7084369475098456277038) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 1044940126306500620) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 6936741474914936373286) (lf 9887797105876965343236)) (node (lf 94905178124558541550665754) (lf 9150449830861283524624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843421) (lf 1080973869248479284) (lf 1843421) (lf 1843421)) (node (lf 140754200461544) (lf 891817741525762098) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1548443) (lf 13086654508) (lf 7748515319844572790844) (lf 1548443)) (node (lf 1026932878649893058) (lf 900822184887795736) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676933) (lf 8265060181606887161914) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 1062960575552520266) (lf 2023663) (lf 2023663))) (node (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 15570108504) (lf 88255274414894044026257412)) (node (lf 51132458688581) (lf 109955995041836) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930661) (lf 9298239989218691383372) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162407) (lf 115457848393736) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3375457) (lf 11408850980) (lf 1105927)) (node (lf 133603213631667) (lf 783705503086870544) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553853078) (lf 7600959373956556062766) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187077582389300) (lf 122608834625572) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745239183) (lf 89619861700624) (lf 127554489745446) (lf 11745239183)) (node (lf 35738222026797) (lf 100059182366744) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 1008923970718318644) (lf 1827023) (lf 1827023)) (node (lf 9298289549712696230074) (lf 891817742196850748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 123156241842220) (lf 129754989428796) (lf 778273)) (node (lf 8486430125394151096454) (lf 1135012667535654936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 9298077853035035983936) (lf 16577781959) (lf 16577781959)) (node (lf 8657969217) (lf 15571083368) (lf 8657969217) (lf 8657969217))) (node (node (lf 1400875) (lf 1008908582051905594) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 1135007169977434156) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823949) (lf 9298167937122211463254) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162419) (lf 990868890009763852) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 1044938474622779428) (lf 13745036271623)) (node (lf 7986405415) (lf 819734300642869264) (lf 7986405415) (lf 7986405415)) (node (lf 67626206978123) (lf 9298167915131978907694) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147447) (lf 134155384815652) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 10939105304) (lf 111062083518506) (lf 9731940489)) (node (lf 532543) (lf 900815587817930776) (lf 532543) (lf 532543)) (node (lf 942187) (lf 8264979114614571089974) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 13154902084) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237135) (lf 1008913530592428078) (lf 13154058308) (lf 1237135)) (node (lf 110514274869385) (lf 1008919572671741976) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 9150512912042392404040) (lf 136904835915977) (lf 136904835915977)) (node (lf 3252619) (lf 134153237332056) (lf 3252619) (lf 3252619))) (node (node (lf 24741897609229) (lf 1008913531800387648) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339913230) (lf 1135017065582231596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 1004393985495842824) (lf 16175194343) (lf 16175194343)) (node (lf 3473729) (lf 7231925394598193938444) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 3424627) (lf 990902974870536228) (lf 5033271307)) (node (lf 4362526745) (lf 918813493921480720) (lf 4362526745) (lf 4362526745)) (node (lf 12839492374438441861196) (lf 1080966172666970164) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 66528440393817) (lf 1004411579963850794) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 117659959222406) (lf 117658683621400) (lf 107764085456946) (lf 117659959222406)) (node (lf 581699) (lf 119852807651352) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 9150512902146787754038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056879) (lf 1004418178912763974) (lf 1056879) (lf 1056879))) (node (node (lf 12953329809) (lf 119859854393396) (lf 134153707094086) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 1117024657037197336) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 8043708269816829296716) (lf 7181262891) (lf 7181262891)) (node (lf 3375377) (lf 9127100424) (lf 3375377) (lf 3375377))) (node (node (lf 11142112669538808283150) (lf 927853684363739212) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 1117015860944044076) (lf 16309215443) (lf 16309215443)) (node (lf 1657395039200706664) (lf 1098983321566609416) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162443) (lf 107761535320076) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 8707908114877520871436) (lf 1138823)) (node (lf 1974417) (lf 1117012567442522202) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151174) (lf 9297978763947629002798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 1098983321835044876) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787531) (lf 3383707) (lf 97867675353126) (lf 112709673787531)) (node (lf 138001394393267) (lf 9150503874056812068880) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353229) (lf 963882476215304244) (lf 16980353229) (lf 16980353229)) (node (lf 8255332443) (lf 11946156082) (lf 8255332443) (lf 8255332443))) (node (node (lf 1548449) (lf 105564055535660) (lf 8707746011679214305340) (lf 1548449)) (node (lf 98530627489893313900199942) (lf 1008908577555300376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 8265123232001670463546) (lf 7449944167) (lf 7449944167)) (node (lf 1958079) (lf 14094426194) (lf 1958079) (lf 1958079))) (node (node (lf 10847144912192639614982) (lf 1008906383028650038) (lf 129757136912476) (lf 10847144912192639614982)) (node (lf 51132458688525) (lf 123151745187884) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722466349) (lf 8265123242996786741326) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326247) (lf 129751499767816) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 1098971775351734308) (lf 4765048839)) (node (lf 133053390676130) (lf 864770297587499024) (lf 133053390676130) (lf 133053390676130)) (node (lf 53332287348761) (lf 7896125293534955274286) (lf 53332287348761) (lf 53332287348761)) (node (lf 13724936103172250566708) (lf 778276) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 6936777505910978658346) (lf 11745222791)) (node (lf 68723570860077) (lf 112155286667288) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 1008926169741606964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732019293) (lf 12617244732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 188431) (lf 136352529055788) (lf 1062952873400926268) (lf 188431)) (node (lf 48933166964805) (lf 1008916274136809496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 9298140903429819285568) (lf 1908841) (lf 1908841)) (node (lf 17249050849) (lf 15839518828) (lf 17249050849) (lf 17249050849))) (node (node (lf 90068884532266470469812234) (lf 1135009371618508858) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121509793800333) (lf 918839882200645676) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399416036) (lf 9150593986731289870426) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211577) (lf 91268860657676) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9739988966106397196292) (lf 3244397) (lf 909834881834975268) (lf 9739988966106397196292)) (node (lf 65424633159703) (lf 1008885487811002384) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 900819985864507444) (lf 121510733439179) (lf 121510733439179)) (node (lf 113038991888536552793096246) (lf 12819152934) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5570256915) (lf 107214061027352) (lf 129753781469226) (lf 5570256915)) (node (lf 1581247) (lf 981880382318559256) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 8265006136212335362102) (lf 1990885) (lf 1990885)) (node (lf 141304224719037) (lf 122608700555332) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826959) (lf 107214597963828) (lf 134153572876356) (lf 1826959)) (node (lf 110514207752328) (lf 981902372551442456) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835899593) (lf 8855401035659521736776) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326211) (lf 1062977068226936936) (lf 3326211) (lf 3326211))) (node (node (lf 59926403964941) (lf 1116999922857476160) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998050958) (lf 1008918473160097836) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 882810539452432392) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 9002812825677532119052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10403029131) (lf 3309941) (lf 15570108452) (lf 10403029131)) (node (lf 8120705077) (lf 1008885487811067920) (lf 8120705077) (lf 8120705077)) (node (lf 15101305051) (lf 918839882200645684) (lf 15101305051) (lf 15101305051)) (node (lf 66528306077785) (lf 14966669354) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269787) (lf 123151745310744) (lf 8560181060790966075442) (lf 1269787)) (node (lf 1630403) (lf 138546787024920) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 8855446061760190873654) (lf 7047258181) (lf 7047258181)) (node (lf 974959) (lf 1044943978019749958) (lf 974959) (lf 974959))) (node (node (lf 303139) (lf 131952334995508) (lf 13556711498) (lf 303139)) (node (lf 113813212455051) (lf 819750793317302316) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726059) (lf 8043744298613848326220) (lf 15906726059) (lf 15906726059)) (node (lf 3522835) (lf 93467615510536) (lf 3522835) (lf 3522835))) (node (node (lf 11745452175) (lf 1008919577168183374) (lf 11745452175) (lf 11745452175)) (node (lf 14832787653) (lf 1135043453861691436) (lf 14832787653) (lf 14832787653)) (node (lf 16175177961) (lf 1004396184787566604) (lf 16175177961) (lf 16175177961)) (node (lf 3293515) (lf 108861046964236) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 846767993437601828) (lf 1597579)) (node (lf 63225610018867) (lf 1117015865977405536) (lf 63225610018867) (lf 63225610018867)) (node (lf 103367511432038389123694614) (lf 8043618181331607306286) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16309182643) (lf 122606955348004) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 3539327) (lf 103365233573926) (lf 1171471)) (node (lf 138001260109995) (lf 8265105194513416765456) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 1117004865827602484) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 122607492595762) (lf 16980599019) (lf 16980599019))) (node (node (lf 1810573) (lf 109964249595948) (lf 8560181066288524214332) (lf 1810573)) (node (lf 127007486189767) (lf 900825483422728216) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986798631) (lf 8265042170506912530496) (lf 7986798631) (lf 7986798631)) (node (lf 8658067577) (lf 1564760) (lf 8658067577) (lf 8658067577))) (node (node (lf 15503646887) (lf 1116999922186387510) (lf 134156257230956) (lf 15503646887)) (node (lf 59928551661581) (lf 864791188308672556) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 9298167932724164952142) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326251) (lf 765688905285795852) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 97862440861732) (lf 13355786375)) (node (lf 33538661834789) (lf 963849490866044944) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769417) (lf 8043708253324154880046) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028069) (lf 12818513956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 927831143100301328) (lf 7231970447087142141994) (lf 1187857)) (node (lf 68723570810925) (lf 123151745122328) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564941984) (lf 1080987063388209204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329366077) (lf 1062954528037240892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319063) (lf 819750800632234030) (lf 9003056046445689634876) (lf 1319063)) (node (lf 48933166964745) (lf 963882476215304216) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487820872) (lf 9150666030031676768320) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 17249018049) (lf 122609640079442) (lf 17249018049) (lf 17249018049))) (node (node (lf 129204361715851) (lf 918841539252813888) (lf 129204361715851) (lf 129204361715851)) (node (lf 990904631520952460) (lf 1116998268757737516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135039063399366860) (lf 9298276029010826690656) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391803) (lf 7305676342096147333132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 1044942872669356068) (lf 9740205143287027277828)) (node (lf 855784546461073558) (lf 783705503489703952) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 1080963973643681844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130743) (lf 122606687289382) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 102265520603160) (lf 8707908131370195288106) (lf 1677910035)) (node (lf 1581121) (lf 1135002771930857496) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 7896107283534492270646) (lf 1990887) (lf 1990887)) (node (lf 139104664395965) (lf 1098986074036666436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4362346521) (lf 107215269134388) (lf 1062957271447437380) (lf 4362346521)) (node (lf 127556839309448) (lf 1135024762163740696) (lf 127556839309448) (lf 127556839309448)) (node (lf 16712081641) (lf 8855419050058031251528) (lf 16712081641) (lf 16712081641)) (node (lf 3178761) (lf 630578717038575624) (lf 3178761) (lf 3178761))) (node (node (lf 59927477723149) (lf 927851485340483656) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026216531) (lf 1008919572671741996) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 909832137216704520) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 103363488743436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476885643) (lf 3424633) (lf 120952453791780) (lf 11476885643)) (node (lf 1405189058061565976) (lf 7084369458605781860368) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 14832853197) (lf 1008911876090232884) (lf 14832853197) (lf 14832853197)) (node (lf 113643749955258445950943320) (lf 1004423674591936554) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107389979) (lf 136350381572120) (lf 129754318340146) (lf 6107389979)) (node (lf 11953940561512800755778) (lf 918834384642424856) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693605) (lf 9298239977124063477814) (lf 7315693605) (lf 7315693605)) (node (lf 2105591) (lf 1099000917913403462) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 136350381572148) (lf 134153975529546) (lf 1368227)) (node (lf 129206509461643) (lf 918829986595848236) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 8265123241897275113548) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 97865662087176) (lf 3490079) (lf 3490079))) (node (node (lf 16040452239) (lf 981902377450422358) (lf 16040452239) (lf 16040452239)) (node (lf 1728709) (lf 900815587817979950) (lf 1728709) (lf 1728709)) (node (lf 7986913395) (lf 1004411577950584844) (lf 7986913395) (lf 7986913395)) (node (lf 3359055) (lf 8117477196528920117260) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 127552744914956) (lf 286725)) (node (lf 1433745) (lf 1117010366271782998) (lf 1433745) (lf 1433745)) (node (lf 2007237) (lf 1080959575597154350) (lf 2007237) (lf 2007237)) (node (lf 8255332403) (lf 1004418175020449804) (lf 8255332403) (lf 8255332403))) (node (node (lf 24740152582155) (lf 3391869) (lf 1062977062656868388) (lf 24740152582155)) (node (lf 33539064422427) (lf 9297978747454954586128) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353243) (lf 963880277192015924) (lf 16980353243) (lf 16980353243)) (node (lf 140754200477940) (lf 1004406082942500914) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698111115) (lf 3490021411) (lf 7305793462074738245692) (lf 14698111115)) (node (lf 13758963909) (lf 1116992771199516696) (lf 13758963909) (lf 13758963909)) (node (lf 16443580645) (lf 8265042167208377647162) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 122609103208522) (lf 2056431) (lf 2056431))) (node (node (lf 10773348927599370608674) (lf 138546787147828) (lf 120960372670546) (lf 10773348927599370608674)) (node (lf 8634058123378647646346) (lf 100059182432300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722712109) (lf 9150593979034708475980) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260709) (lf 107761266884616) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 846770192460890148) (lf 2483134469)) (node (lf 92487031319406406334308386) (lf 1135043456478969976) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951430) (lf 9150449847353957941294) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867061) (lf 107764957872164) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 89619861536784) (lf 891803991590617126) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 9298275985030361579536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1117005965339246644) (lf 1843423) (lf 1843423)) (node (lf 16846250203) (lf 1098983324385181746) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 117660831105068) (lf 12617187388) (lf 270359)) (node (lf 127007486173319) (lf 1008911876090232856) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 8265060184905422045248) (lf 15638257831) (lf 15638257831)) (node (lf 8658034785) (lf 14967079004) (lf 8658034785) (lf 8658034785))) (node (node (lf 1908903) (lf 927843788759089210) (lf 9003074085033454960744) (lf 1908903)) (node (lf 121509793849541) (lf 1008906378532012076) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873101) (lf 9298140915524447191126) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457327) (lf 909804095509135372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 12616957988) (lf 13356032135)) (node (lf 64325524299813) (lf 1134986279256260624) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691792317210438467608) (lf 9150566940944269787182) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023543) (lf 129755190755364) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971768328) (lf 1116982327450206224) (lf 107763548586026) (lf 1224996691971768328)) (node (lf 16980123837) (lf 819750793317302296) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 1135043453861691444) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 1004411581708681284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269903) (lf 927837191689322542) (lf 8117477227315245695044) (lf 1269903)) (node (lf 57730333745161) (lf 1135019264605519896) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860028488) (lf 9150503904843137646664) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162371) (lf 122610311200856) (lf 3162371) (lf 3162371))) (node (node (lf 1053944578863022218) (lf 981890282822516800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 1008916274136809516) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1004379691844468744) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 8560054939110678544396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960827576454) (lf 3482023) (lf 1062958370958917668) (lf 109960827576454)) (node (lf 4362526773) (lf 837748699420852240) (lf 4362526773) (lf 4362526773)) (node (lf 68725987057755) (lf 927843783054671924) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577650871) (lf 1004400584847409194) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 112161125400600) (lf 8707709977384637136946) (lf 12282159239)) (node (lf 1153027620231151776) (lf 112155286732824) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 8855355989767643299894) (lf 1925283) (lf 1925283)) (node (lf 9445872513899808129212) (lf 13288333382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319057) (lf 113262784528436) (lf 13288276038) (lf 1319057)) (node (lf 50033081278475) (lf 1080987063388209176) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 9150666034429723279432) (lf 8255283307) (lf 8255283307)) (node (lf 3244301) (lf 765686706262540296) (lf 3244301) (lf 3244301))) (node (node (lf 1433647) (lf 1080973872671359048) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 1117012562409111596) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657386792662171752) (lf 122604674023432) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293511) (lf 8707709956493916209164) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 1044912086343942156) (lf 155659)) (node (lf 16174669969) (lf 1008926176385433690) (lf 16174669969) (lf 16174669969)) (node (lf 65426915254355) (lf 8264961095818015064110) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846332147) (lf 1044957718492545036) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 8707628905994274553894) (lf 81000834017446539126980612)) (node (lf 94905178124558541550600218) (lf 8855337954478412857360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218701) (lf 1117002666804314164) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056315) (lf 1004411580500721714) (lf 2056315) (lf 2056315))) (node (node (lf 1810587) (lf 100066497314860) (lf 882808886963765308) (lf 1810587)) (node (lf 1630279) (lf 918836583665713176) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9298077849736501100602) (lf 16443547845) (lf 16443547845)) (node (lf 2023647) (lf 1062972121162809418) (lf 2023647) (lf 2023647))) (node (node (lf 1368103) (lf 878307492667850806) (lf 15838576728) (lf 1368103)) (node (lf 59928551710789) (lf 112155286732844) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722662957) (lf 9298276018015710412876) (lf 62129722662957) (lf 62129722662957)) (node (lf 3211559) (lf 9127526408) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 93464394285092) (lf 1006706695)) (node (lf 102266796662946) (lf 79168327057424) (lf 102266796662946) (lf 102266796662946)) (node (lf 9076798001593970114710) (lf 8855337970971087274030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250681396) (lf 111063492804644) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892722831) (lf 89619861766160) (lf 129753513033766) (lf 13892722831)) (node (lf 68723839311931) (lf 102258474057752) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1080981565829988404) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 1004411581171810364) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 123158389325868) (lf 134153036005436) (lf 221207)) (node (lf 8486466154191170060422) (lf 918844280247222296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 9150512907644345892928) (lf 16577781927) (lf 16577781927)) (node (lf 8657838145) (lf 15838576703) (lf 8657838145) (lf 8657838145))) (node (node (lf 32438747504683) (lf 1008913531397734458) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849485) (lf 864793387331960876) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 9150666042126304673878) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195187) (lf 1044912086343516172) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 1062952873400696868) (lf 13745036271621)) (node (lf 30239992635415) (lf 864770297587662864) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 9150666020136072118318) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986896983) (lf 1004400584578973734) (lf 7986896983) (lf 7986896983))) (node (node (lf 10805715085) (lf 4496654360) (lf 11409227818) (lf 10805715085)) (node (lf 516155) (lf 918829986595848216) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 7379562420672666271798) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245757) (lf 13154115652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564823) (lf 1080959579020197934) (lf 120959433146436) (lf 1564823)) (node (lf 128106595147913) (lf 1080977167783411736) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 9298086864632337252424) (lf 16712016103) (lf 16712016103)) (node (lf 3285391) (lf 134155384815704) (lf 3285391) (lf 3285391))) (node (node (lf 59926403964965) (lf 1080969474624847936) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 927853678659469356) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 860280996443275272) (lf 16175194319) (lf 16175194319)) (node (lf 3506497) (lf 97865930522636) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885902347) (lf 3178869) (lf 14093533220) (lf 2885902347)) (node (lf 8120705079) (lf 927820693310439440) (lf 8120705079) (lf 8120705079)) (node (lf 1567305453124927564) (lf 1116994970222805044) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 8121147509) (lf 1004413778987139114) (lf 8121147509) (lf 8121147509))) (node (node (lf 48929945346057) (lf 117660831105048) (lf 882803389405626418) (lf 48929945346057)) (node (lf 614467) (lf 123151745187864) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 8855401025763917086774) (lf 1876069) (lf 1876069)) (node (lf 1056863) (lf 108864469663814) (lf 1056863) (lf 1056863))) (node (node (lf 15100813457) (lf 123156241842228) (lf 1044943972181147718) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 1135039055815114776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 8265069198701746569292) (lf 16040960235) (lf 16040960235)) (node (lf 3457297) (lf 74772696563720) (lf 3457297) (lf 3457297))) (node (node (lf 11142328850567594852366) (lf 1008918479804039244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 1135030259721961516) (lf 16309248211) (lf 16309248211)) (node (lf 132507192107241) (lf 1099000913752653832) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195211) (lf 882782498684698636) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 9003056020057410568204) (lf 1335431)) (node (lf 131954281660560) (lf 1080987066810892384) (lf 131954281660560) (lf 131954281660560)) (node (lf 103366625961301253300994070) (lf 7084387489496965791790) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 1099000914021089292) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472331) (lf 3408255) (lf 8707664934791293583398) (lf 13758472331)) (node (lf 103916399583387) (lf 8043708236831480463376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810637) (lf 981896874993221684) (lf 1810637) (lf 1810637)) (node (lf 8255332411) (lf 14966734898) (lf 8255332411) (lf 8255332411))) (node (node (lf 1810593) (lf 107215269134380) (lf 9002893916859104002108) (lf 1810593)) (node (lf 98531217785703672605851654) (lf 1080966172666970136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 9150566947541339553850) (lf 7986815079) (lf 7986815079)) (node (lf 1827007) (lf 14093639762) (lf 1827007) (lf 1827007))) (node (node (lf 12282355879) (lf 1008913531129298998) (lf 134155183489116) (lf 12282355879)) (node (lf 59928551710733) (lf 131948911951916) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 8855419053356566134862) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162411) (lf 134149546344456) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 846774590507466788) (lf 9597689991)) (node (lf 4094074931) (lf 900799095143333904) (lf 4094074931) (lf 4094074931)) (node (lf 66526426882121) (lf 8265060175009817395246) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028083) (lf 1826852) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 864780748316999696) (lf 97867943788586) (lf 13892706439)) (node (lf 35738221977645) (lf 113254932512792) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450662432) (lf 1080983764853276724) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70926889558125) (lf 14966816828) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 778255) (lf 138549404860460) (lf 1098981670956761148) (lf 778255)) (node (lf 57729259987013) (lf 1080973869248479256) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 8855446067257749012544) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050817) (lf 16376127604) (lf 17249050817) (lf 17249050817))) (node (node (lf 90068884532267569981440010) (lf 900825489529700416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 927847081589604396) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 9298276025712291807322) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3277113) (lf 8707610877302113878028) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205138888510980100) (lf 3260781) (lf 13153894436) (lf 9740205138888510980100)) (node (lf 100617327796375) (lf 1080943082922672144) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 918834384642424884) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130803) (lf 11140849702) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 13086654488) (lf 134151828045866) (lf 5570453523)) (node (lf 1564859) (lf 1008901980485435416) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 8855301946572114755638) (lf 1876163) (lf 1876163)) (node (lf 141304224653501) (lf 1004423676336767044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627507527822) (lf 102265520603188) (lf 945863679793578052) (lf 8191210140627507527822)) (node (lf 1044945627757707400) (lf 1008923970718318616) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016101) (lf 9150548940839411433544) (lf 16712016101) (lf 16712016101)) (node (lf 3350935) (lf 1099005865245966440) (lf 3350935) (lf 3350935))) (node (node (lf 33538124849165) (lf 1135012670153392192) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998018190) (lf 1080976068271767596) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 1004410478170505224) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 7231970430594467725324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476770955) (lf 3342709) (lf 15838576676) (lf 11476770955)) (node (lf 8120606745) (lf 1080943082922737680) (lf 8120606745) (lf 8120606745)) (node (lf 123709890977997) (lf 927847081589604404) (lf 123709890977997) (lf 123709890977997)) (node (lf 8121131113) (lf 1004418177033715754) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959644179) (lf 123158389325848) (lf 11946098738) (lf 3959644179)) (node (lf 1663171) (lf 837769590141796376) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 9150593966940080570422) (lf 7047258149) (lf 7047258149)) (node (lf 909407) (lf 1062958376529264710) (lf 909407) (lf 909407))) (node (node (lf 319523) (lf 131948912074804) (lf 120959835799626) (lf 319523)) (node (lf 129207314784459) (lf 837765192095219756) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 8265105227498765598796) (lf 16040943819) (lf 16040943819)) (node (lf 3424537) (lf 8707628889501600137224) (lf 3424537) (lf 3424537))) (node (node (lf 16040452267) (lf 1080977171206242382) (lf 16040452267) (lf 16040452267)) (node (lf 16443482323) (lf 819750793317351470) (lf 16443482323) (lf 16443482323)) (node (lf 17248952557) (lf 1004400582834143244) (lf 17248952557) (lf 17248952557)) (node (lf 3342667) (lf 8707754992490189996044) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 106663500660870) (lf 3490139) (lf 11140382756) (lf 106663500660870)) (node (lf 32439150206995) (lf 1135030262339436640) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116164807) (lf 8264979110216524578862) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 105015306240036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 10939293740) (lf 8707709970787567370278) (lf 1140973579)) (node (lf 7010609527555859234970) (lf 9150548910053085855760) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1135019264605519924) (lf 794719) (lf 794719)) (node (lf 16980599003) (lf 1004423675128807474) (lf 16980599003) (lf 16980599003))) (node (node (lf 1810621) (lf 112161125400620) (lf 111063291478076) (lf 1810621)) (node (lf 113812943986823) (lf 918839882200645656) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 8855337980866691924032) (lf 6912794663) (lf 6912794663)) (node (lf 8658067569) (lf 778328) (lf 8658067569) (lf 8658067569))) (node (node (lf 100617059360903) (lf 1135007172595253302) (lf 1062970465587003480) (lf 100617059360903)) (node (lf 59929625468941) (lf 900819985864507436) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630434348) (lf 9150666037728258162766) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3391789) (lf 801717702841630732) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 1044932977064558628) (lf 11208351879)) (node (lf 64324987412517) (lf 981863889643962384) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287234073) (lf 9150512897748741242926) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980582645) (lf 14965997604) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035172900632860393480) (lf 963859940119330832) (lf 103365502009386) (lf 10035172900632860393480)) (node (lf 11658900734477227950124) (lf 131948911886360) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1153045214564941984) (lf 1117015860944044084) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329235005) (lf 1062972120223285308) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319055) (lf 837765199141748782) (lf 9003074060844199149628) (lf 1319055)) (node (lf 57729259986953) (lf 981896874993221656) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044900) (lf 9298276011418640646208) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17248952545) (lf 1004423677276291154) (lf 17248952545) (lf 17248952545))) (node (node (lf 129205167022219) (lf 927847087293972544) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062962225558880396) (lf 1135012667535654956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 9298276037806919712880) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 7453250294686092181516) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9731907719) (lf 3375473) (lf 1062957271447273508) (lf 9731907719)) (node (lf 1107989974220161190) (lf 6862972500923845558288) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 1116992771199516724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880279) (lf 1004423674323501094) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910023) (lf 107214866432024) (lf 7231970451485188653106) (lf 1677910023)) (node (lf 11806492703664705601568) (lf 100059182432280) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 8265042165009354391606) (lf 1892547) (lf 1892547)) (node (lf 139104127525053) (lf 1099000917779185732) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6509830169) (lf 109962102112308) (lf 1098986069003272260) (lf 6509830169)) (node (lf 1663051) (lf 1008926169741606936) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 9150566955237920948296) (lf 16175145161) (lf 16175145161)) (node (lf 3211529) (lf 6272523563778688778248) (lf 3211529) (lf 3211529))) (node (node (lf 11068532865973856059428) (lf 963880284506996808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 50033618214931) (lf 1117005965339246636) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 12818907144) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 7748479264659274694668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624369291) (lf 3449251) (lf 127550328864804) (lf 13624369291)) (node (lf 1405189058732671000) (lf 7896026197850478526480) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 16980353243) (lf 1080969471201902644) (lf 16980353243) (lf 16980353243)) (node (lf 136905775554793) (lf 1044940128319766570) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269899) (lf 136352529055768) (lf 134152364916786) (lf 1269899)) (node (lf 11953832472922519257092) (lf 927841584031383576) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852564549) (lf 9298276005921082507318) (lf 7852564549) (lf 7852564549)) (node (lf 2105583) (lf 13557555274) (lf 2105583) (lf 2105583))) (node (node (lf 1400995) (lf 136347495456820) (lf 990902974870650954) (lf 1400995)) (node (lf 129207314768011) (lf 927837185984806956) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 8855419052257054507084) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 8560090965708674318344) (lf 3522847) (lf 3522847))) (node (node (lf 96218744414351) (lf 981902379597906006) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007251) (lf 918829986595897390) (lf 2007251) (lf 2007251)) (node (lf 7852679251) (lf 1004413776973873164) (lf 7852679251) (lf 7852679251)) (node (lf 3408207) (lf 8707773006888699510796) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p34405 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7605a80b1003d0c0e1758302897b122c25e529b8d3e121c37252998d420a8225bc49f096d172e2e685cb09d921f643f887ca52f07cc0e152958dfa1c143704b1996562c641568ac0a5270bdc2bf84ec85470b5c151479d8f8a1e72948c52f0a561c62114c17b04514a3e35082a2a51b1cdc173528b8a3200cc2a1928980b247b6426876190561d823d1d1ed0f454a1e05181f08a3b14743018251099e06543ab8844a50b059c162849b25010a9616b82a4a5070b5c35082a4a5030404091527f8afe02040e3527d89ea150a93dc5d70ba613b293cc17900d606d2260c73f09813ffe2218d529fe310ec21a84391ac53fae6618cb924d6331a629cc531fd63fc41c790129fd7314c7f5838d1fe53ff61a284f506053fae1c98c539ffe3ff41cc8fea95bf2c1c56f927918a609e462f527984da09c46404adf960e2bcc56f826f15c5363638286fb0d1535fe6bf8d8d08ce361293bc71f0d8d49d61ca839122c149ce0148304a4e305e403881b4860b13ec18247dd90561f72937c50b0db61912356c4db09ba1ab23ccc4d309aa1ab21eac4a7015e0f523c8c2d50e8605c4173476f8e8612fa072c1630e56127c2e382d301460a0c4168833112a219c3bc87a311261dbc432926d03e2030c06285e90bd606b428d803100d600842b584f1036a1e6c3cc882b10f21d4441f87910026133c0ca80e50ca204e437c80f50d1e0a92936c5c705a6028c0f7526b8e3e1a442c884690d9217a4934c8871112218216fc721059a059415d82dea4cf171c2c985e8a4cb127c39584b4a4c713e435e85a0a4c313f42b5817900d6481c0d9925fa3ce1e0292ed23b0e621c6292dc2f5095a12ac19852558e86495292cc07103651eb644087aca4af495c2c985951b11495e5ea859117dd495625381710981494e05780d2a4a349448a984ff2339494627c84fb22a9493e3af87d6a49b0094180524ba29a0e648c55249a29a0e74801438380f20e0a923c7c7248b22543d152438282054c06952418e56127c2e283cd247f17ac91ed1ed0ff948ee34e869b09d948e62bb85daa46f01e41c2522fa46a454c9179142a46b48d41c8838f201148d68bd839d1ff148ce7ca838f1f1548c634f84870dcd48be1cb838f1fd948b62e385eaa3ef12b405c91f6a45701e41c35229a452454c1cd9008a4530e641cf8feca44f40148ca839d229d489628285730b6d488e3e78835906e20d2910c69901fa0a3290fc2d70d52172c38c521d8c7e1b9290dc61d0465482626792090b41486627b818aa42f147c01a8318a42b43a4909c05724231e0c3afc8830ebd1a3635087188d131a3437e8688a41f1ccc370520d90aa1e12905c6bb073e168217ec2eb05f9482642888811075481e0ba802703b60632902c5690b39480e066809aa4030bac18251ff8ad607542ce51fd8d7a167a8fdc10b0226055a8f5c7d910ab21e442a4797a3d61e5a3a9c7dd0ea647e63c490e8a3e7199c07582608fdb1fb48f5c8810fa906260148179039a140c0c451e98c361aac11a51e58cce03ac21551d381221fb44408764901719fc34087188fc71a7c22e474d894e13022d1c2f70e99167e2d184c50b3d1e3e2b483930b411d362bf808107091d2e2648540800f001c00291f28dd701dc0f981c48013027405e80a5009e028c00491d31016008c8f4809b00f201d408e83fd1c6e41a4839906f08b6112c5a591f715a9014621286688013028c028804f014a02f48e9874d10160bcc011800900061bac1c583ab20d215a41b587ef0e961e3c3f191eb23ca407c830817d008e025c00f51f78bb20f52375c4070b06026c08e811b00ee01e4374907320f240b482386eb20d1477625685d907b1475e0e990308e9b202c01191f700460024001838b07560ed4834907520e615a41b587ef0fe21d2c3a6878f101247740048007000a00040c984cb07fa475c83751f78136047408d807700f241a48399047205a0e4c0e98ab48dd71af40e9839317b51ba637486fb0dd547d6022801ea37706048dd51f38c0208a23cac4ad07a91d5e3ab8794a3e31e4c3f3c82b0fcd47be37c85eb112647b644a885e8fc322043f647498e921f828f5c0070002146c0c951e9876e41da8f3c8810f2d202e012802320ad1d3e3a7880aa3cb002400091e38a320c5a8f0c54310931d2c42451df8a86132c31551dd834e407a8edc74b0fc547663f6888110a1475e22583e8a3ab1c7c2f551d3804600847d447f58ea61fd23c6c8810f191ec63d888790f31474628d8542a39f031c8e6c8332397219c3b745bd81d2007a2dcc5bd09a616e28e4c0e7003d471e34f810308b9471605180c4a387165c04583a2a38312a41b883d4a37f1eec44a88848eb70b3416f47598b8e1cac25080a302c612d441688330eb61d6440d876f10ca114c06183970bd1336602f801e960f2c1c66c827704d62be266ccb0719b209a45954b0784ea099c1398b0683ff05f40ff81c0a37b0e647c851bb8c2608ca8dcc13d028a048a6bccb451b0e10d46bc51b781fe040c1c351b589e619dc31551b3827e051c09150e982ea0622821d04321d146be8d78237048240ea8d7d0e30472411a874d1af20a208e48745043848608dc1209042a3631c0c37d8101054546be11d8245206d46b6139827511fd46ae01f804302ad0bfe17582fea35346a4808839b233d46a61ce83992019) (ReplayFast.packedGroup 6 0x28c0d780c324da4cf6922876ca6771a641b08452a67347241315337814e0f3299ac59324394cce3558460a5af171496b5331814a0f3419f85eaa65f028c996c75b25ca030a995c10908bd4ca60ed8fc0a64f03f434c828ea64b3f0c0ed90d8a64718ec3705321860e0d5298fc30708114c761b88cb8a6370c7427653198e4211ac2cb9317a52e12d298ac52507a14c4e081845ea62317141e5530f8a620cba986c14701a54c2e3488452a61305ac24684baa60f0dc422f5305a41a1682981c5c5194d4b56663871f17320b242c986ab0bd2117c2e292d4a6030dd404152ff86e247da97ec163014a17142f488690ee2200c06283cd00960c3c1aa52ed8e3e4bb495a52c98d2622542e381af10be49143dd92c903dd4bee0b592f6a5f321a42f552f7891212fa97ac41d19614bc608486ab08bd17b60d792f08bcf17b437685e6a5e711ec8ca52f184163022976c82f1066217443292eca5df1cb43ad52ed8d921bcc2f452eb82de1d32974c307078902b604e80ad1812171c973c1af03dd4b963b887cea5c70594397875b0f9e20d425b92d9086211946588cb925c312ac1f591c6a5bf124c25c52dd8eb607943d087cca5b71cbc3ad52d98e5e1d6c91184b4a5af02941e552d586e2329a969c5c506220f32968c7d110d54b3e0b784bea59b05bc25e52cba58a12da964c131051d4b1e25a92c5906a21a2961d21901894b063fe876ca57f17240f852bda43217aa95dc74f0fb54ae63488450a56f0e4482b52978d922174417528ba56a4a1e8e680c4a4eb20fc4165273820632e2933c7551059498603d80810f29473e0b1808b239e12d292cc0370072055a926c7510ef548a68e792b4a44f04e4420521d818617a490cc77310d5485627f92a6a417173c2fc51e3863610b28efc0a501893ff60d6828e913b187411a41df8f3e077a072c2d701c9226e27991de8eb311943ac451d82ee147244cc33f2515225e0119214912b1c7c933489389f2482a444d229244d12f625384bc910f0e5c93a4883873a49ca440c0251ff921fe0be929690f70b4c943476f894e1dba182c2eb060921e60ed926090e70bac92648678ada496241bc2ed23c520ae0ba9218903f1cc490e46eb82fe1baa0c2c175030907be16981ee836b05e40da41b782f206da0d9c17903650dbe177836e8fa705848e244b5893e12d218cc2ed063106560bb8194832305dc0c8419382ee064a0f8c2d303e107b616981ec86d70bbc1b5418b82ea062a0c3c175030d06360ba818c845705ec115422782f6089a180c2eb06010f9e17883e6862b0bb418a431785da0c5a1f2c2f107c9114e2508452879712941e547758fa61dd206cc7d301b11f463e987d08f571f4c3d547738fa61dca09cc83702711fee41b87fa900720dc40147c5906e207a3b8c8370ee1004e3e280128f171f143c5476b8f8a1daa3b1c7c50ec51d464158750904f20ac413476990561da2432c86710c9200643388008f4f219c3d347a190ce1e82305c87f0c15203e43f880e90bb2224443481d911220723fcc8890ff11ef644487bc8f3f22243cf483f912a20fa3aac8950ea9206e44a881a901b225440647fd912a1ff23ddc8950f75195642e865490db2174439482590ba209240cc85d10311f0e42e87c28f6f21743db482390f2208a3f8c8790fe11d9e43c8766902f220c40b47b591061ed23bfc8810efd1d1e4408746900f220440346f991321be2422c89d0df1210e44b86f89083226c37c483f91261be232ac87b0ca9182e436860a899f2104267483d907e133a41dc83d099d1dfe41d84ce8efb2114267477b9086133a09cc77d02711de63bd81388eeb1dfc09c47558ef204e206cc77501b1004e3aa80128ea31d4400947478e8e004a146c2cf05190a3e167828e88a3128422844158946105220cc4a308311076251841c882f128c20b441b8946106a1e4c4a507910f3625283cc86d30bbc1b4436d85de0db21f4c2f107d112ce24f84b2a54b05fc952529985ae4a623f1c4a90fc5130625384c0a51b0b54946529382fe4a4a947c2d7251d4a1604c9284a56b058c93252718ada49c21c1c2f707050fce30e83f2a4570bdc915520789fa481a959c16b0e9947a60c091e8a4430b3c910523785ee48da90bc2ed242d471e24391c684070b6c10143d9895a0f620e0c17f038107160bf81c4838705fc0e1430d85e60c3222cc4a908b10e2617b838887030bdc1c043d3895a0f4a1e8c4ad07a10f5e25683d684bf0b6412f426385b2098a132c2d904c90a9e16b82a685430b5c150429f85ae0a7a0d1c17d0345071e0bf81c683ff01ec0ff422f830208ba119c18104654ac617c83f2865f0bd4197442f895610ba216c4ab085910ae255842a84bb0b6412e426185b20982118c181046108d60c08234839305fc0e4433185ea0cc2196c2f506590ca617a832886570bd4195438585ee0e121c3c2f7070d109e2558426885312ac21442e785aa0b9a957c5cf23811186254846088bb12a422e445b8952116a22fc4a908bd46de17b91b68977129c25d44b9894e12e225fc4a7097d4a7e17a929ea4ff05fc93f51e58956479290dc181243547ce16c91f2a55b141c3224777906221fc3bb52ab89ba1912409c83710254aa624b8c9ca54f18c418187dd10e94a960fa807b03894a8e29785270d094a862d285ab09d94a7e02385310661)) (q (ReplayFast.packedGroup 6 0x4c7410685af277d4c761069359197e1cbc53c8163173202b4231849b090e4b6425a8c9d055a20cc0458c6f23964e6408086a1054a030c60481bb037202941c391f7194d4b5610680ad255305a49465297a00a44a40eb9072a4e706b4152420d973229e40568cc7041a32040b08723057649cc042932f265a30240528ca723ee4a5c65f816b255212fc39f8cc30b2644b41d885b8a553331c1068c8114f205845cc82bb0e4649cc042932d014a329c9978c0923ee4a5c65f835f0eb61f3c3fd84630922470c64e5297a5b211ac233931d193949ce5cc8cc7041a320415d8a7902c202b49b88fdd197e022c9aa8c9c841b05a41068cbf0e861d32106d273010a05a416a8cc7173229e44c0897d02c61c8494b8cc3041a30240519399018611ac233876d2396327465c87fd1066025c254810312f6329c2e483cd25aa007c1878c8f24b24c8294bccc714f22e649b4934ca4e705a46638b9914f249cc65f8743097e124464e808b0b2e402410985b8a4e74f0c3908a7902c605a493984b51066219441787f9173202b42c993690bd2302437985c5252e329c15a91f718de0d7c94091c325514f0e1098cc2a78347349af53bf8dd2101c1e2481d903a20ba9dec16b09814eee0b5849125bd4ee605280c2a76f4d1418153b5876247dc65393b38b8a029490e53b18b224d8a9d7c80d105a12da9d6c83509694eae07f8cd8a7531e8c2f453a7a392486a9d2c0ff003d4e8e1e6833b0bd54e860818122a73f17141b0939e8ef3472c3bc539f8bd248f41e5539d903a1ffa9cdc85f0bd14e660b180ad0146030c3b691cb248a20cc25a86ed0e4207bc66381ad035e31bc9cbc10125054b560b192d5096d4e5664080ad130225f496d82ad15be31bc0cb9283272306ec9c853938fda0c0a9c8c6a102024a3c8dc8adf04c608b437e86650dce16c427653778b8e028c40287fd0ee61eac42f9376a6d31cac0b1938f096e4ad42c99369010a4d8a9c7c5c7014620b44199245239621949bbd26d26ee030a3acc0fd0d321d629c6c6fd0e0a1b9a9c5c76b10b54a6e1ff929aa7131c8c15d934ea607027405c930324394e1e3998b99015a302499782ad18de040435092830dce01dc2d281c4a70b1ccc05693850b5e1b9a9b8c72f26e14e16231849b25b20aec66353838cbe1c629c0c36126ff17241e5537d8c2e1c629bdc5c903dd4de60b49280a6ef07542f4537185760b7c9b892d8a6eb150c9b9c8490f054dc69b4936f8f9e20d425b536d8fea1dea9b5c6a905494da60568463237249cc233813b19722bcc21a8cb126cf0fac22e93658e0a10aa939c0ad08c6119c9398122897b1cd425e53638146171c90e5361a582030a9afc0a301854d760d6926ca6b71f8c90d928ea5bf1cfc25f42238aea070a056c0ad042a088a62fc72326ad088e53c80ad0552317c39f816b044632040b084bf25be118c248847b198e327465c87230d222e642cb93578eb61b2442e87c8a69f0584045932c98bf29e465f934f18be331a9a7c22319021cbc0b182a925b61f3c41a84b710061dc4056873317324d3c65380a5265a0314045804b25aa327464785af0abe0d6c2fc830f0b7e0f329a7cb99015a0aa40b1822319024b6c3e387bb25b2118c397934f193a022c997820918114d3e5cc82c518de02b415493531972082434c80fd18123fae0d7828e98bf088c640872f02c60aa496d87cf106a12dc3b892d9015a26044be846b08ce327465c897b194e0294062804b25aa323c2af897f860e0d724bdd2af016e02cc00f4223842602b60569359015a05ac25d822314f24d5c64e80ad19860aa423d8feb0b8e081c6044223a6ae327466182a912fe25ec9a782c7058a32046378b990e5a05842ca808b25de4cfc99687cf0f8e1f243e68c09013a04c4050809f014a1dc43dd879f10ca329c06381e303ca17a42f385d9001206b441586f304061e0414681970e8e088c62f534fa6ae3274056816b19860aa4663871f0b224d3c640816125de1f243e6885d10ca17a437986c908c612ea9a7ccc3269e331a9acc73525bd4d5e0569355892217b60b584ba8847014c06240ad99860aa465f872b0bda0b1c640816525de4b643e78835096e02b464e8465197212a48e383eb26a902b66618cbf0e5617b41638c8102ca0aa45cc92ef0f9e20d425b87c7248a0b14637842302ce026405692d5191e01940694423998632fc39585ed058e32040b282a925de1f3c41a84b70ee226044be8a79042e0b6c21180850222025c08c80c3013a029465384ad02ae16f49aaccb1086a2bca211ccc3197e17b4163821705b61cac640816505524bbc3e78835096e1f3443292d908c626044be92d5191e2bcc21a8cb1060e12ac1e2810d022a160c36d86d10dae4a742f4840902ae16fc2118718a6a71a7c983c103260d4b5621f8af28bdb331c65f8cc305524b5464e846b0bda32049a8c16525b117b62c8846b0e560aa41608b9918de1a4c98c92970d92049453c88850f7617b414752d5998e32fc66182a926a20844640816525a94b2e96585e8a6a3331c6618cbf055229e40b1934f19024b5696c846308ce4bbc65c87cd0206219496a534f85520b045cc8c6f25924d361028c08a52f1cac94b92b4891f1cd424784b8a6972124429534986be0f2a9a3c735091e4b3a9a2c78b0fbd4d0e029843f018e4d068e684b6a67f) (q (ReplayFast.packedGroup 6 0xc0a6d8c441086a36c27ffc07702fe007a7f8cff124ae2faa7f8d2571b76165c6c24dab9b562da459a843716ad36ae7f88fff1b552d6e5f68bc708862af2598cb31087e2d6a365c5930d9510be075842ea7df1a4498b4b31a7da355c2208b30a7db10cc21a8b3896b710f42188b5aa28f314c4439147073a460a9f5c4411af14fa62ca859117e94f9e5618591157d4f962ca8b6ea7c70fac21351a9a35245629f0c7230d2211a49ab53df85ae04040ab531d816e173c98e53dd82020a921bbc10306ee117a9edc197040508360e285d104194f662ec80b907ad4c0607f80b326014f5e15693d5835e4c9a9e9c22f20854b6e0b281af055a1a6407e92db051e1ef43e453d180ee4f3a53cca7906014f3e2ba81c483df491c0f75397858a4e5a9e6c16525b54f2e07e93c98f760a3a9a9c48326a54f1e080928ea78b051c95282a4994f1a64653539b907e4e6a9e1d1cd01854ece395816327651de63bc80c2a76b0fac2155267893e10d40719267096d4e9e2858644a74700c40ca539f8d221b229ccc23523d2187422e539581464b0c44a539187964e1e4008832a70b086c910537190d217a29b6c0eb08594da605280a3187d4c5e3909316a5c74b8c1f5870508b94d0e17c82f708b54cae21a8da4994f06bc9368ca7051d4bde0d7926ca5db184c93752e387d6116c21583790b794b7e1bc8cc7820e117a661c5c50eda1dc43fe8869274532e61b88cb8997f012c0624cb98df61bfc22f81470f29329e3de87a4993b171c0c7887a991f164c976483b909220ea640c3cd079614649b6836c98df0fac8f24c0981ee0a325ccc76b0fbd29e62a1898190921f5a030d1b302460184069497d82d64b7a030c0612749130692c801e841b15fc3ca40f582e21d0c97b40ad81ea02b410a8cc2815b08349ac8cbf01ea130404c8c9d0192024c53c8c811732059c056898112fa16546048c8f055a31bc16b8101251e4a0c6538465197212a48e393a702ad329e8ca8575040e0712647c0f50982026464e8b990b2a29e4640820d26b232fc0b280cd015a3adc971935125b6323c23287cd197221948e385e707fa14d41ae4c0981ea130404c8c9d1732165453c8c81041a4d6465f872f02ca03240428463090e12d465c882f10661fe443283a30bd20d7c1b085bf0f2a329a106c0f50982026464e8a7919022e640568cc705760832260ca7919022e6407a8167015a1304661820f18124d0c940812318de03fc15681af038242fa260c4c101ea059c056898112fa4cac9a193ab02454d0e24c84c181ea059c6639343197e4da42608cc2a6d3331c9a18cbf14f232045cc82bb015a17742c9912d269b4d542dc534394f232045cc816526e14cae9ac8cbf0e562e6407a8167015a034c929809d2366329c24d8487193a32e42ca939ea637072c7d452d5880e1ba225ec16f09792bce0e281c10afe4caa53cc21101e908362cb912d033308542dc40f594f22e641069359197e058c96a8c810332327407a8103020232e46378465055a4b6207ad34d01ea082466140f58332083496a8c8101ea2e640568af3055a31bc35082a5260701dc04d4417886a038c25b841725eb203c4184af394f208349ac8cbf02c64d3407a808525aa32043978199193a2e642ca9303015a3adc96d92d9269e1f2c3e68465026a029440788651972329c2f491c70bb20f5c37a83db07d60c3c97a4199a5aa320453c820d26b232fc0b18b9926360ab463786a1270a330c080934d041a4d6465f92d519021cbc07a808514f2058c9b493b526d24b549a680ad041a2e64640931b055a31bc35082a503e607dc0dd82a301ea4d6465f872f0332021453c8163130225f437486e70c261bf43218af309da4d0c64783070aa24bf4299831d194d4da69b492d5269a02b41068b9919024c6c1568c6f0d420a940f981f703760a8c07a809726b232fc3978199010a29e40b1898112fa160c37486e70c261bf45799343191e190c18384ed07761544299831d07114da61068b9925aa320498d82ad18de1a840cc80f5010a29e49ac8cbf02c64d4c22f8ca706be17140529361a6c20f2a98dd34d041a4d6465f92d519021cbc0cc80f5010a29e40b180ad130225f496d932d0f9e027405288350ee2329c25b80c723ee17641eb837307620eac374910b0686323c321863b26354d361069359197e4b54640872f033203d40428a7902c64e1c10b531d863e0f5a658d02d03b243520ccc0f5010a29e41069359197e2e64231931d27324d3464040f594f208349ac8cbf02c62e64056898112fa4b54640872f263a46e48d980f51c0a3f747009005055a31bc08086a1054a0a8c5799343191e066410b81bb037207cc6588c9d08ca32e422f801f070a0c7c0318048996302b45cc92d5190203d47ee82ad18de040410686a1054a25f44c0931d1c0a38041518199042e07cc9c841998e661b943738613237617c495086650e3103d696a8c81263a08349ac8cbf0e5e29e40b18b99011632749b48cc3042e03d409d8af3272a1f3c3e6883510ca12dc21a843f1962323c18383c50b06179c97e8535194e0c6c1a940f5815a2e641069359197e29e40b192d519024c740458c9d26d2085c66191b30e5e26044be9281024631bc07a810301fe0ab465c92db0d321f1c3e687bb10ca0a3c00f81ad03aa06642f485bf04054da605692d51902) (ReplayFast.packedGroup 6 0xc143198ebd0b121dfa44cc8991ba138e60158e109133516416b82d905b639e471c85ff1132068c26e823091330cdc17582d705b20b6c0168015007608c46e484e3110207243ea8e1b02f2226273cc02b066e38469db818a87ef0fdc7088f289ba351bc7448e8d1c3e3a8c0158dd110553846a3782d705b637ac73c8e7f1c3e3a8c0158f0b09b6374487481cf28e5374670881a51ba13c2e01582d705b20b6c0d180150076374470890e9039e51d273fc2d705b208ba73cc2d705b23b74a248e889bd70b5c16c8e8d28923bea6e1c337068a08821fbd46f07ee3b6477a8e451eaa00ac0d28de90672204c706839d03b61d4c4394813a8de3bd419c802b10263c2c1c788730fbe1e2c11c818a90273a0c73f81cf28de3bd419c802b21d21e243ee8873073204747a8408f80d6023a1fbc3f71b86204c6eec1a51ba9204e40981a51bd5204e10e88131b9f06946ee4cc990921502409ce83005651bc0d28dd91b9e0cdc409477d80560bac75e817b0efa1e2c11c882a843b00ac1758ebd02f60d7c1c785691cf2332410e877d1e231e2c8744ebda8de0b6416d85130a32068c01d8dd89cf31c2c16b871505b20b6c73c84db0b02068c00a81c099930e3c015946f031a1e243ee8301066e08860d28dd8843b0b5c16c8221043a332273cc2d705b6073c0e181a51b9d370e1fb81a51b910fdea378dc307ee3b147158ef700560d147208ee1071e0c043ef878b105643a411e81db1d5a046c6fd4e41868a00aca378e831cd6204e0e78607a76e43a21fbc2cb1d7a389c6e08e470bbe0fdc71745df804a146419f803305da05ec1c7856906021f543ef87d70e921dfc3b18e7887ef00946e08519067e00cc176817b05963a0c70d856b1e1a21343bd85410a86182430386030e4a177c71c884110260fdc18087d50fbe1d243b1831927e201621fbc39907ee3902786c025067e1f741814e11804a0cfc3c487dd10e60e741c78e109d7b3b3441bce9b067e20dc4394e9b8046146419f803305b60b543ef87d70ec6212402b8541017a177410b48378046146419f803305da22043ea87df0fae1d243b1878b109220dc02c805721d215042a1815b014a022c39285950b8a4872708c519067e00cc3c087890f061d243b08849106e016402b854102b602942ef9360831320ac0c4823d1c22046c75e4e8385ae0b6c70ac57f010207226e1c2d705960b6c76e8efb1b86392c7ac82eb00560d1401985191d363a0c7868873073a0e3c70a8f1100f25112786c7df0fae1d8c3c5884900b220ac13b85429d371464019817b0ad6073c87487810f121e0c3a4877f0ec239e6424883706321824303860300b215042a185c527e21c94409884089df51ec18484ee9bdb008c11f882a913314641768f0c89df3954a37947b09de1424287850d05b60b6426881a300760b5c2698015039213541188ded005a22647a48eef05ae0b6c0e48e791c7a0cfc0118f4d02f2146417694871d3608fc41587811e1b1d243bf88370ada15ac1e383851e19521e3008e9a9bdb37b46f58dd91bd237246e78dd10ad60bb428c8175039e180411f877f0f02061a44cc2d705b60724a3788991bda37ac6ec8de91b92373c6e8856b05da146419d867502ea180441dc83b0a852266a378711029e10b4a438f57067a1c0c38886831aae103444c83fd1e81226644c83fd1c71226601180f11131521e77a8e2b1d1a3bec0118601047e19d49f5c631284e20aa59ed4871aee4fac59e548b834e3952a44cb45290b52146745487881635e4219843b1681521613682711a55520e1ad830ca8f7395418681a528f5520627b9375105551fe5b1846516d151f62348db4a8f7069ca37835a953b10ec2208a9c953f2a7c52284351545484690890e8a8f312940538138a8ef28c41378a34a8eb0704732547383863992a38c1a506b551be16c82db28db14c402381a29eaf3d5c7a686771e913d5e33d86791ead51ae2ad8682a8d3136c00a81a2a45715cc91554678f16062aa32c0f100b1518e03694618f121da4048545f807a0cbaa2ec0710ada0db2a2dc78710da18b2606cc0d04e22b2aa2cc2d705b2187411854578ae616caa2ac8550b351d9e3b3808ea8a70edc18647b1800600140da87b10455514669e827119ad513e16b82db287d51365de826d1755512e16b82db044551263098230a88f01ac04847678ece1e12a22c57f0391510e1a18302a8830b5c16a82c8a87f01dc0e0543d867e14640198318a877101c34354398e061c443455437866e146493e54358056495aa19c525065d50c633c80aca85f2bbc576caed08ce2bd2a16cc5515ca09b4639542b831a50a6318942790da1e1aa12c6db0591508e2e385e8a7e310ec9f85421859e1a4c41f541f8e5a4cb60b0932ca83b00ac3a982fca6fb186c9be46c98d261b22a0dc63b0c8649eaa0cc535197e0d629bfc0a726fd505e36193ad111d505641a87c5096a0494229539182c602949c884b6a82702640b38122a8230d0493e540f80461404122940d80b2502e908818aa81300c40128059249e0bfa8fad1f502ad501e08486ab08b95016398863f0d0d500e39d8686a80302a4055801ea7ff12349fec73b09711dbe349828c82e305c43b753fb8e42119c25a53f988ca0d848bb53f78e761d329fac16327714fce0b184b6a7e3038c325841890871ef442152578a06)))) (q (q (ReplayFast.packedGroup 6 0x38c2a4ac5691b8a3d4c0ed8e3a9ea701b40484edb810a0f0c38084a709561c3c2548f0f1ea63d2c7a18edb0722112ca48cd751afa10cc3458d808287142c2038085292202140a1814b0245524e01384f70ea5524636d83bd1df53af62818ebc875f0ebc1c14317806a147c18b548f8882364aa46c03d24b5474e8e9836ca91712ac256948a9b8313446e0548b807a0d34195548787224802a3dc307086e356a449c1d5112551d627192b0a8e712a4256946f810215fc1c454698c2608d2a33c4a7095a2d342198b50a8830a441645425895612a46fe4e9380563a4a9bdc39b2401385e053937a9af712ac2548d7508ce35ea40bce0b0969111e22388170fad07be05385c903dd383e39592b51c174b142f548438d32210c9c24e09a42201726e3ce0f1c1219ec70b8e0f1b8e13d4a20884d0fba0bf41c59459284a10147054e179c12383c70b86751b8e13d4a20884d0fba519c181453d8a7a17742da4cad887632b26fec2f907e537ce6fe929f1be5519e0158df0a8b312a425694498ae60e026e3c4ab095a0ccc1a283371b8e37f4a22c03d0655510627a84ab095a50dc6fe929f1be6146c2a18333068a0cac01e8dc6a84b0e341cd8dfea7471aac08482a4a6af1c8c3489356a6c315a472ac4fb1ca94c3e023930ea61b1ce4345468d8e661a32915c9810a8148361a084f5046d2a7e09d930c953b2a7454f51f982de4fda7bbc0350325371603683951b893d660e68f769eab3b848f3878121d13d4626683e89e9b1da48fc4f498a4a0cb27a0c4e3038d3cde38685f89e2b091c0eb818c9e1b0a440e34f0b8d3e116277dc5750b753bde2ba85b69deb13dc8744eef8afe0e1a775d37321d13b96148823486d701b42b4836a9dc315ac0ea92789dbb146c9d14ed98a320cfc2a1436b872e0daa217c667085d3b161948331007a0d7275ec02b03193a8606b823d04563a840c64eada5764802755cf1d06823ca2753c5030056062a751c0990b713a863d687809d1b035c7464e9b8a0600ac8744e938ea64802746c60907d13a262b985ba9d070abc5c54e7990da215a735c56b0b39399600a809a9cab48048f5859c9c97106c18783d69c8f519c43b4e4584de09e45634e4189aa138c2dd4e3d80620162715c6770c61389e1d8922a9bf7076c87448938ad6224a6e2c44b06d9370e3c58186876b48342ce4189831239fc749421d867e1df20c4ce331c4e13dc0ba821d1c5606246e18dc507560ed46fd82ed0a3243a43c0878510aa38f477f8f230ad21e3c3bf86bb0c123cdc1fd8f149c7b062410e8dc5076e3cc2717c59d1e22216a6fdce5528de3b926e4c2db05aa085a6e2c21d1b8638ac7198e2709ee0e2c72a82db05aa06949218c871ce2085c2ee90e90f121e0c3b48849288e38cc71384f71caa51bc6fd8dc51c3d370e7198e55190e370c70081cd1ce1370e71981891caa321c10e83b71e62073c73842378cf6150a0c4cecd031238ac7198e2709ee43a47198e2709ee08741c58e5528de1e243ee8dc30601062672a81a51c563b3472a8e331c4e13dc10e838b28de37241808ddf0fbe1e2c72a8c871c5638cc71384f7291651bc74d882b1cd608dc0e781889c5739540d28e330046377a713d48b1e511ec614287b09c3f14642a04e1b81224e2c3c74dc59b8a0cfc6fd4e0d8f3637b63b494469bd703c4a074de983164d14180421d9caa069c10e4ddd999e09c46904dd9a49e0c0a6eac245031537463ea83029b9f09c413c8b9c9b930cdc1a28dd89b83136c2dd4c8785ae0b6416d8899838651a40e044ef8ec21df210ec4ef043a204640884f709ea389a408ced90a063912400c8011021220626884db0b6d087672a84ef0439177ea1187a310f508862b99236843b0874381871104421a2c11b80ad1c8a19ec71e4221843a08dca3787030e2208842ef8ef51df61a14a3780ad0cea3bba2efc5df1cf200ac0c587890fba0c0c19a8f48906f1c0c3888684902700ac440818a8efb00cc02c45df8e061c4476c8edd0d0a0b2e33b80ac8443087411b946f0bbe088402582cb067220dc0a78711085a0d647a48c87081a0ffc7a042cb80961884165823728de3bd41a2944b1cd651bc409877d1d59204e16b828506b2318a110d46f1132204c1104899834a37a2409ce790bbf51bc7628ed91bba146416c82d500460cfc0c587831092150c3358ade87ef138c322423785ae0b5473f82371c4e3a242ef823d1dba509475542379cfe0fdc11b8e1e8efb1b6ca20423785ae0b5411d82371c96509471143f7848a08e4165ce7f28de3a9c6f58ea107ee00ac16590e887ef0b5c16a944b1cca072ca128e8485970cdc9db421d87ee087473f85df0596391411f8ea0859739fca3782451c56391c70f86010595177e713823f1d1108761fb946f043a3b1476c8e270a3206946ea833f0046062c3c188490cee150a2c4d3730a7d08761fb946f0b12180440985df1c563bdc10e83451c8237b47708789071e1f74439421da8de3bdc10e877d1b9e15ac7418e6a8bbf204c2ef8e470056062c33b88818f062124a1b45df9026180473c82cb834a37246e0851902f60bac16585df1c5e3a0c70d856b1e1a1dea409d46f1dea39147aa81a51bd20ce44098e0d073a481c9a288728b130fdc79482eb28de22647158e8d1dee05d401594591dd617fc0c587810f121e1c3ee886d1102) (ReplayFast.packedGroup 6 0x3cb425483ff1aa238ec6f88e27080e10147188e291c8613d41c682fd0faa201c1f38d5b1c41371e03b81c49ab746ec3099469028637c4384815102961c3c1318e53054a1bae2ba86ea9aa31c043878df91aa2101411c82411d3e398475d4d519bf23cb427b81430952101c6e38e271ab63544764802b06061f5c4248b6309ee08e412085431d223ac433592ec9ab70ffc380870f0d1608e41208e9925da3ae26a8c44b080e37e425384ab095212b479f8d5b1aa23d4c94f8f471e4210d47688e591bc60e34a044f539e4210347744f47895612b4a224f3f895612b41a9929f1d8a3d1c79f84dd1ca71c043878e529e8f0544387826323753cfe11c82411d0d37e66fc84071da13c460118031281932b67878cad15dd3c3e219844115d536962068da49bf33cb427b8e389b8f371c6fc4f098a1a514a782c20f01353bf625484ad07560e0a733ce6705f93be62ff8f3a9bff0cec19b8ed49beb37d4a398dfe9de7058c914419184960642771cf0f08963d0a752c1d10121050e0a18e369d0303c4a044e698a36146472e4e67930249f2315c6bb0c5537b61a0941113020c023a9c263045d050e3a981431e690f8e25584ad0a3614641f148978062225a1eec3dd2499050e73481430ea651cc7318f2d1bda0e7c1ce8f2708063b426f6c0271cce37b43c44e69828651cc73a4e67804e13dc6fd4e6383b607347404753828651cc3a981cd1ce939863098e538d1649ba3a9c14328b20ea41c580271e5a13dc72987df0ea5394e0138f2d09ee3c4270cc981060521fe1a2887287c73be494f8e608457091405641438286100c11583e3004e394a1f1ce37080a075c7318f2d080621fc70c87d710920f8c7a78d93286e504428d8d9a87c71f6c4368f2d080621fc1fc811f07c63ae2731cf2d080621fc1fc8ed31c52101476f8ed50bfe19d412293ea90ff13dc731422b8286100c796822b1ca621fc731c4f51c51394e0148e2890ff050c11584031c5221fc1c88f0290ff050c115887f0fbe1dac7a98e3099e715d40e3487f8806386476847538ea63b42115c3f9080a08aa3a9c30106823c82115c0271e5a13dc201822b0ea63b7a115c0271e5a13dc11587538ea63862115cf2d09ee05d467984031d923b4c41d8e8b05de035c304823f1cce1e043d6877f045608a42b2856d050639a443f824b1ca13866a438f029b6b146c28c8d799c324a7c7164cf399e638da6bac341254d33ce20284031e5a13dc01390e90f0e21b43c487dd284a33cca438f0507c63c4a679c4f71dbe3b4c1f1c5ff048a38aa0bdc74707c61dfa0a1c1431e4e05ec7818d75072a3cb4380870f0d063c841fe84a7095636d42258e5319e60c1c6bc4e53868e0cec6f2948b1dd936d625384ab095236d46c08da5060e10c46794d759e4e050c0bd8f03072a0ff47968e63094e12ac2548f4f1e8a112c6ba8da328f635f26bac4ab095210cc21e8d51060e35d26c9ce630cf63d3a679c4a70956358c9f68d5696c712ac256851b0a32394c94f8ee2942b02940b18871a6820312008c44b05de37143f987f50e9e1dec00883e8907712ac256851b0a3214f6728929f1d8d0fce8f0887082f73c9c0a18f2d0e0212ac38784ad0d0614f47648edf1daa19d40bd8e5107e6112c41d8ed306660cec76d8ec709ba0ca21f9ce5102a212ac38784a9142a10241f98e8b04ca092c679483b8a3605dc33a84f305de112c7698edb1b2617ec41d417b9dbe3b5433a84f305de12ac25484ad253e3b1c28c833b16c6112c76982f907e63b6c7458d930bf605ec41d4b63894e12ac2548da51b6a10d45b1453d8e1e050c38086831e4e3cb4752853d1cc719d4790453d805213d49bd87d71092398c29e4e5d895612b472e929f1de13a967968ea50a3614646cd4ea59e5a3d3c01484f526f61f5c424870f0e021a0c33d853c9cc713d4265851b0a32366c2048029095612a425682f907e64dec3ed886d0c62398c94f8e8f047e38b2731ce4f047e38626cdc4ab095a398c94f8efc8a7b0e6c01484f505d6021425584a90a7a3c4c7a7937b0faa1f84752840905f20fcc754817b0efe364c1de8d809b27129c25584ad06ca366c6c9843528cd3b6e25584a925613a9625584a9099a17ec6e292b11e8914f601484f526f61f6c436840909ea12ac25482f907e64ac42fd84e309aa18ac31886af0d763b6c11f8ea50a7a3a7276dc4f51c9238fc29ec3410a79397e25584ad0a36146472f929f1de53b5e2ba85b49d1b4b142f44e6789ee009c0c643e788963a320a1cf2d080e0ffc0a18e6700d605e476d8f471e7e3c2476b82f10ada13d4014839124021f543ef91e7100e5244a348e9f01ae18241f380130efe1034016851324b63bcaa48c28324f207347214edb9e5a101c1ff81431cce3c0c2b68edb1da6112c6e287f70fe61e743a78e8d1d1651a41419279039a38a276dc56d072a13d401492010faa1f846e28e3b039a524a73ec28524e1399e384814b1cd239bc73b8e7b1cfa13d4014839108960d04a4387d50fbe1f5c3f088070ed621246e28e8d292a13247338e810c2608d4152926f0cd649f20a1c3ff080e021438084a709561c3c254814307863b6ca4b8ed51da63b2476b844b110e5242a4bcf2d292e390c175888303b6524aa4bc2eb11061f7c3b587d50fc20e740148f2d09e252547838341292e5074718549783b6)) (q (ReplayFast.packedGroup 6 0xd848bd55338b26165464f5531906a2dbc9fd8b6087df12041f7552f91c654b6138898e9d8b3b141a9552b84d22e72a94c311096e4e1c99b5527802e0cb2a92c4dd09c6176aa91c273015954863229042a92b0a84a4a82a2aa3f04140e243ed87da10aaa8ec5af0dc11f8e0a287e2aa37051415355198636109aa8bc56f0b6954560be818104bd544e2908562aa2315bc2db4cb9863654123bbc5d5197103ce3bb80f287df0fbca04550f8856109c074832ca89b0be417a84269b9f373ca26461d83020be430e84ecaa1b1bfc386950b8ac21a2aa84c8cd11a213b249ac933126a13b2497c92d125e13b2832d06506724172a83c5bd085954161f68426aa031c84a8055038906117aa80c46b096553fe16286e2a9fb0e7c7f754fb80f60712a7cd18d229a0cdc8b3539d9a86110c6c3533ba6764e749c054f7a9ee09e413a8aaaa9ef2ac413b8b8aa9eb040c242845ea9e7121c98954f18522070a421c4a1108553be39384b6a9db434c1a290c6a9d703ac13254e997da09c45d3484385a2210aa73cf61200e0d147f654e58dfe1c3434254e3858608d267dc27904da33eaa70c51b0a7d534e0af94d2a9bf192c20d54dd8e5612daa6dc72b0965502e23c845e879b04d41e65053868a0cfc8294055a8160152a6cc5192901535e0159200a3db00cc8f68e1ea9ab10fc2208d20a9a71cac2f184b69c13008c7044be588722f92a68c27304da2e1aa67c38f060953360758262a99701dc7ba54c9887e4fcaa63c2c50dcd5156a2a8784817f473405f4f778a3e3ddaa62c13d0e99529e19e91689e9b529ca52408f804e3d340474daf9b722db421a8daea9872cbc68c82791a8d530624b83c2a97f347c670826d166d52f6a5e94bf145e09ac51854bf84e209dc53254bd950a02b41348a44a97752e40568c5d04e22bc2a5cd4b904ee09ac58254b999f609a45b654b7965209dc69e4d498b2616546a454b589061b82a59d07120ae0d0c7b654b182120a9aa57c293046952b6393815f088212daa55d079047640eaa54cabd08662ae2a53c44108762f8aa52cac117da10d45f247e78f261f9c90b54a3a94652947b483351ed5529619e834320a5528e7b790590672418a3f5c80d0fd552865e582791765527e1378aaca93b10f4559549b973616445c751eda3da015a8c1ce2b17212efe234836123052ec60cb8262869f0d3c01e8f488bc720cc43285e2975f2ebc15c82ab17612ebe5d782b3177d526600a8066a92f00f4196522ba4560c02a4ac07d03893d4e0118f529bdb13d46f64ea18c123a82933c15f24cd524e274801e9d4b01ac752462b89f218aa708c4f51c214d861c79360a7df119c9f745df8b8e177a409c4f510251b2e38f86caa5930ad4964532f82c24cba9f5c52127d53abe0b18eae9c5710cc7154dfb804e37ea41dc50b1075521e01494868d1b0b5c346520d8a3648329bdc02926f551e61699478a703029c9c0533b81fa4cea96cc16325b15236281948ca54f039c953549180463bd21bbc48506ed4c1e242930691070bac441486782f2219a8e3c4a9238d52360158300a91706040bf947b8592519e08082a690ff13d443f544389fe510a030c16700c14db6333936ca8a714842918718a86f1424186540d89025032a08c47b12f950361f59409820611721f8c6a307e14fb6022832a87e3040c1f8848508b94fae2b7850509d94ebe294832ca6631c5438684ab01d210b4976c04102ad4a9e0cd8262a453059c05581569f0b3e1491492a7067e4542914d2291f0d3e1697692291f094bb68a092a7868a0ce48b452299f260cdc7c44f53a42201527a8d37d04693d1e25680af02ad23be0be82f50a6248ea476c8ed11de13b279fc38d08960f9c2398efd90462022503ca07086a286a776c16502ba2da2764cec907320e3c8914ec9a2220e4c8844ebb8b8a02943e787cd0ee2200c4329331018932e62e884ec88ef11dc1b88cb9097e04ec09f845f0e0e1e52757c0a327864ad274fc5930e3e17a2736c0a50b8a0f32734c077038d398637f87070dc1397e39886829cbb119495a4e5b82ce02649294e5982d20b9a729c5c51c1d393e0b193fa9c8709bc1368b689c571c9c0af93af27e1355e2038d569bff119c5a34d578a6a0ffc5b1830f06a62d8c38785350e021a2c6ff8f21095619ec6ab840d1e3137e630986449be7142c6dac5751075366e2258f511b8935e6183809a9ab712ac2568d7896c712ac2568e59253e3ba229ec4ab095a14f241dc6db0b690f8e28d85191be614d4289851b0a3237e46e6948d1ab62d8c2618db50482366c20384051d5e184ca348e5d1076397c729829106820f8c7368399039e50726fcc51b0a3237e46f9cdf316c608e46ad4df99cd20d1c02585190a361c0425384ab0e1e12a425685350d1603c46da867b1672366c3098df9253e0d641838b45080251fc72f4df982a21c3c13182329be712ac2568e2a9b6b2d8c1228d5a9aeb1f6442a859896c7146c28c8d751bf214d46ad81431b6a397426184cb1c2220ec77e8b63080e366c6f9886f10ee201c3c5818b000a0fa422584031cbd384601583411c2135d66ad851b0a32397433d84c309960ffc1fe8d9b107600ac6ba4e2b9d1e4a7c7274df9895612b472d929f1dd937ce26184cb1c55373625584ad1bb64a7c6e64db5895612b46f94d5b895612b46da4d518286) (q (ReplayFast.packedGroup 6 0x196ca0256018aea39a2affc5c50bd157f632d8682abf7196c8f1c31b23c605341eb54df81c610eca6f55e7842e02e42ec95e723ed57e639593f2abef1cc437055f586364f627abc72527e620c4419887d10ca19f437a85ea80bb3d5c056405b80ba000402d55f3ab7211caaf8c573071157be194954d2bdb14b438c5171a8a6158a616c5c50b8e30b27ccd15f22e23e62af5d1c70d3e0ffc37043cd886e0f32af4c17d0405579e93f8202abcb0584968432b80820caaaf1c1610eb53aee0b0872d1d761d6aaf0c5c70bd21e8c0f851498e4a4522ae3c5c926fe571c0f843cd8b8a1c9429d85eb10c621a440788030799577e17b82f309ca135c2da83baaa4f1384a9355ddabba2e345d982b917995776aee8c7305763242aeec2b7057a348aaedc5c525a1247648c891d003d576626884db0b69575e1948e83865e01043ca4b8997123a0c5cd55d58ae216d2ae9c4990dd1574638386fb0bf1573e8f9889d23c9528639294a0ab9b0b1c94655cb8c7e397aae4ce1726fe571e40187a89aaf355c79655ad82620f2aacdc5032b5934ee3938d3a87db197c1f6540b8d3e502aa82c65f2a094cde2e49336a8870094a2154f3804620aa6fdc4fd1bf50fbe35183eea99b1a7ca7954a98cce53321bbc6a706ed4f1e16293c682f70bc40bd51f585ea47d2971d34325c525ee9a1897aa94b566ca6e4f4da94a3d34a5455b7a3d60bf2806d159201a0e448bf40f382be03ca503d5b7140e23f2adbd5b711e610ec50055b7888210cc47650c59f3a43127ddd0272b6e40240e690769f7313b4a84892f086a24927d0cfa103b607548144fa19f76073c7d14f9d9f3a3e8275ec1cd1d793d968438f6520293e760ee81d303b23e727d0cf671f42073c7dc4f6783b63d9a8b4d16922820cec8a853af807a4eba8b4c335068245a2ae2d00322ea0e448a6408fa0e2400c867808f2319570e29085daab83061ca138634ab7f14a41e79496ab7b051422e55bb88da56e641187d89ff30e347fc55b3839a42fa6f4c503005637a2abed5b30396075c7dd5325a64a55f2adbd02721a9536e0b792529d1b1cac74694daab2f057c9635329ab2e34e2963c72b258e17a22f1c72b0bc612d2813d027039e4ca2813cfa903aa40b27b3c1d503ba409a7aecf671eb94c96992902f03aa3eaaadac1d503b640b27b3c1d503b63d9aabed0d92022073484052d1a5de4b44abe55b3a05207447d153b79fc241240e690c0a49b00d49264ebd9d7a140c01593b6ab6323e45028435142d56be37184010dcd56b627d84f5210d458e27b84fd0a06458aad5c6010c6556a62ff8632aaf300c47a948178e56205aa76d5791a8d4376a768f749ebf3e04895834522153d767af81cf1eb92bfe1378afe9ecb073486e4f599eca3d647b952138062484a992c1cf2649484e0119213031548e61e79238ab4f417c86481cb222956960e59134a60b076c98255a389fa062aad0c2791681373e6e78ab0ab371cac7054cd384e2334aa4fcdcf293e2b02826c72b2b353f967f281db209943167f390c5039a413aacfc6ff25d5567613782791609566e2ca92caab3306bc70b54a1a9ba14ec70551498a7617aa721c16502ba23ca683ce43229209e45814b0d9a0e2c324ced4a11565236e46d899c811f13dc04755979a6210ec593541d8a065072a97c26f04f22bf246dc8db04f254baacad4db258b4b142f3559399ea09b45b3559182fa06aaac7c50d06b956360af958b8e564b2aac4c44108863472ac3c16524471cbc25b922327995616032897eab07146ca405581958210fc5e545e58e5a1794a8fd2d125dd025604a91c8811f0734047528fa532547c947557f827a0534069557d8e5a17a2abdc06506b955e62208b2e882b192c20a549d96b61104a4e435985ea0bcc1ac557785ea0bcc1aa4d078882110c68351499c8633da4cec99d11fd451e5b8826d19fd314e23584b4910f314c8a38887073e0e6c8a45575806a065223ac47502e155ce23d93129a771ca469d5571a32219dc8c6556f82ca12da05fc0bf096955a6ab48b1caadb55b4ab78a8d04ee28d2ab7c27304ea2912ab6c0ad14d209e4517556ba94609148aa916d06723e5aa3bd191048a52ca542ca8528ee09e41388a7c950b2a34522826d150904ee09d84bea2e30ce48b85211a422016265cc70d19721dda622c4351889310e220843b188555a613b8c72aacf04f4131556587fa187a991c7070dfe4c8a9b9d373030d558e19b8e1e91b754bc13788da9a771c7469d499d93aa09b44ce5561820a33626d7cdaf2ac655845b35563888210ec6d4556188662d62aafc529066155762c89316aab702bc1e95451960a09bc5944cfb99f65142aaccf8f22ce0cfc8c655579ace09e459b55559922322c2338c88aaa73e3c8a6833922cd55467c7914d068a4632aa7d36d1661544e2849512a96f52dc63f554d8a520ca2055c0ab01ce01229cec017002a066c8e480489b574e745a04b31966236aaa49d2a72925541ea269506a35b55348d680ad04f2235aaa6c95d13aa09dc47150a78a36429aaa5c27904ea2b92aa4c6431cc1551e03a807302ad0a4e149822eaa8b010419643cd8c960c441e6841aaa8715e40e2554180fa055aa9fc2f905e61022a9ec17f0302271ca5889a0aa770054196553981b6099264bc46b08ce325a5fbc27117ed54de2bc81c2aa6b) (ReplayFast.packedGroup 6 0xbe43228408a94305a4ae652fd871e45da09dc20502754bce17b82f91e15263e2e2958a91470bd417c864d0c96263c21789c48277082409d43dd9066472c9fa4359887e238a09dc8b913a20d641ee88a302761c7c715d35913b111ee23d9342914726f44e884d709ca0bcc48b85b70b2a454a09dc9bd2da627044e880a505ee228caff886910064c441b0838d139204ecb3792f287bb0d644de88b92da627044e882f3139a1cac1ee92fd1147165448b43dd9172058c2e289b907ba27541efc43d29410f7645c89b92d525b7c4e2435993a25b4c4e088b92a7e4d541ac89b900a6238a1acc04b07ba15841ac43dd93aa273439581630b8a0bcc17a82f705f2238ca568441009a013c416883325964e443fe91cb10ca160c2b48e6d27ea17ac042806d0a3213c41e183dd085e54b21eec8e313aa273445182e9138a38ac23e89c907be0f72a9fd6d31382274445c953f2dae2762a9fc8b913a25b4c4e096dd014a058c06291cb10664ad4231953f11c618fca5689d4adbf196ca2656d7adae5b769aa89ccada71764b6956db93461a44b6cd33313915b5e0528163018a472c41992b51c9e118cb6ad34313915b4e17a82f701720f628ebd1d72272430c0e7904aa3af5b4c8eb9084ada7072c0ec90daada30f0c4f756cf8b9e0f429a1c10326855b369fa933d1c2d577e9dd95dea3bb02e48ee56cb8b224b1ab64d079048244bab63c50b0b6d5b16b628443087a2bbab62cc8b08822b92b61c3ad0f295b060af816516515afe13196bd8a5a199ca2f4385870a48bab5dc2af0d915ae6296865b28bd4ebe2e793aea5c711f497156b38ade15c438c46078a06181aacdc245048244da1fbc4d307ed317662e96b304da09a463f51638e1a1bfc345437d81660df282ed1632b36417c278905cad6f18dc31e84ec8c0f00ac3034cc98f06132466456b58e7a5a12b59caf104ce2ca266bc2691825317662e8b0504e6335ab58c52d0cb60cc2005c00b03655abeb3d900684430ec41104385815e02a41c256ad89ea146c915437d86fa1e5271cc5031c715aae32d842aad53029421892d3270e57e2b53d29f06a95a96ad99046a9df5964afe54eb82c653ba006c60104760032770c66729d538367068ee0ad471aa415356a18a3608dab4fc0f10ef90f86018946485e300cc17887490e8e0f84a1e569d8a6247cc0d150f9873a43e4876569b810215fc0e2569989ba13542b150f9873e100c87c56978bfe50aa277c4ef0f115a568ec836cad2701b41ca8090a6931f3c40185c5014a4d2405287cf0f9a1dc443280c32bfe02142c183c0a70712ac9c1569188d64c5aacfc42506613c562808f1487ab567c1ea568f99f62db29bdc50326f503060608129018d1dd616880e10ee92076052941e88a712d440e8452ad1b0af4647568b810a4eca962d2c525695a2639e8e58ad0f1cac9d65541838201ecaa056858cba1a2ab41c43f096d382e2e3872b1c1657e2b40c72b271e57e2474c9bd1376007a473c8e911ce007ab3fc1a529515856b0a95231689585613a827915cd3b26764912c81af035cb0a567d89ee061a95bd2b720d159ee8a8839d233159e62b98386acef2c7c668826918e959d62a7855709d959ce07681569733139c26c85ba811b2e6404655f1877a57c41e2549f89c213642b14dcfa93e373ab38c39d20ed4fa69f48bf10b2e36fab37c4e509ae16cab36c53b233159ae26d84d30ac557a60bf95e8a19315749864ff38cba09827d0cfa12192417c0e68ff2876b13f41da8dfaacd32e845da826f17b1599e28d8540a93f0b74a4f5665819a019ab31c15d02c22902114c56b0b41003628d824b0a86211c3c687ad032a0034114538ba716511a926c1772499598625584ad06965952b2fcedb0811391e2808e472b51597628285f50b690fa62ff83e8acb7196c21356598c8218e4276565785b6175c38c56558a4a0ca2b29c107003d594636d85ba9123224436255b9ab7211bab27c6ab28195936244964b82de12eab24c3710775224644887d10eb558beac98d36aa0b0bdc285962ea3c71bfc37e91e286ff0faca8293e308521c1433181450b7a13b41bf8460a6bb49149ae564782ce494ab22c31d0baa0f5ab21c09907794cce0849332a817051c1e9413b8e6a11e409d940aac831a8c35384ecac7f173c3ca563dabb25822b1dc7332a3958e627f937aac6f02bc1eb52bb89fe4aeab1ac5230cbe13b2b19c6af0aca16d2b18c5710ae61162b17c57309d958b601480f70fda0c02b15c5f10e3158a625284a100e215b41b756278b9e589639c85f8a3fb07748fe56238762588603c809a81ef129425080f6a5770c0c95d961f8bfe128425183e49dfb128425185ff2c363bf41f2561b8942127cb0d561d80f2007ab0cc4a1094617fcb0c8304ac371aec2365619a5760f92b0bc07300f21e5207bc06d06d101be8f3806f036a03dc3a356158c1208a297ac67b068e151a1b6c56906d9106ea6e92f5083549862e79261279d571e35e84f90b3546ae05395c6a0cb0b6432e87189ddf02047774f6b808e3daa829c01b01353dc68d581a29ed33da482990649ed714c41964f699ee23da419b8f6aac27198c216542b8a0250aa30cc6190c2a1c62b08c60f0c1a1c62b07c1612c1b0aec3ad52bf814e4afab05c7cf106a4fcab04c5050ac5581e32c865709d9581618793d8ac07))))) (q (q (q (ReplayFast.packedGroup 6 0x24ae0b19680922754d44bc490da35a243400e84e505ba04ec0e284e909ae191424682f305f224ac204811d023e4eda486c01d09ca0aa44d7813b041e071448689af041e0074272813b038a0aa415e82b31392244a486c90d056a25644e4d3dd0df639624d7c2b9057624324d4c163250d22ee24688ba932f068c0d5494d8e42582cb07494b82ca1c849b782de925f1724a9449278426083a47fc8030f8a0d84ad6930a91db128c25089fe8ab7019c45d448d891a156cb6f952d0ab65b7c17a82f9085e239ea508ade91cb538c946455b891a23942ad8a0326b24ff4a96455b891a156c50e93592a59156e246934309d2135c27282f309be0be49fe88f7141e102447684390c4218fc4b8813b041e278c510894d0e7a05a434888e705520b0408d892f135e06bc07e828f0f76221447f871f1432156cb428269132d23fe5078a210d220bcc17b86c70d8a27242c196d091db4ffc47b827312e1239617982f513be23944768ffb11fd23b624682f905e6102431084e909ae139426f88ed0882282431f9343141625a44ff84670e421a44749813b041e252c0b488e705520b043638927135222140d793ca93bf13a426b84e509be10c421f88ec91cb277c21a88e4a01b5a1c4344a1d91ee10ec50e48ff886610d447f4fef80ca0d52246c11d09193f662df83d093df158434448db8c421a2246bc72d0bd5178e2e285e2891b13a426b84e509be047c46d88d7091a280c4f78a09088223b24f7c4e909ae139426f8969022e23b4139820f11cf1cf417348d7891a235c00c801d092e27bc21a88e691af047c2468fd909323fbc806843511fe126408f8fd911ae5a2410782b91205403627484d709ca137c5108971057a24ba7f7c43b086623da7eccfef1fb20e44806504d804e5a5a806c2f305ea0be4886840d220d3f7e17a82f707a53f6617a82f91fb210347ef4ffb8ac20d4a7f7c2f505ee0be488c840d2241236e08f82f505f210bca2684292dbe1bf409e88da9d5b19743434e9389d2135c27284df04e623b2717c5612d0938ae86781cd200527ae0ed904887cf00ac28183e693b34ffc4b843e7871a3ab41f349d58cba097a4e8c7e10faa521a4e6c101053d0f761ee95f8925724ac4e682f305ea53e24e6c1a91175271600987f706dd236e17388da92cb140c749492b92ca27148c5934309d2135c27284df12564c24232892e939328842348a0e938b04744b282f305ee571248ed00d123a45141ca8fee92cb259449049c189d2135c4ded3ff0c8925964b282f305ee26e624b811b0779259683882f312ca507488749a3892e10224b2d07105e60bdc4d18965283a45124d1c2f305f250748ab4965a0e2268c120849712c9268e9a189a3089624aa4d1c2f3283a45624aec2f305ea0d4a4a1c02309fa38ba48ec38d07363fea474c569071e167245dc2f305ea554cabb896111d255dc00c801d0276083c1098211123a250c45d49458cba43224a1d577128a27ac05e821711ca056cb40925513c5245e20283c291d309cc47248e3848a38e245cc7050df61a1a451c44b28b9122e28f95748907171c826435988ca4cea107c20f06b2276400c801d0ffe122c4748483003a0bcc24d80992be1120e24192f28fff0bd417b955a89170d644ec848b139211fc979448b891627044e6835913b204ec4a1846506c24cec4d19397035a5722245c3591c55083e09d821706b2276400c801d091623a42d7820e8917228c24589cd1172058c09d894305ee0be448b808b26be5b343b681af0ffa268c9c096d889171ffc1ac848b13b11ffe1ac89d925e627243ff9359139911ee0b180c286b30d6423d89cd08c6119cb6a48a3aa6a27021acc35911c6125c45148e386b2160c23d89cd0e4204ec4a196a9010a238cb7088b891c70d6404c88a3937a165c48b435988f6273439096db0276250c16996d706b24d0c4e484671372228c4ea96df138a238c361888f106a1f1425a84b3024a103c22848e3adb611ec4e683592686272423388e312ba057c121931693731c8424f82f305f220fc44286c30c4210221acc49708f627344de959713a20d649a189c90fff0bdca9a93f913810d6623d89cd137a11acacb89d10276250cb218359010a54d44e0938106c21ffc3fc83a286b311ec4e6959713a20bcc17a82f72b8a0d64a9f89b913aa156c1a956e1814659be0b193c3a78612d2b21c4811391565e23d89cd2c86118c09d89430b8e565c47156438bba11ec4e686af2686272423396e105e60bdc8ca96432cdd5b8609d89430b8e22e4aefc163258d11ee357847b0922577a23dc48d08f627244de84690d5e25f44e8966f0b224652b6dc2f705f21a4cb6d56d78276250c17a82f70b7e17241e889c0aa7f1104471553585ea0bdcb674bbf80ca0d5a107c2f305ee12541dd413b8276083c09d820b122e5b5c4ec89d10b265b4c4e084d709ca16d417b82f92a7e4ccc4e48bbf092e26f42c982f72a6954fe48b89d913a21c7c2e289a3056a5b844de8e9f24d621844e4885d2686118ca9f56e189ca135c2da82f305ee0264a6056d78276082c17b94cd1392245cb6989c1041e2744b7096d7137a1654a9a56e189ae139417982f70b6e0264b6ec49b07795b5e17982f70132126c1e14bbf85ee5aa404c8bbf13795aa617982f70786221c4de55cd858e5a22a9fc5930d9154b627484d705e6) (ReplayFast.packedGroup 6 0x5a241388a26836306c428e42cd830205f477084eb09b2139c27089d5140d0aae31f868884a31cac2e292bd27e907f620888be83930c1c1e141478a6a06aa063c2511116031c1038205030222dc0e488b503da051c46082a926a2119c9e388c8839322b40b2818102fa07240fe88b31dc222fc21a88a683fb099c45740c7818e094444588f7041208144e789bf055624544e784d909ce05fc2da89d703fa3eea155c0a50b8a1cac48a816302fe0aac2c18595204e26ec042849b01861db48e587fd10660f2cafc835f19860eec18389b6855702942e2872b02c617a49d992cb10d2022c3b8880313760314736804b067a0c3c99089b683fb164cb4540c784a2222c49e81fd0556058c39788f726a24f34911881d0f9a21943e7877102fe248c49f809d2bd216fc96885eb0b2a409c29a89ed010a031c02582cc927f058c3979351279a488c40e89230f9a21943e7877102fe507c062934f010a012c4f690270bce14d4166c34712fe2772155c93d053f0ab4155890883fb0a0c16e893f04120a7c052872f02fe07f499696a5126107f6052872f059a058c24f82db09b2139c0bf9351279a488c99689310f9e021441a88031f7616d436b86d1022a04340fe95e90b7e1c4c1e5815706be036ca668139089e28420fec2db02aa07f438c88f9295a10d4511865b140924f6128888b127a25041548147041226c24a0c88b04a224f449f80a50e5e4cb4042820903021364273817f136224c47dd93c70b6924fe47b820913ed24f6397816311ee060449e9351279a20744d381ed13e6119c9e389fa903b1f3443287cf10061dc423185c5103a3aecaed934923be39b42f5839f00960c3c29a835b13b524f647b82a9028e269c488817f12764ecc0e981d9205924ee0bf81d103ae40b2128d309111623dc4fa8209142e081410389cb118624b412882a9055a051c4d6425182c217140bf881d2b6a4b42127c28b049e094491349398e46583a493c4d909ce05fc82985b71f7624b247dd05311f52486042932c922706040bf9466921b24544eb82b513410a7e49889cf055a26c20a3c18102fe0a7c15081470e0e57a2482c4eb09b226f2481c1612bb523ee26c84e702fe16dc7dd891e91ef02e42ec95e891db2e647dd48d58b5e3eea445c88b1271234e10a85b691a317140b292d09177022c7ee48b1ab663f72445c88b128209cc469488b911624f446982691271222e0c0817d1dc225244ea825f04ba191c386814d11aa254446888bb116224fc349871d0426253c44588df1209222e46984a3116224fc167888b110a203c41f94df0b8a0c3c1eb894691bf1c7c2c986c491ab52844a948d1927222c449f82b1120922ee49c94a112a6189c4a888b1127e060426c84e702fa275449e821b120a084c4a785b50b26091482048b1830205fc4ac41ed821207b2455c5d30405228616093a2844f0654265822685470a8c14f88718afa371a274c4c91ae9139628d84f70a85137e32c853285ef554c107c2f7041e0cd47c444d78bea48ba246c51f24990bde7c3820f867a0d0c8a041ed830205fc35582a6827713fc18140fb82c64d8a00ec73928d500660f68019027603ec24688d111ee252c4814019803a02f400c401d841e03ec27484d709ca137c00e9508841f03ec455890d0e624b3200ec01d01f623da00ec13b091a05940e482f7040e007427281c5272e03ec46f413b81f613a426b84e509be542449380fb11f6083c09d88d51442237c96494a112050bde45580fb81f622ea179c7390aba1a120e4c2ad244503ee00c80fb003a13940668207042a072426b84e505e60bdc43885b72dba16d2438c2f305ee48bc1df8fbb1241006643881a912ba0062438d57700311ffe2e389128f370294438455b9eba3d62217c7d3267a21ea17cc7b50f050bd638386e485d31cf439c821681f703ec510826d04e6255200cc019091a156a07dca2104e603ec45887ff1162081c4b382f505f210bc4b488b102ba2434246893b03da25c4397892f12c215844ff41eda7fe243207dca29144209cc0ae81ed01f60f1c05e890d0cba0bd417c842f091a00644b4820912f2282c396879b10d217ac29a88a10096019c06282e9239625c441993f29143065c0d5479b921a123441a88032bf24b4c4b882e912c103ee0f68a29144209cc07d42e98e76542a07dc90d127603ec396894512f103ee48682f905ee4ccc17a842f11da25a4071896d0cba12344ec80f901f60ba470b87a9106a26ba174c283121a12340d6939705d220cc4d742e993121724450848d05d2472c4e089712722253493887d30f3601340278750938324344e0940293b30574166890d091a1d5441689afa7e62762489c18f03e107b65148a2104e62efc17b82f51276259ca05891305ea0bdc4868fdf029a28740c781ed0f8e49147ec81f092271cb448941ed9fbe04fc486848d2bc607b43d488352a6a25e4afc93f712e107b615481ed035a4a0c4d78988977f5b4c4b34a29944209cc51496d3177e02944b34bbf944209cc5148207116128a651480a3127528a645887ff1276029c4b34a21921a083c39e8a18943b19741314a1985823962507c7050dc9282e4bc85c512cd28267eb838d1fb5280e0b194eb01164f024ffc2f305ea2efa4f1c14d07b1243648694a12359277e2258472921b24344c48a2904ee240a4acc2c11399)) (q (ReplayFast.packedGroup 6 0x13b600c84ec93b311a42e285910e3e1a4447f888f0d8527061599384937b32b405649bb8032202c2be9658936f00a4181839b01192466496843d123126ce27584d909ce138450349af8bfe26ae4498e790c551d1e1b88958843f1f5410f8746934f4bac16649a5839e076c7d9499f9f36075480d498ba11e07347db4989892e4ba24bdc96f08ce25aa17fc02905fd25e632d930c92e319aca4e496d8e3e4ec24b3c7232d75235e2e388d692c302bcb61495d82be5a0a4aac0472d39252e1c8962c929313dc6ea459989d616624a0d48b03d124f639d92fa92771cbcab7492f8a5a567a492c69f2a0522ee0138f14912f0594b31437d8ba20df2443c01903ce031c94e40bf82c602fa326c47d12f516663309492892710c449742a1887e534a147c4e702fe59747dd428789f616620f5c0c712ae06bc48441e9818e0a1c0f581af02fe07a485f41eb80320a3c0f482a109d6136427384e103d608549ac892d123e22b40b18213122a488c9a8846512524b847dc41eb851e124c456828712ce03f44ae816303d206040be817f217e438c0f5909c89270854147c28703d224f4326828f12da221c48a890f12c224b49e687c70f76124ca09810312524e144844493910e24c40f4864d122a258449693cd0f9e20d40b284d909ce16dc48f926508ca124c494488783d205fc0638955050d0a3e150849909ce136449e828f013216dc150817d03024e3412f44938542471c24383ff0dd10a3e49e816705420a3c24393a0851f0a840c0817d051e126c4a5428f830205f4770828f0a3a24f43268167050e07a415080c705a61364273817f0b6e431448a8931124a24cc494891f0b8e1cb43258699110e20fc24987c7279a24b2326c21112790a7e07e8ca6850f031c0f38287053e085ca5082a0853f084c150829f050e05fc0c09299122207a48629053277626b404288b5018e2684397932e853f06040bf82a12532244414388b503d216bc82988bb13490a1e0c0817f05424a64488818102fe0a8494c8287268e26b414f89b10e56031c2e3809903d23e742f4886b0fa2252214fc287013207a40c0817f05424a642d790c512210a1e0c0817f05424a644a080c7030205fc1509299042a26c410889a10b8e26940f4816525a2165448841e9853e0a840f4809909360a1c2c193be850f0a7c15081e90936504c04c8a9f030205fc94c893b122225c408189290d324d1c496872b093e46e406385c705a613ac26c84e702fa13849cd864704ca243c3268935054206a4ae541e99276247c27384d912e217742db818102fe0a8494c8911053e02f406382d3003605f49ac892d093e1cac4bc8287050a425487e903b03d213f487c8fcf24063df40188f53112e057c9339683124a20e47708775121d25e649d818102fe42dc816823d121124ee4b885dd018e1364273817f12f206bc49d85b7196124ee49d829e92f30a7c4bc893b813224ea4bcc9710bba06040bf82a12532136427385b7134a16540bf9077039643524b8c29f030205fc150929912e202644bc8989018e1364273817f136216dc0d78cb09313085414f4979853e08544984971853e06040bf82a1253208544b8493b82fe24ec98d8fc092e3031c0bf8931136206bc49d8fc092db126415048878716048c8db92d5110d25660578794929746e412e429f92b20a7c4a5496785421ccc2d792311251252e4a58959122a0ac44ad4961a6b20a824aed3bb1259256649e8213030205fc15092991342244415b89569297084c49e4941a6b226b249ec2a1294224fa145c08b0b2a487207dc72b01f5093e4e9851d131904e624f80c705a606040be872f279a1f3c3e38139128220fa0f5c0c703d622b4051849f05a60a2c49e890f049e1cbc1098914927b127c06382d3030205f477089250426245439793cd0a3a1f1c49e893292934f3410889a0927f031c486c1e7042d24062e3872b275249b2150c0c702fe25244868955121a259c4b08949018e0a844a589a112021c8c4ac8463121a1364273895d0b6a4eec4d682df127e1f3c3e381030ee24914a0988b512da46cc95789a71c2e4fd40e6904692db031c4b4c085265d25764a480c70542252c4d089010e4624340bf90c5010a25724b3c9010542252c4d08723121a2524063817f1ece3e742cb89a512bb026499788b492b3252c486890112920a844ac89a112ba164c2cb89b1134a4eec9a889ac92bb24344ae8961973244b24aec2a1129625644d0890d120244a42488485135a26ac0b2935692b324344a480c702fe25560d790be92a708544e7490d92022524150818102fe0aec4e6890c92032524150818102fe275c48082ad12a524064a480c7030205fc48081af12a727344da49018542275c0c0817d02fe423485a824b133e14745138279120125464c5851d1365253e34786910d2654f24a6c7c7248a1f3c16980a302c221ec12a8138851f128c25089fc83630a340d8828e92930a8448a818102fa24244a4826713aa243a4a5c18102fe27324a4c4eb03021364a9049479c86272c0af88e09283191ca9c493f936a119c4d5493d8c9620fa3d8c6090f623a8228ec18102fa2752150c2130a3a24f41508974927b13ac0c084d920865a2432242a1818e06040bf8e590df60a844ab92c91211147649e851d133d24f60c0817d1117097c12e881d8dfa04f4173451d9202) (q (ReplayFast.packedGroup 6 0x104e0b180c701461cac24f85c705a64fd43bc876d1986104c922883f03e209542a2422981f203bc01a858525ae07bc0b180c70e56171c24887a910d249b4a1185eb09e21924a2e82290fe64e3c4128473096919261c983971d5d08a611491d928b916162c281e88923031c0f484910b0b27ec16389be8923058c051877101861cac41a84b525ae01b41ca847310421f841b6945d120103e601a81e9119203e416388b683fb0fac21440f9806a232445e81ef018e07a415493cd0f9e200c9bf835f01f100d607781ef0e56127c06385c703d20aa41698035117a01c49a89587279a059496884670d6a1f3c3e388c1107e200c3239337061e10449f188be80e307f445b403583de058c077872b018e00d49b180a30b8e17a44348771018a008442f9245100602140f482a927de562c3f386af0bba1364273817f0b6a3eec0638929124500d62c980c70b8e058c3f380a30e56248c24892f9018e028c2e381630fce12443d481f124da16142c685930e56127c01a88050ee603140618031113e1d5a01ac0c70146171c0b187e709221ea40f8926d0b0a16342c9872b093e0b4c0b992d71cda0bbc03880350c920cfc3ab93f51d5e1db423386b5107e3204328864f0a89192606387a924da4b5c03882ef1cda028c2e381f10a3616142c681630fce1cac24f82d302e61e6c7ec833b08ce1ad4a2e8c8110821fbc32491e08eaf1efc0f482a9018e0b4c0b980211c1a511c3498765108201bc0d844918b0a164c0b188350ee2200c9fd80c50186008496b806d23a507be0f7849101de49542e4c1e9018e287c16090c9125912460f482c703df031c0f780ee83fb07a406382c121f222b20f7c5dd1219038607080e30a8903be077821303dd04e60d7903681df07bc24881e90552031c07788bd118622dc25285c90e5e561c9e693510f9e1f1c231880326fe4cdc1af80f91192119c460810303da116c45a83eb03fa508207cc1e9018e0b14a6688b5115a4b6c46040ef83d2031c3ab87a701de287c4fa82c5135a24b40d795c91c2e0d7c3d294cd0f7a4f5c50640ef818e028c0f482a902fe1cbc997808501de27ec491934f11aa27b2077c0c703d20aa4397932f279a1f3c3b887d300421f1c922880326a2561c2e4937f266e385c95f839500da03bc226892881df0cf401982ef03d20aa49e687d10f8e1cbc0b1849f018e028c1698173108a104490b87e90fca004c3f8945d01f21d5409c894d01de23623d3c1e90552031c4df89d7058a268448a81af2b92385c1af87a5299a1ef49ea89c68eaf031c489891f093e1c843ab89bf129e26342e487a68eaf07a4154818102fa561c9e693510f9e1f1c2358467100649143ab89911dc223ac21a89f08eaf031c9bf93371c2e4afca2e87f70eae122a48fc1e90552031c4e589f50e46578c3e7877110061f4c99b817d030226547708a0106222784025855f0355244e0f482a9018e0b4c48f89cb13ea1c8c25285c9265e578c3e787c70f92200c922885d26fe385c4b389ad122607b4496868f141a075441f939f089e25324b3c0c7035e24b248fc0c703d20aa4390891f2b0e4f349a8932f0f9e1f1c23584670ee2200c92287d30096008449489ed11d609e421f89f913ba15744bf4929a6fe4cdc70b92bf067a51743fb87ef0ec6476c3be8435242d247e0b181e90552031c4df891f134207b448a89c727f64fbc4168833248a472c70b81d527e9247e14188ed8d5e0b240f447a7818e0b4c0c0817d1dc214744e189d30866192c93a94ea83df124446280c713ee17242528a1703d20b4c0f78a250e4223b44e782c1126226c434981af1c2e1ea43d3883510061be49f98e4f266e191c2088a11061e4f8c50248ed942e27dc0f78a2503d20aa40639587279a4d443e7846308ce200c508937f02060d7c22d83eb2b6107be0f482a9018e0b1c16289cf136224c49e681af03dd12460bf849120a6247c9ac88ec923f124492a88ad123e248c48a892926b224da494c0c703d20aa4391932f2bc61f3c3e4880310ba4e049bf8929072e0e540f689671221124606381e709224eec0b88216a23306bc4d850fd83d2031c16082c7218a232487cd2c9116943160f482c70582031c862816326aa287c864d2c913594316063935f267e1dc44da8869112942de28285b4a13b0114976509588d64992084c10926b540de85b823920593ffe0c792910a4e355a7fdd0b5206e073c8734fdf8e6e0b1c94d91c69ba305ec6e84fdb816e007a3f1c3eb276a11fc3f14fd982c64a2a782c07727a23c1477b465f884e4db432f823291a701e41d5809b0a1a15cc4694fd7839e13f43ec885504521abc1fb48ff88d2171447f4fb98e3e16449cf4fb78482061a3f3c46b2d95151e0ad8053258645222a2c7e70915130e2a384c30a893ece29495ec9f3b069c101401980325ada7cdc01929dd3d9e00c96749ebb0064b2c4f59803258727a9c0192c810dfe00c837e9e2b0064b1a4ea18032594a749c019253939e600c93a49c870064b034d7580324ce204ac0190129336600c9560997300649d54cb1803232e2656c01927391dde00c877680c300640304ca780324faa5dfc019283528a600c9400944f00647ff4a21803249ea260c0190981282e00c92a08b9700642e54a07803249724ffc019247527f600c91c88b7b00642de49f38032336200fc019003d) (ReplayFast.packedGroup 6 0x19262ef85a11e060e5479687010e1e381478483331e42354479d86830cea19241fe8f188c9312ac254844b1b491686a2c85a08adb15b425684a90c920e04781464d806200cc5b1456d8ada0e341ca84ad095219241c085fb8b923b447848e048adb0e341ca82ef095a12a432483810bba19343278ed11c0a14347828e750ada38dc2868f051cea05e42dd8f2d07c60ccc25584a909ee1504423884f0efe1e2c2fd8de32922072c75b86db1e7618042ff8e971bfa3c622fdc5fb0e2e1c4c384870109561c3c254834d019a00d427692b10a663c647ff8ef88c9f12b4254864907021722326c5f50b9119262ef864d072a381426d84e309ce282c25584a9042a026c95880151e32496c77486491e4119362ef85731e05192625384ab0952112c2068da708d6368a2efc5a10b933cd41c98f028b4312a425683831e6a0e7c702447988f24b3a2c2c1030c9912463909277111e20d4259444f8bee58aa226c5a70b5a13b2209c5a90b62390a1b2cd1706c23442132c26516a210cc5a44265886a523a127c3071ac907b664b8c9908d232d2038c5c70bc900d60388035115d07ae3c095a2806b07ac038803503d226140f682c712b507b60f6872f26b225ba0f6c1e90552578c3e387bb1212031c05181e905520b144ab93d712d64d4c9a7896283d707ac03888ae83d7093c038803503d20aa406381ed04260b044ba890912ae07ac2c9829f120225ac23b896e83db01c449f826506ca23b40f6897a86cb24fc13286af00e207a41b281ed05910d961b2895a86cf4eb43df436583d20aa41b2935114190d960b0872303d20aa49ab81e90552031c0bf932f26a20214813892c84cb4eec127c6af1732414c038817f1f76242207cc59702c65a42038c0f900e2084c127826511c209d447e42658aba1a22127c27704d209cc127424d88d64d420f7c69f2969077e38f8591284504ce3b2944681f307bc07c803503d20aa406384eb03021364273817d09c205fc099824913aa097c12e8a230e0a05141538951126a0a7c0ef8a13260e414a099c1ef00e2031c0c0817f06ce09940998931049a2662132c0c709d6060426c84e709c205fc4cd8935049b086c0d78265048a4092099c071026614d43444133818e079c10b836701f207a409982c7049908a60d4868883bf03e403881e90552031c0d7822924da09942c187a5048a077a126c0c703ce085c26c84e70b6a0d9449b4133818e171c38f824d10be491493681af121e086c099424d8e3e48b406341338d2607a415480c7248a1eec43d828d049a04cca10436786ce031c0f481e7042e0b0448843878cb61a1a1b3c0c703ce07a426c84e7042e0b8c50c82c7136216d41b2c229010a43f48294229830205fc114824504763e7c18cd02503aa4102114c07104ca08a40e682f183aa422a114c071030208a47ea41ef83d2031c0c0817f04ea09dc47082e3119a0bc43138245047640940d781ee85e309dc4668071018e09940d782f104d609dc46c42f1830205f40bf825f04ba1c14a8d88dc845301c411c82291f6109960c0817f217608e481a4229823607a20f7c1e914320b1c4da40f981f2231c13b88a681f314744598269114d03beafe86fb281901c6038821301de03e445b8275118d03e60bf81e9006a01c426c84eb01de19149ac86d524de084c2e782a9018e03e40f795870e5e4cbc04285f91f76157c48c893283df084c4e9821304ee238207cc4d909d619149ac89cb09b213ac32281e924de0aa4063817f26b2286c496872912d23eea077c0710aba1ce401a85cf03d217e436d855d04262504382930c80e3031c0f381e909d6136403880ef0c8901c631f80c703ce085c0f780f90a3a139c0f4883b018e06040bf82dd0e7a40dc11480851432099403882f1223224c2178c0c7014611ec3b69245093e171c39590c510f6243c49b8911049a5082132c5c9142d095639585ea845305fc7dd890f04d223320f7c0f909ce07a441d80c702fe18fc47d9053124e3eec49888ad126e171c0b187e680e3231403888c882e7028c7ec40f98e7612e40f486dd120903be163821681b70e1c3ca403583d20aa406380ef0b8e07bc01a80f9014608a406d95e5283e4d449e6839f0f9e1f1c3e68771248a21943e9926d11ae00842b581d502e508a60b180a30e56171c40287fd26ee1eac3b9882d10be49b406280c3096a508c2f58021073e15ac0b9c4f12716168206dc0ef006a03e42c281ef02c6031c395849f0b8e4b5c73682292702124406d92c72b161134227826481b7031c2ef836506ce0bbc051817301b64ad47ec8eaf1ca620b4010803309e2146440d85a12412214434a806f05e2114206dc0c70bbe058c226844f01b64fd420991cb1066537206dc2ef02c6031c051872b093e171c0f482a905a6036c70594dd0f3613c44168021006649143dd883f1c1a06c40f840db861e1cac24f80c70b8e0b4c0c0817d063217ac8f7886910be191c2089479248a036c12a81f0863313c428c833b0f1e214442c88530e921da442494470a86000421983188bbf0d9c0b180a30e56171c93696cd0f52491441a877110be12d406294230bd600842788e1a892307bc07c816301de1cac24f80c702fe24ac9c784b5089a113c2098085204e099618780c70b8e0b4c0c0817d0bbe17a49cd88690c8e1044a3c80db04ab0954132842d1325)))) (q (q (ReplayFast.packedGroup 6 0x201c6cd436d848a3cea127c01d07160544255870f095a093c19983070f4a1e6c94f834f0f56098c016870906da0ffc1f4853d0ca200aca4687d50f5a1c5c6f28dd30bd237323aec24b01ad1c5ea3287e48ca33b546eb80f10046016229ec75d0ec61eb43ef948d0a7a3a2c76985e9849608e406b436d8f36093c256834f0f4a0074183833306da0fa600e838b1c7e38a46ad8e811b950db63cd87ab08c60074127830708121c5c2f4965f09c61c3c0a884ab095a4a7c1318709005a19441a7833306da0fa476a8deb1bad1c2623184ab09521c223d5c4ab095a17923d2c30f0f370074127830703520d52384cdfd237610222f2c5250661093e3878151034e098c380824f0e1217943cd87ab0d0d1e6e3cd824e8bcb1c4c0d3824f0bca1c3c3d294050f351e9625384a916662cd42338b3a8e13093c3878151034e098c3898701094e12a4716879b0d0e1c248dd8e8f04725014aaa479b894e12ac59847098e1e054413187010d0e0ffc20387b08bcb1c3c0a882630e02129c2558b310d0e50141ff840723761e9425384ab095255541348cdf086a3372127c1a70e1e0544131879b1c7e093c3de86af280a1c247a78563048a06a426e8de71db6008c7238f3c849f069c3898ef10e1e0544131801d07161c0471f87bd0d0e3d3c12285010bca3b5412785f52c791eae19a83ff080e46ec3d58e288fcb38fc3dec40723761ea23d8d1bb0f4b1e9471683351c511e96387815104c600741c587ab1d8e1e9474747ab89560cd47288e8b1da6092c11c840d18b11ea600e838b1daa1e9474e47a784d233523d2c503047217923cdc50708c61354284965e8e13007423187090e0254723c7cd65093a2cea3b2c33d1bc51d5e14287b08e2f12ac25484ad002a51d41c44713895612b4b2a46dd89ea399a35ac38b02a91a5620692168ca300741838463095212b4292925b002a57c2327cb93172a119c5cd43e9803a0e2c27f82fd0fb621b41f485e5048e046c74343e98bf61abcb2e436d88c61024a12801d0716393476f8ea90a06179411e811b1d85003e1b6800f07d117ee280823f2b550c460118e46849f3cd4380870908c61b8479d86bb1e42007418384a70956093c6d6849d16b9093e00e8307094e0c44127843516750c4625384ad08620c446ce45e9803a118cb3083ba899b091c0ec81870f0e1e1443688550c66133493145e5a9ae4d1475345a1840e4f4224ec435087e35620aacea70a064d14a6b414b8b8a1cac96b923d0bd1050e05285c52669007624e84a702aa326425484ab003a37f40a584a702aa12746be8bd5028612b42d083831dc617940e781d90c9e112c75885fb1cdd193e25484ab1bfa3ae473b85fb852201dc10481c0803b00741ff814b094e12a40aa849d1afa2f542fd85a18b42193ca398e631c92075470e464f9dc6076c2f245fb8296129c2548155093a35f45ea84ad07063b8c2f281d90bf6112c08d8eb88bf7046c75845a19c2637c470381cf089637d20a5c155093a050c2d0850b0bf6052c25386510c9e33920a5c70902964f1c77d82a68ca3054438782608c9f129c5ea8d0d0562086c74386db04260b222fdc5a12376050c25484ad2892129c0aa849d1afa12ac328894516791796718844b1c7516862f2801d894e055424e81430b4200745a045e582aa050c24e84a71682007425484ad289235f42558dfd0bc9168671f864f1e9d007625584a71aee1c3c59e8439003a350a24ec14302aa12a42d086490bf605542548273042612722d0c15529421684341d6151a562c7c13b8c748b43118c0a187090e021c3c31f85a10dc119461ff85e59e0e112c79e45c98c7e0bca2d0c5f50d09127669284671a59050e0aa84a7095212742d08d7f028619242fd8155095217241398d2c8b93119c1398d24828716e425384ad17aa35bc6938ff11b122d042e282bb02ba3afc2f2811b0a6a050c70945a18d5e12740aa8463095212b42e486510b420ffc31f8e3f1daa3cf4015850324021f6c412847308963c1ca2c947307023d2c7eb8e7a8b43118c0aa849d0b92194435787090e0212a425686e10dca160ca24856d0552046c16285a11db608d43418e3b1c4238a479f8e308d071a0c11f8f451dbe0f9c78946839bee3a647488e8b26f6112caf946518e121c0420386e10dca3d3c71f85830ada0aa416285a1046a193e11f8e9c8b93055425384ab0e1e501459e449d894e05542e48d85095a35bc2e284a91afa2f542558d770c9e16e47f88d890e3e1a4464c82bd1d7e0b04686849d048a392224ec49d1eb61b141ff88851e863d2c20794208b93055425484ad0ca217246b68467294235ca328c155094e12a43278d7e8b93055438084a90b8a1cac3278d7b0b92192421a815f096e562c4168593143239643dd8d83040a343c15493d51875193e0aa84630e12129c25582c71e42207c59e46499bfe2cfa2fdc155094e12a42efc1ed193d17265e9846717b5168625384ad1936326464988d118e915b627184d50b6d05560aa85a11e0505562d08395071a17ec0aa85a10ada17242dc94a102a21c3c2b08365834e098c56f41558b423c0c1c68ed10bbe1684781856d0e26055425384ab0e1e12a4256850d0c922d8c0c78f211dee39d410185b90b6e572c27192b1272e3c647a6844b0c9e06bc68a8d1308660d92327c4ab0952311c56a843b1881) (ReplayFast.packedGroup 6 0x338c59c8afb04de2c726adc5a50b5627fc64940ed8cb603b2671cddd04da09e46714d5784d62c0a6a8cb272b1234e2494d489125254bc58f4929925252126a4c43d165534be0a6879499ef2e641304cd784d233da563c27104ee316a4d8c9b1158e09dc66b4ac7958e2b6a696c3730b01349628285b69a3b2b5c6218c4a9a371c9c38e8dba9a2f15d476b8db51c861b5c3434d158a0a5824aec86d70da22142689c38d230134462c993ee8d531c3437f86868d4b1a943548f6698830b5c256864d8c9a3102687c5811e2934368c78f950686454a512ca25115933ee33b915499db22cc2da4ce9a5461a1432e81a299cb024c00f4ac784d62b1a14cc57d0531337e35594b096c704645b14cdd8a160fdc2da4cd58b6216a45cc4cd190164e9a661c4e709b216d265ac01501d90a6614c81c299570dd43ca48c58e7a2312653c01d065d328638987e8992f169439985ab0da2324e5cc84ac99030a448f9465fa436197a3d3cc7d0f4e2c9a62cc57118831a942764c3ba706198c2764c1395de09c462d400da2be43bc8ad800d214929965348a2f04da2992500ca011a7d2fde190853291b323646b14a1f99aa287c69c4bdb82be28d2494c92904e233425e9c59727c92e66332866109d917a654e85e897273d4c750845e96c7026c076884496ab15ec25640f381e625725a4c66909592cfe2ba84ec96670454457c10d115d289614b81568f571eac68e4a238da21b5c2564a1f84e22c9a4f9c9f31452020a50dca1b227a19e48994a1b8cee19ec89b4a17982609b456d4a138052272a19ac33522260cec8834335866a0d0488e4a118b7a4fb2506c5bb0d3613b2503ce430d09003633b84f30019281637287050a6627fa2d1c5a3245d280666d8271165927ee12180ac93af275c2da49f9804a272a4fbc18f03121e9412c88b309d927864f0910a93eb063c0c4815713fa1fa238cc7050df61a12021c7190086289a4f8c51b213527b628c89ca93c344a41c6911e93bb446c7c083392215275e721870e93a71b4c40549cf876e026a4e5c4f52455271ea928ca69387211404d49bf8e26068a4ddd30d0d12142c72149b5819e03240ab49b1815a2fdc56241bf837e007a4d6d6c501592686750845c933751840c2499999f65144b4749959a5e09b46764993943a098c291856293231b0435f919c931b31e4575826d18b126162de842892f715d4a78496f903211124b5c7110e061a1a4b4c65b2a1d259e7ae84a892c741c48c8823f21ed256e3d28232926b24d44ad8ff7039a432a4adc1cf03b63ef24abc4391b592546360859e929f41dc83986c1208d25367a9845e894f01b42534941913a4bc46fe400f89f215a4177844b0bfe20f426787f10e9e003a49fc1d9126f075c808437986f2116a49acfa520ce07548154933a0623eb40ea90849263041400f492d8d0e195c119492984da09e46744927a2d253e2491ca2901a5029e0539240923f08445254919a52615d41df4913886611045aa491185222272486c50329ad24264438202920b07ccb4d475d84761d7247ec043007e055a47dc4f323a123b6068815691d7042c0ab48a3871a228a46ecec1047e3a1246cccdf04e22cd246ac6a105861b92464c5611e91231e03e8156918b197434248c391862f245e085911799230e6a48d450b2e35a2460ce7902ad22fe32d868a917b13f40c34255814a058c8e588652832095200ec01d213922de00e8fb2889f007422748b5803a26ea459c01d2d6522be00e9672915b0074aa048a7803a595a44fc01d1ea1214600e9170908b0074aa34619803a1862405c01d2c211fbe00e95ee8fd300747b847e5803a41923dec01d24511ea600e94528d1b007434647a5803a4df23cdc01d23e91d9e00e93de898300742604765803a496238cc01d23f51c4e00e92908e1f00745034701803a202a326c01d243d12b600e871882af00740ab44ab803a186495844a99c861a1a1f9d1f704190ebe00e909d06590db600e817d0d9a1b4c2d4929109d90d3e27983f30c610c0e27a8302849f184c772401d9e42093c1b6840d1e3200741fc8f26849f093c796864d068238dc3d2864c849f093c256834f1dd10db63268335095612a47819473075e19341b68e371c0a3af473a44ab86da12ac2568ca0895312a41b6801d1e4e12ac24b8c9489530db425584a906c232aa326c7651da1129e90380270ecd093e326824f0eca375a127c64d1bce007479382fb049e37bc33c83f90c9a37bc2538de50bfe1e6a253c3330c9a1c0425384ab0e1e379c59887130d1519361278f2101e21ea479d8e370c9a503a1d7c01d1e4e12a425683ae8f63212470f471386661c4a3cdcdcb1bae00ac3cd4765803a100c79347138e261d946ed47ab9a3610d458e47a986660d1c19e8f2d0e263ba23d2c36d1c711e6e1b68dd7242a37ba3bec0230efa495a384d2570e121f7a3bed24f0ef91e5e0ed839d28391df60118e3c8e2f1e5c18145e9948228f42198a4487c728c41338a3486db093c00e8f2706da3934121811f1c490db61b6824f803a1014793415198f631f42338c82803b1c3c0a8824f0e2e355c0c782631e5a38dc1f1801d071617a420391bb0f5219ec05682391d1600ac6f64717849e1c3c38086851c6e3cb46c9836d01591c263b1877c8ca30d1471c45e9849e1c04387868a8a7b063c0d543e98fc2)) (q (ReplayFast.packedGroup 6 0x149465341bd837a080a82ac7a909d9414e5cc8262865352a419493ed0a5a098a825cef72a22080a81bc5d9206d410632d832e871f0e3c8bf4ff9a0e2463c0e790ce9b973fe46e581d9039e43027fccff9210138ae7159070a06f02e41015035a9da350a819cd83077d3f0e0dd8fc2a0630aec1568b1a903b109c40e8428a0572e6412f42f19f620bc481a50279686164c5a350258b262dc268bc5790afa1c02512c17f1a2d226659b8593167507fe17182e105322264a9b81ff095a096c5124dad884226d24b7c7db0cea25ba31acdbd087636b2317c635098e18ba80dc35f0745405e3e688651fc540564a08408a01f01dc806c1f72a853ffe80685e69ff340bc0e990489fe31ddc4ac4fe587fe4792575c431087e2baa7f1c5930bcd3f6615e859311be49a42f34fd78b8e562a79acf3517c53546acd90490486420a6a4cd491aa13f563bb83d09f8f075c80a4d7da01e35f48d04f0f9fca44ea4f5c4e31e1d1ab6356832e927f0d0483a4937926e27ac49f4fa7881a15126bacd751dd73e9c7754fc3910e22aa6ebd075200e076c8cc49eb83ba27aa6e9cdd71ba6076c0ee90469f7b469c0ed90168d5b1ab445b4fb98da61b346494fb38bb2557a7d6ceef23ed3eae9b090689f4f0e6c7fc4fa5964610cc5954fa3863a0dcc27641fd83fa2cc27cec1811cf13dc626892aa9eb708d4a92889e9ea30e2ca0e4f2788420d4a5f2cf030b7110de793843717ca2b0221bc43708862ae27a7c50b11661b342da4a7194ea28bc21a8a70995f32f45788435195d3d2e27b937521d13d1644e84089e87415cb388fa89e7b08fc87d4b55aa4a202a2bbc57716a93bae7f683952285139627284f71dd53cee7fa839122c93c668a88f1922f13cdea22945f0baa256261bc2792a4530d661a8435186d3cd639e83869e5b0b6432e88b29e4f2f14559843b17953c8e3798c5e940f1cc45034f218e621b92649c2d919253c661c890069233136c26984e312313c56b4d83be9d0f1cc47434f138b8e5632787c4d50b693c1ea8283bc9e0b1ddc1eb4f038a161b4c45985b69df32e642304ef19e1e02b2643cc871de2416c1ca8fa29de30e341c88fac990f3e9c82a839b20d9010e6438042837f05fc0df436d8b620db2774c24506213b9619e969e9dc754cca4d40518a5a01426edc33f1bb52846a938a10938f17bc4e34edf88d23ee2742c5d91f39269e4d380349a37186c74243798e4a346a083c10706f1235639b88d488f31cd423c444d889a3b6e10a80349dab018c0328ed3806a007a768c5ab0b4a085401a84ec8e27063c38949c585de2712037c17900dd272616089c89c1b075470643b583b60ed2243c4872bd501860f480608b470e2c2d14ec7a492463a6fed3a31bf93b0e23e83c49d8305548a64d3b9a761c8469f4ebf84c254544fe4cf799ee05f412e4d75a2ee40141c8914e929b0974131818117311186a8a8d7487eb11841fa894c86b32fec6308c7b18fa0d6463b4ebd84e62ce275cc2791a45355e5778d5716d1341e13c826f1611287e6838a1e8f4f1e9c581ceb915de099c5814eb984da09cc62d4eb7a85a099c1398afa9d6300643434ea98e721a12698cb27087234c2750c5bd0855129e1cb84a69a9353546a48b1c9d3b057c58f4e998e42505a74bcf91229e0d148c94e91a9ee2b04a918bbc941716ac3998a0b13fe4e0a6b9c733031e06240be8d72987730ec2564b89975e2e2273bce7715613a3e5598bcb04ee2e32745ce432b953a2639986e69d0f390c50386cd09593a1614a82309ccf14142dd4e51972a02b48c18aaa97c739447338abd1cce10e45f14bb9a9522ee2740c7070dcd39ee561846b156939de56182af155d39d60b3809901a539bea098099153d399e7288431087e2ae2687c7051a1d398e5ea9587176939465598bc7086a2f12727c4fb2b6e16725adcb990a6525c64b8958116b53936a2a818c8b9755242e5471383121c4a2e5d3230b95392645b8ca69c7f0ea47444b9386420c8c5c94e3d9f5a07448184e3b83ae072c7e2429d853a088a71bc145010627f2046c029011a0bfa718cc6918ca31ac9fc8c669c5b16ac2d285f70bea390c50386cd089d38a68618fe3039a412a712d3b71c4a3f0c0e58faa9c4b07440eb902e9c4302640b389229c3f08cca3d4e1da1a607348034e1b9fda07348634e179ce207347194e13a1a207348394095812a55fa703d261279e381600a83309bff0e6c7914bf78cc62fda6fbd2b71f5137d6286830c9be3402c0e690d69bdf1ccc2fc87072b5d015601180549b27364c8114d9b9b36073c0ec908c9b4b36940e781d9217d262e4c590229bcf1bf479b4de580565ab26f1c1cf03b63f1a6eec2bb25b9376e27b802323d9375e804907703ae44b249fcfab127e3f826e9cfa903b23f726e6ce17248e0b7a6e5d5a521b136d686a81cb2259369e1838b3c9b4b40b40e990469b4716f44fe8d769b3b0c8c00f492f819e26d400e892e9b37406c0e9901c9b27423c0e5909e9b133dd40e78f6c9b0b076c7fa4d83861a100c1e0448d8afa070a019c0330062426a176c2ed091924de89a8937210135fe8c781db200532660568ae7088232626bec1db20fd35ee7d781d5206535be0e08cb511590ebe0e184d306190a5e14c8d6f05ae22dc6b78297075d35de29186689ae706746ad4d6f8386070426d953a9adb) (q (ReplayFast.packedGroup 6 0x1a2c2a68966937717d44dd4d5b8b7a10a2682c4f726e6150a669c2d91ab5003e1c9800e932b334c4ca44cd8d7a13320a1c71f02851d5e0e58756894f076c25345859db616125d7cd05175d455e04b93008cc7198c8ab521785824de21bcc4af06f14856391960c837b02c40de4e8581723a12100c579040148260c0801e967f05fc59f495392a600d24bac035042a25d247cc035042a23e24f3c035042a279a12ac5c504a906c637881b09a1f1c3468743f59ea60fd26adc7331ab503ce21f80f293eb05f44fa49f7830227da266c4f909991d5e11e87569b4f369c598492f8e2224ba5a4c9eb2baa1d145a451fb8b82170c3bf4e3b9ef60c1c71d51f58bb232ae18f8caa9c773dec1c5833323ea460ca188e3aa3eb3544760511d815a2e542208aaa9c7b38dc8294cd384f2334a50bca17184d0c7e18f911c9c7745546f490789c5338ec71e8e288b7b05140a685bc9337009c4cd51f1a21637a482351ed976247ae0a693da9a0b0adc15882bd1a0947a689d801ea3c315d495251dba08e38e488550bf846642fc1174fbf83ae55f40e5838d1f7d47662ba928f0445474e2128156a36f08cc82151a18aea088c119928e9f83389474848b1832e085a0e8c1d11f8222c2100c20129f53dee2dc91b70ada4c0c9cb8235023a0bd444080351ef614344ff86e50e6e410c05691d3042d3dee8db93030b725284089809b00e60474732803523423dec56f51a181360bd4b0b8217234224228e9c90923a3069c8c051c9a39202b28dbc5b9294246da71dce3b1c5147265558279171546de10b85b9235a46e446e8bb115bd46b624c85b8a34f065ca544fc183ae072c7e041d19f5240b40e89046a3430694b535169a2d202b25b2c46516c934d669a947e98771bf461d518782c629a28c1d6c904860914823504da0e6465c802904d230d4606ab886790cf6466a8bfcb9909da1ddc2a8819d063a14ca62ccc59054933ee67d9150a2ef069ca545171833a098a8b4cef904f22b128b2c35722b751b40d551578642109a8a4c5c50b8e2b4289ec31d0baa0f4289dc0ff0105346e3ca83d30baa0cba650cd1b05263282899c7770f2925a621384290dfa5312192d65b12d20c946554d719ed647dc87d4903952a34ac6c589031ae1448e08a810d0ec944861c58964a23b3f6c1eb511985ae08ba889c17f195651ba760cec120e136ae6d5843d087e2d127bdc2d901d62302655c01f1fb632aa698d45b030d347645b945e866f0cdc7bd4c45a5621022621c1131a6110ce68e8c4308662b6a621cd1d18863112428c6cd0da62142888c6f3258d315657280ad04e23152884d1110722448a569c5c7180910ce219844115a543f609f93f686b30d6463a50fba61e4794a3650f9aaa243e41a083471f0d43e68a883431f2543661878e6c9c8f1afc723437986f21c843958dbea187430c2564fdb81663f6a865d4270c5d432601f83d6a18b466c8aa83451f2d0bd637f82f49c4737f444e4a0f8dfe14ca46ec6fd141d045e46e8e22821f045c0878156a1871c4c2ed45bd810616f2860c9ff0dc942fe30d93dc98b731f462d826d15dd42968f49408a13b0e541cd9108a13707b4660508f8206116a820d28104693d8e8f8848a927f24fc82b4f1580523ea261dc7050e1a1c4461d4eab9d563b326dbc8b709d915ee2bd92369a6b11ac2328d3504f236da77ccbfb184e09dc5654bab8226270a135c26b04d209dc5d54e2d971e2f6413b8ab4869f17fc1a74e058062146c84d43f186ee0fc4276467d8e4e19f2371c9ff0dc5231e03d88c6933b3eec73143e387c62992194c37d1c090a1e35d828684df4ef4194899d1d7a09ba41bce2d0c7e20da137c213133a09bc1ae9551199d3ade32c9040999f50b475b8b1d04d2333a75ec65d26192d8e04d801516c539560298163250e25725d0cab5176a09b45d049f18a3227c2448c72311212c8eb4d83bc933b15741944305933a552c75e80ac84d72ab4560826b15550a1e1438304933b55a4690494388d63a6226bc56b1ca90ca60d58b2304de085401a85dd0bea423c10482130aa6152c26b94a91d8e267417b94b31a1a0ca41978015016e3be41068565264a0ed44a18f62933b3b1c4ce94c31e2a4c9226bc5f51b9e3eecb4d84d7077e24a2847c5f50be62c8c13782150426154c2a5909d211e463c83882f7133a076408d9126a13b08541378b230bea08241098dcf150a287c6b68f8f2152463c838805303b2073c8939587219e2be4a1f824b052243da847d4a9006a0ca4b0b809b211e3be271bc14d1c6d34e68528d39213a2c9a69cc27704e634e285dcd272b42361a852c0ad18fa09e4577509d84ea2da2818cb2d04ee34fa698c10b003a007a591c55f06b913a618084e913950a1e8f5828684df09bc581c5f5035509be13781aa8f571eac698843f08622c8a580ceb716062bac21f843104ce2c02671cb5d16d610cc5b84afba0622cb415a8b0a84df084c10482150aba157c5988d4912e252a450f8a850e5e09bc21f843d1a1a52cc56d81d903b64cba137cce315f609bc59c509ba5121502321c63b0c8613b2847c32f2caa01041b987949d073a0cb2a42f9a8aa43a2140c6d90b71062e14082f90315423639a85b8a1071cd436f84b8a0db3dac1945067a2c6589248bd27f080e245a45ac17f116941962b583b4a0b70b8c14c84ac994f) (ReplayFast.packedGroup 6 0x13ae39b932a88bf08c422f8065042a1b4436b95912486081c4bf958f06b615b46db84eb0cce456a275c06508be25fcac79591042a15b47f892b706b50bd68c98f9120e619448a7423185ea0c1c10a82310ada14342db84e71fe2044422f86d700ca08540d58f41125e0d6a17ac45f2af508c622f849900ca08c44bf84ea8463033c24c92ab08be0bd40f48065042a1bec10393d10c2a2d242b68d7b06b625549ee82309af707a46bd96372c2e310a6bdc065253e0d6a5a4c45f2b09185622f8065035513ae0f48065042a563c6bd423184623a0412b884488bf13ac1b2c6150e6e1cc438186fb0dfa126410a856d244a0d945a4834b0812042c22f8dad18892d2630a87310e6e1b5c39a80650666069c5a4936d15bd2d2605e9183137a41c497c921286cb0194abf83648c2b141424c8065042a4bac0d384eb0ada34949128ef709ce15c46bd86150ac23b844598a9f2afe084422f8fef06960ff46ad8b4925f609727f7cfef0812107c6224ee180ca490a492c2d905aa2b7a30ac21509d6349424c850509ce046c6bd44eb80ca38840d384eb060e126403284e1018e07a40f38099077a490c183849900ca085499084092472288c2b0861489d70c1c24c8065265e06042758ee126660514abf83b1124a3112999c18104b94cbe2d4850500ca02548294ff1842a3fc2995c16d05cd3a1e8b18e86a5b715cc96d420b8416070a991c02709c94c6e26d84d11f723dc2062c0ad172a03145c852bda57a592a985c85f1d3d4c162768a210379231e65a88c69d5b1cf47565301924e525c87c52fd941a1b942dd4a0d8ae2283297dc181022a248a97cc50123214bce0dc8908a5db255498752e9868638e2970c6bf0c5d375628080231ba94b6e28683a90b6d4b56b5e825ea59f0d0c1f052cd83ce5a6a965c65d1cbd29365258a2b04d22932961c6df257b0ecc2dc47658216044c3b248ed819623b28b4c4f10a824d2c8ff4ef9a2d23be413a827315b50e3e1c7919e98ab460c0d5819d0a623e1462a52759b5e17a46d384331d5e244e2328913265651fa933c7330bf11b8e0f487310a9e155c3714f03818611ec5454d9d9b3a541a740c01f033608c2728c5c729490be627e82f8923f1a84a63469b8dc21c6434e869b1ecd048e09180ff24e91c6638c86e08c0b1c3438a82f51e063a022b3c02728c64322176d4a1042d031695e8b970cd63a44555820516e6171c16980e30c96102c220815f0e4e12bc24f94ad1ca2106c4168833248a20fc8e58865123e18142e382d302be508c0518e0b24da031423d81f10ace499c278806b009e035417652bd955609e41098b8aa56f4a7c0d54c3f8b8a171c61f52af835e3192955c7030e161b92951c909042d415639985070d9a16942f789d320a91f9621f893a81db1f9407652a1880a05c294ec40511110d861b092d6a537069c13745478146171c2a352998e3e1644aff48ff91fe4dc2948c5732d8d4a3e7938408a517545412f861309d90e26273801b07114a2610a8405077a0f14943c57310753a76a8f88d69a4f3a74693815d16813a760b28e9c9d631cc420985a91d61492e10a962e9a631404698407183d20aa403880c6a35353a455e41eb8f1a07aa808d0112351315e136827318ad0e4e8a991430726453a908c39925f93a0637f8e809bc750cc6f14f9b8aaa3e6a808d01129fa45728b7d24b231d40461cd83992021432601390e8a167008c90848d5892a23520d1d46d2192068a853d0b3214e45ba941d27f078549ee55a843f17a949963939264a4934924577815d18f949de2869482a4eb07a400f526f8afa0712932c72b17e145161c99144a4bb171c9684ff18b6e15cc7f8525b80ee0832909d0a920e2484c7c74c59abb23b5c62c5229a4520f0292cc1db20e114a62949238a4af41e48ce81db2015493e8ca900503b641ca926c38d02a949260af816515c5409e9f48d8f0b26362a5e9c21517a6085481350b38a32147c85952478a36065230ac41f0a5a1854334523d83b642ba91dc4fd260a37ea91bc8b7065d002e2b5800aa46300c402a522d82fa011c00f522ba1ae073c83c4c5983d231624e3c505042a081c2a789c713ad430e68f95871ac13d060c7818911661b5c3688a2303f6430a4ffc1e913fe3c8214dc07d05363d0411a5227a1f250cc17b423f9f2e3db411f8f7c9bb300946ec4d138732344a8f4c63b1e0943061df922f171d3ebe9878203206e55327b2c2072d353d3e38286fb1e9d265e26e84d50ac6265a6f1d30f03551d5e2b587569af716e444090c097b707747d74bd19eca2f446bd4bd78a1a3bda5e8cde31ec92d268f48b48979f41d48cc81cf21a50f365e88bd917822f5c1e68bce9693545caec8b48912f225c5ed4a8b912e489c0ad8a8a9f93073c7e45229ad363eea913c89717b62c9a911c721096d42f60e790bc8cbf4db432f4b5b8b5616945ad8cd2a43f15841ae5083a1064d328f4c8810ada54443348a229fab0c6c7ea4dff9bfe380288ccbef08ca2fa25edc16317b5317e15d8c5e92b744644ad4db7916636da05dc0730175426e659843519812bfe57f8b2083db07b484d4d91893e128c2528d90914f006472188a699b709a466d4deda36647a2507c51b0cf637b238ec6fd141d177e38e86c2817f029405f41ed8bbe07b42328cbaa30f461c63e4edba302460c056454d9c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd443a682d70e060b6c70a944b1dfe3cc41cb868b1b4d1d3638181410e9906260c48bae902313d453c4189971220447668bab031200a478e8c55a41a0d0470c4bd382ba49725d7cb891e512eae08b8e009107140c01590e90f121f744414b898352045c9218d7a8f531ea43454b65823e10225b1c65f1c45074e0e995a696b70e5c902445588aa3bba597d09d2211074e0e981d92179074e81481d320892bee6da907695e706b49d14477aa6e11da563c9710cb62f8a545c43f1e2507c62e381f0940b19ac31749e7a00e0e7c20191928eaf13f43ab496b8eca019a497c38b17a608549f345db8db6176a474c01b260912ae27e84aa8af315e44974765822e1d9227dc4fb11d123b627a956291d70094967431f822e2eaa00bc017063d225e0328f368e8f49bc57945a183524a6a2c2ca8b095e225a0dec5d30379003610a800c8227044c08b88ea89d313c427444eba2263bba23bc2d520b50a1e1cc8286882f149474143178a163ee2161cf63062d082e24089e726a64c1c1b884770b0a35a4383908f1ac21c843a383db07d63f6c5478d5507b2058c1878417166d05b6836936c801b0034b26816c801b05b400682c31dad00364b5820b035205b4286857509d608441c581a5040e53c4006868923022c1c056400d83521a2403294a925aa2cc4493800d20e2258c6f444eb841625ac0d484218d123b6a161c207250a088a105c16d0aea4a9473a416d8b7215d40b684eb0586082a0b6c16d02fe168466c84208b4315d410381c2884325ac0b6856d110216e4a2588ed03521a240328df5040e0694182892728be1084a5491a10dbe10220b6c96b0aea349477b958f0a1a43e495285a101a605b43448304932f265c11949bfaafe09824b5cdf30a1615d40bf8ef7254a512c76b86d90d9a1b4c2ed8b3f116e3c1410381c525be101c4b545dba896274c30981f723b115be2b785da9367143471f49259ec23dd40e68f6c8fdf384c80247298e7215322aac6410aaa1a22389d22b23391b961a38f8a8d1b058c9a08f028b93172483a84f520ad172627b850322a10c9e2ea83d1227a256419380668b57142c2da4567819a588a255c39703b6159a0d1c0f12165036e11c90fe80bb16bc2d584ab061a126410984ab0bea16942d585c90dca036c104805d0d1a49840d187130da22492389ceab089d068e25587330dca036c2f882090e0a068c394826e83471c4c0d14729842a00d42d285ab18761c4438284ab0e6634742fa89268d1b12ac2fa87330b4a16ac2e486e501b6082402e8215006a1a34382871118761fbc493468d8b5e17c434682230e52288c492c1d11b9d1ca67668dff1c02385cb3440db8b56085401a85a517320b642d785f50be2113c6698d730d3e14cc137905320da52640a680da8dcb017425585a50b56172439985af042a00d42f882130dca35b46ba8c931ae61a7c13794992cf1172610a80351c861722372c5af0cc734646428273165d12ae2d585a50e6617d410a803506b215342f882130956198c3688c9315bd198e10a85a5006a16ac399854d09322494331931b15bd198e2d585a50e66249437284dd17ee1a7c62244ab8be208242fa81a51ae645921acc5a50bea085401a85ab1d1608242f8821309560d645ad8ade895717d41a684ab035514f66f89078895735cca3643598bea51c2188c53d0311017602e85f1062216942fa8215006a16ac74585af09323994399811b124a019c1048f09042a16bc73287330bea06ac0ce89bf0d9a3152188c5a50bea085401a85ab0b5e126473287330622046c00f8bab124a26cc1ac84090cc63ee465a43598e663c9c25543118622085401a8a0b07fa198a188c5af042a044c4e18d7900ee08249cb88d3299a16942fa80350b563a2c9ac82130932021439986af0b062b1c2558cb5124a35cc7dc84dd140a45fc11a834d208602b41ac80c51c6249244de8729055a4b747c19137062244c2563c2150b5e00d464b8b629367085401a8f59299925aea3780770779249610a80350c8616bc97e4715a3e627dca54432ba61e40dc1958fae8e170ac414f46b581ce0972324cafb1ced16066ab8ac719ad0e0e324846b16c90d962039564822f047408b415388d6259208bc05d022e37220a4c3330c0d045e0a9811b124a05247668e331cfe1c2c38186e5022e1ad40cc4153924a1c2c38186e11e6238cc16a811b05ae3acc0ec8b88829324944b5815300ba053c385870302820524388808507fa100c215845d097e3c7416c82db05aa2cc40329275143d054e0c4818f03561424201814f02821c0c3a68f1d00ba2494385871502a6052438883fd0856117459889b30aa20c1c1a583d7070639fc30f84ed0e161c54a278dc90b020d940cc405d8312063c0a7870302821c4402e855f0aba06a41378f1d0e9a0bce1fe842b1661017610a892505e60b5c16c811b27a6017208bc2d705aa2ebc08b4d7b83524a6c6e4492582821c0c20284bf029e1c441ff842b1e3a35ec16c82d5124a1584580cb010f5535eea1c89249813526490144c78856369a11bc3470996131c11b46978d2e089460448518a1641544284c61975e31846418b9b055a31c2630c6af17120ad415d8c6092ab04044aa492d8372085a1e9d1bb125908061e8820107a52d260f981aa92ab46ec15342f38e220bcc6e4492f83ee570a30ad1d30959) (ReplayFast.packedGroup 6 0xd44dd84450ae615d432e91630e72256c109865b0cae363422392b10cba19648b18e1f28ce31841e8846d1e120f9a236c4071d890f46b0b8c4307a1111e2409312888b17d434443f38a0e202c2764391979a296c0298ac281ef3c7c1c880f68767046c0f48c4287230e4407883b287230e441f943b387220ecc1a183f39e5606a46f043b39c6a128c24f844728690e4671a83410946127ca1a87db103219ec222437f8a161b4c2d488b709d90c0e01e8066826f20ec27380192cd503de07b84071d9d04b61a0830281ef03dc096811d1c0503de79c80f71e663c9409b8ecf0732586c41287db094904de79280f71e663ce435d84a1093e0ff478b961f1012208c238412d9e7203dc799837f1e4a38d409b8f17025a20a441288270f16215c43a88bb112617ec75a8e7312223a521bfcf3901ee3ccc09b83f91e2d04de09b8ecf07220e7c77e413780520e74b0c412d873e586a07bcf39025a03dc2378ecf09fe0ccc701894b1e0204dc1d6846d1e4904de27f833312963c042b9802925763c5c1bf8f2b026e3c7a1bfcd251cce15243998ed10bde186207bc0f707e604b41bf8f38826f128c24f813686ff380c7808ecf09fe0dfa07bc3f3025a380c6fa83b31e0203dc792446f87e604b47018f0101ee0e462018f2481ef128424f8395072203da1f9c12d1e72380c1f98ecf05b30b6496d43f387e63cac71a802908de1e1c4a4446f8946127c40c8f1f0cea0d04222446d8942127cb1c839b2b710fce2b9965d0ae61abc1f98f25075a17d469243f38942127cb1c839b2b750e463f9882508dd0dfe1c889d101ed04de1a0896f027504b679c83f306fe04dc096823108da0ec49128e270b12128c24f8ecf08f23cac71a802b019a37841a292bb1aa60fac78b446d87e60dfc09b812d0b123c042368ece8b1308c4784446d87e639ccb1487f3104a1d3c79c837f026e1abcb0f8f1708da0fe4792446d8942127c1c6846c826f16e41c583b1076e39cc78085891d9d04b61bf83f3010a160cb118137025a16e41c58e731e021626b1487e10faa12964868e34826f02142c1812d0b720edc767412d8dee128409681370dde127c9ac94cd1b664874550437f842a00d425284a1093e17c42fb85891e12234c28689cf2566585c6c88d9509022e4c1bf45899c6a3b3c2fa8f2b07e639cc79c802b0b121aac78096290fee1e2c4a446aba822389a2c4c3f31ce6085424f858914aa072c08d8eb48b1302141048137025a030c3b692451d9e17d42fb85dd00563ce479584f30dee127c12286770b12204c28d8ee71cae21ec0238ce918950fce9e882090b06021400686ab152e01dc2ba92a52c460fca54bc6f7094a04b409b86ef093e2a6490e8d988d574f4400680850b061bdc25284a1025a04dc3778dab1af60ec48fb86ab152e48746cb4dab84124f426bdd3590b711aaeb0086ab2ae5089e1258239044d35e667296469ae7142c38686ff0a0a1a14108850d1f0a0c12689cd13228a45721c7c38f22b135be2dc8b891cbd355e7718b971936165c66245fb8d7617ea68ecdd319e6074268bd5d1241d34569ec82168b1319dc2c4894899db405c49c4cd99ece363266bc01d1e91334e2c992c690a31b6c0f4885099a307ec10b44efa9e6008c2774ca7ad2a167a3d4c32728be5b3a08bc1170f51185608b8614918f045c4634ca1822e3a1a428c11710a1325e08b9122915f045c45741ff822e07fa643c1171941321608b9236938f045c4e34c57822e35ba621c1171885043e08b810e9387045c4e146ad822e1ab25f2c117194d22d608b88b4975f045c68b4bab822e3d3a2bbc1170aed2d5608b8b549713045c5f24a0b822e282a511c11714452cce08b8e48965f045c6684aff822e2cca57ec1171a29274e08b89d293af045c4eb48fd822e23f24dac1171369230608b88c086db045c1b6401d822e007245bc117116d113e08b844e9167045c45948ad822e22b244fc117113d211608b88448c33045c30c480b822e202a3f4c1170fd12b9e08b8f468f7b045c3de47a5822e1e923cdc1170f35130608b84c08e1f045c3874701822e1c02256c1170959055e08b815694f30d1ca534a09a76a0facade4995822e3d6a3e0ce692505108e0ad84228e9b06fc9b543e787ce44a2326c7050c991c561028bfe8c3b06ec30e471195ce099c57e470398ae59da2d5c68b0aae259a272c65b2769131e6d59034836b3e8c89941858f821f0c8f38787030e061426280030369006608b85050d0219fc2a788b3003233b225fd46d23ca4a7a21dd21122f60e348ca43e7a1c64494885904707ce447a185c30b081108069ec969b040110b61d59620872f073c73543178e2a51b2179c3170b550876a1e821d08763b6216dc27317650b5e16b82db20a2076c89f42db83ae077484542d79f6240640ec8fe88313321c7148fbf165e28220a7c0652afd050688791350f2e412208bc2db05ae045c0c4814f0e0605043888f1d097e0bca16bc2d728710d46011834709c90b5e16d82d686231aec77442d78312142408b814f0e0605043888407061a0ff416b8f1c85b7100c0c442d78d0e12fc1c584c685ab265457f8b50822f045c16a804b24860b5c6e442d980ba26ca16bc2d50096157c18842d583121c0c16c871105aa377c700835105ae39c471981cd0d16373a16bc71103120d340a7842d1e3a)) (q (ReplayFast.packedGroup 6 0x562ca5b426189aa39848f6927f0f82072436a409581fe239c07594a104aa3a4402482612a2a085410382cd04be069404a42cd858a126c306889d04ae08d44d1830b09c6070c99292db1c790986a5092a72a2a0b1424d82611762183411a861b2c76085c0b380a9118103fe07f88e684cb22c423040ffa54e545400f4049893607a402491b9254e098c00f849b294203fca098425116109564739359059a03ac12a92852b9e2cc40328e2084ab239c9ac82cd01d6126ca5082550d420b149e3822d00924a9c2a991b904c645c4458844d1d110956a50956d26b216147488d3901d60e2c47395cf1de22cc46d3869b0dee1cbc3ad831f0f9e1f341048197100636bc12a95e704c90c7ea5093591a72239cae7869b0e5e3a4477886f7166255b407582171df216bc0518921131103ae47394a126b203ac2c283e705520b1469c86832ada3a44045848304123be49af91cb0f9a4f3418f95cf0d350c7e045858526be1db492280a3063e280c37692e71a05120ea5083e726b203ac3418d39058a0aa447382171162469c24386d10905121e8e394cd113a49fc12f825d0e1a47aa241c3e7294203ac3418e912ada022c08d900287cf03ac47394a10932109410b860507ce01269c6804911b90f9e95383e6884b00d4399805d0dce574c9c6869d084a190c0ce825e87cf2ec48f68a27237103ae075849911ce5284341866705520f9c35a848302fa06942b78ce5137d120e47394a10d6a47cc1038ef91d224d6469c825f0dfa4a5424394a126b233944a389a7090623e44ba827312a5121e9ac8487080e4044368c69b12264d4235ac19b0d69199e24c8123271a4a9a1f3c1810932059c162860d113a4a549538ce5046a102426a830d00ca248a075c8e70312209436b800d272e08542b6888101d61c341f380e70336227c12e43e791ce0854440856d2942062441280eb0cce059c2b783e7028a3e7412e43e78dae1b4422f8b33060a111c0d58df507cd15be0b3817d04b639e4514815681d7081c0c488250dae1b44006939702ce0854a8a8a23254e15bc3bb8e7915ce117c11a80eb04be32140d28d72904b126446e92a70247059c0f48ce50245208e50b8e451819204e2e38207159d202e02e87798b960e9c02e92668d9713442698f9a8c331a946c645a18b420aec37992d08b43164c62f455f9d3e0af493486ca8abb2e3464885931919154e04b801e8a972ff45c68a6b18c6322414f8c8c8177102430c8c44807f00fc05d43ab971a0b6e16d8ab2874f168440585530a96157c2fa855d042a00d418683fd27762cc41d383ab0ef2343c03b8c4313090e9e2af855d1016154c18693bb0bea08244b883a72065202e2fa85a1035220261fe8403080e0c468c7907123163e3c8c2831123211f56840896522b90e9e1d392288ef3085401a950f1d420dd4a87842b029a58fa3bac39920e5193610a803505921934a3d47559f2e1aec7ca443ba7ba31821c9c43b07251d3e27f92008d571aac44f46f99b36364a377c25703551b561e0830c8d1b1094306c2c528d114b60fa81c0884b12642128733123e51a2212c499271a4aa48dd9469272e4a9c496920886474734afc431f81461a320c4c1890d9a1b4c02486db0db2142c256844f2a22504c0f48cb91cdd062636686d300921b6c22781890d9a1b4c02484ad0db607a45df41899cb2085a024c50b00ba0c8c77b818900920c7a191c6db0312012402e860d03d2142c366863f0b5233541bf8c3b237635dc9e3832325b649fc1a989271c4a3a3a191c4070db206241de431f8c7e101c94886db0db2389448e8e2c8313101c0c483ff1c4e012436d81e90db21abc1918cd523760c7a191c40703120ffc713804900ba142c36c86af1dee4e5ca34831fa30a462c8ba914d1e7e43da0c4c3ff238d0126306863f0db607a40248cd50a1616a461d8d770d9a0dfc1c593591662369c1a9404980ba183436d81e90a161b6431f93591dee4e5c024852d2a0a0c7c8d9913b080e10940c483231a3a2b1a0c4cf4d03122cf2212c1e91bd90c7e9ac863f0db21b6c02e850b1dee4e5c30681e90a5a5414276870d0dde1b5420381e926b2528418f89bd1e9a1a6c15b89e116790c7e2128323003e024c18f46f785620adc6808d0308822c2a36acf092cd62b1c4d684c713c243e41588b0d1a15012602e929100ba142c77b863f26b21b6436d88810daa1b4c72c870d00ba142c77b860d0c7e1bbc44086db00921bdc4588ade8def059c10380930192042c4fa404983d206ac37b80930192007c6d180488def085c474809a8ddf03340d294a125451b5630681e9236644ec1ff801f130a19a4598806319591b3e0f380c714411aae0fb95368d374ca47d28435088234ca07bc0f7273517ee07b91ee8bdf03dc3ba45a581ee50822c4c0f70ef1152607b8754894b03dc37c44a381ee2102250c0f7107d127e36a86cf0959095686c825488f3112c65344718e621a6a237c6a129fd111e2fa844688af00e40334447acd634921c0cbc124f6398a1bdc46f042a26cc2b98e6706a600f408f84471b8200d41bd838106624a3c2388457083e113a238d36513410dee4d985731cce0d4c2238dc11c820c6c236837b188911be4d985731cce0d72236ced528bd111e285965087cf06a4493438f9a260e3a1e8c215006a17d41e885a513750f4608e930d042a) (q (ReplayFast.packedGroup 6 0x84451c85930b8e240496495df035a2c3c450838291cf081456748dd8c7e27ba440c2130d06251438845cb85762ad22b8c593156915b65e8867b264914ce2e5926688b3101c4f7943700750d662f885f5089e14cc5064199833208546fa850d06b216ec2b882d9042617d42c1828107fa101c201845923021a245ec8a951b0e36046c78d2b02c60aec9f741998a1a0c342b6850d2a2216e40248881235a101c0cc8a2317ae27bc46e86692942085c458890891bb2f5c02485b91102143420391ad033227bc08d82a907fa4b6c2b680350b063f546ad834b23025284481419993fe3dea024c0490331234e03b8908916f369457d480b842a00d440548b5986e2dc413a8af48ecb046c3b287b8914f19e46e5489b89ea31523ffd0a3091645020c7c0a31c1657e429a818f105907c605181610e5a578c74e87c70a6a063e92287ff0355051e2e3876d0ee2491443481f10bd6063c0a3486ba96e30dc578827516d9215e0b0815b1651210e202864110832224a2b8d748e2359dc38187108ea7404c0e690da8343134426d81a120551cee11d8f9e8c7b18f445344a98e76155c38084a88bab175401580271fd9175678a905688271cc420984ac80ff3f6c00f807f0f291746a7285d10baa3d72247c3b1091e141487c448f8ae6123c2dd407f80fe055a332c4ad1b1a22d434344938cba1182146c6390eee1c0210dc21b0e4209a41468211149a532441991cb084608140518b74851b086c108821b042609dc146820502be10fc2578a590cca14d4b5a428d8e4203ca10dc721043603ce02994c91066472c211813501e5086e390815f087e0ccc748826904e62e74527821b0cba53744169245051a2ed41038b7909262edc72d80af254e0694b3f846106ea346a249d2bf0926063c5dc428d8b223f5c1038b7884372eec10a8a4e82d71a4c10d82b30519048eb4c92ac807306a401c803b880e1a2201cc1a9080e286c01c834d06660ff488d912f224a44ac8c18519069d00e601c84030246019a01cc40707fa06a450d81e9002a00e401e803b006e261405690431aa22cc4959816b0dfa1d9c3a9483f819a25aa412d64d00cd1ee60f48077003d1ece28c8f4a89bf458c26f47358e6a510a35ccf0f0d723f1c84346b983b22f6a359c67b2255001e0788679049609f43d987b90f5a1d8400383e08a871a244fd45158f0e1e0c43688491136130c2a186b90d6614523e0c501048a19e4a148dd48ef3091433b94d88a2b145428b80f68e6b1f7c3b188ea8e33149424d46f78db616c401a8d15251a04fc8f444e789ce13642db412d930204b2376d2f304691b9e11a92f324111b7e282849a8daf085402446d58b7219745c492ca8da73a7c5c546d1ac0a106a350c3b124491a76086811502ad1a5626d84d30935199e6458a75180a330465e8aef0146475490c84228ccb292452a8e5114ad186e55f8a2b1552382c55e44bd96ba10c45b5449f96da359c0298aa4823304644e1448f80ba16da06dc24501b50a069de84bd093e17b4332848f0c361a241404665891216e2330c5b92bb227ac783461b8e6a1b6425c44bd893e085403284bd257a0d7224fc49f2c9a127c24485f5093e123c28285b51dae495425d856f827e158e10b81a71155127e24f84b9093e4bac2fa85610501127e2fa908c850316e414086df1ef5126e1d38562890f0e9c10b44838d7644a2238c5092a264c542b1444da0da32b2212c9a51315099619e869484c314c4286857304c209945cc946c87cf2eac2da86d309590e2677b805d1df50c7e1488e6909c608d2185c49f1ee10b3672093a6854307440068dd284cb0ea428692db141a113a130c20925b509561338aac83df465435e919680e301241d381ee8093012431f868900e2158402440c799ca55fa038c0c7040e01c4024863f093203ae39892950d0d01c607581ef0a6a0b14154807100921cc4a5093590b06489469294cd1e5a22cc3d38c5d199e191c39585e710d221ac41a87d112ba4f345658b2515f22b8c58585c7108507be155804881d70124075853500e2012431f873129424d642a785570dc6580c34389ff0b0615b459f865d08c64e5c9e987a718ba333c5759594818f012431f80c7029f22e424c8f2081d718fc72f849911b9031e024863f018e160c24c80ea818f0aa49ac94a10b0a012431f87312c061a1c344865d0a6a1e9c62e85e710d221ac41a87d129ba4bbc3d54071809218fc398814f00e200d4209868680e3053c2d885a9009218fc0388a070352396c4e34071829e16bc2c180490c7e52849ac817d0302251c4ea87a718ba1a2406385c702fa06044ea85350ac201c466782a111c1053e24d80490c7e1cc438c81ef035203ac04c8e5b029e0e241e0414f809203fe24d863f08e103ae01a84708093528447380eb0936012404b8099006a27f404a80ff0dfa1c349c692950c1a09740d385f9116103fea5080970132025424d84611d7e069c458868d1a2d025601a85af19aa0992024c8e701d609541c580950cca198407f804919aa16a42d88b3f030200d467b80bd029e58240474049a94203ac24d825511ce01241628095252a245c9928e9081ff0e9c2d78de6812b239c075849b2a2a02542d78778812b239c07594a1012a4d642c280ff0936095402482c5055234e410b88b1037a097c306823504c2160c51185bf2b0e) (ReplayFast.packedGroup 6 0x1014353854f018e00d4340867f0b5615dc283856103e204e40d381a9003209b474988aa84db10141ff84070c72085c14682b7071e3fe413687d520b240bc7b7907d20d641ec01294cf0fda228a15bcbe32d12046c078855a851b0ffc01a950f08561ddc697426d871e3fe44b2914c818f04e40d4801903e2031c45b811b04a3156c078932483e3153c33f868102fe2ebc2d540c78ac206a44fa8211034e19fc28381f105920404128851d018d0946108854f0cfe1a04128826d0b5509468dd96a283e315842a7813913ea069c00c867f0d0207a42d58577140607a410881f118c218649ee41f1880e1014764870301320f0a09cc5070ac2153c0f88139042214d40d4820704a202f425781a7003218fc0b382b7165a23845588acb163a164c9648b0b0d4a0404380858d1f2a1eac19e933122d60a347a442b78c7e05941e08ac313fe0adc57a43c182ca0f0440b93510b8e0aec55443c182ca059c231846b0706396c04c872305524a04324425191f22cdc59489450c7e2dbc15d93512b0e11ac233843107062d841f88b58827300d42a7867f0d0204e42bb85aa827307c401a81390c6e19941e086af0ac20064283825128d211da1e0c5350782383c72985c715d215bc56243c18d5e11ac57683830d4653d2128c1630032141c29a86a50e020a342df85d313f61f9c231846707064bc45a583c1010a0942332c1f1027218dc35781a70352158400c8507146e28bc2c6843108ee28f48bb91ba8b1b3e3c854918f20e216342c995788c6f00d40f8854f0ac2006433f86810a0e14d431f8a4715ea058c2d58baf0aee11dca3486a514324f743808b2d0552174c4ff4477a35e101c08d903310860e0a09cc67f027250145b741398cfe18dc1028ad9157e5a241608b1708ee51a409c8af08c6f07c43908a430a9e006459486370e1e2d3c0528abf057624847dd4637842e15be2a7867f0d023a142ec866483e315bc9ff8b670cfe50145b581f1040a2b5c55e92c905822c520f8c5070cfe15842b793ff0552153c0d4853503e206a447981a70a0e1e9c063d2a7018e264a0f8cb67164e1cb44798a4103e2578c56b87cd0c6e219455e8fe316d51c8e391875b0f9a219474e91d50b8a2b424ffcb6f1d3a2b722b7c9ff140e02f43c88a0d175e15bc9fb4a0d83d2153c33f86810b55281e3c8854f034e19fc2838a0d2516281a506c791034e15845018a07a3f20f8a501cbaf0a0e264c4ea8145140527fe2a781a70ac219fc28389ff132627549458145175e280e9b5946893ff5a243d349fba292205a4fac67f28091c3e33f86810af2199231bc6370d9e1c3a4f0cdcb1b8e24da48ec4fd1c991d5e87b90cf230a463c893875720e116062c0891c93a340ac56f49cf8b8a48fc98849c7a37a3e520f5cf8720ae428c8768023049608e40f587fe938710c49f9495788d6473a3c7c72108d64f0a25ec78f097a12744ab49bf831216e2408c51b1021269e80d91f692cf00f46424913840a2ff2459c1610e5a487238cc50906961c62428c233047d1d563aa8f9086733e048958347224d0cde39e8912826f04dc19b8f7e826f0ce41a290f48033269c09b83a7134e006409186810cfe22cc0f4854f0a0e259a00cc3a710a21b6c0f48018934f0e9c2b0818919b91d4e90d889d295237f22ebc3070ea5174e2e986a90bae3d724d2c7cf03e21dc465f461f8cae187a0cfc015033e118248ac9151526084475c49159d72359422082131ad209e46918205179a24ac619490f8b8a1cac9c8426d922a243c13688cc930359fc49446a7a7fa4d6409146a38d461a9c66c42f1a33a0bc40ed8fc892eb325c033496f8e7a57f222fc1c1190251b2118cccb15ee10d466641fb83f651b2030c96f00c208c40c4896e80c325bc22f849900c1117e22f896f80ca08546618e210b7125ae10a8ea292a7149436f494784222b7a2a1c6210cf2150a4a2c9451776251c4b58bf1172e2afc9ff8beb04362f244b58bf1128a2eec5cb873d12a62afa4b5cabf04ee2e5a4a9c2691c5e2ea24a2c945157d06d60da8f04929710241d48f0a929306a48034947a9422fca4a2c273172d24ce32d873d2a1524b632d95189247036ca55491f85c2085a48ecc130159245e5b69025158122069f488809227390c345475388fa592239dd385237e3b7a194c4db06511cc66a89071224e3e3c8c59191230a008c7234319813a04c47fe82028477036c39d82f104760c62365c9330ea6073c0ed8fc48d1b0dd41df414182823f8231ec72f1a751386398863c89b3136436541378bea04da1cbc4fd072d045e32c811683ff07cc0ff41a189c20682296c07b0a5918363068df88be7062434645798be615e2488c269070524365aa84ec88bf1b6c22f4729895e244a076c0ed095915562aa872892070ccc98049018666489a2a6c5550a9923de47b91f491d70b8c1638a19113e08d42f884d52a2d23a6a2f930f04dd1cee06d873b1f61239e5ff92af171d22068138bd890273c8c96846c5a5824fd22e5c46b2ab915c63908c5287074c241c18d27163e22045a185710d8a172c40992d08d8b4c244408a390ae20e0c58f8b41168601c45a3871f0b964f34af295870f921f34379885d10ca1b142f386210cea14d43448b448b9701c45a383830b962c7a2b8c881168601c42b88b468707239c55a9309168201c45a388811686)))) (q (q (ReplayFast.packedGroup 6 0x3fb42b4923b076a076c3588b7d03662f620c6d0a31f0e415c6ea878510aa1e043c691530122431c8a081eb04023ddc0f3969b29e2371c8a18dd32216168c2b49262830b415c7c3801922aa126c0d38333214600c46f5914c81af415c00c91550a02024486385750bea1414b2e85b7034e09143578495214604e40f381a91f0e375401887810f0e1e344368193099618ca048d057030a454c048910b01ae00642fa91550a02091413e818d0dbe069c0d4833321463e1c78880f1229906360c291530122442c06b85f504fa06a40c6427d8a46148451195d8831b06148a9905701ae00648aa8f871baa1e1c3db87890ec2008c33582450a0214142fa81ad229a1aa44f780f11dca069c0c5827d2282428c16e824b006243b402a8181017a275c24385631d0a551206bc18d01ae1a2213dc2050fd108de119895b0e7227aa06bc18d0cd606148a990570122442c0d686db07fe452c202863922c6363411b80d721da0604119865d02364c3433040d7843208e4a3d80d705ba1ebc3da827a846f06148a9809122161b6c20293fd229e0ffc28581ad20ae09248dd90ed28f608e412582e3214612b40be8e432c62193c08d8e1a831b454423b818522a60244885818d0a1618348769057047202b20c6d05722aa33ec1154091a0ae072c120818d22aa0244357823722a233ec865967c846f02440c69057048208dc144c6af22aa415c0d48f872196375211bd057039606348aa8501030a454c2fa8fb70f121da43c091e71d96251411b91430d4248947f685d5078108de9388867051206ce2e383f08123415c0c6818522a6072c0488fed036617d42dc83b9229e415c12091550d7e2e6a0d9c18522a6063482b824119f606cc1c585b9088a02b20d9d057030a454c1209151039659f43c3886d031a33ec0488fed22aa06cc1dc92e1229d06ce2dc844517b102460d99057031a455445d87890ed201ac01381cb030a454c2dc838b012106ce82b818d22aa22ec3c188490f0e21b43c091e7004e14040c291530482072c2ee85f50bee454467d83550a7e130c264851309960ccc93c88e90c5a57f415782131779063682b8241039600648a885c92cfa1e043c191e7109206347f681b324f2132411b85dd08ee14fa11bc18522a6415c0e5818d1fda06cc11b824100324544b3e878123ce49e42b285d50f121da428583c10b6508de82b824100324544b3e87870f861abc15f41b385060a141be418d830a415c0e58241003202140c690571f0e008c8a8967d0f0621243c487610f0217240ba914d06ba43e433d80f1046e4bd448d81a300b6062c8fd802f116506360c2915320ae090400c9151039659f43c091e70ace450c73e9271097643b20c2d057039e063425c910b036609040c2811d229e1b0415f41b3831a415c0e784fd036512e60c69057039e13f408d81b39fda17547aa418d89720a0c11784b9031a3fb4277915520ae0914141856b039e160c45e878123ce08d42cc80690366079c03c811d012e0e4c47344ef897212ee1419468897343b40c68fed050a0fce08d910a831b415c0c691551bf61e243b483f288ef19ec8a643f380d6009c04281cf0b064a74048418da0ae009c2b581cf09fa3b2c122818d10f21e1c3c2886d10aa224c8a7811f22160a2435e95c70b8e18bc1f8c66f0ce619dc2fd43c187163a921bed46921d90d568a09151124e1eca172cf6d03b63e5216ad2d7270e4ad215bc1a704bd09b633d86b883e324bc1c14139a7a22c8a091c33f09dd031e3449181124602b2053c57513763b5a03fccbd15a6199a020cf811eda3e5c2668f94803715fc455401980e2031c1d381230352101c03f803506aa006400d80410d3a011400f40418082007a03fd309018e0e9c10882070e8a01fcb238b55255901fe08d8019874e031c0918407035200640f4801b18860d5200cc01903d2069c06385071bf20fdc4e84019880a101c10281a700320e9c03f821124aa031c28386210a6a210405383ff03d20e9c06385071bf2222c40e852509360c6c1fb82b6814f2cf449b826c80ff101c00c807b880a0f1200dc01b035201ec203835480fb22dc6e38dd280f70e9c06380710245006e06385070a4a01f400d837d034e13b4309902b00f62b7a03ec07b018e0e9c18780150a6a17948bb807d040e4c2416a89991046029c50f407d818e0e9c00a85e522ee01ec187853505aa2a144cc85c5014a39b492087fd143e217c2f5871b256501ee06383a7002a188429a9255040a084403f85e522ee01ec8d4826b223a251430d81f1027101ee28380c7074e006c29281a90e320064102821100fe00542f29177056e0b947fc857900ee01f403d857d126e247c171861485cb0b9407883c1116e3eec03c83f1080a0eea1f8c38302420e4a1e0c0770b4624641c142e59f2a3db40ed81cf29963d8215bd25509da2434307861305c652540e188b70c261844135911d0ead01fe06383a70a4a08441029255034e0064283849b0e32006c1be831b09da184c8158cb500fe14a40b48845245e1a3459e83c1056d01fe00d801507e60b9403f43c193c2183448f902b118e32d44229324856f031c74882b7040a0e9c06386210a6a084413642b7818e4954748428d897212ec37e956684db3d344a2861b027207c45f68277018907c62e3815f294904e65248b811eae2e0a063c3a70ac2) (ReplayFast.packedGroup 6 0x3c04881a700223c6c8c683331f1e04542c18403231641c427b84072322460428a8dd4822b02440078011101102c605891808023101c8e88083034a004405683330162101c49183fd080604340bb811523ca197c47e817f0a6235c4196922d09aa0dd4186417f846621441a390751e7a466a058c5090a4e126a041c407034e1a22008c17f008e0ff420380110d1215849168f49286e0dd46b8401182fe14c402383fd0806101c00881a502fa020c6b8832f065a2ce41e780b11ad64a543f18ea109d6585c7dd8bca816303c43aa408382fe1c640d98531008e0ff42018407002206940be8309060e08ac0fc91e528da020c104820503e6046c440892903024654078947e81074794a36831b02fa011c298822b0a664a5447786e11d4210ac39b80b1028a081c5a4811b010624a47dd835f128a29645f38bdf17da119416a41f982fa100c1fe817f008e14c4184822b036600440d2822311de07e2115cf531341088e6d38719080607e4ae88daf04461ca4a3e8dbc84473e448ca859101e22dc20fcd29f061214c4023817d003e3f6c194869d15fe13b412d825706c906ce20185ec82ff0ff420184070022069415481a70d1217b41ad8b391ac62cc40af842708521c146f39295028a359c6b5845d1abe34445e54011834a100c1fe81a7080e031c344801105b235c432f81778bda2cc2008c3fd0a1a05f41ad8261245a0c1c1c4811b021a020c0fc8fdb097d003e04881b3001e01fc8568407216219d4115901e801f088c00883fd04fa19d4144906f20ee17fc00788fb109621b4315817e801f09f4144801120ee088c33a84070a3605dc03f833b068e41847b6803d07fa41bc2ff811b1f52031c201920920e6003c4d59069010240b2144c22304fa19d4203807f04571a24115427d880e01fc8c0827d0806465a13ec40700220a2483c822304fa0d447cb42898236495a13ec4070022088c03f9079233a046c92b900b073e4c8c199833b22da00f43448bd9104a25c2008c2230a36101c03f84030d1246040d582d907fa02b408d908f0022465c8be91892016112c1ca8be71b0214f4183800d12e9004628680110fc2201c122906f20e641a47d485ff089601b41ca8d8106d20f9418383c708161034a229060802313cc423886f0a7e1774279824520de41cc8348fa90bfe0044b1991b48447101c03f907523361a248c0822a83d713c483b41b3812206cc203919083671884048807f0d1246040c8c22b20e101fe0c8811b00fd064e2a786a9064906067ca8f971f223e347b08f750cf226ba03fc1a900fe006420183fd03023eec0c98719036617b47a641b392d2197c491911c832706a400c89ef0d524ff45f196ab070e2424abf82e8830306a403f801907fa14240c089ef0a9e22e46c1929324fe0a4430f41818032100c1fe87190302080449185790522197c2f690a5113e3d346d382e3249e1ca469c418180324c24056911d0cf2495a03fc019074e142413e90830302248c03f8b3f17ae2894183969880ff0e9c961810d07fa4b6c22d827d00fe4b6c38c86df137a0c1c2738d5a80ff0e9c0868535055227bc4ea86a911722424153819304221cf4163854b00fe0e1c5754193a8f6316ca16960315d506061d3827d0a12060497d88eb042e221c82583070dbe01c405385630b6906461d383fd0a1242a48c280190352046c8c88f8f20e217fc1228dd50a021e043c387ad10da1d7487b811f00e20c443188ed711d619ac71591c8831b426c57a418588061ba20bfc40320e5035e3a0900d0bf102460bf915320ae06147f68191031a0244863927f0522035c876418d82fe454c82b81851fda064c0c690ed01ae0646255914281af05fc8a99057030a3fb46fd87810f1a035c8a88091218e5a6c48281e72146146c0c8418d831a05fc8a99057030a3fb46fd87810f1a076c06b8091218e46ec12490c12d3624140408b49040e1ffc76a8302832705fc8a99057030a3fb46fd878710da035c67d8192831b415c1228239031a0df48aa41858122431c82b81850366442c18f823921d906ce1209056830b046c0bf915320ae442c0ec818501ae0d7487c8b8c830b02443b290c682ff035c8a8847702fe0614056818d8122431c82b82410472442c14890ec830b05fc82b8091218e088c10480ad048209148858df322a905fe06b8091218e06146c6817e830b1c3480685f1201e53945c480810a160ef436c951682ff035c8a890570122431c8f08575001a05fc0c282e927a24f3cb4d84ad0baa00543ca8e432d62142c8a089270ef245520c2c091218e15d40bf818522aa142c27080a6830b236c06bc091218e415c00c915501ae19ac12283a7030a14141448ed6830b415c8a9818503b607641f98fec830b454c82b80d7003245541228185117a1e1c4368a050d7a1aec8858121229d06161d3894522a600648aa9057048a035c3358fed0baa061435e86b70d62442ca15801922aa415c12292070f021f8429a8091218e3b2c30085fd21da17ec14885c524fe0dac8a14185a2a600648aa9057048a3fb4903878710da281406bc1a901ae00648aa818509b61494293818c832745548a9910b0d7a415c123862e830b061426981b303ce3e1c0d390a30062415c00c91551baa45343c0878d0326132c3e041b381ae454c00c91550122431c82b8ecb2d36371c8a183bf245e)) (q (ReplayFast.packedGroup 6 0x84c104826526da0d5469a8a1e84cb1a248c0826525624634853919120e24614122834e85b317d434491810652014410a82d906a617545e58a91067235ac2d78d4701160cb219cc2150bea1a241949181152235345e5811900960cc41098d208663058449c92e523bd0b662fa868923020ca408c804b042a084c10482d9033216bc14e8d21179635ac5488c310fa64b9449c42d980a20ca42fa83310d1246041048213042a0e2c6fa828105b201749b682648663400c8c69167232241c4013877884cb099434d85e91e9a4da49c442d9853a14342fa868900a2017477d8dc11c820b6410a8035023206941ac866907fa356a196cff5200e3ea43bc900a865317d4028892706660c9a08cc119074e0144aac832194f23e2419d8f9282330464190829d064f0bec0204321874e04640289276823317d408c431789ba0674119411980a20d5c10983051d7a333a028c05d00a217d408c850b08410b36b0b809a8233046418b931d042a00d414e82cd0b760ca400f431782320a746e082cd0bea4a7c198803d03550b3608c8215006a0c8416685f114150b3608c85f512f20a7402882cd0841046610a80350be217dc08c930f062e16bc2d389bb064e09bc474944509ba1ea41d68371165e3112193c3170b5e04642f889b32bae0cb41939444865b04649878b02862f37d408c88e900ba370208cc11906710a661a09002823317d44bc8213034a0c5c28690f90609014602e8351053a17d410a803506f639041b2836b12f252a408c8051023616f41048299089d04661a8829d042a04642fa8351053a0d94109836b295225e41bd832d069a0a04025821506d10dae1a8829d1b820dec196803d042a00d41988fdb2c7d0da64948eeb06a90d960d2832c86ab2a144948dcf143e18f48e74351865a0d2e01e834a865b08241a885f503564c3c19690fa86a317d41ae811585f604521a5c21500cd0ce62fa8215060606aa196cf6b0b9e107c5118209062e113ca3692ed052a31bc3cc429d8b4e16b410a80350aaa17dc2f885af165e0c1c1098209065a0ce41a5835119260a743a989a286a316bc2d383070be217dc10a80350aaa2cbc19c921b13450d2e3d28215006a0b2414a8c9304650ce619685a70b5a085401a855504262742196c5a70b5a085401a85f50aaa17dc2f885af165e0c1c109820906660e2c0d2835722ca0c5c2988b991c0e27dc620864d18c2410c8f843178a6217c42fb8209062d0c962039043001f0bec00740df842a1264aec85b912c2525a06ec0dd01be1d42188c1d90d7a2472174cfa920ee0e7c83942e5927e41c2057c2e9245e05b468c809106223504057879507aa276c6a182e52b0d0c4668c838302ba08546a292ef0f9a21943e788030e5a17142f5820718564cdc28c82790db90ba6917816d1a320e0c0ae82151a8a4bbc3e688650e5a14d446b85eb185617148fb8d4082db48bc0b682e9003206a41c1838102fe03c405e917520e2400c8c79477094d0ba60d48a9f02de536c66b81a9003255aca518155012105b691782e91a4e249c10a816d125242ec263906d2b0e02bc3ca8d291a5616fc1ef416da45e249c87c9163112e25640b6871085d348bc1ea816f124e43e49fb898128890b962e884c685ab444474c42bf8b2a3ffa157c59319cd0a262a7868884fb4b2458a426599c636c431a4261a4a2006482e41f9802a03b20f7c98b084a267a0d9d183190506160488191008206140c9c40700c20c1c4f781b31ef500ce038819300723e04199912701e207bc1a58019034e44bc8238033281d07be01c8f8101e21acc5b841d789e21d2c17c41938ac200ea041c0830082064404881d70326101c058c0b1090644ba0ebc6af080e0c1c2dc81b38bea10820c9d12d080e02c2041c403012101b62b590cc808306440488005880e020c0028041071650dc18684030a1a02c401c81aa808300142038403008201b40c991291fba1aec784912c832702c435f8f09200901b60208403000a101c042918300da1afc8c5929707fa19e4826406d880e07ba020c403000a101c89780b11e12066480583a922fa01b4897918320f2075c4cd40058806101c020850d1e120c341fe838b0752064c8979197201646248be844b08e6208441483e90ed60014b4981d720f1064e020850d061a0ea41c583fd1e12064c893918b200646148ba8243089611cc41088270fc221d46e284c52b51064e020850d061a0ea41fe8407036646043448543007244a4892911f0672064c225894b1abd06ce020850d061a0ea41c583fd1e12101c0d481b3048619e4317887510ee209c3c581f91baa22ec7b041f9a0de41cc4ef90688083101c02081ef80720ff40d941938d120ce46b54041880e01048ce86e9230641e40ec8b9a8083101c020918f032606a41fe81f8832713e4203918120e2076411540418cf2101c04186e90a8606a41fe9437071601040f4918303de18bc43788770e921e2c6ea906f04ca418438c93fd032612f212dc1ab116e1d946e9422b848e5702111c8b72606374a0f7d0b1215e133480f40b1932207ba041c4070162460c04180ac83f346448c591851f1e41c435f8ee883673e048239127225e44942ff87c083230244007c00f022a101c05880112322069c3448190816319ac05841818cee3e4a0bfc2e51ec105de6eb85191b0a45aa08ac00f034a) (q (ReplayFast.packedGroup 6 0x6aa01fc18b042a00d498181d7040200fc02141d7808e154a0c5c177044614d42ee805500b2076c048818b0106009a0c5d69b02ee177402881eb044601540ed90c90f0a21545ad818b0dca45d20bbc25b032205dc0c58f6d00aa01440f585dd2ce20d1443981d70fad096e028817704b63d0c20182e884b701440bb8dd30446177412d804101060ccc2cf885303af21240eb84c284b7411c02881771ba601540c58f6d044607ac2ee834510e61f6442a91fd0b3e41e4202894e82ef088c02885dd053205dc3b2902d0ad6046c45b826482ef14d414c85dd1eda0b2c0c882fb04b600944f6817704dd0b2e16582eb04b60b62175c53505320b2c7b6822300a207ac6f385dd05d60c0445b900f0f7201dc06b92a72c4a2b7a180c59f0b3a020c26489f885d721643ee887f05b3101c04842cb8a6a01446f390791d52460c165417782ee418214cc2991eda0d1c838429986660d2c14c426584ca393c12dc25b04450996132809084b704743ba422380a241dc028918f0446024427b85351bce177412d8f95068e084c98692f5060a213c3c594f304820644041803284b701448c78223012214d46f381a5261a19ec0c8808304b637bc5fa422389ee014410a85dd005601648c783410cf6130c426884f0fba1e2c1808e9b0716046c111429d874e375a132c2fb0106101c0c2853500a2379c75490790cee2fd20ebc67b20e1009e02a8dfb0f0621243c28855004e075c4f3859e80b30e9c17d818b04de43e402c817786ba0a7202cc05100aa1e5c8cc80270412177413281771f7601644e5429d80a2084c7b596270609099628180510bba43243cb878323321ec48b5418b874e062c1998265008107ae27b81ea8533418419d907084cb062c02882651bae0d0483880511afd09960c5826500a2015401482090bba0a6483b84d7205a5a6c7d5429983162594132c05105f601541ce967b049f0d048c7419390924604261418b831601446f3930d04263a420c5c18b041201447dd8dd32d3648d40c8418b80a208242ee80550326062c6e98dd7034a093c28d8a130321093e91e901e831701442ee818b20ea46641da85692d3645e20c5c24f09ee009c77a87850f06215442496670a8213242ce818a849f41dc278826510a62124b33824e84cb41dc902969b20d1064e02885dd00aa3eec132802720ea064c816426584ca40b486a90d309ee3bd466483b484cb064c83a90652331064e0c9907722d2146c127c1a5203d064e27b90c90f0a1e0c42a884923fe599c0c5c1a5215d04e692c918e80ab0154805826503260a640c5802f0bba014409c8dd31f52064c74d87831092140cb338328831700bc02881391ba6062c7b0413980aa402c13281391f52064c3038299032504e602a900b03260064803829900aa402c01780510032401c09c8f611f7606947da851b201217740c98fa90a0605d417d82eb1bca599c1c592351112162c423927f08aa1dfc14890010c123f3a09cc055201600bc2ee81931f52140c17d85d5049e012c0c5813900323ed480394e71c09062e16c9002827304e402a900b005e01440c982fb1f7600644829007245e21fa09cc0552016012c01785dd03260bec3eb88490032401ca7384c30cd6084c1ae830480ab400c7d48193048a0154708900680ab0e9c017c02f2016064c7d48503049e09140c58139017a06a47b081a700aa00c47da418b83263ea4017900b048a401c7089002827304e41898486827300bc805824f03263ea428182fb0baa091416e818b0cf2400a017c139005e06a40d28fb5200e064c7d4850305f617548748783109248348014139805e0c4c0c982fb0baa006480381391f765a6c0d2922f053904e6189819305f6142c19681d11dae3bdc36c8138865b00bc00c900703260bec2ea86db0b7206941c5829d9f6a283c8014059ad3648d2017c0191ec2400c16c9003200e19ec0c98f6120060d0c17d835d053a0c4c1278059005a00c40178b391d6e572c345871b159a2264af08b3680b3064c1a18fa90a060bec2ea824f1bb2016214ec01905390c4e189819320063ea47b08343049e4ba43be88e304723ed48058fcf032e46ea189d0030352401c1898329834a3ed2189c19305f6175444d42d983260d0c3038fa8853b064c17d89271fea3ea42ea824f0e123d82127d00303260bec0788f610baa06947da889b129108ae1278fba83273fb4203900b03223f74801867901063fb40208193201213e47d48dd30455099600c9006844301442dc410784421214081826526ce50341f58705020e28449f14265890a4c241bb8b3104ca18fc3208407078a01442da426584ca0c9c7614265a6120ddc598868900e25972110c48506e2423c1fe83bc8333040c971412d82c2028c4d2875a8233042c4da40b78192496c2268a2680eb0aec126405d832e414a028c05d00a2173c1eb80b701660854769405d80a217d403a805d080e0d4a02ec05d07a217d410a8035106e01d428580a700a20ca433589791376169c2b9830d023238ac2ea80910bba04b483a90611bee27b2096c0911c3a04b426141198baa02445e18bc1178a3cec78c8df706263d2a02ec05d00ea17dc2f88b2e80eb17d419491810d12017403a83391ad501d602e82d9044217d43449181065204640258051042a00d414e83530502026c7208dc10a1a066403a83f5034a) (ReplayFast.packedGroup 6 0x1de08d817e80d3084403280cd0baa06a402c8091042a0694034901f20ea0c14335881107161b547a1406980ca081c10a80cd005e0aa404880110f2e01dc0348ae518e62f4c5fe406980be081c0d485c9042a03340178091017a036c904811f00d226dc303808d1aea5a6c3f7407780ca0694066821507560c1428e89d5143a18fca208e37250e3eea02cc05900ca03341508211075501667b68f810122090471c40498122085482391db235e09640248061001a2e241d5809903a101260f4912d254e1e5c67280548023085405880110352033402f8049001a01c466195d913d639e4344950513e501260248215128a00440668207092e48a2024c215009208544a28011019a0a8403281a50422081c0588fbb00b20ebc14889d518b9016610a89450022033415082a900ca08441038fbb2d3602ba008c215128a084405880770022018400680b70aae069c02c82a12afe24944c994bf01930d0c0c8405980ee02c410a80b700321aa4008806100b21a844ac80c9166e083cb2a960312d5032603b80b1042a02dc00c86a900221a844ac805900c247e410880c9087e083c836924a819308544a28077002201640488085016202dc00c86a9001a01842c191f90422347c6b080d702ba1cbc21a92dd1aaa38e48bb9603046e036a05bc01101620854ac88689080e0aac20285b901321982008c215128a081c0588011054222dc03e943f016e15841ad81ab008e06fa05bc215128a004445b82070542032492d8077042204440d58f6b064202dca5f4111842a251400888b7035a081c15080c924b621c4058807723f2084400c86e323060444002804102ee054c68f4177842a10fca598d0d1b76165c0aa415382a60aec6b44111842a2ca456c8b67169e37345b74011816201dc8fc821504220aa40888011003222e40bb8b3716522d9cb60843126a24f345ac84630f9e196c50496032a6105de0588215003222e415491f90422054c21f84391a6e36a48bb959282a7347c6b0815d26a24f3421a84630f9e3554afb88350cb628246b493fb1ab900460888077042a084405881ab0d12054c00890f9191a09cc68f4153842a081c59b90f906420fec87d41118162045490f40d7842a018468f8945055a25ac9cb8d0880ef01dc10a8945042202c48fc8ff920e238ac867806100b2072c8618091224e43e42478121003245d48c59477249901de10a8945040e02f400680d7019201dc92d8111003206ac8388f8f231e46346ed81d922ce449c22f929e8223081c06b8dc70aca50fc141800d01621a248c890711f1e463c0d3824500460c446ea90a9224e1e0401882910f1a1eb411390f681af08544a2800d027200ba05fcd891f2902c6108821510d501ce9788747091a331a036c38b137d01660308f088087124c1fb403fa07e3f4c0ed910480670a4435540279f420d045e8400f9f422f44992889b03dd000e007800300a20a741d38027001e000c0288de7179e403c03b962501ae01dc2308ade804f003c013811b001e000c02881a7233241d40ec912a804f000c02881a71bad003e1098209042a121c748805120cd000e1048177044614d402885dd007e000c02c8fbb012201040418333004d000e019800f000602440bb8e9b0f121f74a1a853521f100ce0078003012205dc10a80330dfe010c89082cc808700cc399873f0e360214007804b000602442ee81771d361e0c42482230f0a215427d8215008601b45c08b851492054c05f406d82ee088c02881eb042a1774ae491ab072e599c1c583331811010e5bf8a5317ba2f8405181532cdd00ce29a800f0096000c04885dd02ee3a6c3c18849042601440f582150bf2482c2df803316fe2edc529842f2cce0ccc9d78926806714d402885f90b9a16fc90580030122177400781771d361e0c42488ed04461e1442a84fb009602140f58215079220143b980c1149246ac4819666801f00fc028811b116d000e01f805105f6000c0c888b68007085402885352ba210b40198401262625f400782fb0066020c2008215085a05dc11185dd00860fec001404388020854216838b013601cc4058be92c7e2fbc9fc8be08007167c42d878b1dea52440018f8b1f2211e47c6400f8066100401f8535001e01b429a80511bce4c34021406d80a2085401a85328087084c02895d10222143c30682a70591003e29a805103d605dc00781870f0621243c28855006610044be82232ba2177401c8def07f650240d280430d8244644a84043a31642ac33d94e0801f05dc0078241007100ce01f8177044601440f582150bba010c01980b1085a064c0e7806d03af046c8c1406d8a6a01b40c3419382ee088c02881eb0bba435c8668569001e22dc01c95c7048e370c42d40b1808600fc0bb822300a21774048802b016222dc0e7812103ad02c6048817700a20854a0e838b2c4204741c94033808600fc08e803280db064c3c1403382ee088c02881eb042a177405880910082020c0c8842d006622dc100856900d9080617c859b0046216c7cb878b048e59f2058c1770056088c02885dd03ae073c2b582f9023602c20ebd0d721a20e6435d84e8808700fc199832703ae14d4493833304460d2c86e856b0085075e29a8927066605dc10a830303170914862404382ee024401582230a6a1774862828706223a5c0908f5e807f14d40c5803f0eca))))) (q (q (q (ReplayFast.packedGroup 6 0x142c02884f703d2443484c90df2d4246ec3099469080a211c124878d1f4e491c883802d126231643a68bab06fe1814179407b8072445484f802b113501b60d2806d225600e404684f70cf6384484c96a12b06211c000878d248e09241258077a376437a036d12b0072413c822901d00a20d0428d867b00da1b72034cbab0bb60dfa032c003004d01862038f5e80bf04dc87890eb067e3de202dc2d3248a203495f8545091603849f887930a9203543a84057813a04d472540499ad6245459d402f81161e3a013c02f004e52846b440279792323459b802f04ee359c39e802714323422013c02f2612358459b80271aba0af413b8d670d2203f402480571fd6017a02bc4670d221c843dd88850d8e1884756404984d23382017c071005d011e9e382c50be61ba2017d3091ac2009c6ae8d6908ce347c5e482bb26a1009e984805b1ac2015c6b48721009200bc68f802702c635142b8846b105e217402382c11a12230c364405b9ac200bc68f80270416352c02382c11792342402d93f50eda4914acc805f840a30ba02dc0271ac200bc68f80571ad211f41058047058234240818c8d1792352c1c5872113ca27a40428089010e041c59b9399142a064487b804d043e0bfa02bc02f1fbe347a024c2a9008f00bc68f8b372d12323413b8d66805f00bc0238d6905762512023c02f055211fc34f881f2aad00be01780711ad100be0178d61049a082c6a2402f804e35840b1872f0eb61f3c3b895871a964fd404280711ad209340838d44804f00445474025803206aa00ec2af19d5004600e8091002200940aa800d004e3db40789070804b0854012802f003a02441ce8047004e00347ca80f11d8d011e00e8091042a0094017839b0716004400685b9093235d491282f48023009c02380f120e2009c02380f1048a004400c919080230914013804701e2464400681ab0482009c1398025040e084400e801100ae012402d957b001a0094108957f042a0c145d98ff30daa08aa02dc00d22ca333a024c01d004a003410382410356004411c821121c601248dd4057804a0074048838b25120a84a0e4011801a3d7c9448010808f00340128207003a3db4030824504823e5c7c08019251200440d54025823a003402381ab0032075c012801d0122003410a8f6d1f2205541c589c7071a48947c54025808e00340d5801903ae015c00e80910686462c023800d035600640eb8057003a02441a19191001a011c0d5801903ae00740488057004a016c75387890fba0d0c10a874f07160e348b7922522e9016e00e800d2965015e00e8091017a0184012805b0062015c3b1875f0fbe1e0c753813b20f1016e71c901e808f033c0be8093003e042c47e4027803a024405e80270b92016c00680270356564400e8333124e011c6bc8f6a80b701846ec805a8023249c008946c804f00340138a9f2afe059c03887bd01a602a400f828f1199009e0d38019003a003405e81d700e2009c4b59077215e3e541309230804f01c404c81f0803b007420382fb0322108200ec01905f6064402082110ac2020c0c288b503650046199802700be01940b7821122ee0044034943302160072034c027042a0ccc02f81a700ca08448bb8011001a527c0558ce480230854199800d02de081c223869524a6034c00883850799019610a8333004e017c2238695001a024410391771662343448094b305ee005402281c51ff20464441802e80bf19749538027001a45dc4804027a1f200360d4800d0d12101c02f850b009601840668027001a01940d48215124e5ae403483bd0ae656fc1f3406980be019410a84992a2e037a02fc027019a017c034807a80bf08a40064027804e003403281a90096018403b892680b30b0c49a4027819a009c10a81a9001a0194b5c8d6f00ee016405e8207005e017c15080af2d3602c41c18bd5087e023a058c0912d5e0e7412740af804e033415082150352003403296b91ade01dc0d28211112e48bca548ba0804f08540d4800d00ca5ae46b780cd004e01940d4800d00ee06a4444800d080a1a22046c341012101de186850f0d11009e154800d00ca084422c80af1eca019402c8211070201dc0068459042201940d480270cc501de10880591339017e025806080b347e4006d309001900461508fbb05525a6c0b6400d8dae01a403281a90096085405e80cb019a0234006805f040e59fc02c8b311a36249cb4d832f011e5764763400d842a03340178069012200440d4804b0422081c02c8a1f1b9e2c1c41185c705ca01dc0e6800d219e3844869408d80ca033406880690352012c10a808d0422081c02c8745124e525c6e795d905420a5c7dd408d80ca01a40d4804b20da249c030406985f601a203bc2a10552085401780650352375c09c853b087e352448b8eed25a1018602c82fb00c201a6032804080c3016417d806900c20102034c0591f2a01a47c980771f2e060417d819101063e041218f6d03b234142658d3080ef101c02c406980b23db400c8f97048a14247ca8211042a01a4186895f0aba03fc18240698ac250c47c74059842201640348207199e251c2b0916480d301941088cce80b30244008805900d201dc0308f95011a16547b68de902fe02fc11c831f1ef9023602c806900ee084490f8e9080ef08441d5821100ee0c1428e83050cba4a9c0068ce51249) (ReplayFast.packedGroup 6 0x111a053c8b90d520bfc2ba90fd1155025608687e880c3017402180c680bb0174028883b0ae60c7420389b880bb017492a8019063a142c021805100c200d404a87370b524a3409e820519ee029c4e98b5505da07ec0d540a78a16010c02e9255063a02542d4928d027a33dc0308035040a056400c82ad080e1b34028858302a60b0cb0982ed1f0a52ec5988c2d2b16236204ac09500ba014439e8cdc812b396402e4061880e0174028831d0032142c0308cdd2bb227ac39e88bf05ce04fc0da8ec480c3014418e8019175618ec161835280bb06240288cdd003201440eb850b00a23b5c8b1805d034a242202ec22112fe3634021850b00a23b5ca3d946718c2025402e803500c2333a04ac93d04410176021805119ba0ca44ea404380ba010c1198617237608bc028831d012a0b144f58a23034e108204ac05111aa27aa02ec0430466135427184dd2376014402e86a90455017602e831d008608cc26e91bb243601444f58495263e00d436f81aa80bb010c119805126b227aa021c05d00a2010c04a850b1d5a23ac130409580a2010c04a8235063a029c76b89c8814f16c42d48153033a253409e88e4812b010c02894a113d5010e02e831d014e01440eb82af0a16184c36786ed05e6025402140a780a20abca5481d7063a27bc130807113d60b2411b8295014e1434a8b8908814f125c62288870d3a4b7c0f4405d814e08849ac805c814f017492a848906520a3202ec31d006a042402e83b90762029c2ba86eb2c020c7c0d594a9045a25048c18731044e26b202ec05d021300d418e850b0032184c0848df92d6a0cb2084c36d0355029e01a831d014e042400c80250c265ad41b693a6821300d4053831d076e3ab408481ab21f2066c0ab8de31392573a0abd54f20e24644471914c8213029c7568035063a0ee4028895315fa2d8caa78730814f00d418e83b107720edc02881d7055e469c012901480bb0c7402881090d120a243548505034e0a7411580a700ba2874756814d05e901760288109063a0a2414e805c821300d4028810902ae07145a49699046507162ba8051038a00544cb415782120a6c2ba92a5006a07f4a5081692cba1bbc0ab41fd8aea00d418e805103ae0abc5a4850515fa264c85b84952371042601a8051021207f40eb82af234e06ac5988afd1f8107f602894a113d6272411a410980a208bc9cb805d93d608ca01ac303063a01440fe826303ae06a40d2805d206e4f6401a842080bb014418e81fd0b62098c2d481d7092a08241038cf3059620fc002805d021257c2103c05104c606940d481d703fa2424103842084c752840fec05103520c741c582cb107e001410481a500ce00dc01e810f061a1a2413183d72be2460c0fe8ec084c71c3437f82631cb22b7a19bc4df04450cd629d9594865f26a4afc432d83560ca602882ae863b01c4110423792f60814a20421f88ce323a04ec237065209cc134809c80e75a6c03942138e7a00b20e1c31d0e3903b634e8e58803b160c00e849700d30814914401d84260c0c203811f058251a464b82c71aae06a42c181a500d20534296825d0d963e841cc8911003901a60b482c1043e0b1c0ab82e3040a01a4a868d8d01d901a62c183f71102070c2b6404795ae2d7c3858b14806b00d403440118022011a0ccc0350331017601a805c814f00d4053432980220f8a190c0351b390c4e01a85d2862300d419b430d806a1982181c01112e90bce01a82f2860300d420942ff806a12a217cc0350c310bd6008856285db004437b42eb8022121a174c011093d0b9601a855285b300442f942cd80220e4204ac01101290b2e0088456858b004466842c3806a0dfa0dac03503690abe00888b0855b00d465042a780220bb2150c01114990a7601a8eb0853300442c242978022461a147c0350a990a1e01a8caa84df00d48154265806a2682130c0111c75096e01a8fda84b300d4321424f80223992125c0351309091e0088a70848700442f4423780222992115c03513ad08a601a88c0844f00d47b34223806a3d7210fc0351cf1085e00895e6842b004454e4211802255b2107c0351961082e00894bc84130044a4c4207806a2efa100c0350f3507c601a92e283d700d426041e9806a27f204dc0110135075e008821683a3004452141cf8022297a0e6c0111151072e00888a4837f004453341b3802229ea0c9c01114d1061e0088a6a830b004453a4181802228ba033c01100cd007e01a801e82ff004452d417d8022292a0bbc01114a905be0088a2a82db004452c416780222a220aac0111465054e01a84ec8273004452e41378022298208cc011153504460088a3a820f0044523410580222a8a07fc011152503860088a3681bf004452840d7802229fa06ac01114dd034e0088a7681a3004454040cf80222a42066c0111459032e0088a62817f004453640bd8022290205bc011147902c60088a30815f004452240ab80222a1a054c011154d02760088a7c81330044552409380222a0a047c011146902260088a8c81070044539407b802228fa01ac011006901de16091b1143101b6343802d80321a2a006c06d07fe00e4006912b005a0ccc19a834108ae08e4b5f8076805b01ec28580390cf608e4016802b0106226c848408383d246ec3099469295250d43eb884924fa144c4f8846d09da00f4082874c805b)) (q (ReplayFast.packedGroup 6 0x145c1a7813d0b12133c338841104a6195204ec2a9030a005c9e687cf106a027403882c903764d44056818508823bc4b278aec837724ec0c2409d8552061400b93cd0f9e200c0c480710592080c2b082612b0e0be44f791bb28f606ec0f9916305da02741478223066e070c5fb830f131a39b421a8ae884c30624157865d13aa0a448b191ec84070b241548185002e4f343e788350312561c9a882f904c20abc4ea8a1d05220534189820284c3118c0c280170e5e333c580895d0cb62824a174185830a0d84577418586d20daca508cc1172a09840c288952592217c63592451cb2040493686fb24e50db615a876e86d70dac1608c6a86d72e5413094a119824b241b4c205180901be43d8031004201ba1b2c49900210d8e102801686c3005c130818502b609e4056807119822e546768593057614d496886f306b7236c448414587d613940a2845a86b33ab400c96b4841f57ec8f184d9041d0d5e0df92c902f9017e02f8f6886ab08848ca43539402341c8a34351980a2b5c1348c0e8127074406982690125000e9ac9355000504860908054869f089c0d98cc107ba32a2109c1070b26074207fc02d0b260192016c02d26123592024c1e7031100b60168b3b01fe01940248c3301e20d3a02bc2130d0d01261028350805b019439580ff06a628541978d4f01fe028c61985d902c60194a6e8831101e01241a8873d005a3564036864700ad00b632d802c86a7012459d849d06a2196c39e802d805a0e1a1a8cd23167609cc6484049895e01221a7c92b17990d2e10283048693196c190c0970641000e00188808683000c48b433b8006251219cc00310ad0cb6001886a8653000c93242e980060ba2191c00308e10c7e001855c863b000c6ab430d80062652157c003055d0a9e00182a68603000cb4c42ff80060de217ac003195d0bce001899285db000c62e42178006085a173c0032b390b4e0018dae858b000ca5c41d180060742161c00318d90ace0018b16855b000c603429d80062b6214dc00319490a5e0018d9e852b000c5a7428d80062db2144c00319e90a0e0018b668503000c67740d38006034a137c00315e1098e0018d3c84c3000c65e425d80062d6211bc003160908d60018c4e8133000c04c40938006024a115c0031841089e0018cc4840f000c62441fd80062d820fdc003182107960018db883af000c4b941c5800625da0dac003165106760018d8a8327000c64d415780062dba0a8c00319f9053e0018dbe827f000c65b413383d2097206ec29100e20b2202fc23900bd02062a786590d1501ae0a384228037171c05182d302c65374197892b1fae382c021882d10720134027924524da21ec2b5806b003601be0378132803717bc2a48edd01ba1e4a00bc007000631fc0388c83029e02049ff8c7d002e31d42c8846b2329005e04093ff18fa01c4641819315c6056c00b800318fe171409f8151033231e421a801b29b904fe04093ff18fa01c4641819315c6056c00b800318fe17146698b8a8103005c1e38003015a02040ab9355027d055e0a7808115c6005c0018c7f03264acc37d957328120d7c0ab880125ad053e00b83c70006125c240813e8103000c63f80170b8a01c46418ae318fa52b400dc83310ca1b4a00bcc7700364ffc0c480810bb2053c00b91f706ea007a0a7cae301020ccc335814f11ba320a0a7cc7503262e2c045800318fe165414b8c7d0d5e4254053846b0fce053c417804f191e0afc2e1879f29020aa46308af303c102069ff819318e62b8c0018c7f00e2320c38f80f318f9006e63b800318fe064c056801b18e614ec0408ae315be014c8d38c792c0a110ca6f87eb06910206056800318fe064c5fd854715c5006e0018c7715be075c2ec80b9032e4f6c8fb9645042e006c0408ed502a615645a4415382a608b413741898006075a0abc3db07d64fc463c414f98ea31fc0a7822118f6320c234859103262e2c045815718c23f9c08e913882af04fc63a8c7f19062e2c0c48bfb029e3eb40ab89cc8313064c045896d02b62b8a0abd037055e42fa0a7cc7b190611a42c8871f03260aa49cf926b111e22342e085c70ee21fec3d088650bce2e2c164808b238607940f1828301820d8c011882b24be06da09fcc75032631fc63d8c7706c21ff442f813f2532320a09fc19318f631fc63a8c7706c21ff44168e5d26b231f209ec6c51cd9043631f814e81cb039425a40c785661cea05ac4ff2b51029e390895680ff001c2374061800e574a008c007002101761d382f480a34b240aa4043864611ea013c92b1225001e021805d00c20c741c580270666029c0d3805100fe001a028c02700ba27bc0288260814f06a4030403580ba010c491402780c2009c4a98043014e0c7419381a7006a0e2c02e82f7000f248c0488de9207641c483c8f6d000e407a013c32700ba02d439e838700c2141414480c702a615cc05380270d5200d4084c41705ed02d6030850500ba0a2406381530ae6029c18e802700a222e435483011dae00d402182f503ae51ec21d91f7016a001446489dc818f014402e88b9063a1aa418089ea804f017445c831d0d520c0402180c7040a248c028802700c214140538ed70a6a010c2c181871922322c5c68bfd25924b146318cdf2aa9031e03081a70086275466740a780c201740288281034e49540eb80a726aa) (q (ReplayFast.packedGroup 6 0x491443d803124da15ac3dd80210026573439e81850e56242c5cd81df1c1a01bc72c85a5055206c2013c33b002706140368013004e005c0218279015a043411382bb049a561c9a8819305ea119c0cc813e8087004c13740278026034c0c28205055a009c05680430326022c026826e8087004c13794a1008501360b193c12959010e01380ad030a1c9c102801301a60ab4051816303ae07141138e55295a019441688330ffa472c8e280c3009e0134043804305364cdc138805a8087004c0368185000e175c4c48497027e025c12d8467041a475a013c06d2d11004e0388013004e0614395804301220c7a021c027002654cc0c28043013a061457a818d0882083c056409d836624ac47b8c0a8087004ca9980270366125c0c280071952010c042809d0392040c1af890f03e20632021c027036602940099533092e061400393f500861db43fe92d715ea06341af844103920d24056409d804e06cc65481bb0f9e004c0c2808503ba4f3409e9217002d004e0c2802700e206cc0098163131e32a4ac586f51256302c57a809d2bea32cc07186d0802701c40138af500260274231818500da001c220818d015a196c05a865b03324ed41f58a09028a46e4a8c857a816b07b41838321078902760368185016a043405f8187135a24ac04e40bf821a02b429d843d0bce21a441a94dd127605649468016816b009c01681850e56024605f81b28027009c0c2872b00da02d40098091021a00b405fc0f315e902460098185016a058c39592b5271e02b4048809d86962ff2009c185016a4ad4aef85c50b7e1bcc37a81630e564e3c009802700da02fc06a810d013a1c54341409d830a009c00980b502c61cac95a938f2bbe1bd437985bf0b8a02fc04e80d58e56302c6548c9f25fe57d49ec80b9197632cc187879508360d7c0978452817f061405a95df0b8a058c39592b5271e009c03680bf015a04346058ca92bea063205fc185016a19ec962409d800e027205ac013004e001c0d980bf013b12548ca4091887a0cd2009c027030a004c03881b280271cac0b192b52bbe4b1404591cf106220b44178839271e1bd437985c50b861704b3787bb10361e7c3fc8131026a027c050800907460e94177834509ea0274053845106de27143fb87f501221dec11286970026182a053cdd127260dba04ec17502f20782009c4f505de02743c5809129e607840bc82850026029c1b787f310da02d406c40a788a205ec43780b4813b1fdc43b836f016a1142048c79d0f1606dca7981e0804f06143958593004e02440b1809d01aa4ad464795df258a0b54417938f056a1704279879f0ff21c5404580a7005e0e9404f8009068a03bc32881e081df1c5c0db40d580da0614003846b2d1232648c7409d830a02440b180270b261abc00b82bb19da323caf29587049a14d40f686f3193222441c18621086a03bc64a4091804e164c0c280bf08d6024400b81650b4102460c08185004e02fc048846b0b26057c2208247057e0b5405685350c4225ba048c46b0b26540474688390b8e0272013c593000e009c048918f030a001c0c08247088202b41a48988804f061401381870302164c395815f12ba10fc41c8fd7013b1f4409c82df06c502460038593004e0ccc1c58307012237a483b40278b2601b40c28007225a0aec00b9689015a26b404180270d7e3d5a013c185015a26b429d80268107001c24b919480db020c0698185013a528411382a905820b0c34980f903261c8406a806d05c2081415681bf027e119c1b393d4837f12140ea414ba60e1c1c08183710385020e04e8083029652840d9414b8106061439580d500da0274154800729420b0463882051816171c051829f267e4e3c1458cbb010a12d464f810308c60dc410f4083813a0b040c282a90106323c235846301aa164c9f7806d05c2052c0df92c917fe300c0ead30706e2040c039870722ae070e12d820107b106fe3958c6518d22b845fc930701461c1c72a828718c5052e102809c810703540c282a90b264fbc036809d01060b041ab81bf02721a4c2ec80b92632470405f40d5813a06140b180d329420b040d98357040a04e2036c09d05c60aa40c2806d01a6035439585c529420b040d981bf1d3e0b3c349886910be2184250883510ba237c0a594dd02be06020a5c6210c8e19b434380ac80db070c04e94a1058207540368ca918ce4b241028c0080db06140ea872b013a0b04a50816305c6001c2e280a50516080c042814b193e0c746328e9f2b163cbc3498865094a3264323806c829702940c2872b02060274a5082e3000e121410f835f121e052c4e785350b26061457a818d088222fc056421f88b60ff41e1420383aa027416094a1030a058c0a18c71267e081460541d5813a0b040c282c3053602940ea808527ea1db49229599040a0ab20eac2a9030a0274a50822705820b0c34981632632064c390800704de39544c48064838706140b1809d05520b04a50813d05860a6c09f82270d2603f4052872127f6119c9f7882d2cde07549e4413d830a04f4654821f194504f62e281bb10d204f474f8cba837706143958163000e20d43b88803096e12d49fa91df1cda4b5c23181ed010a0cf41af81c92aa904f605285c5030a1cac0b187bf10d23a7caff85eb1306261c638858f0b0e0b3c07e8699264e488425181d50c06) (ReplayFast.packedGroup 6 0x2402193091629010e0048021004e00c40c4864900861c942ca801b01161a4c98488f111ea0a645938143271248546768ddd04ea4f849688891013e1f3c29b853b0a7238e42e086230ff60e8441e87f106dd010e392866b0b2a006c5968b1b02c24d3caf192d10f8e1bcc2df87bb0632065c1a94031804e1c9401085950036010c026935900622c6c027820515b9013ea1187a325ed00c6018804d808600245b58737009a4f1c16c807e809b010c0048b6b1fbe008400d8205008f011c0094043804200240218475009a081456b404d80364b2444a8b1510be4d744504043804200240218b5f0e86081456a92c914322c4a021c38b0d5e088401085950036022c0048469040a010c0268355024244b2026c2a90f21010e56b85c724d600a615e8012804f0024014802700e22daa013c00900524ffc0134029801200a49848b6880534ffc00d8009004200a402182a90b2a0a6459392d119da1bcc29a835a8087081416382c124aa2dac13e8ad6805300842ca838b002600a435782bd044244b2014c009004e04349ff8b6a804f2dc49ac8b68804300249848abc8013008400d80090116058c0388ac30fce1bcc2e5820515862ac415c80128043006c004808b1196233c0b1872b1552171c3f38ac303120b1c7ef8abb08ca1d640728aae8013006c004859501f600840c4802729422b72013c01b08d65a340094021801200842ca801b27660814590807500e22d4a010c38b0bb20154b0b809a8013006c0b1838b119601c45618e7b0b2215c44b68831105e2aa440787f9074a0e8c1af80210666009c1e391dd061e0c6c55c878f05aa1f9c09a809f014213fc37a85c30b8210747798009014d009e00d816300e22b0c2b8883310ca164439595ff156d00861c580711cf62b0c2c8801b02c615c441787f907460d7c1d2882d0ffa25b45548007156601548fb824f2cca2adc9198e6d067e178a00dc01b040a009c00d873d00e205bc08381d1019a2864028401b804200a4038816f0426041c00982bd261202f400381d1011e0b7c46887cf022220d42eb801b070500a60148071020d00a63578029042605ba014d309017a01ec2338691004e07440218621009a1cf402795fd005214d4aca404f80f6010c310802700421a4498480bd08ce013475680b105a21cf40e8872b016e194c027805b092e0c1c05d405b8d224c2405e8467009a010c310802700263ab4058873d03a20e0c0638a1902a9013e2df80f6809b4c2405e8013011e0a6415c93168053009c010801300f6010c3148625261202f4233866b0666001c0e581cd03a2102c224881510321d248fd87db009e01341e3892d0636016c09d800100520c547fb811d22e5016e1fc83fd22c1013e199838b092e0c1c17e9160809b044498480bd00f6074439588ff0705010e98480bd08ce020c98480bd08ce1a4474c812503a21cac361888f0f8a4ae41ed8835096650541af812b110a009c010838313b2044449680b7081e12842e391f70199009e01081d1261202f43958013015e01c4083862700860e0c2c8846b004e01ec34889d91286177c0888125111e20d43e2941509664ae41af824307b60c6ca8c84290e1a278a013d309017a01c40838043070611ac0e885910422004c057862700420ccc00383ef090246943228309210a458430380270abd010e0388107261202f4057802103a21cac0038497008602dc121864b009a01ec08185d702de044410985c5131e3a7c093812b10c6217c250880f0d1e10641ed845c809b02bc02193090486004c03881070c4e02f40e8869108ce05bc15e84908087004c98480bd015e125c03881070c4e001c0cc807b08ce05bc109919f234a006433d91a28043013401094a1020d0086010930901c202f400981d110c621f402780af0c4e10f429d867d0de2010a027c869100620d40278129009a05a498480e103a202f4395800700b65404259838308c6119c03d8103033202dc969811102960dc404b821e80b70134430885d009e049498480e103a202f400384b1086202dc02d83830b224654240807b1dbe01b6154968880b7196c42f87bb10d21f140098497033201ec95c83db23ca10ac05880e902d6055400f8097242d013e98480e1017a07440278431016e0084434883527f6425403d81990705013e98480bd244620cc4328021809a07440b78895004101360478071020e4c2407080bd00260ae4ac3824d26a210c41c18467016e066403d40439fb205ba018c2c10f21009e2e38021840a033200dc1d1017a0a6484a4013a612004a00bcd8d003222e2009c01315560084056801704e22e1a00bc013004e06140be8021018a006c95a882d248a00c400b8205295232745b940218062005c009817d00360084021401b8062005c0c2801302fa241c485802715560134ae68b9b0c9e11ac5c78199172210d400d404d80262aac88e8031002e004c483890b02fa009c0c294a1173611ac00dc01b008708145b940318086118c16e8027002605f48e48aab120e242c0c2800700622e6c327846b171e06645c884352b0e006ca6882a916e619740cf8bb105ca46e2021c2dd004e004c0be91c91556061439592d9009201c4a688b7318c219740cf819713aa08b407986e72a1a2e32018c63f01d5008601385c7030a058c95a8eaf02e620b44198e0f258e219427880270b8e)))) (q (q (ReplayFast.packedGroup 6 0x19ac180869500aa00640d48045002608fc064896280a3046c00ac005002a014441f800704da24da028c051002b00140038019002a24dc33c82d6802b00140d4805903ea006400a866b06021ee40298cad0465016600c8007114e1c4a02ac1f700820a4437681c6809f001c7de9088808b0814002866b060900ee003910303b63f42016c00721e63f340ed90388023001c0468dd6800b00140208011060606aa008c0050022046c02d40118032004c491801101ba0012008c01f00b600ec008873d005a01040228019002e1a2c0d589270cb6259a022c011008a1cf400386850cae196401d8511252600b4a72896f2bae249a022c1a900221cf41c386a9007600b4102969b021100ee00f800505c2004439e803b2876197432d8205008a0b0462b40458352001c1288008800b013c41f80410356013c008802d00820064b4486a90312221c4848045000a0bda029c1f50089009e0208024802b410c009401180aa00b402c8011002a009c0298089057602a2013cb2b05762dc200ac007002a00b402c82e9002201748964011802200b402c82e900aa0104013821700d1009e58c8053004e059a008c01500220182022c113008a289a02cc059002a3e040038f9503b23db200ac07100ca005402a82a900b200b40038f9500de01cc04c82630662053a039c5931a7e3aec054406f852e164c6d0401580aa062401682a9002a0ba49ec806980d2022400d811902ba4bbc2e287cf25a220d402e87e526b20412034c05316563aec5a8406580aa062400a93d880bb164c1a080530151005602a818900b201040d5869515be0104a54832b1bc6005478686b480b7001c7dd4059860620fc0274055840a5284016925500aa016402d8c5118962b6c38f80f280b700b402c80a30012014c0ad93951b7a1cac72a4059820a032c054801b0b262a2a02ac1e5013208d405194a105fe3954010402da61200b402c807100aa016c00380ff0a9e155c02095dd199e413c4ea82f3059251040a6805d02a5016e00c807100aa03fc00380132bba036c02d8245227d016e00980070236510412282f080b300b402a8041035601041658a1d199d015639e8a1900265a241028169000e010418180250236015411d9537091a07040fc88ac80ab5a24003807100821cf450c811f023608141178033113a429418682492952197495381ef0d5a0f1c02c402d805a5284182402d80ca033c6b18163005a03fc02a805100964e541a58c3080ab033c032853519da4b14690846308ce08146af8c3100e64b244508d0a80a301040d5404d89a2136c293852b0a5e0c441854041808201340f98189058207fa020c041009f001c6e9404d800e01047dd4047855e2b7a020c11b003e06240f9804080870abc8dd4031a4aa0622014c01304d626c4162820b1256160200fc10b02d2046c72c86fd002600a40188845003e07ac47e92a7004a4f4a018c11b2d121e440038029040a50fc0188041800e22da018c01304d6047408d80132b9e07a47a6809700f235447168407071d00a6160810114321bec15286fd00524a9c3dc40298202286437d82a5040a371c271823300ed004616c93c6801300241c184970042006c0148031010a0814021816300822adc56880fb267e164c588801116a5010602180090706125c0188085000e008400d80a50b8a4fd43b687fd07960d7c0204043840a00241c1849701ea00a40038b4d0086010602083ba8087008456b85c7157a006c1af92d729421ff49858b6a805300c41028028806300241c18007092e262419383c4805300241c180f502d2008400d8085012e052c0148abd15522aec757846700e22b0a014c16900120e0c04b814b01ea001c24b8021005201341dd969b0086040416082a32d1200c41d98ff90cbe2cc2021c0850036010c0b194a1008d0136004838300830bec1838040808f2b7499f8b1a8087011c00d402982d200241c180970296021407a8007092e00842c98029009e2b5c5af804d00860eecb44830706462da4b368b34809f006c07d846715a90136004838306e605a40a580f5000e008456b8b5f00fa010e00d82a905820a7c58a4031850e1bfc72c40298042164c004808307050086004838306764c2401081fd092e006c141816300e2055c390846727f620b441788390f7621743e88939036a00c4894802902ad00c634882a905821b1c15980130c42189c07e836d13820a3410c82370cba0adc46240278562004a010c031004206d419d800926120e0c013801b02060a0c397800705be1f3c41a898903e201944e1825c80634c241418021036a1cbc19d818900120e0c00d808525fe0a54052932d00e20aec0ab4021a61200241c18021010a006c141816302060ddc04b8fdf02d2055c0a58721052a4fd48e58833096e07c412e82d313861cf41478064804300241c1847d000e01a419d400980120084013c07102ad008600d800900420a0c0b1833b011615c423585970f1e20bc05180a50ff20a744d382948043495400493ff051a0cec9ac81570b2e006c0458189067206d490a82bb0f9e1f243b8879f2772078c14a81ad0bb202e49ed82e68013002401080270062010c1b293090e4a165400d808b05322c9c5b5921519da377415d93e110264b443e587cf16be118c379880f0ee2501c13a889101820f6c1f581230cea10545ab404380e2) (q (ReplayFast.packedGroup 6 0x814006800305c2007400c80252542009c026809500220112011c00b040a004c006802b2086010c0038407004500ae001853503560104005820500260b840158037003a013404a96b506ba3a3a008d6b50075002e009800d00160044016d043003200ca008c013001a000c0c4801d003200940138038801700ac009800d000614d427b81ab008200fc003802d0086524400880230f02079c5a491e7048208e40d190e7001642d2021c00304823e02011c02d0472008c001853503560104a4887810e921e243b084f70f06212410e87870f6e00dc018800d048219ec07892f521ce438470485e1025a51b4124827e807f000c29a81ab008200340c48039855e2d246e782ab1b1a51ea01bc00d00060ccc976805e80670904895402d801a090411c90e48057004c0068324803b00344914011801a000c7af8345068e08f4877400d8022007c00e8011001a0164001802b0f2206ac02d80410d12100c7a6816923720fb4820402b80220814006805900060b8417181ab190e066c12b8403241208a490b80b306190046008801d880e0032008c00d00b21a2400180470355003601580390022004c0038041003a006400685510ab200dc08e84090ea6187444e402b801a007400980190006069c02d802d00563a6c3c48241006500ee7f28f4c803b00e40068003035601040cb80132376007201cc00d0006062472c968902d2528437d801f00720094a3491bb07ee095c9e2876680731e44003801300b600b401b814912e100de12282d680671f743b08f8128860d0c1f090a0803b0074303802d8482091488b402981be063c5e3400f8036063c55e400d801a069c00c800f002600d4001802905c20b8c019801f005a0024128826a805b000c00f8013006a52a401683330012094430392551e9a09148af402d802600d40018301295e09145f282f1086e3e647474029801a0064014921b16c900a600681a7005200b42ac855100e20b247e18152805b0bac0064029801e01ca006c00306ba0034a3482c1001a000c02181aa801b007400181ab062e003c00682931ada0b8413d400d800606ac0078197055e007c00683f9242e227200ec0130006062a007c00f003a486c00c8b64803b0154029400f800606ac34491bb2d6a0aba006c041000643ec7c28e8e8007004c00782410072001c0d281a92256000c3b2801f001a3a440c181d31b96226c37c400d802600a40078003003e06243b281a9034a090401c8239000e0ccc8b1801d00ca01bc7fd8f50800700a4009800f048206a489581a5007208e412280070666050433d803700760034016807128d246ec20283410006485ca548c370d3500ee01c800706663fa48ce8797222d00de0148333000e004c120800f007205040d481a504721a24006801d005b01bc3cb8fca803b06a4344916300c6482430996890dda0622007c029022a046c0338013005208e400381a50352003c004827700da036c20292a1006e060c01d802d007e226c00e9096806f004c11c8007066609ac01b94a9283a3d34808406d823e0b04a348f44801f004c0c48e91160e060c00780db0266097c0d081bd0e1a096497982c8801f037400740678052158434483ff0236458c15580170cd6004c11c8007034a10140318265007a1cf492a893305c25ad410283d3115e00c4004814d04d2019c01d82c1003a22b411881af2171019e0098239048200a4199833b006e2e945d685c724d6507201ec18905924bcc76a4037a1e23f349919092805301b40d282cb002608240338303006e00f4087807500e605c4076820516621bf4230802880eb4db41f6824b07fe46da036c1a5035201b2039c04f1d2101be00982410472437a036c3030412004c3448493237646ba032c8d324050186102803080bb00240c440318062062402e82c100c101760c4968900ba312c039806f00e9018600480612942019492a8c4c80cb01b403080652b9a01b43358005170901b602e807300e901962b082ab0ac20184b5a806d1829018603082cf0d26495400380770e3e01e42c982b500f601940af85cb0cd61cf40028561126627bcb5a8d8d22c61a2c310864711be223c442828f106a12842e2807d02d2315c696837727de30f203ecc352bf204da03dc07924aa01ec33580050ac25ad41a8407ba4aa01a46254079a4aa2e04032801304362dec2b096b504d22dd203bc2070676019433580050ac25ad40fd806d84d2004a030c06d00c2308a036c2a7184a4ffc0098c1f00da305c15c9587049a4d4460c8467183a066460d8435159101b60e7822b183e058c335873d00da2ddc0028593191e4fbc4f7808108d6307460c8377044501d60328c5080e7018403994a1184d01ce16e818880df01740328c2904f22b72034c277002501960328013019609dc00d40658026018411a8b830b2600140b184af000e5a3423584671872311c0cc85d7086630fcac540618312017600982770011016e6a8801280b3006417d80130322460a02ac561034e06a48bb8a1d01ce0c9c48040538cd61584002801900260eac33580051d5a2e7c1348ab280a309dc5f6404f80220622022c23922010056a958ab080230814002866b008a001c0288015002235f429d832c807700ec81e401180a200540228011000a19ec33c8407009d00560288005000e006400a82f10cf24c9200ac015000a) (ReplayFast.packedGroup 5 0x36c2001c00d000a018400480010016009c49996b5055633c467c8435125500069848017002a003403080a3002e00840ad800b000a001c0098001005e165c0f28023004e09a40014001801a00840058007008200040d58059004e007c0ce8251259a5302000c0210016010400981a904d2000400182d329520b12001c00d12665ad41408435051100061998003006e130c28d88470f1a06542458001005620441a68032802f0034030800b0b26003c0ad801101e24e5200ac01304ee0082002c00d0012002c03480048023001c011400b801a4954006800b00260184008816d04ee00f2008c00d0016005400895cd02fd005600685612d6a0a82008c00b02ee004c06f821b0035002e006800b00c200240ad80a30676005c00880150652006200ac00d00120074005c00d002a002400580130ac25ad4155826917590056006802500c2028c005833b12e200a400a4025801a0184005802d158e0092016c00d0e7a015a012c00d01460cec0128029865e52841664025801a52845f7400b801a002c03080250011002e0069689001a0184004800b004b005c008815b01460cec38f8019828e03c48e24017801a018419d8013004a0142008c00d00c20cec00981a504ee09ac5f694a91e9a0092007c0090019002e006800b0ac20b8c45f80172d6a045c00682e100c20024051800f007606aa007c33b0026012c1348ba7174610d4197400b801a0b8c19d871f001e1a2c563800a801f003403081a900320044051833b00d6003a013c66b0ac2001200cc00d0032158479a402581460cbc025818e803b01a45f6401586762f1c55e854717d90046014833a801f003c19d400d8026003402c80190352069c00885611d2200d4196801d0b26009a008c04f1d220034027801305b6015400a400d802600d40128073001a3a441968011004f01c445a9030804b004c01a86890556458c012800d004e0bb400a803f0023164c15e8010804f012415789d5143a184c01881e8804b013c3448013002a0abc50e82cb0049005600a94d104a900760168023004e00e439a801c807f00fc1398cda807f2cb41338b08807b079c02e403b83ce0252018c6ed0061000e00190208073000c82f4037800641fa019c00320b100b600190228057000c831402780063dca011c00321010076001908a8023000c827400d801a069400882ab22c600f2008c00d00c606940c483331d222b7c8d38115023601c408f82c911123b5497981b91f6615b47d0893517a207bc28f86dc801b06ac0208189032e00341558dce801b004c0c481ab1692065c1648b0705f22554344400ba0e2000e009800d004600b400980230016))) (q (ReplayFast.packedGroup 2 0x10d4003820b1266035a003c00d0016000402094a9002a0852001c00d00160004082801501a1000600692550026001c000801304d2003a000c00d0006002c00094a1029e054400ac0272d69000e00180098026001e13b800e80070034009800904d2003403080090016000400194a1008236f467f892b2952) (q (ReplayFast.packedGroup 1 0x240069255001a002c0008013003609a400180050022164ca508006801f0d640064007801a002c00080a9002a02aa002c00d0026000400d8269000a) (ReplayFast.packedGroup 0 0x8003000a002404c40058006000400780928007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34405 : (runProg 6 (evenMask 217) (s34405,get4 s34405 0) p34405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h40 h74 h78 h82 h84 h86 h88 h92 h104 h106 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u78 (R u74 Z492 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z498 74) 78) 106)
  have u66 := (R u106 (R u78 (R u74 Z503 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z504 74) 78) 106)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34405 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R (R Z7016 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z1171,Z4678,Z1171,Z1171⟩,⟨(R u106 Z2179 106),(R Z5423 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2921 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R (R Z7285 u82 82) u108 108),(R u65 Z239 65)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z4834,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5540 u90 90),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3108,Z6344,Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4118 u76 76),(R Z7624 u108 108),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1735,(R Z4985 u76 76),Z1735,Z1735⟩,⟨(R u49 Z2550 49),Z5659,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3251 127),(R (R Z6603 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4416 u90 90),(R Z7810 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,(R Z5323 u86 86),Z1918,Z1918⟩,⟨Z2750,Z5809,Z2750,Z2750⟩,⟨Z3488,(R (R Z6832 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R (R Z7183 u82 82) u108 108),(R u1 Z36 1)⟩,⟨Z1242,Z4720,Z1242,Z1242⟩,⟨Z2230,Z5451,Z2230,Z2230⟩,⟨Z2965,(R Z6184 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),(R Z3918 u90 90),Z7352,(R u15 Z305 15)⟩,⟨Z1495,Z4894,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5560 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3154 127),Z6438,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4280 u86 86),Z7706,(R u78 Z717 78)⟩,⟨Z1799,(R Z5004 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2621 113),Z5715,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z961,Z4470,(R Z7846 u108 108),Z961⟩,⟨(R Z1947 u40 40),(R Z5343 u86 86),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2778,Z5837,Z2778,Z2778⟩,⟨Z3531,(R Z6906 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z7225 u82 82),(R u65 Z127 65)⟩,⟨(R u28 Z1299 28),(R Z4747 u76 76),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2261,Z5494,Z2261,Z2261⟩,⟨(R u106 Z3005 106),(R Z6218 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4030,(R Z7439 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨(R u78 Z1529 78),(R (R Z4950 u76 76) u86 86),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5583 u90 90),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3197,Z6530,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z745 79),Z4326,(R (R Z7734 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1832,(R Z5025 u76 76),Z1832,Z1832⟩,⟨(R Z2670 u20 20),Z5753,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨(R u127 Z3299 127),Z6662,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z1070 u86 86),Z4524,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1974 u104 104),(R Z5373 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2808 63),(R Z5887 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3598,(R (R Z6939 u40 40) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z174,Z3827,(R (R (R Z7258 u40 40) u82 82) u104 104),Z174⟩,⟨(R Z1390 u92 92),Z4804,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,(R Z5521 u90 90),Z2347,Z2347⟩,⟨(R u127 Z3057 127),Z6288,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4078 u76 76),Z7579,(R u15 Z518 15)⟩,⟨(R u88 Z1646 88),(R (R Z4967 u76 76) u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2533 113),Z5614,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3224,Z6570,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z766 15),(R Z4384 u90 90),Z7764,(R u15 Z766 15)⟩,⟨Z1873,(R Z5048 u76 76),Z1873,Z1873⟩,⟨(R u84 Z2693 84),Z5783,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3357,(R (R Z6724 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z1099 u24 24),Z4574,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2099,(R Z5396 u86 86),Z2099,Z2099⟩,⟨Z2870,(R (R Z6003 u40 40) u104 104),Z2870,Z2870⟩,⟨Z3642,(R Z6987 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3701,(R (R Z7020 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4688,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5429 u90 90),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u49 Z2932 49),(R Z6084 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z259,Z3875,(R Z7291 u82 82),Z259⟩,⟨Z1456,Z4847,Z1456,Z1456⟩,⟨(R u106 Z2385 106),(R Z5546 u90 90),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6410,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4258 u86 86) u90 90),Z7689,(R u79 Z660 79)⟩,⟨(R u106 Z1752 106),(R Z4990 u76 76),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2570 113),Z5669,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3255 127),Z6616,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z887 u20 20),(R Z4420 u90 90),(R (R Z7822 u40 40) u104 104),(R Z887 u20 20)⟩,⟨Z1923,(R (R Z5328 u86 86) u90 90),Z1923,Z1923⟩,⟨Z2761,Z5813,Z2761,Z2761⟩,⟨Z3495,(R (R Z6849 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R Z7192 u82 82),(R u1 Z42 1)⟩,⟨Z1259,Z4732,Z1259,Z1259⟩,⟨(R Z2237 u108 108),Z5463,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2983,(R Z6196 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z328 79),(R Z3975 u76 76),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u79 Z328 79)⟩,⟨Z1500,(R (R Z4937 u76 76) u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5565 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3165 127),Z6448,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4294 u86 86),(R (R Z7714 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1812,(R Z5009 u76 76),Z1812,Z1812⟩,⟨(R u113 Z2632 113),Z5722,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3271 63),(R (R Z6642 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z4492,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1956,(R Z5349 u86 86),Z1956,Z1956⟩,⟨Z2787,Z5857,Z2787,Z2787⟩,⟨Z3542,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R (R Z7243 u82 82) u108 108),Z139⟩,⟨Z1341,(R Z4784 u86 86),Z1341,Z1341⟩,⟨(R Z2266 u42 42),Z5503,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6228 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4046,Z7451,(R u88 Z382 88)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z4954 u76 76),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z5589,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,Z6540,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z749 79),Z4346,Z7746,(R u79 Z749 79)⟩,⟨(R Z1843 u40 40),(R Z5030 u76 76),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2679,Z5760,Z2679,Z2679⟩,⟨Z3318,(R Z6678 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z1075,Z4536,Z1075,Z1075⟩,⟨(R Z1998 u40 40),(R Z5379 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2826 63),(R Z5962 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,Z6945,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3831,(R (R (R Z7265 u40 40) u82 82) u104 104),Z194⟩,⟨(R u28 Z1397 28),(R Z4815 u90 90),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2356,(R Z5527 u90 90),Z2356,Z2356⟩,⟨Z3068,Z6312,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R Z4088 u76 76),Z7587,(R u79 Z556 79)⟩,⟨Z1659,(R (R Z4971 u76 76) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z5623,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3228,(R (R Z6576 u40 40) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4400 u90 90),(R (R Z7779 u40 40) u104 104),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1893,(R Z5052 u76 76),Z1893,Z1893⟩,⟨(R u49 Z2706 49),Z5787,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3378,(R Z6754 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z1141,Z4579,Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R Z5411 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6018,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3651,Z6991,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R Z7029 u108 108),(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4698,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2197,Z5440,Z2197,Z2197⟩,⟨(R u113 Z2946 113),Z6094,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3879,Z7321,(R Z272 u14 14)⟩,⟨Z1478,Z4866,Z1478,Z1478⟩,⟨(R u78 Z2389 78),(R Z5550 u90 90),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u63 Z3127 63),Z6420,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4266 u86 86),Z7693,(R u78 Z705 78)⟩,⟨Z1770,(R Z4994 u76 76),Z1770,Z1770⟩,⟨(R Z2593 u82 82),Z5685,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3259 127),Z6626,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z939 u20 20),Z4438,(R (R (R Z7826 u40 40) u104 104) u108 108),(R Z939 u20 20)⟩,⟨Z1931,(R (R Z5334 u86 86) u90 90),Z1931,Z1931⟩,⟨Z2767,Z5824,Z2767,Z2767⟩,⟨Z3501,(R (R Z6865 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7198 u82 82),(R u1 Z91 1)⟩,⟨(R Z1283 u90 90),(R Z4738 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2247,Z5471,Z2247,Z2247⟩,⟨(R Z2989 u42 42),(R Z6204 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3996 u90 90),(R (R Z7382 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1505,(R (R Z4941 u76 76) u86 86),Z1505,Z1505⟩,⟨Z2467,(R Z5575 u90 90),Z2467,Z2467⟩,⟨Z3182,Z6504,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),(R Z4302 u86 86),(R Z7718 u108 108),(R u15 Z732 15)⟩,⟨Z1817,(R Z5015 u76 76),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z5739,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3291 127),(R (R Z6646 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1038,Z4502,Z1038,Z1038⟩,⟨Z1960,(R Z5362 u86 86),Z1960,Z1960⟩,⟨Z2796,Z5862,Z2796,Z2796⟩,⟨Z3557,(R Z6916 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z154,Z3810,(R Z7247 u82 82),Z154⟩,⟨Z1356,(R Z4789 u86 86),Z1356,Z1356⟩,⟨Z2318,Z5508,Z2318,Z2318⟩,⟨(R u63 Z3031 63),Z6256,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4060 u76 76) u86 86),(R (R Z7470 u40 40) u104 104),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4958 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z5599,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3212,(R (R Z6544 u40 40) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z753 79),Z4362,(R (R Z7751 u40 40) u104 104),(R u79 Z753 79)⟩,⟨Z1860,(R Z5034 u76 76),Z1860,Z1860⟩,⟨(R u84 Z2683 84),Z5774,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3325,Z6690,Z3325,Z3325⟩⟩,⟨⟨Z1084,Z4544,Z1084,Z1084⟩,⟨(R Z2024 u104 104),(R Z5384 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),Z5978,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,(R Z6966 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3843,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u1 Z213 1)⟩,⟨(R u28 Z1404 28),(R Z4820 u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z5531 u90 90),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3079,(R (R Z6322 u40 40) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u28 Z585 28),(R Z4105 u76 76),Z7594,(R u28 Z585 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4976 u76 76) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z5642,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),(R Z6584 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4408 u90 90),(R Z7790 u108 108),(R u79 Z794 79)⟩,⟨Z1899,(R Z5056 u76 76),Z1899,Z1899⟩,⟨(R u113 Z2731 113),Z5794,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3397,(R Z6761 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z1154 u24 24),Z4626,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,(R Z5415 u86 86),Z2121,Z2121⟩,⟨(R u88 Z2889 88),(R Z6036 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3665,Z6997,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,Z7036,(R u65 Z27 65)⟩,⟨Z1235,Z4712,Z1235,Z1235⟩,⟨Z2212,Z5445,Z2212,Z2212⟩,⟨(R u113 Z2955 113),(R Z6172 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3884,Z7343,(R u78 Z288 78)⟩,⟨Z1482,Z4879,Z1482,Z1482⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z5555 u90 90),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u63 Z3140 63),Z6428,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4274 u86 86),Z7697,(R u78 Z711 78)⟩,⟨Z1789,(R Z5000 u76 76),Z1789,Z1789⟩,⟨(R u49 Z2597 49),Z5708,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3263 127),(R (R Z6632 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u84 Z949 84),Z4458,(R (R Z7830 u40 40) u104 104),(R u84 Z949 84)⟩,⟨Z1941,(R (R Z5338 u86 86) u90 90),Z1941,Z1941⟩,⟨Z2774,Z5832,Z2774,Z2774⟩,⟨Z3521,(R Z6877 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z7217 u82 82),(R u65 Z116 65)⟩,⟨(R u28 Z1290 28),(R Z4742 u76 76),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2251,Z5479,Z2251,Z2251⟩,⟨(R u106 Z2994 106),(R Z6210 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4008,Z7421,(R u79 Z346 79)⟩,⟨Z1513,(R (R Z4946 u76 76) u86 86),Z1513,Z1513⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5579 u90 90),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3189,Z6512,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z741 15),(R Z4314 u90 90),Z7728,(R u15 Z741 15)⟩,⟨Z1822,(R Z5019 u76 76),Z1822,Z1822⟩,⟨Z2658,Z5748,Z2658,Z2658⟩,⟨(R u127 Z3295 127),(R (R Z6651 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1063,Z4516,Z1063,Z1063⟩,⟨Z1970,(R Z5367 u86 86),Z1970,Z1970⟩,⟨(R Z2803 u86 86),Z5869,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3586,Z6935,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3816,(R (R Z7252 u82 82) u108 108),(R Z165 u20 20)⟩,⟨Z1382,(R Z4797 u86 86),Z1382,Z1382⟩,⟨Z2342,(R Z5515 u90 90),Z2342,Z2342⟩,⟨(R u127 Z3049 127),(R (R Z6268 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4070 u76 76),(R Z7481 u108 108),(R Z429 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4963 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z5606,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3220,Z6558,Z3220,Z3220⟩⟩,⟨⟨Z758,(R Z4376 u90 90),(R Z7759 u108 108),Z758⟩,⟨(R Z1868 u108 108),(R Z5044 u76 76),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2689 84),Z5778,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3335,Z6710,Z3335,Z3335⟩⟩,⟨⟨Z1094,Z4552,Z1094,Z1094⟩,⟨Z2029,(R Z5388 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z5994,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,Z6983,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z227 65)⟩,⟨(R u28 Z1413 28),(R Z4824 u90 90),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2377,(R Z5536 u90 90),Z2377,Z2377⟩,⟨(R u28 Z3087 28),(R Z6330 u108 108),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4110 u76 76),(R (R Z7614 u40 40) u104 104),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4980 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z5649,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),Z6596,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4412 u90 90),(R (R Z7800 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,(R Z5316 u86 86),Z1906,Z1906⟩,⟨(R u113 Z2739 113),Z5805,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,Z6808,Z3460,Z3460⟩⟩,⟨⟨(R u88 Z1161 88),Z4642,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5419 u90 90),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R Z2906 u104 104),Z6064,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3672,(R (R Z7009 u40 40) u104 104),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R (R (R Z7017 u40 40) u104 104) u108 108),(R u1 Z4 1)⟩,⟨Z1181,Z4680,Z1181,Z1181⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5426 u90 90),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u49 Z2927 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z244,Z3868,(R (R Z7286 u82 82) u108 108),Z244⟩,⟨Z1447,Z4835,Z1447,Z1447⟩,⟨Z2382,(R Z5541 u90 90),Z2382,Z2382⟩,⟨(R Z3118 u108 108),Z6346,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4120 u76 76),(R Z7625 u108 108),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1736 u42 42),(R Z4987 u76 76),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2551 49),Z5661,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3252 127),(R (R Z6604 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z881,(R Z4417 u90 90),Z7813,Z881⟩,⟨Z1919,(R Z5325 u86 86),Z1919,Z1919⟩,⟨Z2753,Z5810,Z2753,Z2753⟩,⟨Z3489,(R Z6834 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3745,(R Z7186 u82 82),(R u1 Z38 1)⟩,⟨Z1247,Z4722,Z1247,Z1247⟩,⟨Z2231,Z5452,Z2231,Z2231⟩,⟨Z2966,(R Z6190 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z3930,(R (R Z7355 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1496,Z4899,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5561 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3162 127),Z6442,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4282 u86 86),Z7708,(R u78 Z721 78)⟩,⟨Z1800,(R Z5006 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2622 113),Z5716,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3268 63),(R (R Z6638 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z969,Z4472,Z7849,Z969⟩,⟨(R Z1948 u40 40),(R Z5346 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2779,Z5853,Z2779,Z2779⟩,⟨Z3536,(R Z6907 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7226 u82 82),(R u65 Z128 65)⟩,⟨(R u28 Z1301 28),(R Z4748 u76 76),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2262,Z5495,Z2262,Z2262⟩,⟨(R u106 Z3008 106),(R Z6220 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4034,Z7440,(R (R Z377 u24 24) u40 40)⟩,⟨Z1530,(R (R Z4951 u76 76) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2509 49),(R Z5584 u90 90),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,Z6532,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z746 79),Z4328,(R (R Z7741 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1833,(R Z5026 u76 76),Z1833,Z1833⟩,⟨(R Z2671 u20 20),Z5757,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨(R u127 Z3300 127),Z6668,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z1071 u86 86),Z4530,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1975,(R Z5374 u86 86),Z1975,Z1975⟩,⟨(R u63 Z2811 63),Z5951,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3602,(R Z6941 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3828,(R (R Z7260 u82 82) u108 108),(R u84 Z177 84)⟩,⟨(R Z1392 u92 92),Z4811,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,(R Z5522 u90 90),Z2348,Z2348⟩,⟨(R u127 Z3061 127),Z6292,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4080 u76 76),(R (R Z7581 u40 40) u104 104),(R u15 Z519 15)⟩,⟨(R u88 Z1647 88),(R (R Z4968 u76 76) u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2534 113),Z5615,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3225,Z6572,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z767 15),(R Z4386 u90 90),Z7766,(R u15 Z767 15)⟩,⟨Z1880,(R Z5049 u76 76),Z1880,Z1880⟩,⟨Z2694,Z5784,Z2694,Z2694⟩,⟨Z3359,(R Z6726 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z1100 u24 24),Z4576,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2102,(R Z5404 u86 86),Z2102,Z2102⟩,⟨(R Z2880 u40 40),(R (R Z6004 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3644,Z6988,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R (R Z7021 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u88 Z1216 88),Z4692,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2189,(R Z5430 u90 90),Z2189,Z2189⟩,⟨Z2935,Z6088,Z2935,Z2935⟩⟩,⟨⟨Z263,Z3876,(R Z7292 u82 82),Z263⟩,⟨Z1465,Z4855,Z1465,Z1465⟩,⟨(R u106 Z2386 106),(R Z5547 u90 90),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6412,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u78 (R u74 Z702 74) 78),(R (R Z4259 u86 86) u90 90),(R (R Z7690 u40 40) u104 104),(R u78 (R u74 Z702 74) 78)⟩,⟨(R u106 Z1755 106),(R Z4991 u76 76),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2572 113),Z5670,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),Z6618,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z888 u20 20),Z4422,(R (R (R Z7823 u40 40) u104 104) u108 108),(R Z888 u20 20)⟩,⟨Z1924,(R (R Z5329 u86 86) u90 90),Z1924,Z1924⟩,⟨Z2763,Z5814,Z2763,Z2763⟩,⟨Z3496,(R (R Z6856 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7193 u82 82),(R u1 Z45 1)⟩,⟨Z1260,(R (R Z4735 u76 76) u86 86),Z1260,Z1260⟩,⟨(R Z2238 u108 108),Z5464,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2986 u42 42),(R Z6198 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3976 u76 76),(R (R Z7379 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1501,(R (R (R Z4938 u76 76) u86 86) u90 90),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5572 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3166 127),Z6494,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4296 u86 86),(R (R Z7715 u40 40) u104 104),(R u15 Z729 15)⟩,⟨Z1813,(R Z5010 u76 76),Z1813,Z1813⟩,⟨(R u113 Z2633 113),Z5723,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3272 63),(R (R Z6643 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4494,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1957,(R Z5350 u86 86),Z1957,Z1957⟩,⟨Z2790,Z5858,Z2790,Z2790⟩,⟨Z3543,(R (R Z6912 u82 82) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3797,(R Z7244 u82 82),Z141⟩,⟨(R u28 Z1343 28),(R (R Z4785 u86 86) u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2300,Z5504,Z2300,Z2300⟩,⟨(R u63 Z3024 63),(R Z6230 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4057 u76 76) u86 86),Z7459,(R u88 Z385 88)⟩,⟨Z1553,(R Z4955 u76 76),Z1553,Z1553⟩,⟨(R u49 Z2515 49),Z5592,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,(R (R Z6541 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),Z4348,(R (R Z7748 u40 40) u104 104),(R u79 Z750 79)⟩,⟨Z1847,(R Z5031 u76 76),Z1847,Z1847⟩,⟨(R u84 Z2680 84),Z5765,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3320,(R Z6684 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z1081,Z4538,Z1081,Z1081⟩,⟨(R Z2001 u40 40),(R Z5380 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),(R Z5964 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,Z6960,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3832,(R (R Z7267 u82 82) u108 108),(R u1 Z200 1)⟩,⟨(R u28 Z1398 28),(R Z4816 u90 90),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2362,(R Z5528 u90 90),Z2362,Z2362⟩,⟨Z3071,Z6314,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R Z4090 u76 76),Z7588,(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4973 u76 76) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z5624,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3229,Z6578,Z3229,Z3229⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4402 u90 90),(R (R Z7780 u40 40) u104 104),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1894,(R Z5053 u76 76),Z1894,Z1894⟩,⟨(R u49 Z2707 49),Z5788,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3380,(R Z6755 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z1142,Z4580,Z1142,Z1142⟩,⟨(R u106 Z2110 106),(R Z5412 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6022,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3652,Z6993,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7032,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4702,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2198,Z5441,Z2198,Z2198⟩,⟨(R u113 Z2947 113),Z6096,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3880,Z7322,(R u78 Z275 78)⟩,⟨Z1479,Z4867,Z1479,Z1479⟩,⟨(R u78 Z2390 78),(R Z5551 u90 90),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u63 Z3128 63),(R (R Z6422 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u78 (R u74 Z708 74) 78),(R Z4268 u86 86),Z7694,(R u78 (R u74 Z708 74) 78)⟩,⟨Z1782,(R Z4997 u76 76),Z1782,Z1782⟩,⟨Z2594,Z5693,Z2594,Z2594⟩,⟨(R u127 Z3260 127),Z6628,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z940 u20 20),Z4446,(R (R Z7827 u40 40) u104 104),(R Z940 u20 20)⟩,⟨Z1932,(R (R Z5335 u86 86) u90 90),Z1932,Z1932⟩,⟨Z2768,Z5826,Z2768,Z2768⟩,⟨Z3505,(R (R Z6866 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7199 u82 82),(R u1 Z92 1)⟩,⟨(R (R Z1285 u73 73) u90 90),(R Z4739 u76 76),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2248,Z5472,Z2248,Z2248⟩,⟨(R Z2990 u42 42),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3998,(R Z7389 u108 108),(R u79 Z341 79)⟩,⟨Z1507,(R (R Z4942 u76 76) u86 86),Z1507,Z1507⟩,⟨(R Z2475 u40 40),(R Z5576 u90 90),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3183,(R (R Z6506 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z734 15),(R Z4306 u86 86),(R Z7724 u108 108),(R u15 Z734 15)⟩,⟨Z1818,(R Z5016 u76 76),Z1818,Z1818⟩,⟨Z2645,Z5741,Z2645,Z2645⟩,⟨(R u127 Z3292 127),(R (R Z6647 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1046,Z4506,Z1046,Z1046⟩,⟨Z1967,(R Z5363 u86 86),Z1967,Z1967⟩,⟨Z2800,Z5863,Z2800,Z2800⟩,⟨Z3581,Z6917,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z159,Z3811,(R Z7248 u82 82),Z159⟩,⟨Z1357,(R Z4791 u86 86),Z1357,Z1357⟩,⟨Z2319,(R Z5510 u90 90),Z2319,Z2319⟩,⟨(R u63 Z3037 63),Z6264,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4062 u76 76),(R (R Z7471 u40 40) u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4960 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z5600,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,Z6548,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z754 79),Z4366,(R (R Z7752 u40 40) u104 104),(R u79 Z754 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5035 u76 76),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u84 Z2686 84),Z5775,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3326,Z6696,Z3326,Z3326⟩⟩,⟨⟨Z1085,Z4546,Z1085,Z1085⟩,⟨(R Z2025 u104 104),(R Z5385 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),Z5980,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,Z6968,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z221 65)⟩,⟨(R u28 Z1406 28),(R Z4821 u90 90),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z5532 u90 90),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨(R u28 Z3084 28),(R (R Z6323 u40 40) u104 104),(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R Z587 u10 10),(R Z4106 u76 76),Z7595,(R Z587 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4977 u76 76) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z5645,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),Z6588,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z811,(R Z4409 u90 90),Z7792,Z811⟩,⟨Z1900,(R (R Z5313 u86 86) u90 90),Z1900,Z1900⟩,⟨(R u113 Z2732 113),Z5795,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3399,(R Z6762 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u88 Z1156 88),Z4630,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2135 u73 73),(R Z5416 u86 86),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u88 Z2892 88),Z6040,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3666,Z6999,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7173 u82 82),(R u65 Z29 65)⟩,⟨Z1236,Z4714,Z1236,Z1236⟩,⟨Z2214,Z5448,Z2214,Z2214⟩,⟨(R u113 Z2956 113),(R Z6174 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z3885,Z7344,(R (R Z296 u66 66) u86 86)⟩,⟨Z1490,Z4881,Z1490,Z1490⟩,⟨(R u78 Z2394 78),(R Z5556 u90 90),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u127 Z3151 127),(R Z6430 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u78 (R u74 Z714 74) 78),(R Z4275 u86 86),(R (R Z7698 u40 40) u104 104),(R u78 (R u74 Z714 74) 78)⟩,⟨Z1796,(R Z5001 u76 76),Z1796,Z1796⟩,⟨(R u49 Z2598 49),Z5711,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3264,(R (R (R Z6633 u40 40) u104 104) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u84 Z951 84),Z4462,(R (R Z7831 u40 40) u104 104),(R u84 Z951 84)⟩,⟨Z1942,(R (R Z5339 u86 86) u90 90),Z1942,Z1942⟩,⟨Z2775,Z5833,Z2775,Z2775⟩,⟨Z3524,(R Z6901 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z117 65)⟩,⟨(R u28 Z1292 28),(R Z4743 u76 76),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2252,Z5480,Z2252,Z2252⟩,⟨(R u106 Z2997 106),(R Z6212 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z349,Z4012,Z7422,Z349⟩,⟨Z1515,(R (R Z4947 u76 76) u86 86),Z1515,Z1515⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5580 u90 90),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3194,Z6520,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z742 79),(R Z4316 u90 90),Z7730,(R u79 Z742 79)⟩,⟨Z1826,(R Z5020 u76 76),Z1826,Z1826⟩,⟨Z2664,Z5749,Z2664,Z2664⟩,⟨(R u127 Z3296 127),(R (R Z6652 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1064,Z4518,Z1064,Z1064⟩,⟨(R Z1971 u104 104),(R Z5370 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2804 u86 86),Z5870,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3589,Z6936,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3817,(R Z7253 u82 82),(R Z166 u20 20)⟩,⟨Z1387,(R Z4798 u86 86),Z1387,Z1387⟩,⟨Z2343,(R Z5517 u90 90),Z2343,Z2343⟩,⟨(R u127 Z3050 127),Z6272,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,(R Z4072 u76 76),Z7484,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4964 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z5607,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3221,Z6564,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z763 15),(R Z4378 u90 90),(R Z7760 u108 108),(R u15 Z763 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5045 u76 76),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2690,Z5779,Z2690,Z2690⟩,⟨Z3341,Z6712,Z3341,Z3341⟩⟩,⟨⟨Z1095,Z4554,Z1095,Z1095⟩,⟨Z2083,(R Z5389 u86 86),Z2083,Z2083⟩,⟨Z2855,Z5996,Z2855,Z2855⟩,⟨Z3637,Z6984,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3855,(R (R Z7278 u82 82) u108 108),(R u65 Z232 65)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z4825 u90 90),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R u78 Z2378 78),(R Z5537 u90 90),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u28 Z3091 28),(R Z6332 u108 108),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4112 u76 76),(R (R Z7615 u40 40) u104 104),(R u15 Z633 15)⟩,⟨Z1712,(R Z4981 u76 76),Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z5650,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),Z6598,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4413 u90 90),(R (R Z7801 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z5317 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z5806,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3464,Z6809,Z3464,Z3464⟩⟩,⟨⟨(R u88 Z1162 88),Z4646,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2170 106),(R Z5420 u90 90),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2912,Z6066,Z2912,Z2912⟩,⟨Z3677,(R Z7011 u108 108),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R (R Z7018 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4682,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5427 u90 90),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u49 Z2929 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z247,Z3873,(R Z7288 u82 82),Z247⟩,⟨Z1452,Z4836,Z1452,Z1452⟩,⟨(R u78 Z2383 78),(R Z5542 u90 90),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3119 u92 92),Z6406,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4254 u86 86),Z7630,(R u79 Z658 79)⟩,⟨(R Z1737 u42 42),(R Z4988 u76 76),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2568 113),Z5662,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),Z6608,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4418 u90 90),(R (R (R Z7818 u40 40) u104 104) u108 108),(R Z885 u20 20)⟩,⟨Z1920,(R Z5326 u86 86),Z1920,Z1920⟩,⟨Z2755,Z5811,Z2755,Z2755⟩,⟨Z3491,Z6839,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R Z7189 u82 82),(R u1 Z39 1)⟩,⟨Z1254,Z4726,Z1254,Z1254⟩,⟨Z2235,Z5453,Z2235,Z2235⟩,⟨Z2972,(R Z6192 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z309 15),(R Z3973 u76 76),(R Z7357 u108 108),(R u15 Z309 15)⟩,⟨Z1497,Z4901,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3163 127),Z6444,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4290 u86 86),(R (R Z7712 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1809,(R Z5007 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2623 113),Z5720,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3269 63),(R (R Z6639 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z4478,Z7851,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1950 u40 40),(R Z5347 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2781,Z5855,Z2781,Z2781⟩,⟨Z3538,(R Z6908 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7238 u82 82),(R u65 Z129 65)⟩,⟨(R u28 Z1303 28),(R Z4749 u76 76),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R Z2263 u42 42),Z5497,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3013 u90 90),(R Z6222 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4038,Z7442,(R (R Z378 u24 24) u40 40)⟩,⟨(R u78 Z1536 78),(R (R Z4952 u76 76) u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u49 Z2510 49),(R Z5585 u90 90),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3199,Z6534,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z747 79),Z4332,(R Z7743 u108 108),(R u79 Z747 79)⟩,⟨Z1834,(R Z5027 u76 76),Z1834,Z1834⟩,⟨(R Z2672 u20 20),Z5758,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3316,Z6672,Z3316,Z3316⟩⟩,⟨⟨(R Z1072 u86 86),Z4532,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1976 u104 104),(R Z5376 u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2814 63),Z5954,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,Z6942,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3829,(R Z7262 u82 82),(R u84 Z186 84)⟩,⟨Z1393,(R Z4813 u90 90),Z1393,Z1393⟩,⟨Z2350,(R Z5523 u90 90),Z2350,Z2350⟩,⟨(R u127 Z3062 127),Z6298,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4084 u76 76),(R Z7583 u108 108),(R u15 Z524 15)⟩,⟨(R u88 Z1652 88),(R (R Z4969 u76 76) u90 90),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2535 113),Z5621,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3226,(R (R Z6574 u40 40) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z768 15),(R Z4388 u90 90),(R (R Z7769 u40 40) u104 104),(R u15 Z768 15)⟩,⟨Z1885,(R Z5050 u76 76),Z1885,Z1885⟩,⟨Z2700,Z5785,Z2700,Z2700⟩,⟨Z3372,Z6729,Z3372,Z3372⟩⟩,⟨⟨(R Z1102 u24 24),Z4577,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5406 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2881 u24 24),Z6008,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3645,Z6989,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R Z7027 u108 108),(R u1 Z9 1)⟩,⟨(R u88 Z1217 88),Z4694,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2191,Z5432,Z2191,Z2191⟩,⟨(R u113 Z2940 113),Z6090,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3877,Z7296,(R Z269 u14 14)⟩,⟨Z1470,Z4857,Z1470,Z1470⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z5548 u90 90),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6414,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u78 (R u74 Z703 74) 78),(R (R Z4260 u86 86) u90 90),Z7691,(R u78 (R u74 Z703 74) 78)⟩,⟨(R Z1761 u66 66),(R Z4992 u76 76),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2573 113),Z5676,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),Z6622,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z889,Z4426,(R (R (R Z7824 u40 40) u104 104) u108 108),Z889⟩,⟨Z1929,(R (R Z5330 u86 86) u90 90),Z1929,Z1929⟩,⟨Z2764,Z5815,Z2764,Z2764⟩,⟨Z3498,(R (R Z6863 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R (R Z7195 u40 40) u82 82) u104 104),Z88⟩,⟨Z1274,(R Z4736 u76 76),Z1274,Z1274⟩,⟨(R Z2240 u108 108),Z5465,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2987,(R Z6200 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z334 79),(R Z3986 u86 86),(R (R Z7380 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1502,(R (R Z4939 u76 76) u86 86),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3175,Z6498,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),(R Z4298 u86 86),(R (R Z7716 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z1814,(R Z5011 u76 76),Z1814,Z1814⟩,⟨(R u113 Z2634 113),Z5724,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3273 63),(R (R Z6644 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z1023,Z4498,Z1023,Z1023⟩,⟨Z1958,(R Z5351 u86 86),Z1958,Z1958⟩,⟨Z2791,Z5859,Z2791,Z2791⟩,⟨Z3553,(R Z6913 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3799,(R Z7245 u82 82),Z146⟩,⟨(R u28 Z1350 28),(R Z4786 u86 86),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2303,Z5505,Z2303,Z2303⟩,⟨(R u63 Z3025 63),(R Z6232 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4058 u76 76) u86 86),(R (R Z7461 u40 40) u104 104),(R u88 Z391 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4956 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z5594,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,(R (R Z6542 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z751 79),Z4356,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 Z751 79)⟩,⟨Z1848,(R Z5032 u76 76),Z1848,Z1848⟩,⟨Z2681,Z5766,Z2681,Z2681⟩,⟨Z3322,(R Z6686 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z1082,Z4540,Z1082,Z1082⟩,⟨(R Z2002 u40 40),(R Z5381 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z5968,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3617,Z6961,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3837,(R Z7268 u82 82),(R u1 Z201 1)⟩,⟨(R u28 Z1400 28),(R Z4817 u90 90),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2369 u42 42),(R Z5529 u90 90),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3074,Z6316,Z3074,Z3074⟩⟩,⟨⟨(R (R Z562 u73 73) u76 76),(R Z4098 u76 76),(R (R Z7590 u40 40) u104 104),(R (R Z562 u73 73) u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4974 u76 76) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z5630,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3234 63),Z6580,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4404 u90 90),(R (R Z7781 u40 40) u104 104),(R u79 Z792 79)⟩,⟨Z1896,(R Z5054 u76 76),Z1896,Z1896⟩,⟨(R u49 Z2719 49),Z5791,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3392,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z1150 u24 24),Z4590,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2112 106),(R Z5413 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6026,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3661,(R (R Z6994 u40 40) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,Z7034,(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4704,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2210,Z5442,Z2210,Z2210⟩,⟨(R u113 Z2952 113),Z6098,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z277,Z3881,(R (R Z7325 u40 40) u104 104),Z277⟩,⟨Z1480,Z4874,Z1480,Z1480⟩,⟨(R u106 Z2391 106),(R Z5553 u90 90),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3136 63),(R (R Z6423 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u78 (R u74 Z709 74) 78),(R Z4270 u86 86),Z7695,(R u78 (R u74 Z709 74) 78)⟩,⟨Z1787,(R Z4998 u76 76),Z1787,Z1787⟩,⟨(R u49 Z2595 49),Z5698,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3261 127),(R (R Z6630 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z941 u20 20),Z4454,(R (R Z7828 u40 40) u104 104),(R Z941 u20 20)⟩,⟨Z1933,(R (R Z5336 u86 86) u90 90),Z1933,Z1933⟩,⟨Z2769,Z5828,Z2769,Z2769⟩,⟨Z3506,(R (R Z6867 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7201 u82 82),(R u1 Z104 1)⟩,⟨(R (R Z1286 u73 73) u90 90),(R Z4740 u76 76),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2249,Z5475,Z2249,Z2249⟩,⟨(R Z2991 u42 42),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,Z7412,(R u79 Z343 79)⟩,⟨Z1509,(R (R Z4943 u76 76) u86 86),Z1509,Z1509⟩,⟨(R Z2478 u40 40),(R Z5577 u90 90),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3185,(R (R Z6507 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z735 15),(R Z4308 u86 86),(R Z7725 u108 108),(R u15 Z735 15)⟩,⟨Z1820,(R Z5017 u76 76),Z1820,Z1820⟩,⟨Z2647,Z5746,Z2647,Z2647⟩,⟨(R u127 Z3293 127),(R (R Z6648 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z1048,Z4510,Z1048,Z1048⟩,⟨Z1968,(R Z5364 u86 86),Z1968,Z1968⟩,⟨(R Z2801 u86 86),Z5864,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3582,(R (R Z6925 u40 40) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3813,(R Z7249 u82 82),(R Z162 u20 20)⟩,⟨Z1361,(R Z4795 u86 86),Z1361,Z1361⟩,⟨Z2326,(R Z5511 u90 90),Z2326,Z2326⟩,⟨Z3042,(R (R Z6266 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z424 1),(R Z4064 u76 76),(R (R Z7472 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4961 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z5604,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3216,(R Z6552 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z755 79),(R Z4372 u90 90),(R (R Z7753 u40 40) u104 104),(R u79 Z755 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5042 u76 76),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2687,Z5776,Z2687,Z2687⟩,⟨Z3327,Z6702,Z3327,Z3327⟩⟩,⟨⟨Z1086,Z4548,Z1086,Z1086⟩,⟨(R Z2027 u104 104),(R Z5386 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),Z5990,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,Z6970,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3848,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨(R u28 Z1407 28),(R Z4822 u90 90),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u106 Z2375 106),(R Z5533 u90 90),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3085,(R (R Z6324 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z618,(R Z4107 u76 76),Z7602,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4978 u76 76) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z5647,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3241 63),Z6590,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4410 u90 90),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1901,(R Z5314 u86 86),Z1901,Z1901⟩,⟨(R u113 Z2733 113),Z5802,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3410,(R (R Z6786 u40 40) u104 104),Z3410,Z3410⟩⟩,⟨⟨(R u88 Z1158 88),Z4634,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2167 106),(R Z5417 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u88 Z2898 88),Z6044,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3668,(R (R Z7002 u40 40) u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7177 u82 82),(R u65 Z30 65)⟩,⟨Z1239,Z4716,Z1239,Z1239⟩,⟨Z2215,Z5449,Z2215,Z2215⟩,⟨(R u113 Z2958 113),(R Z6176 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z3886,(R (R Z7346 u40 40) u104 104),Z300⟩,⟨Z1491,Z4890,Z1491,Z1491⟩,⟨Z2401,(R Z5557 u90 90),Z2401,Z2401⟩,⟨(R u127 Z3152 127),(R Z6432 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u78 (R u74 Z715 74) 78),(R Z4276 u86 86),Z7702,(R u78 (R u74 Z715 74) 78)⟩,⟨Z1797,(R Z5002 u76 76),Z1797,Z1797⟩,⟨(R u49 Z2609 49),Z5713,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u84 Z952 84),Z4464,(R (R Z7832 u40 40) u104 104),(R u84 Z952 84)⟩,⟨Z1943,(R Z5341 u86 86),Z1943,Z1943⟩,⟨Z2776,Z5834,Z2776,Z2776⟩,⟨Z3525,(R Z6902 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R (R Z7222 u82 82) u108 108),(R u65 Z118 65)⟩,⟨Z1293,(R Z4745 u76 76),Z1293,Z1293⟩,⟨Z2259,Z5483,Z2259,Z2259⟩,⟨Z3002,(R (R Z6214 u82 82) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z353,Z4018,Z7434,Z353⟩,⟨Z1518,(R (R Z4948 u76 76) u86 86),Z1518,Z1518⟩,⟨(R Z2503 u108 108),(R Z5581 u90 90),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3195,Z6526,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z743 79),Z4318,Z7731,(R u79 Z743 79)⟩,⟨Z1827,(R Z5023 u76 76),Z1827,Z1827⟩,⟨Z2668,Z5750,Z2668,Z2668⟩,⟨(R u127 Z3297 127),(R Z6656 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1065,Z4520,Z1065,Z1065⟩,⟨(R Z1972 u104 104),(R Z5371 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2805 u86 86),Z5871,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3591,Z6937,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3823,(R Z7254 u82 82),(R Z167 u20 20)⟩,⟨(R Z1388 u92 92),(R Z4799 u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,(R Z5518 u90 90),Z2344,Z2344⟩,⟨(R u127 Z3051 127),(R Z6276 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4074 u76 76),Z7486,(R u15 Z513 15)⟩,⟨Z1606,(R Z4965 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z5611,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3222,Z6566,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z764 15),(R Z4380 u90 90),(R Z7761 u108 108),(R u15 Z764 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5046 u76 76),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u84 Z2691 84),Z5780,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3351,(R Z6714 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z1096,Z4558,Z1096,Z1096⟩,⟨Z2095,(R Z5393 u86 86),Z2095,Z2095⟩,⟨Z2859,Z5998,Z2859,Z2859⟩,⟨Z3639,(R (R Z6985 u40 40) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3860,(R (R Z7283 u82 82) u108 108),(R u65 Z237 65)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z4827,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u106 Z2379 106),(R Z5538 u90 90),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3092,Z6336,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z634 15),(R Z4114 u76 76),(R (R Z7616 u40 40) u104 104),(R u15 Z634 15)⟩,⟨(R Z1733 u42 42),(R Z4982 u76 76),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2548 49),Z5651,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3249 127),Z6600,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4414 u90 90),(R (R Z7802 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,(R Z5318 u86 86),Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z5807,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,(R (R Z6811 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u88 Z1165 88),Z4674,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5421 u90 90),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u49 Z2914 49),Z6068,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3680,Z7012,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,(R (R Z7019 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4686,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5428 u90 90),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u49 Z2930 49),Z6080,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z250,Z3874,(R Z7290 u82 82),Z250⟩,⟨Z1455,Z4837,Z1455,Z1455⟩,⟨(R u78 Z2384 78),(R Z5545 u90 90),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6408,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4257 u86 86) u90 90),Z7688,(R u79 Z659 79)⟩,⟨(R u106 Z1749 106),(R Z4989 u76 76),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2569 113),Z5668,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),(R Z6612 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4419 u90 90),(R (R Z7819 u40 40) u104 104),(R Z886 u20 20)⟩,⟨Z1922,(R (R Z5327 u86 86) u90 90),Z1922,Z1922⟩,⟨Z2757,Z5812,Z2757,Z2757⟩,⟨Z3493,(R (R Z6841 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R Z7191 u82 82),(R u1 Z41 1)⟩,⟨Z1257,Z4730,Z1257,Z1257⟩,⟨(R Z2236 u108 108),Z5462,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2978,(R Z6194 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),(R Z3974 u76 76),(R Z7365 u108 108),(R u15 Z320 15)⟩,⟨Z1499,Z4903,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5564 u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3164 127),Z6446,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4292 u86 86),(R (R (R Z7713 u40 40) u104 104) u108 108),(R u15 Z727 15)⟩,⟨Z1810,(R Z5008 u76 76),Z1810,Z1810⟩,⟨(R u113 Z2624 113),Z5721,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3270 63),(R (R Z6640 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z4482,Z7852,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1955,(R Z5348 u86 86),Z1955,Z1955⟩,⟨Z2782,Z5856,Z2782,Z2782⟩,⟨Z3540,(R Z6909 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u65 Z130 65)⟩,⟨Z1306,(R Z4750 u76 76),Z1306,Z1306⟩,⟨(R Z2264 u42 42),Z5501,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3018,(R Z6226 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4042,(R (R Z7446 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R u78 Z1542 78),(R Z4953 u76 76),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u49 Z2511 49),(R Z5586 u90 90),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3200,Z6536,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z748 79),Z4338,Z7744,(R u79 Z748 79)⟩,⟨Z1838,(R Z5028 u76 76),Z1838,Z1838⟩,⟨(R Z2673 u20 20),Z5759,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3317,(R Z6676 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z1074 u86 86),Z4534,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1977,(R Z5378 u86 86),Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z5956,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,Z6943,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3830,(R Z7263 u82 82),(R (R Z189 u66 66) u76 76)⟩,⟨(R u28 Z1395 28),(R Z4814 u90 90),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2351,(R Z5524 u90 90),Z2351,Z2351⟩,⟨(R u127 Z3063 127),Z6300,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4086 u76 76),Z7586,(R u79 Z555 79)⟩,⟨(R Z1655 u92 92),(R (R Z4970 u76 76) u90 90),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2536 113),Z5622,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3227,(R (R Z6575 u40 40) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4392 u90 90),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1886,(R Z5051 u76 76),Z1886,Z1886⟩,⟨(R u49 Z2705 49),Z5786,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3375,(R Z6749 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z1129,Z4578,Z1129,Z1129⟩,⟨(R Z2107 u42 42),(R Z5410 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6012 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3649,Z6990,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7028 u108 108),(R u1 Z12 1)⟩,⟨(R u88 Z1218 88),Z4696,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2192,Z5439,Z2192,Z2192⟩,⟨(R u113 Z2943 113),Z6092,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z270,Z3878,Z7305,Z270⟩,⟨Z1471,Z4865,Z1471,Z1471⟩,⟨Z2388,(R Z5549 u90 90),Z2388,Z2388⟩,⟨Z3124,Z6416,Z3124,Z3124⟩⟩,⟨⟨(R u78 (R u74 Z704 74) 78),(R Z4262 u86 86),(R Z7692 u108 108),(R u78 (R u74 Z704 74) 78)⟩,⟨Z1765,(R Z4993 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z5679,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3258 127),Z6624,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z917,Z4428,(R (R (R Z7825 u40 40) u104 104) u108 108),Z917⟩,⟨Z1930,(R (R Z5331 u86 86) u90 90),Z1930,Z1930⟩,⟨Z2766,Z5816,Z2766,Z2766⟩,⟨Z3500,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7197 u82 82) u108 108),(R u1 Z89 1)⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z4737 u76 76) u90 90),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2241,Z5470,Z2241,Z2241⟩,⟨(R Z2988 u42 42),(R Z6202 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3994 u90 90),(R (R Z7381 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1504,(R (R Z4940 u76 76) u86 86),Z1504,Z1504⟩,⟨Z2454,(R Z5574 u90 90),Z2454,Z2454⟩,⟨Z3177,Z6500,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R Z4300 u86 86),(R (R Z7717 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1815,(R Z5012 u76 76),Z1815,Z1815⟩,⟨(R u113 Z2635 113),Z5730,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3274 63),(R (R Z6645 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z1025,Z4500,Z1025,Z1025⟩,⟨Z1959,(R Z5352 u86 86),Z1959,Z1959⟩,⟨Z2793,Z5860,Z2793,Z2793⟩,⟨Z3555,(R Z6914 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z152,Z3800,(R Z7246 u82 82),Z152⟩,⟨Z1355,(R Z4788 u86 86),Z1355,Z1355⟩,⟨Z2304,Z5506,Z2304,Z2304⟩,⟨(R u63 Z3030 63),Z6244,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4059 u76 76) u86 86),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4957 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z5598,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3210,(R (R Z6543 u40 40) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z752 79),Z4358,(R (R Z7750 u40 40) u104 104),(R u79 Z752 79)⟩,⟨Z1854,(R Z5033 u76 76),Z1854,Z1854⟩,⟨(R u84 Z2682 84),Z5767,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3324,(R Z6688 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z1083,Z4542,Z1083,Z1083⟩,⟨Z2015,(R Z5382 u86 86),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z5970,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3618,(R (R Z6964 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3842,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z211 1)⟩,⟨(R u28 Z1401 28),(R Z4818 u90 90),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z5530 u90 90),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u28 Z3075 28),Z6320,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨Z574,(R Z4100 u76 76),(R Z7592 u108 108),Z574⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4975 u76 76) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z5640,Z2541,Z2541⟩,⟨(R u63 Z3235 63),(R Z6582 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4406 u90 90),(R Z7788 u108 108),(R u79 Z793 79)⟩,⟨Z1897,(R Z5055 u76 76),Z1897,Z1897⟩,⟨(R u113 Z2727 113),Z5792,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3395,(R (R Z6759 u82 82) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z1153 u24 24),Z4608,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5414 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2886,Z6028,Z2886,Z2886⟩,⟨Z3663,(R Z6996 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,Z7035,(R u65 Z26 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4710,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2211,Z5443,Z2211,Z2211⟩,⟨(R u113 Z2953 113),Z6100,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3882,Z7330,(R u78 Z282 78)⟩,⟨Z1481,Z4878,Z1481,Z1481⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z5554 u90 90),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u63 Z3137 63),(R (R Z6424 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u78 (R u74 Z710 74) 78),(R Z4272 u86 86),Z7696,(R u78 (R u74 Z710 74) 78)⟩,⟨Z1788,(R Z4999 u76 76),Z1788,Z1788⟩,⟨(R u49 Z2596 49),Z5700,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3262 127),(R (R Z6631 u40 40) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u84 Z948 84),Z4456,(R (R Z7829 u40 40) u104 104),(R u84 Z948 84)⟩,⟨Z1934,(R (R Z5337 u86 86) u90 90),Z1934,Z1934⟩,⟨Z2773,Z5829,Z2773,Z2773⟩,⟨Z3517,(R (R Z6868 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7216 u82 82),(R u65 Z115 65)⟩,⟨(R u28 Z1289 28),(R Z4741 u76 76),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2250,Z5477,Z2250,Z2250⟩,⟨Z2992,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),Z4006,(R (R Z7416 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1511,(R (R Z4944 u76 76) u86 86),Z1511,Z1511⟩,⟨(R Z2479 u40 40),(R Z5578 u90 90),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3188,(R (R Z6508 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z739 15),(R Z4310 u86 86),(R Z7726 u108 108),(R u15 Z739 15)⟩,⟨Z1821,(R Z5018 u76 76),Z1821,Z1821⟩,⟨Z2652,Z5747,Z2652,Z2652⟩,⟨(R u127 Z3294 127),(R (R Z6650 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z1049,Z4514,Z1049,Z1049⟩,⟨Z1969,(R Z5365 u86 86),Z1969,Z1969⟩,⟨(R Z2802 u86 86),Z5868,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3585,Z6930,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3814,(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z164 u20 20)⟩,⟨Z1381,(R Z4796 u86 86),Z1381,Z1381⟩,⟨Z2338,(R Z5512 u90 90),Z2338,Z2338⟩,⟨(R u127 Z3045 127),(R (R Z6267 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4068 u76 76) u90 90),(R (R Z7473 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4962 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z5605,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3218,Z6556,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z757 79),(R Z4374 u90 90),(R Z7754 u108 108),(R u79 Z757 79)⟩,⟨(R Z1867 u104 104),(R Z5043 u76 76),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u84 Z2688 84),Z5777,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3328,Z6706,Z3328,Z3328⟩⟩,⟨⟨Z1093,Z4550,Z1093,Z1093⟩,⟨(R Z2028 u104 104),(R Z5387 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),Z5992,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,Z6982,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3849,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z226 65)⟩,⟨(R u28 Z1410 28),(R Z4823 u90 90),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2376,(R Z5534 u90 90),Z2376,Z2376⟩,⟨(R u28 Z3086 28),Z6328,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4108 u76 76),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4979 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z5648,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3244 63),Z6594,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4411 u90 90),(R (R Z7799 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1905,(R Z5315 u86 86),Z1905,Z1905⟩,⟨(R u113 Z2738 113),Z5803,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3434,Z6791,Z3434,Z3434⟩⟩,⟨⟨(R u88 Z1159 88),Z4638,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2168 106),(R Z5418 u90 90),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u88 Z2900 88),Z6052,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3670,Z7007,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3739,(R (R (R Z7181 u40 40) u82 82) u104 104),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1241,Z4718,Z1241,Z1241⟩,⟨Z2229,Z5450,Z2229,Z2229⟩,⟨Z2961,(R Z6182 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),(R Z3911 u86 86),Z7351,(R u15 Z302 15)⟩,⟨Z1494,Z4892,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5558 u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3153 127),Z6436,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u78 (R u74 Z716 74) 78),(R Z4278 u86 86),(R (R Z7705 u40 40) u104 104),(R u78 (R u74 Z716 74) 78)⟩,⟨Z1798,(R Z5003 u76 76),Z1798,Z1798⟩,⟨(R u49 Z2610 49),Z5714,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z960,Z4466,(R Z7844 u108 108),Z960⟩,⟨Z1944,(R Z5342 u86 86),Z1944,Z1944⟩,⟨Z2777,Z5835,Z2777,Z2777⟩,⟨Z3528,(R Z6904 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R Z7224 u82 82),(R u65 Z126 65)⟩,⟨Z1297,(R Z4746 u76 76),Z1297,Z1297⟩,⟨Z2260,Z5486,Z2260,Z2260⟩,⟨(R u106 Z3003 106),(R (R Z6216 u82 82) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z375 u40 40),Z4026,(R (R Z7437 u40 40) u104 104),(R Z375 u40 40)⟩,⟨(R Z1525 u14 14),(R (R Z4949 u76 76) u86 86),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2504 u104 104),(R Z5582 u90 90),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3196,Z6528,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z744 79),Z4322,Z7732,(R u79 Z744 79)⟩,⟨Z1828,(R Z5024 u76 76),Z1828,Z1828⟩,⟨(R Z2669 u20 20),Z5752,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u127 Z3298 127),Z6660,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z1069,Z4522,Z1069,Z1069⟩,⟨(R Z1973 u104 104),(R Z5372 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2806,Z5872,Z2806,Z2806⟩,⟨Z3595,Z6938,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3826,(R Z7255 u82 82),(R u84 Z173 84)⟩,⟨(R Z1389 u92 92),Z4801,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,(R Z5519 u90 90),Z2345,Z2345⟩,⟨(R u127 Z3056 127),Z6280,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4076 u76 76),Z7578,(R u15 Z517 15)⟩,⟨(R Z1630 u24 24),(R (R Z4966 u76 76) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),Z5613,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3223,Z6568,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z765 15),(R Z4382 u90 90),(R Z7762 u108 108),(R u15 Z765 15)⟩,⟨Z1871,(R Z5047 u76 76),Z1871,Z1871⟩,⟨(R u84 Z2692 84),Z5781,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3352,Z6716,Z3352,Z3352⟩⟩,⟨⟨(R Z1098 u24 24),Z4568,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2096,(R Z5395 u86 86),Z2096,Z2096⟩,⟨Z2860,(R (R Z6002 u40 40) u104 104),Z2860,Z2860⟩,⟨Z3641,Z6986,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R (R Z7284 u82 82) u108 108),(R u65 Z238 65)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z4832,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u106 Z2380 106),(R Z5539 u90 90),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3099,Z6338,Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4116 u76 76),(R (R Z7617 u40 40) u104 104),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1734 u42 42),(R Z4983 u76 76),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2549 49),Z5652,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3250 127),(R (R Z6602 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4415 u90 90),(R Z7808 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,(R Z5319 u86 86),Z1917,Z1917⟩,⟨(R u113 Z2745 113),Z5808,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,Z6815,Z3467,Z3467⟩⟩,⟨⟨Z1167,Z4676,Z1167,Z1167⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5422 u90 90),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u49 Z2920 49),Z6072,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3682,Z7014,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34405 ok34405)

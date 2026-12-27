import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s37560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105595) (lf 891787497708060680) (lf 57349)) (node (lf 990879889489084556) (lf 927848736896958504) (lf 936846584397054000) (lf 990879889489084556)) (node (lf 94905178124558541550600218) (lf 9297996768450533867548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 1004413776973873164) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 2751602697) (lf 3326245) (lf 7674611223571009454092) (lf 2751602697)) (node (lf 30239321546759) (lf 981891934036115520) (lf 909834881834975292) (lf 30239321546759)) (node (lf 5839118407) (lf 7600896323561772761134) (lf 5839118407) (lf 5839118407)) (node (lf 7852564517) (lf 1098983323445657636) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175837705) (lf 3424599) (lf 990873288056471572) (lf 26939175837705)) (node (lf 3288637453) (lf 7084306408210998558736) (lf 3288637453) (lf 3288637453)) (node (lf 131405666967755) (lf 9150539925943575281722) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 1062954527768805432) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159251) (lf 837748700024881168) (lf 8707773020082839044132) (lf 12282159251)) (node (lf 134152365310100) (lf 7600815246673852039192) (lf 134152365310100) (lf 134152365310100)) (node (lf 16443416787) (lf 860264503768612872) (lf 16443416787) (lf 16443416787)) (node (lf 1693419988264583224) (lf 1062964968028889170) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1597579) (lf 8658067577) (lf 882780298319200264) (lf 1597579)) (node (lf 1564833) (lf 927837191689322542) (lf 945863679390810160) (lf 1564833)) (node (lf 4362575901) (lf 954848889352650780) (lf 4362575901) (lf 4362575901)) (node (lf 121510733455517) (lf 1004393986301149204) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 1138699) (lf 3359031) (lf 7674674273965792755724) (lf 1138699)) (node (lf 8486322024707295297670) (lf 954876383787122766) (lf 1062964968028782652) (lf 8486322024707295297670)) (node (lf 1663051) (lf 95663954690094) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 909832139498405930) (lf 2023655) (lf 2023655))) (node (node (lf 936828446616682632) (lf 3539297) (lf 9002920916466635718676) (lf 936828446616682632)) (node (lf 91277957943850287122169870) (lf 9150368766067990708240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223439) (lf 8043744292016778559552) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 891820491177246788) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805780629) (lf 783715955561054232) (lf 1098969576328527910) (lf 10805780629)) (node (lf 135801968418967) (lf 7084369463003828371480) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 860288693024784392) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 7231754255613330292744) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 9002902895471056437256) (lf 10000343173)) (node (lf 6509830173) (lf 927848737836482614) (lf 1098992666072973360) (lf 6509830173)) (node (lf 35737953509409) (lf 819747496258879528) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827023) (lf 1004413777510744084) (lf 1827023) (lf 1827023))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 7674755338759085572108) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 1117010368419266646) (lf 8707854102468317904964) (lf 12416524455)) (node (lf 59928820162635) (lf 9298276001523035996206) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 114362027737136) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3506553) (lf 7674611236765148987428) (lf 14161207443)) (node (lf 4362477609) (lf 7896071233846752313360) (lf 4362477609) (lf 4362477609)) (node (lf 102157552558725185994768402) (lf 119853210615884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272316500) (lf 1098986074036666436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537361555) (lf 1116999920173121560) (lf 891806189405732906) (lf 10537361555)) (node (lf 66524279021593) (lf 1116976278525280280) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711868569) (lf 945830694914506760) (lf 16711868569) (lf 16711868569)) (node (lf 70926889558125) (lf 8117233999950018412552) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11208302727) (lf 3490073) (lf 6272631652368769122316) (lf 11208302727)) (node (lf 319523) (lf 963877535123947578) (lf 1098979471933276216) (lf 319523)) (node (lf 1630403) (lf 92365419806760) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 882795693293994020) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3359055) (lf 765693304540315668) (lf 1171471)) (node (lf 837765199679471754) (lf 684626313297985552) (lf 8707854105766852788298) (lf 837765199679471754)) (node (lf 59928551661581) (lf 9150539923744552026166) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 1004411580500721714) (lf 8389501005) (lf 8389501005))) (node (node (lf 86321931657349) (lf 107212852977692) (lf 7674674287159932289060) (lf 86321931657349)) (node (lf 133603213631667) (lf 963849491537641488) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 1135026961187078234) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 1099000917913403462) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 963877533110681628) (lf 990885382684377130) (lf 51131384569877)) (node (lf 12416524441) (lf 6862972507520915324956) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139083) (lf 1004392886252634124) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131228) (lf 7231871349203642138632) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105535) (lf 990866690986606600) (lf 77978150488493595035746308)) (node (lf 270359) (lf 107213658783784) (lf 936849882931986480) (lf 270359)) (node (lf 138001260044443) (lf 8043645193033766928412) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767885) (lf 1004418175020449804) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 92918464454791) (lf 3424553) (lf 882782497342357516) (lf 92918464454791)) (node (lf 56628540137479) (lf 1116999922857476160) (lf 1098986069003108412) (lf 56628540137479)) (node (lf 127008023109831) (lf 9297996778346138517550) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876165) (lf 105014501015590) (lf 1876165) (lf 1876165))) (node (node (lf 82209907356971112272592904) (lf 3391835) (lf 7674728321559367811092) (lf 82209907356971112272592904)) (node (lf 7315267597) (lf 8043537100045640073232) (lf 7315267597) (lf 7315267597)) (node (lf 131405532717255) (lf 1116994970223116346) (lf 131405532717255) (lf 131405532717255)) (node (lf 2105581) (lf 107764957872188) (lf 2105581) (lf 2105581))) (node (node (lf 14429905047) (lf 107212048007184) (lf 9002956954059747770404) (lf 14429905047)) (node (lf 31339772698647) (lf 9150341748868272947224) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 666607518017028104) (lf 134704470319253) (lf 134704470319253)) (node (lf 2040055) (lf 1062970465587028060) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1089541) (lf 8658034753) (lf 945830694041911304) (lf 1089541)) (node (lf 1564827) (lf 981880387217866798) (lf 936857579513495600) (lf 1564827)) (node (lf 1564735) (lf 1134992876326617116) (lf 1564735) (lf 1564735)) (node (lf 121510666338460) (lf 1004400583371014164) (lf 121510666338460) (lf 121510666338460))) (node (node (lf 5033287691) (lf 3277113) (lf 909804095509331980) (lf 5033287691)) (node (lf 22542605918217) (lf 113262784675918) (lf 7748524331441874059332) (lf 22542605918217)) (node (lf 99740291233317385855918146) (lf 8043708253324154880046) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911015) (lf 1062954526829281322) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3342691) (lf 6272640672762163413028) (lf 1204243)) (node (lf 131403384971431) (lf 7822239221555506102288) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 9298140903429819285568) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 1004413780731969604) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780617) (lf 878304192119652376) (lf 7674674288259443916838) (lf 10805780617)) (node (lf 9076653869361651826838) (lf 9297978751853001097240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 74773166522376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 8117197971152999383048) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 8707800026287440527368) (lf 11074117765)) (node (lf 4362346513) (lf 107214598307894) (lf 1062970465587003440) (lf 4362346513)) (node (lf 96718788228421268019740704) (lf 9297978760649094119464) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106390194929471084095471648) (lf 990873288258060308) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 42333143965709) (lf 3195205) (lf 9002920912068589207564) (lf 42333143965709)) (node (lf 11342749833) (lf 1117012567442522202) (lf 7748542346939895201862) (lf 11342749833)) (node (lf 42336231399437) (lf 864791189114060854) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 122609640030256) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 90163980402724) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9298023783451228373008) (lf 1466419) (lf 1466419)) (node (lf 133605092925651) (lf 1135043453861691468) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549875) (lf 1004413780866187334) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 878294296783290396) (lf 1062942977795948586) (lf 12550627475)) (node (lf 12416639145) (lf 963853889584152600) (lf 12416639145) (lf 12416639145)) (node (lf 136353804877976) (lf 1004423672310235144) (lf 136353804877976) (lf 136353804877976)) (node (lf 68726792364093) (lf 738665108900970504) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 7231862344203410636812) (lf 11208417415)) (node (lf 1368227) (lf 107214866743354) (lf 8707746009480191049784) (lf 1368227)) (node (lf 5704884293) (lf 954855486422417448) (lf 5704884293) (lf 5704884293)) (node (lf 1990891) (lf 1004411579561197604) (lf 1990891) (lf 1990891))) (node (node (lf 5301985295) (lf 3490127) (lf 882786895388868628) (lf 5301985295)) (node (lf 8633913991695749628042) (lf 6420169578360718196752) (lf 9003002015344788996178) (lf 8633913991695749628042)) (node (lf 100344827939109294114947084) (lf 864793388137316410) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554371817700) (lf 990896933328093234) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14295441557) (lf 136352529055779) (lf 909817289648865316) (lf 14295441557)) (node (lf 16443187379) (lf 1134986279256850448) (lf 16443187379) (lf 16443187379)) (node (lf 64327135158341) (lf 105013293342740) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 990902975072010314) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 1116982328255512604) (lf 8707746001783609655338) (lf 85837127663781805736280076)) (node (lf 136902151184553) (lf 7822203199355556839452) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029675210) (lf 1004400582834143244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703836) (lf 6567806576947399835656) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335429) (lf 2056383) (lf 8707664918298619166728) (lf 1335429)) (node (lf 221199) (lf 819750800632234030) (lf 108856349261872) (lf 221199)) (node (lf 1126004372998013082) (lf 927827290380402716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555702301) (lf 1062926485121916940) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 92919001325701) (lf 3359023) (lf 945832893065068556) (lf 92919001325701)) (node (lf 127005338443943) (lf 116561319460940) (lf 936859778536783932) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 7896071250339426730030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676901) (lf 1098969576328912934) (lf 15906676901) (lf 15906676901))) (node (node (lf 82209907429036952849055752) (lf 3277149) (lf 7453376399873705295892) (lf 82209907429036952849055752)) (node (lf 7315365901) (lf 6715398548333900709904) (lf 7315365901) (lf 7315365901)) (node (lf 8191291231262545068174) (lf 981890277923455040) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753462198480) (lf 111057050353724) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10330320810210796666888) (lf 981891930814890000) (lf 765703199339659302) (lf 10330320810210796666888)) (node (lf 93696104730989123407757334) (lf 7084333434206809341976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416773) (lf 1004392885984198664) (lf 16443416773) (lf 16443416773)) (node (lf 2040053) (lf 1099008059235991647) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630585349) (lf 17249050817) (lf 7305793433487435923464) (lf 4630585349)) (node (lf 1826967) (lf 1116988376039227438) (lf 936859778536783920) (lf 1826967)) (node (lf 516143) (lf 7084333443002902364200) (lf 516143) (lf 516143)) (node (lf 138553297895580) (lf 105013293056020) (lf 138553297895580) (lf 138553297895580))) (node (node (lf 10403029131) (lf 3440955) (lf 1062926485121630220) (lf 10403029131)) (node (lf 31339370061861) (lf 981901280086278228) (lf 7748542345840383574084) (lf 31339370061861)) (node (lf 120410416439435) (lf 954858784957300782) (lf 120410416439435) (lf 120410416439435)) (node (lf 2040039) (lf 105015306240048) (lf 2040039) (lf 2040039))) (node (node (lf 3422773267) (lf 3178869) (lf 7674593222366639472676) (lf 3422773267)) (node (lf 1071961176664260750) (lf 7084387473004291375120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027448465) (lf 113256140750924) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 1004418178778546244) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 107212584878104) (lf 7674728331454972461094) (lf 1269787)) (node (lf 35737953558553) (lf 864774696439644184) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134423) (lf 1004410478170505224) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 6124985639985762959368) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 8707854069482969071624) (lf 13221798021)) (node (lf 10805813393) (lf 864793393975787578) (lf 7674728338052042227762) (lf 10805813393)) (node (lf 140750441922720) (lf 864783492532666408) (lf 140750441922720) (lf 140750441922720)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183))) (node (node (lf 86321394720907) (lf 3342661) (lf 8707809035685718540300) (lf 86321394720907)) (node (lf 3959808043) (lf 138549404860512) (lf 8117513257211776352326) (lf 3959808043)) (node (lf 51132727140421) (lf 864791190456238134) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943819) (lf 129757338239024) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182728842672787832836) (lf 3506557) (lf 936838887815643172) (lf 10182728842672787832836)) (node (lf 11289920813158002606098) (lf 981863889644388368) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410953375891) (lf 1117005965339394126) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114389) (lf 1004418178912763974) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698373275) (lf 837759151358033948) (lf 828755793951522858) (lf 14698373275)) (node (lf 106115288719513) (lf 9298140881439586730008) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 1098983321566609416) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 7674584199774221926408) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1122313) (lf 3440927) (lf 7748371178268217606156) (lf 1122313)) (node (lf 2751766533) (lf 105564055633984) (lf 7748524324844804292664) (lf 2751766533)) (node (lf 46734412128261) (lf 1116985074618466344) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 1004417077119418404) (lf 1990819) (lf 1990819))) (node (node (lf 13892722831) (lf 3195219) (lf 1062930883168043028) (lf 13892722831)) (node (lf 7315267627) (lf 7600761199080276983824) (lf 7315267627) (lf 7315267627)) (node (lf 61028331806791) (lf 9298023806540972556346) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958123) (lf 882810542673657912) (lf 1958123) (lf 1958123))) (node (node (lf 1237015) (lf 878287698908119056) (lf 1062939679261163556) (lf 1237015)) (node (lf 12416491669) (lf 7084252369413516525592) (lf 12416491669) (lf 12416491669)) (node (lf 51132995510293) (lf 105015306608690) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 1099000918181838922) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230797) (lf 783718705078321192) (lf 8707773023381373927466) (lf 121506572230797)) (node (lf 33539064487979) (lf 7084369465202851627036) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 76972189777932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 7453250292487068925960) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1335431) (lf 1958111) (lf 7674674271766769500168) (lf 1335431)) (node (lf 86441664369572614215221262) (lf 864786796906020910) (lf 134148203708464) (lf 86441664369572614215221262)) (node (lf 68723839311931) (lf 1116978477548535836) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 1099000914021089292) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 756683911430455428) (lf 3162419) (lf 8707664920497642422284) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 13087014988) (lf 1098989367538040892) (lf 6715398561535624495238)) (node (lf 4765294601) (lf 9298023799943902789678) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 860288695306485802) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 3440993) (lf 9002902902068126203924) (lf 114908697043081)) (node (lf 26941189349415) (lf 7600842263873569800208) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 927847082797678656) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 120952655151164) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893333) (lf 1134996725959720976) (lf 828753594659766310) (lf 10268893333)) (node (lf 101717107859607) (lf 783709904489005080) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 105012487651336) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 630578717843881992) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 8707745983091911983112) (lf 2483200005)) (node (lf 1318945) (lf 878304194132918326) (lf 1098989367538040880) (lf 1318945)) (node (lf 1564847) (lf 783718700582027304) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 891817739512496148) (lf 778327) (lf 778327))) (node (node (lf 13624270987) (lf 3375425) (lf 8117450174931155845132) (lf 13624270987)) (node (lf 10920724719606218145800) (lf 1135023667417153620) (lf 8707800059272789360708) (lf 10920724719606218145800)) (node (lf 1053962173196812426) (lf 981880382721572910) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16711983273) (lf 107758515421232) (lf 16711983273) (lf 16711983273))) (node (node (lf 10403094675) (lf 3252619) (lf 765702100633337892) (lf 10403094675)) (node (lf 3288719377) (lf 9297996761853464100880) (lf 3288719377) (lf 3288719377)) (node (lf 63227757764691) (lf 116554675683404) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867123) (lf 1004423676336767044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107127827) (lf 963877532842246168) (lf 9003001991155533185062) (lf 6107127827)) (node (lf 66524279136281) (lf 9298023787849274884120) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116164807) (lf 1004413776705437704) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 7231790284410349322248) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764803079) (lf 3326229) (lf 666609713886167052) (lf 4764803079)) (node (lf 12953329809) (lf 927843788759089210) (lf 909828284765143096) (lf 12953329809)) (node (lf 581699) (lf 864783493874843688) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 860285396368900132) (lf 1925349) (lf 1925349))) (node (node (lf 79174300680324) (lf 3244363) (lf 738671706776043540) (lf 79174300680324)) (node (lf 7181131819) (lf 6198790635077291409424) (lf 8707800062571324244042) (lf 7181131819)) (node (lf 51132727140365) (lf 100062001201206) (lf 51132727140365) (lf 51132727140365)) (node (lf 15772246187) (lf 860288695843356722) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981046451145187332) (lf 3408255) (lf 1098968476816900132) (lf 10182981046451145187332)) (node (lf 16308953267) (lf 927820694518611984) (lf 16308953267) (lf 16308953267)) (node (lf 8043744303020015894674) (lf 981902372954128470) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547861) (lf 1062958376529264710) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025429) (lf 89620667269148) (lf 882798990016872490) (lf 33537051025429)) (node (lf 136901614297241) (lf 7084306414808068325404) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357895706) (lf 666609717040283660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 747672308155727880) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1140924421) (lf 3178789) (lf 747674507984289804) (lf 1140924421)) (node (lf 15369314469) (lf 954870336271843392) (lf 8117513249515194957880) (lf 15369314469)) (node (lf 125357547602052) (lf 819750796135940142) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852630117) (lf 1004423674189283364) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892706439) (lf 3342675) (lf 9002839851673342902292) (lf 13892706439)) (node (lf 4093992973) (lf 9297861653864642740240) (lf 4093992973) (lf 4093992973)) (node (lf 100948774286038799349235726) (lf 1135009369000869946) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 936853738202202168) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893331) (lf 878297594512916496) (lf 8707745998485074772004) (lf 10268893331)) (node (lf 101167016476820) (lf 6715371531134182948888) (lf 101167016476820) (lf 101167016476820)) (node (lf 12544200348022960848916) (lf 115461539487826) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9150697582724241866934) (lf 1099000918584492112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572181645) (lf 878304193193394216) (lf 828760191729549360) (lf 121506572181645)) (node (lf 67623924949035) (lf 837755297698627612) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 891817738975625228) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 801715503818473480) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 90117) (lf 2105591) (lf 909801896485978120) (lf 90117)) (node (lf 990878240020267148) (lf 954870334661230632) (lf 101159096746032) (lf 990878240020267148)) (node (lf 102816351084699) (lf 864776895462899740) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 1004417075508805644) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 2751668233) (lf 3162407) (lf 8707628891700623392780) (lf 2751668233)) (node (lf 56628540153895) (lf 105564055797824) (lf 936856480001851452) (lf 56628540153895)) (node (lf 6912860231) (lf 7822257252446690033710) (lf 6912860231) (lf 6912860231)) (node (lf 6778560549) (lf 1098968476817285156) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 3473751) (lf 1062930883168141332) (lf 44531361882121)) (node (lf 7315267621) (lf 756683907336044560) (lf 7315267621) (lf 7315267621)) (node (lf 114912858300559) (lf 9298113878533520130106) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958125) (lf 1098983324787834936) (lf 1958125) (lf 1958125))) (node (node (lf 14429642899) (lf 878304191582781456) (lf 8707800041680603316260) (lf 14429642899)) (node (lf 134152767963284) (lf 7822176175558769311768) (lf 134152767963284) (lf 134152767963284)) (node (lf 14295916693) (lf 630578720997998600) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756623416) (lf 1098993770618060882) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1335443) (lf 8658067553) (lf 891787497708158984) (lf 1335443)) (node (lf 1826977) (lf 927848737299611694) (lf 990899676335603760) (lf 1826977)) (node (lf 8389140541) (lf 963856088607408156) (lf 8389140541) (lf 8389140541)) (node (lf 139103053766813) (lf 860280997248581652) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 1006739467) (lf 3424567) (lf 8707691942095406694412) (lf 1006739467)) (node (lf 1384489) (lf 963883583041880142) (lf 1062970465587003452) (lf 1384489)) (node (lf 50033081294923) (lf 1116988373153185838) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892551) (lf 936853737262678058) (lf 1892551) (lf 1892551))) (node (node (lf 936836693155233932) (lf 3162467) (lf 8707800032884510294036) (lf 936836693155233932)) (node (lf 91277957943850287122137102) (lf 9297942718657935556624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465169) (lf 963875879816708160) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 891820484734795844) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876937) (lf 878297595049787416) (lf 828753594928267302) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 819738700165857304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 1004403881100640264) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 7453115184498247565320) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 7674755336560062316552) (lf 11074084997)) (node (lf 2214797329) (lf 954870335600754742) (lf 990907372917112880) (lf 2214797329)) (node (lf 70922862534705) (lf 7822239234749645635624) (lf 70922862534705) (lf 70922862534705)) (node (lf 12987084341976450695248) (lf 1004417076045676564) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1155085) (lf 3522881) (lf 7748542315054057996300) (lf 1155085)) (node (lf 11342766217) (lf 1135024766928781398) (lf 9003002007648207601732) (lf 11342766217)) (node (lf 44535388921869) (lf 7084387493895012302902) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742795) (lf 122609505796144) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013756563) (lf 3539321) (lf 8117333094534983532580) (lf 12013756563)) (node (lf 3288670225) (lf 8043645186436697161744) (lf 3288670225) (lf 3288670225)) (node (lf 102158438002440724053245970) (lf 1135026961187029068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 1098986069003329604) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361547) (lf 1134996726496591896) (lf 909820588183650346) (lf 10537361547)) (node (lf 11511056563710617518104) (lf 1134990677303197720) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16711852185) (lf 1004418174752014344) (lf 16711852185) (lf 16711852185)) (node (lf 68727329366109) (lf 8707529810309797806088) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 738667307924226060) (lf 13355786375)) (node (lf 352291) (lf 981886984287633466) (lf 7305793459875714990136) (lf 352291)) (node (lf 1663171) (lf 1116985074618302504) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1004410480049553444) (lf 1990887) (lf 1990887))) (node (node (lf 3154255887) (lf 3408207) (lf 8117333085738890510356) (lf 3154255887)) (node (lf 1053944579064422562) (lf 684626314640162832) (lf 9003002010946742485066) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 963870382258569270) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788191944845590604) (lf 1004417078058942514) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10537345173) (lf 107213658325027) (lf 8707691955289546227748) (lf 10537345173)) (node (lf 8929061901273685835922) (lf 981863890047156240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 1135043453861691488) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 1004417079669555274) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569869) (lf 981891931620196380) (lf 1062942977796046890) (lf 51131384569869)) (node (lf 16711622825) (lf 7084333436405832597532) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 860280996711710732) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975724) (lf 7674593206973476683784) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1106053) (lf 2056439) (lf 1062924286098276360) (lf 1106053)) (node (lf 270351) (lf 1116999921246863400) (lf 990893079265738800) (lf 270351)) (node (lf 855786745484361882) (lf 864776896805077020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057749) (lf 990896930777956364) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 92919001325703) (lf 3375405) (lf 891789696731316236) (lf 92919001325703)) (node (lf 88859811084653856798556166) (lf 1135012670153392192) (lf 936857579513495612) (lf 88859811084653856798556166)) (node (lf 118211393151111) (lf 864786791067549742) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876133) (lf 1004417077253636134) (lf 1876133) (lf 1876133))) (node (node (lf 82209907429028706310520840) (lf 3473755) (lf 7748515297854340235284) (lf 82209907429028706310520840)) (node (lf 4093943821) (lf 756683908678221840) (lf 4093943821) (lf 4093943821)) (node (lf 113813078204559) (lf 1135009369001033786) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941713) (lf 107758515421244) (lf 1941713) (lf 1941713))) (node (node (lf 1253401) (lf 927848735286345744) (lf 8707854084876131860516) (lf 1253401)) (node (lf 30239992635415) (lf 9297915701458217795608) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804037) (lf 1004384089891045384) (lf 14832804037) (lf 14832804037)) (node (lf 16712130745) (lf 1098999268176199772) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 872488965) (lf 8657838145) (lf 990866690986704904) (lf 872488965)) (node (lf 1826971) (lf 981891932828155950) (lf 945864778902454320) (lf 1826971)) (node (lf 532543) (lf 9298275991627431346204) (lf 532543) (lf 532543)) (node (lf 1135028616763703452) (lf 860288693830090772) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 5033517067) (lf 3309881) (lf 936825693676208140) (lf 5033517067)) (node (lf 31339370061863) (lf 1117005970372755534) (lf 8117459212916736180292) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 927837187193028654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 1062942977796333610) (lf 16577781959) (lf 16577781959))) (node (node (lf 1812111379) (lf 3244397) (lf 747687701318516772) (lf 1812111379)) (node (lf 131403384938639) (lf 819734303461523472) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1116998268757999680) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 936856487451033668) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416458905) (lf 864780748853870616) (lf 882796790993616934) (lf 12416458905)) (node (lf 9076653868811560468630) (lf 7084387477402337886232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248573974) (lf 122604673794056) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 8707493781512778776584) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 8117513223126915891208) (lf 13221601413)) (node (lf 6509830161) (lf 1116999922186387510) (lf 1098999263142838320) (lf 6509830161)) (node (lf 106115624272032) (lf 7084387486198430908456) (lf 106115624272032) (lf 106115624272032)) (node (lf 12987084341976450596896) (lf 1062954525352886292) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5167521805) (lf 3227973) (lf 8117504218126684389388) (lf 5167521805)) (node (lf 12416524425) (lf 1135026965952036954) (lf 8707773038774536716358) (lf 12416524425)) (node (lf 59929625469003) (lf 7600923349557583544374) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846266603) (lf 122610311200816) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3391869) (lf 882795691481890852) (lf 1220629)) (node (lf 32439284424723) (lf 927820693310636048) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605361361107) (lf 954876377143345230) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662549) (lf 936857586962661446) (lf 16443662549) (lf 16443662549))) (node (node (lf 14698111123) (lf 783715955829489692) (lf 1098971775351783466) (lf 14698111123)) (node (lf 12416639129) (lf 9150548914451132366872) (lf 12416639129) (lf 12416639129)) (node (lf 136353804877976) (lf 1062954524547579912) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672658419804) (lf 6789140484234552836104) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 7305649320498383061004) (lf 13355901063)) (node (lf 1400995) (lf 1116999922454822970) (lf 9002893914660080746552) (lf 1400995)) (node (lf 6778626117) (lf 9150539916047970631720) (lf 6778626117) (lf 6778626117)) (node (lf 1925315) (lf 909832139095752740) (lf 1925315) (lf 1925315))) (node (node (lf 9731956875) (lf 3211601) (lf 936830091722620948) (lf 9731956875)) (node (lf 3288686629) (lf 6715317483540607893520) (lf 3288686629) (lf 3288686629)) (node (lf 100344827939109294114897932) (lf 7822284280641524072506) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1098976173398679602) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 734170311808974864) (lf 936838887815741476) (lf 10537312389)) (node (lf 12013838485) (lf 9298275985030361579536) (lf 12013838485) (lf 12013838485)) (node (lf 46734814781461) (lf 105014367084580) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 1062960569982378058) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 1116999920441557020) (lf 7674737340853250474026) (lf 85837127663780156267462668)) (node (lf 136902151184537) (lf 783712103512260636) (lf 136902151184537) (lf 136902151184537)) (node (lf 8191345281055680184474) (lf 860288693293219852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204256988) (lf 6789167505832317108232) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1597573) (lf 2023663) (lf 828737102253850632) (lf 1597573)) (node (lf 778267) (lf 878301994572759086) (lf 114354578489392) (lf 778267)) (node (lf 9224227823600260169882) (lf 954848888547278876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 1062972117002059788) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 92919001391241) (lf 3408175) (lf 990868890009862156) (lf 92919001391241)) (node (lf 100616656707719) (lf 117660831105100) (lf 945866977925742652) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 8043645202929371578414) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1099000915765919782) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3318163) (lf 7674737328758622568468) (lf 79724190736521)) (node (lf 11068532865974057385996) (lf 6862972500923845558288) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 8781650092566125297806) (lf 105559559340096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 114355585286204) (lf 1990771) (lf 1990771))) (node (node (lf 10330428900450345598996) (lf 89619862126608) (lf 765703200144965670) (lf 10330428900450345598996)) (node (lf 93696104730988573316399126) (lf 783709903146827800) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295802005) (lf 747672311309844488) (lf 14295802005) (lf 14295802005)) (node (lf 16712114361) (lf 5460866824533992112136) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1409392645) (lf 2105593) (lf 7453367386077380771848) (lf 1409392645)) (node (lf 1564815) (lf 1116999921649516590) (lf 945866977925742640) (lf 1564815)) (node (lf 1581247) (lf 783718699239850024) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 882810540257738772) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3506491) (lf 1098955282677465100) (lf 11476770955)) (node (lf 26940786647049) (lf 116559172075604) (lf 8117477227315245695044) (lf 26940786647049)) (node (lf 1053962173398212802) (lf 9150539919346505515054) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892521) (lf 105015708942384) (lf 1892521) (lf 1892521))) (node (node (lf 5570256915) (lf 3277173) (lf 8707610890496253411364) (lf 5570256915)) (node (lf 1071961176664227982) (lf 7600896307069098344464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027440272) (lf 1117005965339246668) (lf 14027440272) (lf 14027440272)) (node (lf 16309182643) (lf 990899676335603775) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378259) (lf 927848735823216664) (lf 8117450189224807006246) (lf 1946378259)) (node (lf 66524816023607) (lf 7600923333064909127704) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577650887) (lf 891817738707189768) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 6272559592575707807752) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7231862348606289805445) (lf 3178773) (lf 9003001974662858768392) (lf 7231862348606289805445)) (node (lf 12953329821) (lf 878307492936286266) (lf 8707746006181656166450) (lf 12953329821)) (node (lf 1153027620231119008) (lf 7600923341861002149928) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 860280998322323492) (lf 942187) (lf 942187))) (node (node (lf 86321394720901) (lf 3424585) (lf 8707854071681992327180) (lf 86321394720901)) (node (lf 3154468875) (lf 138551552344160) (lf 9002956972751445442630) (lf 3154468875)) (node (lf 59928820162629) (lf 9150449851752004452406) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 134153237332016) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981046451145187346) (lf 3539325) (lf 945846087204601892) (lf 10182981046451145187346)) (node (lf 11289920815357025861650) (lf 79171280273424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 133605092909203) (lf 1135020364117311566) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 990900782491205702) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 7231952432688632627242) (lf 8043618171440365453450)) (node (lf 136902151184567) (lf 1116976278525444120) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278219) (lf 1098953083654496264) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 8117306057544056471560) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1140924423) (lf 3473695) (lf 8707601870102859120652) (lf 1140924423)) (node (lf 6778331173) (lf 107215269232704) (lf 8707755016679445807160) (lf 6778331173)) (node (lf 97926681115943859833552900) (lf 6863008546213539004462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 945860936114782244) (lf 1597603) (lf 1597603))) (node (node (lf 11745222795) (lf 3227987) (lf 1098959680723877908) (lf 11745222795)) (node (lf 4093992997) (lf 7822122127965194256400) (lf 4093992997) (lf 4093992997)) (node (lf 61028331806735) (lf 927843783054819386) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958119) (lf 1004410481391730744) (lf 1958119) (lf 1958119))) (node (node (lf 3691192343) (lf 756694357259911184) (lf 7453367401470543560740) (lf 3691192343)) (node (lf 16443187365) (lf 702645109854011416) (lf 16443187365) (lf 16443187365)) (node (lf 64327672045589) (lf 105015709261880) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 945870283775557712) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223348365) (lf 878297596123529256) (lf 8707800044979138199594) (lf 88521223348365)) (node (lf 33539064487963) (lf 819740899189112860) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 882810539720867852) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 7674611221371986198536) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1597575) (lf 1958079) (lf 7748461248061741924360) (lf 1597575)) (node (lf 1319067) (lf 878307492130979886) (lf 891820483057057840) (lf 1319067)) (node (lf 4094124061) (lf 1134992876326453276) (lf 4094124061) (lf 4094124061)) (node (lf 68725718491165) (lf 860277698713649172) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 756688309476966532) (lf 3277107) (lf 828739301277106188) (lf 756688309476966532)) (node (lf 8486322024707362447522) (lf 136350381572172) (lf 990906273405468732) (lf 8486322024707362447522)) (node (lf 5436399625) (lf 927837185985052718) (lf 5436399625) (lf 5436399625)) (node (lf 7449927719) (lf 105014769451050) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817677) (lf 3473761) (lf 7748542319452104507412) (lf 114909770817677)) (node (lf 26941189316623) (lf 7822203192758487072784) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465229) (lf 9150512907644345892928) (lf 5436465229) (lf 5436465229)) (node (lf 7852679219) (lf 122610311200828) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893321) (lf 1135014318145765392) (lf 91263492030502) (lf 10268893321)) (node (lf 135802102669479) (lf 9150368770466037219352) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 74773166424072) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039993) (lf 6567671468958578475016) (lf 2039993) (lf 2039993)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 9002893888271801679880) (lf 4630683653)) (node (lf 2214830105) (lf 864791194952532022) (lf 945870276460675120) (lf 2214830105)) (node (lf 1581121) (lf 9150368779262130241576) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3408193) (lf 8707745985290935238668) (lf 11476885643)) (node (lf 92919941079177) (lf 981902379597906006) (lf 9002947964452679057476) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 9150566940944269787182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039977) (lf 122608700391472) (lf 2039977) (lf 2039977))) (node (node (lf 12013707411) (lf 3375481) (lf 7231889378995314442276) (lf 12013707411)) (node (lf 35737416622121) (lf 864770298393133072) (lf 35737416622121) (lf 35737416622121)) (node (lf 63228026216531) (lf 1117009263874179148) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867109) (lf 1062957277017636932) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959644171) (lf 981891931351760920) (lf 828755793683021866) (lf 3959644171)) (node (lf 35737953443865) (lf 927825091357147160) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 936853734980976648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 7305577260705321746440) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4765048839) (lf 3375385) (lf 666609714691473420) (lf 4765048839)) (node (lf 864779649611399312) (lf 927848738104918074) (lf 936849882932019256) (lf 864779649611399312)) (node (lf 614467) (lf 9150449844055423057960) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 860288694903832612) (lf 1990885) (lf 1990885))) (node (node (lf 85771571798154) (lf 3375437) (lf 8707601874500905631764) (lf 85771571798154)) (node (lf 102816082649227) (lf 6420151563962208682000) (lf 8117513259410799607882) (lf 102816082649227)) (node (lf 59928820162573) (lf 1116992771199696950) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 105015306321970) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321931657363) (lf 3441023) (lf 828752495416639524) (lf 86321931657363)) (node (lf 12550824083) (lf 9298086833846011674640) (lf 12550824083) (lf 12550824083)) (node (lf 8929188018558074372242) (lf 1117010363385905238) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 1062958370959122502) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 33537319477269) (lf 107212853313564) (lf 891806189405831210) (lf 33537319477269)) (node (lf 12953526441) (lf 756690504405811228) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825607806998102042) (lf 1004384090159480844) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719069) (lf 6567788562548890320904) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1677795333) (lf 3227941) (lf 765688905688498188) (lf 1677795333)) (node (lf 1026913085091496068) (lf 963875884313002048) (lf 9002956965054864048184) (lf 1026913085091496068)) (node (lf 1026937276495052932) (lf 9150404811357684154414) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 1062954526426628132) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892968591) (lf 3424597) (lf 891794094777925652) (lf 13892968591)) (node (lf 7315365931) (lf 6420223621556246741008) (lf 7315365931) (lf 7315365931)) (node (lf 100949364644900102929465358) (lf 927843784262795322) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 1004417078461595704) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268893319) (lf 878301992559493136) (lf 9002893903664964468772) (lf 10268893319)) (node (lf 134152768077988) (lf 6862945483724127797272) (lf 134152768077988) (lf 134152768077988)) (node (lf 12544308438262509764628) (lf 120959097626716) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2039929) (lf 990907379560972370) (lf 2039929) (lf 2039929))) (node (node (lf 720662262378037388) (lf 864783498371137576) (lf 97860561813552) (lf 720662262378037388)) (node (lf 94902964506261946789871642) (lf 7822257242551085383708) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555816989) (lf 891789698409218060) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 828737101985349640) (lf 974943) (lf 974943)))))) (node (node (node (node (node (lf 155653) (lf 2105583) (lf 936823494652854280) (lf 155653)) (node (lf 990879889489035404) (lf 963877533915988008) (lf 882806686598234160) (lf 990879889489035404)) (node (lf 138001260109995) (lf 7600923335263932383260) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398229021) (lf 945860934504169484) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 828739301008605196) (lf 79790579942186610048679940)) (node (lf 30239724199943) (lf 107215269396544) (lf 990899676335603772) (lf 30239724199943)) (node (lf 5302181895) (lf 837765194645454894) (lf 5302181895) (lf 5302181895)) (node (lf 1941733) (lf 860280998456541222) (lf 1941733) (lf 1941733))) (node (node (lf 26940249612297) (lf 3490135) (lf 7305793440084505690132) (lf 26940249612297)) (node (lf 4094042125) (lf 7600815242275805528080) (lf 4094042125) (lf 4094042125)) (node (lf 131405666967751) (lf 963872581281824826) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040960209) (lf 1098979471933562936) (lf 16040960209) (lf 16040960209))) (node (node (lf 12282159239) (lf 864780748316999696) (lf 8117513238520078680100) (lf 12282159239)) (node (lf 1499191) (lf 7895963151853741735960) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 1004379691844468744) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756607032) (lf 1098993765584724050) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 1597587) (lf 8658067521) (lf 909801896486076424) (lf 1597587)) (node (lf 1269911) (lf 954870335063883822) (lf 1062957271447273520) (lf 1269911)) (node (lf 68723839311901) (lf 981870487116922908) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 105013292957716) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 2885787659) (lf 3506487) (lf 882782497342455820) (lf 2885787659)) (node (lf 26940786663461) (lf 981897981551394894) (lf 1099008059235991612) (lf 26940786663461)) (node (lf 50032947060747) (lf 1135002771931103278) (lf 50032947060747) (lf 50032947060747)) (node (lf 1892519) (lf 945860936517435434) (lf 1892519) (lf 1892519))) (node (node (lf 936836693155233928) (lf 3260771) (lf 8117513229723985657876) (lf 936836693155233928)) (node (lf 91277957943849737030778894) (lf 6863008529720864587792) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412305) (lf 981890278326222912) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 1004411581708681284) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416393365) (lf 819744752580083736) (lf 7231952430489609371686) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 819738701508034584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 74771019038728) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 7674476113383164837896) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 8117477194329896861704) (lf 13221568645)) (node (lf 4362346521) (lf 963877534855512118) (lf 1062964968028782640) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 819747497601056808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12986944728738600452128) (lf 945837291984273428) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5167489035) (lf 3547567) (lf 8117477196528920117260) (lf 5167489035)) (node (lf 101716168319113) (lf 119857706958938) (lf 9003074065242245660740) (lf 101716168319113)) (node (lf 51132458688581) (lf 837769591349788726) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742763) (lf 115461539381296) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161240211) (lf 3187075) (lf 8707628904894762926116) (lf 14161240211)) (node (lf 4362477585) (lf 864770299735310352) (lf 4362477585) (lf 4362477585)) (node (lf 102158438020455122562727954) (lf 136347495694412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114419) (lf 1099000917779185732) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 1135014318682636312) (lf 936842186350526506) (lf 12550643867)) (node (lf 11511308769138242289688) (lf 927825092565123096) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16644751572) (lf 990896930509520904) (lf 16644751572) (lf 16644751572)) (node (lf 68727329366077) (lf 6125057697579801018376) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 6789140486433576091660) (lf 11208351879)) (node (lf 417827) (lf 981891933633462330) (lf 7748515317645549535288) (lf 417827)) (node (lf 1728707) (lf 1134999473396219944) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 891817740586237988) (lf 1892547) (lf 1892547))) (node (node (lf 5301739535) (lf 3440975) (lf 8707628896098669903892) (lf 5301739535)) (node (lf 1053937981793255562) (lf 9150269686876188377104) (lf 9003074068540780544074) (lf 1053937981793255562)) (node (lf 100344827939109294114947140) (lf 981884780768084022) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484331) (lf 945860937054306354) (lf 16980484331) (lf 16980484331))) (node (node (lf 117108525703317) (lf 95668450910254) (lf 882795691481989156) (lf 117108525703317)) (node (lf 12416606373) (lf 9298140877041540218896) (lf 12416606373) (lf 12416606373)) (node (lf 64327672045651) (lf 105012488036360) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 945866985240674378) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127537679366701088780) (lf 89620667432988) (lf 7674728333653995716650) (lf 85837127537679366701088780)) (node (lf 16711622809) (lf 783712102170083356) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855819) (lf 105012756086796) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 9002758780282980319240) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1138821) (lf 2056431) (lf 1098953083654111240) (lf 1138821)) (node (lf 778273) (lf 1134999476013858856) (lf 1062950674377408560) (lf 778273)) (node (lf 1126004372998078634) (lf 9150449837458353291292) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555767837) (lf 990868890211549196) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 84122371432581) (lf 3391789) (lf 909804095509233676) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 1062958370958917692) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 7600923345159537033262) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443613413) (lf 1062954526560845862) (lf 16443613413) (lf 16443613413))) (node (node (lf 82209907429036952849072140) (lf 3490139) (lf 8117450179329202356244) (lf 82209907429036952849072140)) (node (lf 7315365925) (lf 9150341744470226436112) (lf 7315365925) (lf 7315365925)) (node (lf 131405532717199) (lf 927847081589702720) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248919761) (lf 122608700391484) (lf 17248919761) (lf 17248919761))) (node (node (lf 18143619751945) (lf 954870333050617872) (lf 9003001990056021557284) (lf 18143619751945)) (node (lf 93696104730989123407855654) (lf 6715398552731947221016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482325) (lf 860277697908342792) (lf 16443482325) (lf 16443482325)) (node (lf 17249018101) (lf 1098999263142862940) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1409359877) (lf 17249050873) (lf 1062924286098374664) (lf 1409359877)) (node (lf 1237135) (lf 95668451147822) (lf 1062958370958917680) (lf 1237135)) (node (lf 516155) (lf 6715398561528040243240) (lf 516155) (lf 516155)) (node (lf 138553297944732) (lf 1004403881905946644) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 80396297311661228071944203) (lf 3359035) (lf 945832893065166860) (lf 80396297311661228071944203)) (node (lf 26940786663433) (lf 1135020368882270286) (lf 9002902928456405270596) (lf 26940786663433)) (node (lf 99740291233316286277107722) (lf 9150512897748741242926) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 1098983323848310826) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3285391) (lf 6789149506826970382372) (lf 3422724115)) (node (lf 855780147877691534) (lf 9150404794865009737744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223377) (lf 1135012667535917120) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 1004417079266902084) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393353) (lf 878307490654584856) (lf 891803990382575654) (lf 12416393353)) (node (lf 1515577) (lf 837753098675372056) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 882810539452432392) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 9002641686692668473352) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074183301) (lf 3440913) (lf 8707809033486695284744) (lf 11074183301)) (node (lf 6510092321) (lf 1135007172595253302) (lf 1099008059235991600) (lf 6510092321)) (node (lf 140750441922744) (lf 7822257249148155150376) (lf 140750441922744) (lf 140750441922744)) (node (lf 942181) (lf 1062930883168428052) (lf 942181) (lf 942181))) (node (node (lf 42333143932933) (lf 3260741) (lf 8707800028486463782924) (lf 42333143932933)) (node (lf 828755251310133384) (lf 136350381572192) (lf 9002920943954426413126) (lf 828755251310133384)) (node (lf 51132458688525) (lf 7822284278442500816950) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726091) (lf 129755190755376) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944596496403) (lf 3416479) (lf 891802890870849572) (lf 15944596496403)) (node (lf 63225878470707) (lf 954842291477512208) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410819158163) (lf 963883576398102606) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582645) (lf 945864786217418822) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 878297595318222876) (lf 801734196187250730) (lf 12550627467)) (node (lf 16711622839) (lf 981868288093667352) (lf 16711622839) (lf 16711622839)) (node (lf 16644751512) (lf 1062924286098661384) (lf 16644751512) (lf 16644751512)) (node (lf 114852675792889672658288700) (lf 738665109706276872) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 7453223273088327909388) (lf 13356032135)) (node (lf 1466531) (lf 1135009371618508858) (lf 7453376419664914595896) (lf 1466531)) (node (lf 5704818693) (lf 963862685677174824) (lf 5704818693) (lf 5704818693)) (node (lf 1925283) (lf 909817291058266148) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3244369) (lf 945837291111579668) (lf 9731956871)) (node (lf 4094042155) (lf 7084252365015470014480) (lf 4094042155) (lf 4094042155)) (node (lf 1695823) (lf 864793389479493690) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 1099000916571226162) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295474325) (lf 878285499884830736) (lf 945846087204700196) (lf 14295474325)) (node (lf 16443138213) (lf 6420169582758764707864) (lf 16443138213) (lf 16443138213)) (node (lf 64327135158293) (lf 105014769737770) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 1062972121162809418) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736230924) (lf 1134996726765027356) (lf 8707755008982864412714) (lf 85837127663781805736230924)) (node (lf 9150449853405433495704) (lf 9150368772665060474908) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 9224371956933029675162) (lf 76970042294284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 765686707470549000) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1138823) (lf 2023647) (lf 7231952413996934955016) (lf 1138823)) (node (lf 188431) (lf 837765199141748782) (lf 120952453562416) (lf 188431)) (node (lf 4362575931) (lf 981870486714155036) (lf 4362575931) (lf 4362575931)) (node (lf 68725718556749) (lf 1098983321835044876) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 6198790635083801870468) (lf 3440943) (lf 1062926485121531916) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 119859854393420) (lf 990902974870536252) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 864786792409727022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547813) (lf 105014769352746) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 3375457) (lf 7748524305053594992660) (lf 114908697059469)) (node (lf 11068532865973654683660) (lf 7084333429808762830864) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8781650092566125265038) (lf 1116998268757835840) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986913395) (lf 115461539381308) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330428900450345598984) (lf 107212048171024) (lf 8707628905994274553894) (lf 10330428900450345598984)) (node (lf 101717107957927) (lf 7600842268271616311320) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416725) (lf 860280996443275272) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 6051162634893771505672) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2483134469) (lf 17249018049) (lf 7748515291257270468616) (lf 2483134469)) (node (lf 1826959) (lf 1135002774548742190) (lf 990902974870536240) (lf 1826959)) (node (lf 1564859) (lf 7600842277067709333544) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 882786897200971796) (lf 794719) (lf 794719))) (node (node (lf 13624254603) (lf 3522875) (lf 7453367388276404027404) (lf 13624254603)) (node (lf 31338833158153) (lf 116561319559252) (lf 8707773037675025088580) (lf 31338833158153)) (node (lf 981897982089117834) (lf 9298113871936450363438) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040037) (lf 12818284592) (lf 2040037) (lf 2040037))) (node (node (lf 5570453523) (lf 3309941) (lf 765702099828031524) (lf 5570453523)) (node (lf 3288719401) (lf 837748701971038224) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 1135020364117164108) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 990899682979577924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959660571) (lf 954870333587488792) (lf 8117459196424061763622) (lf 3959660571)) (node (lf 31339772715033) (lf 864774697781821464) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430036119) (lf 891787499385962504) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 666607514862911496) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1105927) (lf 3277077) (lf 9003074032256896827400) (lf 1105927)) (node (lf 10805780625) (lf 102265520750650) (lf 9003001997752602951730) (lf 10805780625)) (node (lf 1597507) (lf 7822284270745919422504) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 105014366699556) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 702640716170477700) (lf 3457353) (lf 9003074034455920082956) (lf 702640716170477700)) (node (lf 7181033515) (lf 1135043456478969976) (lf 9003002008747719229510) (lf 7181033515)) (node (lf 44535388872717) (lf 9298023804341949300790) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250187) (lf 134148203995184) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981044251920580612) (lf 3359103) (lf 990882084149395492) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 1116971880478769168) (lf 12550856883) (lf 12550856883)) (node (lf 133605361344659) (lf 963886874932985940) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549861) (lf 990900776048754758) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 864780749122306076) (lf 7674674290458467172394) (lf 1286173)) (node (lf 101717107875993) (lf 9298275989428408090648) (lf 101717107875993) (lf 101717107875993)) (node (lf 67626072694859) (lf 1099000913752653832) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 8707601867903835865096) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1677795335) (lf 3490079) (lf 9002749775282748817420) (lf 1677795335)) (node (lf 10773348921001831055364) (lf 927847087293972544) (lf 9002902921859335503928) (lf 10773348921001831055364)) (node (lf 125358554259650) (lf 7084369475098456277038) (lf 125358554259650) (lf 125358554259650)) (node (lf 8929278100447367282850) (lf 945846088077295652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892706443) (lf 3277139) (lf 7231952420594004721684) (lf 13892706443)) (node (lf 2885984269) (lf 702640713149677584) (lf 2885984269) (lf 2885984269)) (node (lf 61028197556295) (lf 954865381221695546) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958095) (lf 891817741928415288) (lf 1958095) (lf 1958095))) (node (node (lf 5838675991) (lf 878294295977984016) (lf 7748515306650433257508) (lf 5838675991)) (node (lf 16443187349) (lf 9150287705672744402968) (lf 16443187349) (lf 16443187349)) (node (lf 64327135043605) (lf 12818571324) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1004418179583852624) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682645) (lf 878301994170105896) (lf 8707854088174666743850) (lf 121506840682645)) (node (lf 33539064422427) (lf 9150404801462079504412) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555817045) (lf 882782499154460684) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 8707628889501600137224) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204363) (lf 9445859000902036996286) (lf 8707691939896383438856) (lf 1204363)) (node (lf 1319063) (lf 95668450983982) (lf 909834881834975280) (lf 1319063)) (node (lf 8389107771) (lf 927827291588378652) (lf 8389107771) (lf 8389107771)) (node (lf 105181121531399715726983244) (lf 738671709124853780) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 756688309946753158) (lf 3309875) (lf 7231952416195958210572) (lf 756688309946753158)) (node (lf 8486285992611741450374) (lf 136352529055820) (lf 1062963868517138492) (lf 8486285992611741450374)) (node (lf 5436383241) (lf 954858784151928878) (lf 5436383241) (lf 5436383241)) (node (lf 6912794663) (lf 93464864194602) (lf 6912794663) (lf 6912794663))) (node (node (lf 114909770817673) (lf 3490145) (lf 8117477200926966628372) (lf 114909770817673)) (node (lf 25841409253391) (lf 8043564121643404345360) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 9298086860234290741312) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986896979) (lf 129755190755388) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416393367) (lf 878287699444989976) (lf 882796790993518630) (lf 12416393367)) (node (lf 100617327796375) (lf 9297942723055982067736) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 122604673695752) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 6789032397843495747592) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3260675) (lf 7674737322161552801800) (lf 4630814725)) (node (lf 2214830097) (lf 878307492667850806) (lf 990906273405468720) (lf 2214830097)) (node (lf 35738222010417) (lf 9297942731852075089960) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035))) (node (node (lf 13624369291) (lf 3440961) (lf 7674737324360576057356) (lf 13624369291)) (node (lf 11342766245) (lf 117658683703382) (lf 8117513256112264724548) (lf 11342766245)) (node (lf 44535388921925) (lf 1116988373153349678) (lf 44535388921925) (lf 44535388921925)) (node (lf 136354878750888) (lf 108864469516336) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 14161191059) (lf 3424633) (lf 7305676355290286866468) (lf 14161191059)) (node (lf 26941189333009) (lf 7600923328666862616592) (lf 26941189333009) (lf 26941189333009)) (node (lf 50033618214931) (lf 1135023662652096588) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 1062957271447494724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107127819) (lf 107212585041944) (lf 93462515286058) (lf 6107127819)) (node (lf 66524816023593) (lf 981868287690899480) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711868629) (lf 1004417075240370184) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 7674512142180183867400) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 8707529812508821061644) (lf 9597689991)) (node (lf 1335331) (lf 954865386523361338) (lf 945857082320977976) (lf 1335331)) (node (lf 680003) (lf 9298023796645367906344) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 105014366797860) (lf 1876163) (lf 1876163))) (node (node (lf 85771370446980) (lf 3391821) (lf 747678905225494548) (lf 85771370446980)) (node (lf 129205167055019) (lf 6715299469142098378768) (lf 8707809069770579001418) (lf 129205167055019)) (node (lf 59929625468997) (lf 927841585239539766) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 3473791) (lf 7231952429390097743908) (lf 10268876947)) (node (lf 16308986035) (lf 954842292282884112) (lf 16308986035) (lf 16308986035)) (node (lf 8929206032956583854226) (lf 1135024762163822678) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 1062972120894373958) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 927848736091652124) (lf 909820588183748650) (lf 33537050976269)) (node (lf 12953526425) (lf 9297915703657241051164) (lf 12953526425) (lf 12953526425)) (node (lf 121510733439179) (lf 860277698176778252) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 6789149491433807593480) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 22541666230281) (lf 3260709) (lf 765688906493804556) (lf 22541666230281)) (node (lf 1368103) (lf 963877535526600768) (lf 9003002001051137835064) (lf 1368103)) (node (lf 1026937276495052932) (lf 7084387489496965791790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 1062939679261450276) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 909808493555843092) (lf 7600842263877932630150)) (node (lf 7315218445) (lf 6715371526736136437776) (lf 7315218445) (lf 7315218445)) (node (lf 100949364644900102929432590) (lf 9150512904345811009594) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 945860937456959544) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282175639) (lf 837748699420712976) (lf 8707755005684329529380) (lf 12282175639)) (node (lf 134152768077972) (lf 7084306412609045069848) (lf 134152768077972) (lf 134152768077972)) (node (lf 14832804051) (lf 129755190755423) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756623476) (lf 990907373118521426) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8117288054694580748428) (lf 878307491728326696) (lf 882803388063301680) (lf 8117288054694580748428)) (node (lf 94905178124558541550665770) (lf 837755299040804892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294605) (lf 1004411577950584844) (lf 51133398294605) (lf 51133398294605)) (node (lf 909407) (lf 74770817613832) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 155655) (lf 2105567) (lf 945830694041813000) (lf 155655)) (node (lf 270363) (lf 981891932425502760) (lf 891813885987192880) (lf 270363)) (node (lf 138001260109979) (lf 7896071240443822080028) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 945832893937762316) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 84122371432583) (lf 3326247) (lf 76969840869388) (lf 84122371432583)) (node (lf 56628540203047) (lf 1116998271643877440) (lf 1062957271447273532) (lf 56628540203047)) (node (lf 6912925767) (lf 9150422825756193669166) (lf 6912925767) (lf 6912925767)) (node (lf 2007269) (lf 105014500917286) (lf 2007269) (lf 2007269))) (node (node (lf 44533509398537) (lf 3359067) (lf 7453367392674450538516) (lf 44533509398537)) (node (lf 7315365937) (lf 7822176171160722800656) (lf 7315365937) (lf 7315365937)) (node (lf 114912858267791) (lf 981886979791339578) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958097) (lf 1099000916973879352) (lf 1958097) (lf 1958097))) (node (node (lf 14429642887) (lf 878307490117713936) (lf 8707809048879858073636) (lf 14429642887)) (node (lf 31339772796967) (lf 756688306724732952) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 860268901815189512) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130805) (lf 1099000918718709842) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 7158066364012550996100) (lf 8658034785) (lf 936823494652952584) (lf 7158066364012550996100)) (node (lf 1269903) (lf 963877534318641198) (lf 1098986069003108400) (lf 1269903)) (node (lf 8389107741) (lf 1116978477548699676) (lf 8389107741) (lf 8389107741)) (node (lf 138553297944788) (lf 860285395295158292) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 5033271307) (lf 3522871) (lf 891789696731414540) (lf 5033271307)) (node (lf 31338833174565) (lf 113260637192270) (lf 7453376426261984362564) (lf 31338833174565)) (node (lf 58829040082955) (lf 7822347324439237607470) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040911047) (lf 990896932791222314) (lf 16040911047) (lf 16040911047))) (node (node (lf 936836693155217544) (lf 3309923) (lf 9003001981259928535060) (lf 936836693155217544)) (node (lf 96218744414351) (lf 7084369458605781860368) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 9150566950839874437184) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 909834883244310596) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715631349897) (lf 878301993096364056) (lf 7305739406784581795878) (lf 101715631349897)) (node (lf 9076653869361651925142) (lf 9150404799263056248856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 105012487749640) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255135803) (lf 7748263089678137262088) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10000375941) (lf 3457291) (lf 8707773004689676255240) (lf 10000375941)) (node (lf 6509830169) (lf 981891933365026870) (lf 1098993765584617520) (lf 6509830169)) (node (lf 96718788228421268288176160) (lf 9150404808059149271080) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 12987084341976450695200) (lf 1004418175557320724) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 1946296333) (lf 3178821) (lf 8707773006888699510796) (lf 1946296333)) (node (lf 12416524453) (lf 119859854442586) (lf 7674755370644922777670) (lf 12416524453)) (node (lf 59928551710789) (lf 7822257256844736544822) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 115455096930352) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161436819) (lf 3219847) (lf 828752495148138532) (lf 14161436819)) (node (lf 35737416572945) (lf 9150449830861283524624) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410953392339) (lf 138546787385420) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 909835982755938374) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 756694358065217564) (lf 990885382684278826) (lf 14698127515)) (node (lf 12953526455) (lf 9150512885654113337368) (lf 12953526455) (lf 12953526455)) (node (lf 14363033752) (lf 990866691188293640) (lf 14363033752) (lf 14363033752)) (node (lf 68727329235005) (lf 6272631650169745866760) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 738667308729532428) (lf 13355835527)) (node (lf 1351843) (lf 102265520914490) (lf 8117450199120411656248) (lf 1351843)) (node (lf 1613893) (lf 927833888658145320) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 891802892548751396) (lf 1892515) (lf 1892515))) (node (node (lf 3154239499) (lf 3457359) (lf 81367887380500) (lf 3154239499)) (node (lf 1053944578863022218) (lf 6198808649475800924176) (lf 8117513262709334491216) (lf 1053944578863022218)) (node (lf 100344237589254090412032012) (lf 1116992771199860790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484325) (lf 1004418177570586674) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268876933) (lf 107214597963811) (lf 891802890870947876) (lf 10268876933)) (node (lf 12416606357) (lf 1116971880478933008) (lf 12416606357) (lf 12416606357)) (node (lf 51132995624981) (lf 105012756471820) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 945866978798223434) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280084) (lf 107212853477404) (lf 8117450191423830261802) (lf 85837127663781805736280084)) (node (lf 106115288604825) (lf 7600842270470639566876) (lf 106115288604825) (lf 106115288604825)) (node (lf 120410684874907) (lf 122604942131212) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606910172) (lf 765686706665242632) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1204357) (lf 2056415) (lf 801715504489578504) (lf 1204357)) (node (lf 221207) (lf 1135014319756378152) (lf 107756703416368) (lf 221207)) (node (lf 1126004372998078618) (lf 9298023790048298139676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057741) (lf 1062954524816015372) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 92918464454789) (lf 3457325) (lf 936825693676109836) (lf 92918464454789)) (node (lf 100617059377319) (lf 113262784528460) (lf 1098987168514752572) (lf 100617059377319)) (node (lf 963883583311200390) (lf 7822284274044454305838) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676933) (lf 1062940778773078054) (lf 15906676933) (lf 15906676933))) (node (node (lf 82209907429036952849072136) (lf 3539291) (lf 8707745989688981749780) (lf 82209907429036952849072136)) (node (lf 7315169293) (lf 9297915697060171284496) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092566125297862) (lf 954868679756578880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105553) (lf 108858027065404) (lf 2105553) (lf 2105553))) (node (node (lf 31337759285257) (lf 963877532305375248) (lf 9003074047650059616292) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 6862972505321892069400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803989) (lf 738665112055087112) (lf 14832803989) (lf 14832803989)) (node (lf 17249018101) (lf 1099008064269221996) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 2483101701) (lf 2105597) (lf 1098953083654209544) (lf 2483101701)) (node (lf 1564823) (lf 107214061436974) (lf 1098987168514752560) (lf 1564823)) (node (lf 516151) (lf 6862972514117985091624) (lf 516151) (lf 516151)) (node (lf 1135028616763703452) (lf 81368088805396) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 9597722763) (lf 3391803) (lf 990868890009960460) (lf 9597722763)) (node (lf 31338833174537) (lf 963886881576763476) (lf 7674755369545411149892) (lf 31338833174537)) (node (lf 129207314800843) (lf 9298086850338686091310) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 1098971775352168490) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 3482023) (lf 747687702123823140) (lf 5570207763)) (node (lf 1071961176664260774) (lf 9297978747454954586128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396644407632502292496) (lf 9298276011418640646208) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16846315731) (lf 945863680263340100) (lf 16846315731) (lf 16846315731))) (node (node (lf 6789122479188201341064) (lf 89620398833688) (lf 1062940778772791334) (lf 6789122479188201341064)) (node (lf 35737953558569) (lf 9150422813661565763608) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650899) (lf 882780300131205128) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 6051198663690790535176) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 9002956938666584981512) (lf 13221666949)) (node (lf 10805813401) (lf 1135014320695902262) (lf 828760191998033970) (lf 10805813401)) (node (lf 1153027620231119008) (lf 9150422822457658785832) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 827459) (lf 1098959680724262932) (lf 827459) (lf 827459))) (node (node (lf 5167620109) (lf 3293509) (lf 8117513225325939146764) (lf 5167620109)) (node (lf 1400875) (lf 136352529055840) (lf 8707800060372300988486) (lf 1400875)) (node (lf 59928551710733) (lf 8043645207327418089526) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 129749620613168) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190542357) (lf 3441021) (lf 909817289648767012) (lf 46731190542357)) (node (lf 11289920815357227327522) (lf 963849490866470928) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 133605361377491) (lf 981897974907617358) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 945864779774967878) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 8707664936990316838954) (lf 14698111115)) (node (lf 106115288719529) (lf 9150566928849641881624) (lf 106115288719529) (lf 106115288719529)) (node (lf 16644735128) (lf 1062972116733624328) (lf 16644735128) (lf 16644735128)) (node (lf 114852675792889672121417788) (lf 7453223270889304653832) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7674584201973245181964) (lf 7305658333200028598407)) (node (lf 1351717) (lf 1135014320964337722) (lf 7674737348549831868472) (lf 1351717)) (node (lf 55531042086981) (lf 981877084186689576) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 936853736860024868) (lf 1990851) (lf 1990851))) (node (node (lf 11745239183) (lf 3162451) (lf 990873288056373268) (lf 11745239183)) (node (lf 3288686605) (lf 702640711807500304) (lf 3288686605) (lf 3288686605)) (node (lf 44535523139655) (lf 9150449853951027707962) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 105015708975160) (lf 7449731119) (lf 7449731119))) (node (node (lf 7822122132367603810436) (lf 734172510832263184) (lf 990882084149493796) (lf 7822122132367603810436)) (node (lf 16443138197) (lf 6715317487938654404632) (lf 16443138197) (lf 16443138197)) (node (lf 64327672045637) (lf 12818571312) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 1098989367538212938) (lf 16577880279) (lf 16577880279))) (node (node (lf 86322065875085) (lf 1135014318951071772) (lf 7674755355251759988778) (lf 86322065875085)) (node (lf 1531963) (lf 9297942725255005323292) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 105012756185100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 7231889363602151653384) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1204359) (lf 2023615) (lf 7305739390291907379208) (lf 1204359)) (node (lf 778263) (lf 878304193596047406) (lf 129749620326448) (lf 778263)) (node (lf 35738222026781) (lf 85768350040092) (lf 35738222026781) (lf 35738222026781)) (node (lf 51132995575837) (lf 1098955282677751820) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 684626317392527492) (lf 3457327) (lf 1098955282677366796) (lf 684626317392527492)) (node (lf 100617059360903) (lf 10939531340) (lf 1062960569982206012) (lf 100617059360903)) (node (lf 5436399685) (lf 9150449847353957941294) (lf 5436399685) (lf 5436399685)) (node (lf 15369543845) (lf 860285396771553322) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417976457) (lf 3408225) (lf 8707754996888236507156) (lf 88520417976457)) (node (lf 1433647) (lf 783705505100316688) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1135012667535753280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 120959097602108) (lf 8255348851) (lf 8255348851))) (node (node (lf 84122774184073) (lf 1116999919636250640) (lf 801731996492890150) (lf 84122774184073)) (node (lf 101717107957911) (lf 7822203197156533583896) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 765686709819359240) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105593) (lf 6272523563778688778248) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630618117) (lf 2105537) (lf 8117450172732132589576) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 1135014320159031342) (lf 1062960569982206000) (lf 8191210140627507527822)) (node (lf 1564855) (lf 7822203205952626606120) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 1004410478975811604) (lf 778331) (lf 778331))) (node (node (lf 11476787339) (lf 3350935) (lf 7674728317161321299980) (lf 11476787339)) (node (lf 31339370061833) (lf 1117009268907638868) (lf 9002920942854914785348) (lf 31339370061833)) (node (lf 1053955576127045770) (lf 8043744282121173909550) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1876137) (lf 107764957872176) (lf 1876137) (lf 1876137))) (node (node (lf 10134659219) (lf 3342709) (lf 6789167521225479897124) (lf 10134659219)) (node (lf 4362477615) (lf 9150422809263519252496) (lf 4362477615) (lf 4362477615)) (node (lf 50033618231379) (lf 981901273039798348) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 990899676537126980) (lf 2007157) (lf 2007157))) (node (node (lf 6107144219) (lf 963859940656201752) (lf 8707773021182350671910) (lf 6107144219)) (node (lf 66524279136297) (lf 9150449835259330035736) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577650839) (lf 1004411577682149384) (lf 16577650839) (lf 16577650839)) (node (lf 16846250171) (lf 666607515668217864) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3293461) (lf 6051198665889813790732) (lf 2617319431)) (node (lf 12953329817) (lf 107214866579514) (lf 882806686598266936) (lf 12953329817)) (node (lf 565315) (lf 7896071247040891846696) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 122606552743972) (lf 1892581) (lf 1892581))) (node (node (lf 702640716170477700) (lf 3162443) (lf 738671705970737172) (lf 702640716170477700)) (node (lf 3959775243) (lf 1135043458626453624) (lf 8117504252211544850506) (lf 3959775243)) (node (lf 59929625501773) (lf 954863182198439990) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250155) (lf 134155384815664) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 1062939679261065252) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 1134986279256686608) (lf 12282388627) (lf 12282388627)) (node (lf 8929206034056162730178) (lf 981901273442500692) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549845) (lf 1004423676470984774) (lf 16980549845) (lf 16980549845))) (node (node (lf 15944730714125) (lf 878307490923020316) (lf 8707691958588081111082) (lf 15944730714125)) (node (lf 136901614297257) (lf 6420223628153316507676) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961242) (lf 860268902083624972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 9002749773083725561864) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2751537159) (lf 3522847) (lf 6272640659568023879692) (lf 2751537159)) (node (lf 11342749829) (lf 927848738507571264) (lf 8707800052675719594040) (lf 11342749829)) (node (lf 116561454579844) (lf 7822239238048180518958) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876069) (lf 990896932388569124) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3293523) (lf 7748461254658811691028) (lf 11745222791)) (node (lf 7315218469) (lf 9150287701274697891856) (lf 7315218469) (lf 7315218469)) (node (lf 43435743043599) (lf 102261024456762) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958063) (lf 1004411580903374904) (lf 1958063) (lf 1958063))) (node (node (lf 5838921751) (lf 783715955024183312) (lf 8117450188125295378468) (lf 5838921751)) (node (lf 16443023509) (lf 6420223625954293252120) (lf 16443023509) (lf 16443023509)) (node (lf 12544308438262509879364) (lf 107764958093380) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577650871) (lf 1098992671106433104) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682637) (lf 837761900606865448) (lf 9003001993354556440618) (lf 121506840682637)) (node (lf 32439015923739) (lf 7084387479601361141788) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817037) (lf 1004410478438940684) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007711) (lf 9002776794681489833992) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1335435) (lf 2105473) (lf 9002839845076273135624) (lf 1335435)) (node (lf 1319055) (lf 107214061273134) (lf 936856480001851440) (lf 1319055)) (node (lf 68723570860061) (lf 8043735265026314502172) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 1004392886789505044) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 756688309946753156) (lf 3326259) (lf 7305739392490930634764) (lf 756688309946753156)) (node (lf 8486322021408760414342) (lf 138551552344140) (lf 990907372917112892) (lf 8486322021408760414342)) (node (lf 180325276237832) (lf 981880382318805038) (lf 180325276237832) (lf 180325276237832)) (node (lf 1958119) (lf 882810541734133802) (lf 1958119) (lf 1958119))) (node (node (lf 720655664502898824) (lf 3514795) (lf 8707773011286746021908) (lf 720655664502898824)) (node (lf 91276186993368266130636814) (lf 783705506442493968) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523155985) (lf 9150539929242110165056) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255332403) (lf 134153237332028) (lf 8255332403) (lf 8255332403))) (node (node (lf 88520954912905) (lf 878294296514854936) (lf 936839987327270950) (lf 88520954912905)) (node (lf 135801968418983) (lf 6863008534118911098904) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 860285394489851912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615731) (lf 630578718649188360) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 7748524298456525225992) (lf 9463472261)) (node (lf 4362346525) (lf 107214598144054) (lf 1062963868517138480) (lf 4362346525)) (node (lf 35738222010401) (lf 7084369471799921393704) (lf 35738222010401) (lf 35738222010401)) (node (lf 1827031) (lf 909808494965243924) (lf 1827031) (lf 1827031))) (node (node (lf 13624500363) (lf 3473729) (lf 8707754992490189996044) (lf 13624500363)) (node (lf 101716168335497) (lf 117660831187030) (lf 9002956971651933814852) (lf 101716168335497)) (node (lf 51132727140427) (lf 1135002771931267118) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925227) (lf 122608834625584) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3449251) (lf 7453250307880231714852) (lf 12013723795)) (node (lf 35737416622097) (lf 7822284257551779889168) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222141603906) (lf 117654187327564) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 1062972120760156228) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107389979) (lf 1116982327987077144) (lf 882798990016774186) (lf 6107389979)) (node (lf 66524816023577) (lf 83569326784536) (lf 66524816023577) (lf 66524816023577)) (node (lf 14430150809) (lf 945860934235734024) (lf 14430150809) (lf 14430150809)) (node (lf 68727732084845) (lf 7748299118475156291592) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10134560903) (lf 3473689) (lf 6125057699778824273932) (lf 10134560903)) (node (lf 303139) (lf 954870335869190202) (lf 1062950674377441336) (lf 303139)) (node (lf 1614019) (lf 954855485617045544) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 882810541331480612) (lf 1876131) (lf 1876131))) (node (node (lf 85771571798148) (lf 3457357) (lf 765693303735009300) (lf 85771571798148)) (node (lf 129205167022219) (lf 7084234350616960499728) (lf 9002956974950468698186) (lf 129205167022219)) (node (lf 51132458639373) (lf 9150512902146787754038) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792478797) (lf 1004410480989077554) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10537312403) (lf 3506559) (lf 7305739405685070168100) (lf 10537312403)) (node (lf 102816619585683) (lf 9298113855443775946768) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 1117012562409160794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1098987168514957382) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 954870333855924252) (lf 936842186350624810) (lf 51129237020685)) (node (lf 16711688377) (lf 6715398554930970476572) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139091) (lf 738667311078342668) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527069) (lf 747672308961034248) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1677860873) (lf 3309861) (lf 7231889365801174908940) (lf 1677860873)) (node (lf 30239724216359) (lf 981890282822516800) (lf 891820483057057852) (lf 30239724216359)) (node (lf 1630279) (lf 837765193303277614) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1062972118612672548) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3408215) (lf 945837291111677972) (lf 1187857)) (node (lf 4094042149) (lf 6862945479326081286160) (lf 4094042149) (lf 4094042149)) (node (lf 114912858300615) (lf 954865382027067450) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 990896933730746424) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429659287) (lf 837759150552727568) (lf 8117477209723059650596) (lf 14429659287)) (node (lf 1098979476094877844) (lf 756688305382555672) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14295916741) (lf 134153237332063) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259515448) (lf 1062964973599031378) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 990879889489084564) (lf 107213658619944) (lf 891810587452260400) (lf 990879889489084564)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 909804096918732812) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 882780298319101960) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))))
set_option maxRecDepth 524288 in
private def p37560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc20b941b836a079aa0ac1cf01d608da47fc8270c72505429b89071212255c4a6891511fe191c10485a8a8331a1435e5417904e183461f82411242079c435c8c510d54ff612693fca82b06fc3d385370bad504e12a81aea8231ebc206464b8c6a192a23dc04508f5503e31f85c4a81b1a9435e540b8de61bc433a5409886e05f41d154078482183431a88270c8e1df49f8c919127b24fc49e4c3f8c6a0904306864696f34fc461f8b7d07662de261fc3bf077230fa9f8c3c1076e0ef45d04f939f26267c1df89fc9f270f041de89ac83c74fc4a0381e103c63e4aa03cfc103ba3ea29f8cfb71f3e077c81553e3898e138486453b58d2e4ed2893d127258615ac974455b8e66156a623cc4727e12ffe9f18c0d082a2ffaa02ce511f0e15ac7a25403a44e43cc2b592468ab7051c2ad5401905e4de43568674a7ff282c54483bb13814ff631a882b0c8e4fee9c19312a7f32a2420b8a6aa7ef118c36c8674a7eb199400d829e881f10d42074cd3843608940d74c4799a60eec1d88c4699a7316c1da8cd2a7e7088c11881aea7e32e9c5c483af176d4fbe9f2824f044a07fa9f6c13d0ab94fae009801b01294fa631f85c8a7cf018414f45578c7a18fc2ab46ad8d5a1aa440e435184ca0d429f2c24f035d4f8e20d842119dd4f86183831120c54f7e232813d0ab54f763d7840ea6f320bc9bc444f9062113a9edc4650ab521164898844a7b328044d983bb14ed4f5e02081a301354f561d4817d27a7061404d53d188c21a8c24852bba55a4adc27792baa79f09a4352829aa79b10cc12b844ea797038c1914411886a10429e4c4350f5e10429e3c1c504014f1636c80bf05cd0cce21c8332a78710cc129844aa7834f04841907d05e242c2841d2ef05da420a9e0d07b210e0bec84a5305860a4c129dfc32f0dff1bfc37d8674a18b43149df90b9098e434a9dfd0c5277e131485d53bf8996431686390c509ba42d2960c4cd09924b029dec037277719ec23948cf9226233a42bc91310ad4ee61e08740a76f234442cc8b710b14ed602880dea0a7412c8298569206d4c663579318a7671a14352938ca76320c42284447904610ac1268423088d4ebe4128444a75b096422853ab89aa040c5a953a9824e214a44cd38d105a20723ccc78b0f322072093c94511310486093821f02414b169d486810cfa4b129d4d1790cf245ea9d3c1470abd0e3e217838ea74b1a2c06f538188564e029d1c46100ce03ec24a53a1872a4c629cfc68b273b012406f539b816a12d29ccc1c7038612d29cbc63f26464e5601381c1046d4e4e45c889192ae22429c8c6350c9207949c7c91710cb2534432538d8f561ea433a427ba2a2467c154900481bf099c13d40db81b6003406f429d84d20a729c4c0b5096d4c661349318a5b348fc2639230a183430495c9389255d430686084c9098e4332860d2d909c24302229c43308a54e2e0db85d8a713133c26390b68a27190407d8512a70f02d425c53858f62152c2f653839182247648f891ca7030934224537f808e04dc013537d8f4e06fc1ff537b886a1edc9bcc6f11039081631e84350f722072101c203043608129bbc575025a055a9bac3bb076a33229b9c6f70e214dc63d7881ca6df20bc3f0536d83aa055a9b5c0d503de07cc11b5369919624ae49c892aa6cf045c06a53658f8a1d0a41fc83f12661d0a9b1c77703120e9a23cc021001a11e29b0c19f032e08da9afc67f007615d4239535d8e121c0c40e535b8ada04bc0ab535984820864323886d12ae24529abc15726ab21f442ac92d10a91e1e3c3878d10394d4e0ba875f26a306543c1934f90c2247c4a0534d8dea1c429a5c21f043a0ccc40983a8a6931b3c33a802105cd4d1e37b8332a68b10bc0b9876107221e0c9a1c8a112ae24ea9a0c7ad0bd94cfe99f830306023eaa99fcf9506123f5204fc0b301a9027604f800b01394cf63c4933b8f2e207209cc46302714ce635282c1073201a414f41398db202fc25b4137827204dc11b45138e02144a99bc4390e020cca198c4390661450e32087010a2d1fae17d91428fd31fa440087eaa66b05f41e581ae910f190428948439086221a46bc94511ad237e49788dea653117c99453338996488a998c17f046d23d641f88f4913720fc44d532f88be164c23b4885928e2212994c69326514cb622f868908f14ca62ce847a865b10e4196402b806200bc015802926524c9c834532b88be11ea994c68b0d1241a2441c94511054c9e22f8478a64b246c427c92f109d4c8e0c18187004d4c860c28181004d05e60bd8179004d11462198450a63f1eb40e385eca63b038c19f810ea6371a14388531980da0a7a98bc25308a14c56456895712914c4e2158446a62302240478026a61f4c3483d830f23914c36181830105d6420a985d06322ae0bf489a530984d20c9c1705075a31e45641849074a60f0c3c1819096a60b0c2417791e2a60708741128200a603070c0e384b8a5ff201c402846108c6145a97dc46308be4bec94b92fd89c24a0297dc4cf09924a1a97cc21f044e080297bc56f0ac649ea1b0c2690cc60d8415052f5901220040e2840ea5e7149c294851b16b14bc60328069046d415e025847c806b4bc401a802b005e415a01ad2f11f5e00d47c952f1805a00cc01c8f94a5df0c4418382fb20f54bb617d8307061a44d2975c24d0889) (ReplayFast.packedGroup 6 0x4c9432554b991222122a5bc09304aa52a4a5ac22d035d52ce3d384a30bb152c699083a8a95f03a427e54ad8f7217c21f3c25707ce114aa55c4810eca05dc2d554a98126095408f54a782fa0e9aa52d06f21020bac84754a3867e038c42854a1808e035a428d31310a20432a4fc1d10bdd21be432886ea93b1f3c435c86b12a5526e0df85d8a93305f41d4549780c20a72a4ac8230c1e1b84a0ad4150c91524e352829ca92306b404e548f90a24c4aa46c1c70bdd522e3578492a9131e8c2ec5487849e05940fe548583a21ee42f75483829e079aa40c401059e0cc2a3fd47928fb230448e864a90a32144460547b81de0cc2a3cc82b262551de9c781e8a8eb03bca2e547390564c4ca38d3830c9151be34386bca8db06d40f4546ba44613548495469816a0372a33c4d3211151960f4938f0c91518e2518481258d5186240849ea8bf4efc04c545d8dee0cc2a2dc70106610c8e3778322a8b31a8c35e54578d1211d2a2ac8f5119950d63d185d6a82b1f3ca00c933122d4ffe460891d28494f864918914a7ab210448a53cb84a6114a9dfc05d00be08da9dec00910e54eee10c8926a7671bd428a492f8f4624ba9d7c0e5021d4e468a5867f22b14e2e3099452a6f315a487453778dee0cba45ac8b512414dae49987d0a6b31f3433c87cea69709a4a00432b88720caa9a4c04726d54d1631a935891ff1d7c47f531d886e4f52975c439277d4b061209390a10709a4a1a4f93860a420a323c8270c8d311e135934896f31a049b2495f87724d124aec63d2829256e26792c092b313849de47ab8f564de24abcf9327fd255618693e0929b10c49e5494b96f2311a4a3c2692765251621593ae927f115c9dd4939906e1c42497c6372715247e110934a922700ec9bb444988561122190c43106412436124931c8c9318d43244391885e0e42146c26105190a2e130828a864710c4191431f88620c7a255c45b09550e4e2178392871b10bc1c643fd885a0ff2192c431064909d612f827486a709941a9434f84ca0d3a462c42b25d51116215844488e7115c239454388ba150a29fc45d0a7d150622e85408bb318dc2ec44fb8c7613ea436c8c510d9230e46288c2916b231445a48a7918a229a10cc91f043121a648f886891d3247c47448b7923e2432428c91f10a1218648f8860910322dc440489f916e227a004c913001123de48988f6815b24bc05648e7925e239a46ac92f11a9225e4978896911f24bc44748fb927e23ea480c93f1201234e49f88d2926725344a54909929a242246ec94d11b922be4a688ae911b2534446492392ae248a420c9571081241e4ab890691fb255c47e48e192ae2382456c957115922864ab88a0925b24b44994911925a2442454c92d115123b649c88ec91b324e446c48eb928e23aa43bc94510ed20e64a2883891df251447747ff92ba1ffa494c9590ffd249e4af87fe924b256c3ff492392aa1ffa32ac9250ca921de491865490eb24a432a4873924e195210cc875043121c6439821890db21dc10c484790e20862420c86d043102b642380ac80132104004483d907a002241dc83b001120e641c80088b33013c2cc932a87f710b41fd43ff885a0ffa200c42d0801176e31b85da8baf18dc2eb45a78c72169a2d4c6390b5116ae31c85aa89f318ec27c44fd8c7613f2256c45b095912a622d84a88a8b11742a254538c6a191a321c6350c85191631a864488fb117c23e54318c7a50c2a12c24d2849507e15e941ea82310d4a08447b88be11ea9a0c63d2681113e219844ea7cf09a49f3505788be415a9fbc26b27ed4f7621a93dca7db11949f653a18d5e4e829c0c82b27014e662319398a737118c9cd53a78e664e9a9c3c463270d4d7e22b935ea6fb10b49be538988c64e229c2c63d27094d1e21c9346a8a3012c993531f8c464c7a997c04f265d0cbe21c832e8a2f190428b42e184d60b82172c26b05c90b8e13582e28bd318f42f4447788be11da23ac45f08e912ee23184ba896b118c25a44b388c612ca288c6410a21143e320850e8a2b190428a43a5886e0e921d4c43707510eae21b83aa882710d4209440d886a1032205c43508150a7e134829e853709a414d42a184d20a82173c26b05cd4c2605b93088abf11942af455988ca156214cc2690531124e23084928b7718fc2dd43a3886e0e8a1d3c437074d4c5e21a931686c709b41b142e984d60ba224ac461092912462308490891b1184246448f88c2123a25bc463096d12e623184b88abb11942ae444d88661132225c433089517c631e85f08bdb18f42f645eb8c7a17aa2f7c63d0bdd4c062319300a84f0f64a1353f58d224e722abc4650aad4f1613593c48ce719cc9fa544f84a64ec29b1c43726c55136025932ca67309a499c5329809e4ca2a25c12d06a24ea40ab5449824a019414e54478326511648c885d927e2172a21c235103921be4378218911324fc4444905923e2412451c93f1145510612a8124a87f07140fd543d919e24d2a1dc25308a150e612b8450a86f215c49a543580ca50b414e447d8d1e11f2a19c6e50dce19d2a18c1cf26810cae40e832b046d50be13687af0f520d8aa16c0f701e6009aa15c0130cba037aa14c66500360a72a13c4370eda05f41d354258c6a20ac32354238f5a188c3f2455b88ca156aa10c43901de4d1aa0fc2670d4a4e94005829ea83b)) (q (ReplayFast.packedGroup 6 0x10dc21c961b8d5e01b415056198cc2005415056178d9a4e1ab0ac0972c27005406b5611808e07e4a34560f83f203722ccc6890b3158360b185ceac1713fc09c56098bba4e1ab03c5ad2c0b018c24956038d2611d2b00c5610b9d415e3499056abff06941f655fd809657caafdc7270eb5415e2cb9056abf310d421b95f7828e1ccc1b155f58d125742af9c685264d57c62988124abdf10d421c843317560b445c84e8d886a10e4af04e8980a21a5c9954e8780a24cb2742ce871d123a34af682ed1d0957b621a843929a13a3674483071d1957ae38d812d2bd20d4444e812710ae24c40aa83bf0e8157a61d983b12bcd4ee638d812d2bd20d4444e812710ae24c49dc8154abd30ed41db95e782aa5796a1b8740abc70fc41a955d5abaa09d2af0c0b305c1577e01c815526aa09d29efc5ad27bd57762d695db8d46124aaecc721026a150aaebc6930b2211eaaeac7412ba724b443e55d1808a4c9aae7c71b0e814fb639393ecab9b14c49d955cb885a1e9449145538cc612442a955c984d609a419745538aa616eaae3c83707cd53ae39894eaab8b1e943e755c3819208f40f455c18d265142adfc75f0ef956f641c885302a953be07494eeab771d7c0ba85aaaa9f092c072954f0c95240e072890311fa239c48a84fd0fde56b2adcc257089556de0e887b90bd955264119548ab6b03ac0768026ab67070c0e08087811a021c01355b1836a1e941ff52d78bee128c28e92d6ab5f20acad6551784961494a8b55ad849614b432555ab8eca05dc1c854d5884e0b44a6a55a98c2607a2ad3c1750ebe16a2ad2d171205a0acc90b55a386921cdc1c055a187be20d4229549d883e527245ac8b528a5567e32588a7ab1a229c490559d878e112aacdd321004e0d5c1d3559986b6103a9bfc0b304d64dfaacbc0b301b9565612c83db0895564e12081b70bf651dea3b9452ab230b0c199557d877255f2ac7c37f06920e4aac6c3b902e61d841c8558bab1642141819064ab170c3c1849146ab13428c1809162911724ec0da841f0f4a222a2ebc7a30bad561e9e2826b0be202ec0e582e70cd6009aac2c1890b75560e3d19414ab03091c0ca557f8ebe1dfaabec1732ae555ee0e081fa828b43144ad92b309c24b820a0c145028208daabcc5470b9955de0b681faaaeb003400a809aaae7209ca22c247288955c6005801501b955be1ee81aeaadb10d40e28236aad70714208556990021ecc3db931b0ce9541603f9504889f094c1ed844eaa3f0b9437c951ea8f31c0407d8514a7270bd472a4d33a292421c17a91bc9a130b4420a87a7037e51e420088af117533f60598a9b8d9e0b92190c519105e558c12883210c821bd407887110246049428a88870dca1acc068808908c2124c9c3931f0aa24c44566852715350c86ab1944f04a21464a668d090dca559ca7f8cfd0642149c6958cbd082a0cdca7b43219a8a34cc6518d15049a1bbc07482d1082a0cdca3c93930641559e17280b70166048a684d56304a220bc28c94cd0e221acc35b880d0de2559c67e81c527ba53fc3f1826d0e520b94010867499fb34242908cfcaacf1464ab18251105e533445f944f2aca0cdc38886f107de0b8c16884152379559669585211a3522fe65e85211959223e1269478911722b4200431385a21054189888b111e224445f83210fde4c4aab1d56316ce14a46a255638a4e14b45aa556181ca08f429294d7264a0432aafc24b2abb52ec087555b807e03529eac63502ea4f5432555418e025502aacc07f0329555e36b82e6aaab083c20055538f461f3a613d553184e186c6a255538c26183c60c55518082025aaa7c4fb2a9b239c48d554b8c16091caa4d45328021f32aa3c0e501c632b2a0ac82328295516a168332aa87119423185eaaa8303ec199553f838a07faa9ec215021d54ee28993c528b554cea998194a997532c4725539839608daa9bc5ef2a6b089c4435529879e114c40188052a5152760da87a5293a07a2a99c85d108d54c6023809eaa5f21ac3e6552d885a22b442083ff02e20d241d345d7836e175aa95c2270bdd54a614783332a4f08b41d4545b81f6516aa76c43529d9549602093bf004d548ea009452aa43089c092551f8db2221aa39c24d28e54b6696c921ea93f0b9417086d9293d54760a781e4aa37242448b5519a62607a443488c0aa2f03940865515a95623f448a864aaa270a5c1af8026aa231a2c35e550f906e4eb2a86c0d3272d542e44d883ca9a706d4a6955098382070c0135507839208daa69c41f29a554160b98194aa0709649d84851882a2142a80c90911c553fe0e293c8a9fb200c40587e6a9f720942118850a9f3424c84484c5211953de16891bca9eb132491254f38ede2072a78c4a329df1bbc27d54ed8f66103ca75c72d103953a612994e7906e1142a72c6ef0641538ea7184df099a4872a71d223099248d2a70c7b70821537e0da841703d15376427891b0c89536e42094d9922a1912a6bc61310461922a6ac1b529a71e9420054d18d9e0b8aa66c0ef299a0492a67c30121014cc631f933091ab24cc45d485184920d14065885082c3235448d415b82c2056c01354cd85864d1aa65c9010b55532603f810ea98f092c03f94458c9651140ca54c5809611da37dc32d06661bec17354c3836a07a4a60c865122e1912a5fc88111a152f603f81112977) (q (ReplayFast.packedGroup 6 0x3fc153827510fe21147ac88571de205526d9c1291b653bc601e826f086a10dc7808ef106c63d94094936c9de319a43948ebd1de13d9601f8435086e0d8c790c01d01b93c060c583ad165209f421b84331ba21e44790471787720efc38b841f19853be639b83ad07051c5e39b95f9069210d421b843307720efc6618ccd036a167c2f981e910c622b41ff95b10e2e1d0a77acdef1c970bfc6f24d879b3e00f41e295f926a6361c6b38e051bae37ac05483691c29361e01e95f91652361c7258ef51df215d413a887910fe21f444188cf125a4d7c77f8dbf00ae12747b9870b26ca3dfc78a8b79098e19447b2828b2c5e0c647524eff84ea21e4477812f01521c6431c85429df30da46e8849d1eee1c2c76983031f1d3bd601e826f165209f46b98efd1b4202a478184990d0e3bd43c886a31db1392e6c3803d2bf20464b0e8d731dfa3be4097856b01523c0c343872904ea3bbc43f8857119e055c23981e109a63bfc7808e2b8fbe1e442c6875a815302a413a4d879c56392c6c3961d859610dc21981ad0f360fb2725ce250466088403881250e160c0c725535396520a949a98de4a6cb3b146b780a8a6a72ca47c5c2a51d1a3a541798eb49b3f367c6f940a98e3215b4097845d16520984214887910fe21f44778857125a150c2a2935b02aa1d043a1875f02ea1e8c30381b7047620843c193531282015c45b8219107202a42ec4f5980ae063c0424d9f9b3e3ada7a6c56d0e324d926cfce8d05d63a7a1e2d64d0cd20f146f98f091d7a24de1798e9e878b0d9c594803d078a24dc440827511530a941538eb2878b593432d86690e260dbcafc83c51c0a38546f785690e862de43de86e91c1d0f16b2686690e2604ec1b795f9008e0f144548ebd1de21d0c7a68e9b0f8e367c7534f4d85e63d2e1758eb49e570ecc1df8b8c9de33c7c1798eac9d7b10d421c96329b3f07e42c781a302dd22a6023856111523e0c2b1963f1f1522a62b080470ad215bcb1f8f7a878b011c01e83672c9a1c4c09d836f2bf23cac13a8ef110fa22a46cf8ebd0ac23d2c2b4856f1e2a3dec0fc816f03160f1421e8ec49e973af42b0803d1e5609d443e88a9008e3e0c78f85631f1607e40b7818b078a10f47694ebd807a3cac13a887f119e09bc594827d08e61d0478f8dd1093a3ddc16684330e163e3c76984dd087a3e2c2c78c549b3f0d9cb2687130692367c75e87409e572ca415382a91b413bc63bd83672c9a196c3318ef09e430b344a54ef1965209f41378ed9859a1af275ec3672bf20d246cf85691df93a1621a84390d9e58ca684c3371a1138e63438df98b224caa6e2c12f26b61d0c30385449b5b3b4c17f8f1e9b3f3c0c1b78ed896533a14b158b29086e10e49e782c3057a5874b2a843708724f3c161961d1b3e3af424c8d989b3f0bfc17596191d352ca621b8439279e0af472f8e391d6d01565948ef1086e10e435282a1002a015400593cf05460b0c15e961d1b3e3c8472f8dad1d6e371433e8df91e7538e617596191d3d37e624d870b1e55371672f8f4b1c6536ce0978f529b3f10dc21c93cf05860b0435282a1002e005402a800b05460af4b0e8f4d1b3e38e46c34d9f807a1a0c1178221035e09d443f8857108a233c7ac84731b6605540ac812d025e07547a98df91b3d36ce0c78db31ba2125c3c88dbb0e16372c26e8dc52ca716342e74f598ad60de47a9c435086e57e41b187291f0537e66fc808501fe035a7a6c43708724f3c16182bd2c3a5952594cef1086e10e435282a1002a015400593cf05460b0416182bd2c3a2ca47a696550cfe00f413a887d125a3d4c7ac818f1c73126471c4f598cfe08bc11081af102e361c2ba8f590b7636fc2e687192c1f1dec3a04f598e6e57e41bf4f538cfe00f413a887f108a215c7a980ff010a361c2ba8155025a04bc6cf95f91b7d3d4e33f803d04ea21fc467884510ae3d4c6c3857502b259640ea80d69ea737e424c80d71c7207542ba81589e9b397c6d68eb71c661a047a5c02f031e09d443f8845010a03fc08080d91be52ca6778843708724f3c15e8b291cbe594c75b4b29886e10e49e782a305860af4b0e8b291e9615bc6e284991ea53d2e7a680310cfe126424e8e651ea63d2c13a887f119e11cc26e870b1eb13d3633f8d8d1b66371401e827510fe233c239849709ba595a594c43708721a94150801500aa002c9e782a305820b0c15e961d1e9a583cb2a82330442047c33f8437086600f413a887f108a233cb2c8df900fe163c59483b1167d596622b8db31b02125c4ac96579b761c2c6e54f4d8e6e15a47a696571b7d3d361bd95f909323d32b2bd5f906f5595673284991b1937e604284991d7a04046fc4ef1886e10e49e782c1058658747788da109323bd2b0cc435086e10e4171961905c1211e4518846aca70bfc78456519d3e0bcc784564f826a20e2b26c435086e592e09d8362ac93046402081a3012d591e0ba957f2c8b4d3c0c956438b4206942e54ce1875e3382b20c6cd271158fe0d1963d83f205bab1dc68d0fbe1d6ab1cc92d0e8158de33086e8ac6b1c9c09e858927b558ce05982e8ac63002c06c562f886a10e4b16c6d9017e0ba2b15c6891d0a10dc21c86a50542002c993562990ae055a255c6c70955589e5e0962599b60ec4b11c3b91a2958862778b4aac3f18ec074821895bb2b741d98adeac3b) (ReplayFast.packedGroup 6 0x3404414934519fd0d3e594843508723a3471183f119060c6471241519186250a098c0a91cbe37743278e5902a2386c3268e5b06ea3a0438b871b0cfe011c72e8811086a20241f88585025204c409a8e731b021d0c4988127069e2fec0fc816d0fca340a5fdce5d07e2396c6b58583165210d421c8433190633ac0b78bfb06320c7411f818b07ca313a6c0c43508661f1c73b81f90b0e2fec2128cea8b0b0fc438d8353024e24c42c24717808e15842b4856f1ce639dc09e81a52c7916163a187bd0f8e39dc0fc8d8082a3397472d8e59044208a40a5812d00760e046c381d503fe367c0c583e502a2214c09387171b2a16147468e731ca61c84af147178fbe1c5a6cacd950e2f1c5c73d4d9f8f2a594a44fc353113e21d26cac03b025a3a143468e530eb60fc4389872706a639cc44e856b2c51361e72e8d870ae2365473b4c4f965210d42148433071609fc10c88c1189e0f845d58d9f175d313e21a84331896313c6cfc829089136567468e5307e20bec6c087df1cf5361e72e843508663a3472983f11b021d5c5fd842119d5360621a84331b0230042118bf69b0310d42198421084e33c25bcc4dd127d193e6ee864f1cf6397438bce8d05f6394a327ce591d0a394c5948387086a10dc2198e5d1caa0fc421e8cc2878b04b401d815527520d420c6c6a32c0d02a6afc80a9078a397c6ee8e73031a3a041b783691c36396c72e856b1d1a394c3278e55165210d421c8433063210f463e8c8f17c6107c3ab8c988c9f39747468e53044208a40ff8e5b165210e42198e55063210f42c68c8e831b02a41e28ddd031a19367468e52831b02a4afc83c51ce61c640c68ddd1cbe15a4326964d1c3610d421b8363001e04a400e803b004a09b45bc87171cf6585c2e8854511f221643274717815257e41e28e73031a377472f864d2c9a386c21a843706c6003c094801d0e2e3d3472e4b799ce615a438c87170e860b3c408881b045239ac2f886c71b0223345bc935f0db612f43858e6e9b031ef401d885511ea055c2a281d50c0e18b473b4b7988ae2ca413088cd0caa4d7c34c84c70cea1a1473d4717807615a449a88570c9f055c0ea80dc8c9b39743348ebd1ca60bb472a43c5878a19341b6836b031a57e43278df31e123a3438b8e9e8c9f193c6eb8e311d1a388c1768e248c9f202436e88110fc6193c5bc812f0e3215d401d8221045237bc0fd8f4d126224d447788570a8a4d6c2e881e10c5a382a5bcce8d16f23a6c1838e9496f30bec1788eb48c9f381478a8e8d1d8a0bb475243c586da385478f8e8d078919361b6864d0c9e2de47078f1d1d1a3aa41768ecc96f306345bc8def2bda378c1768de496f357b4afc93f506d60d945bc8e231d4a3a6401d8575025e36040aa818f059236526c0c12f0e3215d4429885511de23342a2935f0ba2585c750870b097a3a8a5bccb791dde0bb47594b79a7ea2de47188f15007615d438c812f1d6a38c4594822f044210dc21c8319059206bc6d3818f2bde57a45c64b79a7ea115c1768e251d8a00ec2ba8719025e0b247128b2904c208bc1108437087206bc6cc8057031e0554af788532bd220e41698b8c8e2f0bb475b418d831a19fc33c864f9e760c6eaf68eb71e120bb474f418d815257e421a8437031a19ec326872906c60db41b781291ce60c6c70d464d9f1e57b478f83c59da60bb4756431b8ad600ec33d86770c9a193c5948261086a10dc3948363002e0db472e8ddd1cf63a14729831b10a623bc2a185450b421744b0b8e6b015620e402d95db1cc90c6e0ab81e11c5639da0c6ce5f06da3d02054c0a90d0619f46f98f3b1d0a5942054d5f9165210d421b83c51b3e00f46c3818d1c0a375c097856b01523854394836906c637ac0078017054e09d443f885702aa062c0c780971b0102a66cf83c51b0e06346eb95f91c0a15ac0978d67007a10d421b84330e320c6c13a80a910fe21f442b892d02aa055c3a0874304761c5a18dcb29054a37920c6cef1165206343bd8dad16f20a9418d83691da52de6afc8b791b6600f421a843704ea21fc42b815502ae062c0ea86510e2a0d8c3948dd1031e1e6c7814dad807a57e421a84370aea36b413a887f10fa215c49687410e260d8c094936d0ca136b62ba803d16520a9406d8ec503aa1c64af2935a96f315ac3c88f82831b06342b585751ea6211e00e800f01b1063601e95f9031a0c6c423827510fe215c06d81d526b6056477e818b031e36fc01f80971153005406c4847863600f41378b2904fa10d421b8db304ea21fc42b815502ae062c0ea865106c6198c32d8ed90e2b00fcb0a4651801e007406b431b91522ca20c6c3691b5a0eb401e95f906922ca421a8429086e2de432887130e321c541b18d79001e04a400b8f151dfe0a8c16582751d8a36fc43c887f00ae220c42b828d051605540ab8173071e0c6c0c681d9108d3bfe01e8b29086e10cc1f6818b02aa215404c887d1b7e3be6154827496f30eb401e95f9165210dc2198b7907da062c7c58435086609d477f887f10fa3c5442b892d02b21d0c20f842518952de61d6803d2bf20a8c16582751dfe21f46df892d093a3dcc3858f7f16f23c526c3c3c51b0e375c778ce251d1a0bac7114d879b0e367c1e2826f2bf23bd477c8ef10ac215ac2b88f831ef61a1c39487910eb61f7c78a830d1efd3bc66d98b29007a)))) (q (q (ReplayFast.packedGroup 6 0x146c538565d85fe0bac8ef565b8022004ca0556598bba12e2b2bc6fb05c1595603193d6aca71a1c3c8940caca31a7c350881cac9b1d841c7563f8d160b32b1ec0b3015e0cc2b1bc6492a9a13f2b19c01d001e046c0fb80d6ac57071c2f6562981060ed4ac056159026203439a940a8aa7089410e81fc8307005c0c18552ac1f1b243428674abd31a9c24855e580ce08daaf1d2f32bc62d4c2918d30abc714b42908b4aaba70a4c1d4559381ca149427c558584a203b411b557f86ce07faa9cc2c92749546659482a9054a3662a7cc64101e208daa72c26908c21abc9c654df8b0256124dcc5fb28a526de4db89b90ce9522e126824517a55206a4084dd098e4a52a40d28509964a02a1bc6350c72356a9ffc243048e2d9a9f8c6f90ce94ea6394875aa74f02cc1735371900a20343f0536d84aa257404393658c7a54e26f5c8351bd54d5e0d8822729014d4e0db8fd29faf09040f34fd3848207a27e7c23f29bd3ede1d983b117a53ece413957e9f5f1c6c1a84f8f8bf22f0a7c5c03926ae09d276ec6411db93e0e47e893a9eff209cac94f7b8d2a4e727bbc2bb01313dce2b687409ecb574c13a4f598c7e17343a885c69ea71a5ca284f4b8cd2196c3744f4181660b9279ac43d13f937e60258df89c53391c7188e289e3f05b406d4f17826a1c8444f4ed1861e3b4277fc58f1dfd3c5636782e69e13093441593ff089123ce0d288f29d4f162c7534f038a4a0394aaf4f0180c2026a77ac63d0c023bd277fc63f0346171a77ec3011d753bd63068d409de318f4320939a9ddf1c64739935a9dbb0464299447d8096162c23e8edc9dd318fc2c585c69d434fc43c145a383aa168a479c58f27d123660ba82471046511ca2944ad831618fc7504003898e1b0c47988f511b223342568003127d3b9602b88389dbb203c403863d0fc6189a76dc6c30996174c2544ed98c7e1904247483f907e233275ec6572c6d3ab626484729d4f088c115863d1c653a963478ea38b1611d2214c42911a1169631e8641017e1b6425d45a38f7a18b227bc5a50b4613dc27a93ba9d43583c2e64e9f8fde192274cc743287a11ca74bc63f0c7a38c2740c63f0b9939de0aa8e73a86e1d0a737c16d03fd39ae1d383a906b2399614a86749cbf4fd41c14e5981d25392104c2090c95392e46a87cc9c130c641454de98c7e18f4094812f025a38246f487330abd38ce0fd86289c6311949d34e2b8d9a12ca247c063091d389e41187d09c47112470dc8bd1c2b24f43c14e0b8f7207442084e05a9c653e26f5c25707d6114a6dfc06d291536b631a860b0e7a191c9f8877e9b3f20bc9b84d9587aa0ea2329c12d0e3605549d4835283c7515c6ca8dad03c60144022804f1f5e04bc38c8561005200343298fcf097217442a288f910b2367a329c051008a013c7d785610052194a6cfd35b03be367a0f1c30f00523654a2b85611b7e0c2c6d687190d12012c022804f1bd6215c9ad858b03c537ae34089350e861ef4374902c9bc7016c1454dbf808a013c6df4ddd8f361af26ebc6a5108536fe1858fb69b5b0114028804f1b5a3ebc1878fc305ea1b3c7d94dada8ae36b42b0804500a200a46df830f008a0bd4180900b008a1b3c7f34dbf9f9e194e3298d9e9b5b36b402286cd0db20c3c6d9c2f51fe936b602880450db21b347ea82fd1f8d367e2c58fd29b2b01140288fd7061640ba329c0a7025e077c26685d302ae214c46b88ef095a194c2a248f791ee22726c3c7ad0bd1360636786e89ad71dcc33a4d038d9a12da680c6d9097106ae2e78885267506760d5819d046d33ae31381c70c61313e313863117f7071c2f848858b9e1dac2e348759e9a077449a885726b5210e1ca829e9077210c43a464f87c6173a2c2c28d094f221441d442990b205521a7c7550fc50a163bb9584815b04c405480ad08520e0477a8bfb0d0600f42b082851c621614096887910fe23bc42b88cf02ae11cc2b085810b1a3c543278f16850b00f4341834f10fe215c43c888117f6129c3ab812708ae158421c8433025a055c0f0858d0b023dec390835306a20fc420f84171d4e0a1464c4bfb8d0600f47138edb069e21fc42b8bfb03c2313a663c3531226107c3a14c4f8b1a3ba25fdc56102ae04bc2c08ee48c9f1814327493782a21dfa438c92312761e0a214c0ad026202a46f98e3300723c24438834f0cfa10a479d48719e123b74719812d0072158443f885702ae078479a858d07010a0e340871b04ea0d44093887885030984140828327791e5611f95188c9f04d43908544815b04c40568def0c9e3a3474d464f8c9e0bdc78e4717ac3e249a327ce851e963a6a2c2cb2904ea0a9475a40ad826202b472542859652098421a8439050e0a1443a88390d7e028417440ad826202a405685848c9b3a3474f458588520c3479d44299d0a24da056c379070202b41798e8d1d2d02b60568429094f0bcc7468e2288530bcc2b8856b061a3a347548ea51d4e1a3439387df0f2a1d6a1a7cb2904ea0a941798428815b1a0c01e8b29069e0bcc0568275054a10a67468e94815b04b422b8b2904c210a421b8439086621e443f8857119e055c23981db03b207842c28417199a323c1c5834d050e0a1443b88390d7e129c0738ebd015a35b443845859652098421a8429086e10e42198cc7190633ac1c5828504fe20e462680e707c6) (ReplayFast.packedGroup 6 0x1adcba7d74f066e0cd462e574f99320d0461e4d358a4e148469a5501a9665404a78574d8be208942dd574b860647cab14c1732c514cfe1238173267d5d2648b80cf10ca51b2a65c17729955d1e64b873d191d4dae4108423048a4dacba251f3a3e60bac8c14b95972a0cdc5d9851d17612e565ca851d17253e9637b8fa52e821adcb9d573988465a5ab77c5270a422eea7d2c6b52e821bdc7d286b725734ae419a9738a57332541a08c389f4b5d043838fa50d6e091c41186f50dee196437597312e8e0cd419b8c5301d23144370860f0a3a514cb1b891508fe2384a7784a10d121c0c34592b92182460c17596eeae8f091c41186f50dee5d0c370860f28a62464490893d11865d146188c8d07821474381868b0f06460c3f982ff29295d1621183bf12895d0e645834118655d06a878fa4aa47548cae24b9997320cdc5da56a3877e5a8ab9fcc8b1946326c211973d877e5a4ab9dd73b06820cd45c8573b96ee0cdc5be5739866e3162a65c4810eca532ab9bc57d0be15cc6b988341066a325ab98cc3b066e316aa22c5cd2e62173a44fc82328891e863d08287113d5cd60978f8aae6715fc2dd57318a8e0a12a24d49728914eee0da93baadd306d40b99344ad77208439e96e8a61b4c34b5d572f8c2a5cb623484eaae57091c6d6873d0fe6552ab94cb3d0a3a2ceab93cb45066e2c7ab92cadb066e2b7ab91c62329193e9635b8fa4ae432c6428e8b1eae3f59143bf486b8dea14ca3e8c1eb10d61f42b8cc8270c955376a6e8108a67f511c3224fa58dee3e9457dd33f15f65c5e1a0833516292bee99f8afb066e2c0299fc343068a0ce46184fa58dee0274a748fa52e2e0cd456d808301b61a14345933eae2f1bdca7480db2e320d3cb8b5719a9d21bd437b86e70e0a5c62b8ec35526c53e96a74809d0dea1bdc19c834316ee30d45eb807f0a46031c06d8fa4ae3706241d54fa58a663e92b8bd71706860cd458b8ae92e3a2c8ab8bd7172e362c0c573971d8dc2109c06790b0ae370ce46198bd701961b8421390b0ae335c5cb8c8b0516062b9c21380cf215614745855719867230d46198bd70a3e032c21390aaae2f30f419c8b0eae2b08ec41086132a46389a865c6110192432a9c7d38f28d95c4e0bb85a88df75a7437d5711a71e514ab87c8052de95c364a0968aa997532c27e570b8bfa128c95957098c2610949c157078c4a1f92b82c3b32d155c0e234861721715c061aa93dcadff1844a3656fd844a0eaab7dc1732c9951b6120841b28d95be62f785e903964f6aa38c82b28e22312b7bc4810ebe16aaacfc2472b3d5bd61ed9690ade71484b4b56f1807a11ca95cd2b920915bbe08c8f4123e55bb62018236add71d841dc8782add318543e856e790565112b72c0f12dc94dae9b588baadcb02c405a94f92d6a1442abcd5790b9d5b8e263893ea69f06549a7877eadc306241d456df893242fab6ec03d04e95b6e00b8096a59f14b441391eaa5734ae424c92cea3d7092c32591e5a64a04226f1c69d1bc53fce8f291eb09323fca0f6c3df2d2107ae0f5820703d90d3e4068805069d5b6610781e6adaf0bfc181830121615b5630994d7271e07b2b69d6c100da1c04af456d18b421732b67c5cf0b9a15f42dd50a1a1420c2493b56cd83924c42b65d27705e24752b5fc069053d3f1615b82ab1f895aeeb5d96bead93162c23b56c7816a0362839d17920e613248c056c5a3060c2483756a58ec25a92b61c1d108255b06036829cad7f45141779072ad7b0364b4ec0f32d395aee18482f120c15ae68c182f122815ade3b08dacad6b01ac2da8492a7771d840b993baad674ce411b5693848a1484b4956b1904e091c32556138016584ab57c51d2d455ab60b99444ad57162ca6256a984b608dab3ec00d2cf95a9e03693d082c3058432556a5904e5a3a70dce1b08895a8e1229692ad430934b47569f84825a3ab4ec0b306595a6ea23864aad3312042d55697849a5a4ab4ac62501b54e0ea12938311895a4e415947d11895a4612c8452a7c31e9c9f052e189464b82b47cea10c955a361478d948a03140409c568b8ec21e0a70ac7611c295a260e885f0ad0f018c9e85685838a103ab41d0a9098e42928b9c251024941b68369173099e41a2836c4e1098e41b2b40c4c9216159fe05980d8acd71d84450966aacfb005404b567b8436089c08f56799faa59de08c9675807e0362b39c063092159c638d812d06a559beb378307060a41cab37d067061245c25eccc5d084e2f62b36c12d1f5d59ae49d877eacd342ac184929caccf00541725665acca0c1c17691f2accb4a7417891de9e2f117478b4eef8ada3bba189c337062555a64069568a7ab091c9ea551384da544aa5ec243297936b64108dac90eb19e443a55838bf2560a481c5231205553e292954eab530904ad4554b9046552aa82c2432a09528e12494a2a98f14b4a63560f8d3e583a4dcc24113714d4e2fd9352aca700e413a4ead806e3ab26cfc4351b3d587e218961eaadf095cab754f181d253c2a59c1bf2965191e31a864692bf209c4af55d38586594aad8c1852ba5537e3bb94de88fb415c23e4ef58c2e3bd26cac17d1b2954e620f95b0a7bf160c9ef54d78482535a4acc45712b1231641588c4a7db010ca9c45898b124fb2ae6c0f12b99598e4189438a63f18f498f56618436089c091565f94ea)) (q (ReplayFast.packedGroup 6 0x2d1a4bec6f7100a1e84bb597568f431c7ca818bd706720cd440287a12ed62c2a1fdc21911660fea3d0c71f17ae1bdca278339066a201422687a107b62b9a3d0c805089a0eb4be28827048e1bd419c83350aee5e541ed8b0515fa2bfc0da81730f4122d631a93e113711e86b0f970c8e3f2f5c37b871f2a1e1bd419c8335086215dc40286eb10262da44ca899316b22c2c410940b0c7650ec1ed979515ea114c59a821d29aa1e94bb288af16561d84494471f97ae0ce419a85770e3e543c37a88052876204c4b78ae712e22bc4a0583db08a60874bb28aeb07721484b52471f97ae1bdc40293ad0e3d1cee2a596148e3f209c12383390aee2014bca871f075a0ee4229821d0e762cbc5928613116a535239dc8132eca0e9cbc2940b0692266c4c195390c2622d238fc5772f2a1bd44138339066a10c440286eb288e5f1438f8b0f16be26644cd8b5b16722cbc1ed940b01d206d40b9845318724d1410d97bb16c91c7e41382470c6a10c4309945312322454451893d115a53544be8981164a2ccc3b096fb01d2248c3bf871f0e761e8261cc5fb036e4d12619c613104e3dfc184955297bf1194adb8aca97af1bdc2bb880517be513ca81844d08a20eb41ed823904362f5cbc88cb7187220344028827288e327c3ab87e50be630ccba49452996f30bc1a18b12993f2c6c1a18c3698f31844a324c2d993a31e4616846508c617a45154c798dea1bc44068c9f270a152cba54c3d896e17a2619cb17068630ca616ca1d28152f7e40293ad17bd175ea0596150a9214d42a595a70bae32da5efcbdf075a20142264bdf8dee5f146168bdf29d22faa5efc6f529d22ba45ef8c3d17cd30b6be28577100a1bac11d86f52f2a30b458f8cbf195631e464288210f4a18ec072842f277530b6bb58c2cab53184cb8895a8987b1494b524c2d904e08ec6168b232f322c42616c343187a30d46168c2f0c26039421796e898732c7c1a18c38af8b20141e3844caf87092cb5b4bd795d20d0c5eb5447904e0792a0bc6d305c50796123860d282e053c61f9447060a245c107886503c95f06402976aadb310840a786172db15916b228782af7f1074b428b30af7b0c0c180905ca3af5ef418382ed23ad5ef68e882f124bd5eee2f99384ab170bc489c5305a60a4f02ac4d58b2b115dd6a4a8d14a82f511c1079416ad0b0d74b424ccf8c425dd2661c80d102633346678cc30a960d7439a5417829e505abdcc3b92d493a864d683b914792296b8c875f1d412186b2688a511422474430893b0c8e064c2b9877e9fc73f8c1599130a95f1484240864b2a9a52babdbc0190921532e074852129955a2e9a1968aaf6b1f7c37457b382ba06babd8c3cb2eb15ebe12585250c955eb620b96f2af5708fc212894502a25de2484c63b29661e9c48456d984765b64222579f8de220341ae979eaf53053c12284250c322514b6cc8bd1182217443496d88f431d840b98431104208ec450884112465634b2681b30f414df60b987612e3d176e25181bf0f4e4df42ed853506925852b83c7572e0d5e9e2a7931eaf4b4e7406f804302415e8e1d383a5030a0a72bd0c1c52f215e7ebc8840d2f3b0734172579b845a0492bccc6131c2a2464a295797845a048ab52c2472d495d3e312974eaf2b2014bc8979384361142bc8c6f1101a103c208826d06ba0b94010940aaf1f4f94bc6c17f0b895e2e0a581e4af13203440286250e8e1f826d6c2471b595e1e0e28355081d5e16134826d07495e0e3698f40adb35b640c95781901a20143f14909921224a2bbfc1b10be10f3e1e79690aefb192c48c893d2dd54fc637e93f0aef70d74207577990421cf43bf5681a52e5a0494357778026008406e57758a9658aa9cac17927295dce0bb9698aee307149ee4549901a204c2a4874b0e695dbe48c893d2e095db61a4840eaa5309b423287330ce9247e1e79529051e247abb5c3db08995da60f880dcaecb0d641d3575d8796529abadc03f01355d661ac94a6ae9f1d1c3f25447848e053ca238c3e8f0b0394a6547818f0a1fb43c0574b8bd2073c25b57478ebe1e0aba0c47f2c6d15de35b8576ae2f5d1c64c56b9ae965ae22bbc5772eb61bdc95c4c3bae4e0ce464a45778aee5d6c37b8c3b05461ad4b984c3b8d6e1bdcb8b83370aee1ad461d57178d6e5d6c2bb86b518b53e9641197588aef1bd437b85771f4a0cdcbae4fa58aee5d6c37a86f71f4a0cd48f9c52119193e9637a975b2eca15debad86f70aee0d0419a86851f4a0d3c64c4fa58aee1a1437b833506825d6c7d283432e2e095464586590dc21a2c383956723e515de35b86f71f4a15dc19b975b10265d0cba79740aec3033c7e7574f904e093432589171266108cb9c860f0dc20eb41d995c5185a30bc1aa94a68aef1adc37b8fa52eb65da462885772e835d04ba745778dea314c41386eb10265d843218919122a23ec47094af08fe120462b817f0b7616fc29a8c550e7a15dabb4c6b718615d9e20c87a50e7a1f32bb2c6b72ec71484629457788d215dabb0c60f18a123a648e88e90c8630fca7785f515da1284b918b42aebf03f411b575d8a42149c64d575b9f4a2014a1c57598c1e190ababd75706860cd4590575798760ce458657558482191448b80cf10ca4d4a35cc6b90b9d5d4e05b82e4aea35c64aa694f09f4b3e94ba0c6e7069d3e96ba08fa50dee) (q (ReplayFast.packedGroup 6 0x1ba42e788b71a5a2a0c5428d131042186ca0580cf0dc2527467688bb0a9607442f88139082122ee6898d190c5a349425992e0916f173c2bb86f703ca0cdc38f87d104761bd445b8a8d1516347468b940b0a3a033c30897552e3234a448b854b10ca1d2cb0a946d06ba33c245bc8270b9e15dc37b81e5066e1c7c3e8823b15e2184ca298919122e24044998c33116e203445d8adb281608ec413861328a6246448085610e96385466183592c2a152451848b7901a22dc56dc46508c62a04b448a52916f0ee41d6880d11761584a05874b116e330c0c483592c2a28c629a854b2b4e348245dc26b04da29fcb618a50916f1584409874b2eca330a3e8c6f10de6106c2138a8d151633c4bcf86748bb70efc30893828943147432241e592fa543c37b85770942079464b8cbd19461f445f685db082a22ea2edc2450dea32b428e882b0c96245448388ad146628c4a0588052f421d2464394230bb632ea3e8c6f5195a14744158245146628c4a058611019e192448b88651f9e5e7c64341e5894225f437b857703ca2b6c57588b7082a1f44bd08c848fa32c843e848b799420efc12288290aee111446088b9116e22b45f58a2d145e502c338866f0dea32ac402979f190a1d24a1185db19712bae56d81e50de215dc5758b1d165e105459a87d11666094431294ff1e824f1a59ac80d100a5d3c5904b2f877e1bd440693832d5e17dc5108be7144632a4667940a963b15dc4068805143e28745f2974f28152bae56d834103ca1bd42bb8aeb163a0bb420a8b2f0fa25e84599ca17142a502a597c3bf16422cbc59997a119052cce12288290c125dbca294b2f8dea5e843a4941718e6320461797810792147438291d496435e7c5f04b1d877e4e0cb578609194d2bae56d81e50dea15dc5f28aeb082a5e8463f4aebae7a326a56dc1e517c632542bb8a1b1432502c64586f5191a1bc44068adb191e1894667978909662bac6494adb848e1bd4646851d2e32245448385770c12286c50c940b0dea323440297a10e9231f4a1194b3192507962bb823b15b620a41df8421088a230443481e5163a28b4517940b0de21bd44068ca1019e2c847e7979f19092c8665085f30c0a32e42a5943118792c761df882919425b6465841e590520efc11d8421088a230448e8577101a07949c189b90be618446164adb8aee322c64a80cf14362864a0586f5191a08ec28e86112e32245c432979f28da31f23e8c9cb139a502a250c6f50dee15dc2508cc10fa22fb465188bf197a325c2118245292a1e9445dd7a1190d1f466608c97084609144128ca30dc2033c30d949d190e32f45198a3128161bd4656851d2b065b5465d814f06ba32cc2a5874b2c29175e10e979689431bdc2bb84a10bae2fbc65f8c99077e1bd46578ca52d5e1054bd08c888baf15dc25086f71042175c64a824508465d1445d89330fa220346508beb145a28bc370940b199e32e430195528fa3108c37b8ca119621b84b5d45d789421bd437b85770bae1f441df84232706183cb9f47d1848e1bd42bb880d1432286c6468c8b17c6502c28e860f0dc2333cb8c8c93122e128cac188dd060a13a22ebc5d7077e108cb9593830c1e32722ebc80d1432286cb8b8c8f17c6502c2eb968518f9175e3d2841d2a95128637b84a1047615dc64a8a2d197e28bc4149745281622f44608901116e1f446588ca10dc2033c30d949d26d6321439b835d0bad1f461df97a889431bdc37a84a1194a32bc64c83bf08425aba250c82704761bd42bb880d084e184ca2989171242237449988c318665d146498a1914363234645940b0a3a1b8406784e90fa256a4250854b2efd25f637b880512fa2ba456d8339066a5dac56c4af18c26535459088b3061221a4a364adb8dee25f456d8ae906865f045bb4ae9ae4a0ce41a28b9092fb15dc4be86f715d21e845788339163a2daa590c42729aa4c54ae24b1d963a53a457b4b1d96aa1b845b3860f10464ffc067949d2f2a2cda578c6f712fa2ba43d08b210dee32f437b8cc110461bd465685250486551c651860f0196192448d884f00fe0422574c98115d20ce419b8b450aee0ce419b8985130e502c37886f5101a091c5a48b3d16761ba4b9486e12e32245448b88e1126653c4a778b4309422bc45768ccf2f7e5aec59f4af196761b84307882103aa109c06795a901b65aec0d890d32e6e2cfa574c9810aee20345788979162a25dc591940b08462c7c1df97092e564e0c5748b1b0bf2333c58e4af1868a2bc464a47d199325c5c647814f0c321f42578c9810dd61bd41a28c8d19322084bd7891712662194aa7824309421bd41a28c8d193220843788577101a322c374860f0dc2032c2518c9315e22f8cbd08c7d083a5712578cc8b0dc2075421381e901b65aec0d890d32e6e323a4bec6f70aee2034375897d0dea26045788b2f068a323450c8a1b281630ec41397af2a9e245c432979f18fa322c25080cb0946324cb9196ff17c52cbe57886f712fa260437a8577163225e458a897728160efcb93979f16261054b578b1695e31bdc4be898106720cdc5a28577066e0ce44c2898728161bd459e8813103620643d588050e925e7c598941705a22bc4576978128461c1459d9729168612cc592c4a323dd2bc612386f516765ca430880cf271e5c62575c70525ad26064c08b21068a325a4c0c339066e) (ReplayFast.packedGroup 6 0x126493542098a42209c1044beb82c64f925f3c16307052f863b083b316212cb601f809695bb2cb456e83bf07722c9a596cb4715ca0ec45964bd7904658da5ccc24b17312eae41496a09733209c296968e972b209c290969e971b122c03741eb90d207aa5b7c011003e035a5b6c4250bb523a647485210a4e2a3a5b5c80d10265d325afd6ef178a146c5df4b5b96e20ecc5b74b4397560ecc5cf4b3f9d420ecc4d34b39904234b259bca890762292a59ac6250b9d2cce3099522893f0734b66416182c2127a597c26d02864c42592c82908892c8e6058ced083e34b2590c5810bd904f609e816e963b1a9c24a454d8a9a17c258cc0f10a212c561d98b8c962320a470d454d8bde15343184af18d4e12324bec21d2f35249e39e92c291d32a6428d8aa891cb1b4425b42098ebe082245dc62d0b3d082624084fd11ca2384480891504125a6244bc0b1015e08da3ffc1ad08a51f46585852116091e16033849087fb02c4bb443e78da60b920e1c1c30aee1bcc35e435d82f25ecc01341e582ce058c06e41c38dee20140f283e70aee206c40688191026070c3ff898106ba36541ea87850fa20ff23c2c8131036203440c8339066e261c1fed75926950d7637886f30dee1bd440283e70aee225c1fe87d10f0a0d141ae8b1912ee19d4bcf8b13082a5bca3c2c80507ce1bdc44b87d10de21bcc2bb8a190cea5e7c63e86f718ea1d8421783fd162a1bd4646852501ca209c31a86eb102656b43c2891502fe238449184fd0f4e11fc649854f0b75225e37886f30dee20141f3857706720cdcb938985130e2c9c33a979f16621d8437a8b3d01d21bcc3788987130a19d441386350862203437588130a42532c5a0817f0b7e2cfc47489270f4e2d0cbd3854f15da16ec120860d2e811ffe0f285770a911e1658a8c8d18ea1e142a5d1f319290c9618191e283871bc437986f7100a07941f3857710260f842a48981064a1f440e197592f0a19d20e1c80503ca0f9c37b85770a92260437a854b0a6615dc37b97a1100a0f9c1f0832507fa1bc437a86eb0386036c37485bf2bc61ffc85041c38dee070c1ae8c9918ea2f8c64787611175152e0f285770a921bd429986eb100a07941f386f70aee15244c083e1064a0ff42a594170de21bd437485bf2bc65b2c3ffc35d162a323463a87858f0a32422a5c8270c6a070c1ae8b15193231d463e8c8f04961d84ae5860b122a191a0e1c1c3068a09342a541c3962a326463a97c3191d0706127816307c24fbc0ff8091011607040e1802704ce09b41bc47d194360d144bc454b96462c44b5b8b1a87fb2c7c1a28c3a86bb0d141d98b10864b1bc437986f70aee204c19c8337130e30ec5a489850cea5d64593832506ba2bb2192c7610dea2cf407488270c6a1bcc3788985130e19d421886f7101a1bacbdf97a116620b443d287ff1252225c457832507fa10041c38207037e5adc5a18ccf167d0d763b08339066e1bd441386f30aee1bc44c289870cea2d2437b86130fa22bc4598835d11762cfc3a596152e522cec2a59755168522ee39e94068a930f8437886f30dea204c12a80930a92529cad8817d2a524f440d785bb02d217122a4c6f30dee1bd440987070a911c160f780dc8a93024c12a83e1288208b407681af0542059c0b4815d059a4f4413385c50b761194ada41e58dee07942a4897d2a1e5cea2a4c7070b9e1bc42bb880d100a152438297070dd11c1637b897d0de2152412895670e0a07945cc86f5172a59922a4c6f703ca1c1458e8b990b9a22ec4138577164226844d18b9d16da2e44a0597090a920ecc1ac8b8c964315dc19b89ad13562ee45b8940b15e215241ae8baa963b2e6c19b8bb68e0b5c3c4be433584365482190c35527ba08941d341e58dee0cd458e81e529d25cc20f2cb1d066a1bc437a81e5066e1bdc2bb880529d25e845448d1b150e33bca0b940b05a22c84190874928465e0468a84b31a4e1c145924b219a5e10743d28d2b2aca091cbba4b1d866a25f437b8b1d066a1bd40f2833712fa1bdc2bb88052dea30345448a870476502cbcf95651a56345467780cf0c225304a364b1daa1e5cc2575c7570fc92b6e56d85270a42343256dcd190a36344a19ac3350b9e22ee40d880d10322014409875726ba1f8a45bc00d05c91e862908c0a8e7759748b582ed22811c7e1789102866b1bd40f283370aee203438f85cf0f420cd45468a8b1a3a303ca058ccf1a5a34a468b82471a6a5d4219ac707116e1bdc2bb897d03ca10c419a83370e3e173c3d0873b2f42505c0b686f10dea22ec3748adb273a4ae46298c510a3a5ae256dc6f10aee25f40f28431066e1c7c2e787a10e7605b445b88bb0dd2034437b97a1282e094437a88132cca07fcb2f8225044e070409293ed05960b0c9888379075219bc1b14a31950a149c53948bb84a259840fe48b78e0e1bc42bb85cf03ca10c419a83370e3e1e8439d86e90dee5e84a0b86f52cca22dc2bb897d03ca10c419b871f0b9e1e8439d816d04a21bd44098a31059222ea518c6f512fa204c2c68383059622ee092822d01da57a4b6748b7aec64ae239dc8210dea30144ea89d72816302c12388b70e76245429097188e77275c4ea940b0e961bd4602863b0dd6572c4918bf70f460d7439d8c08916f1d7c3b08c0717e20d642a4471f8476075437886f503ca0cdc2bb880d0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x50b2b64c83326e55b161248345082a4c4ab61cd5d08323412191c0e906451d9e3b487670ce95b0641a83df27955aee1ec9498ad6f08b428a56af906a5a42aacc2432ab1581e1ef844ca2e7094429880f1024645cc29880f12b9a1bd4443882f0e22585c3519607263d45ce29880f122e515562aa931ead4b07f406180acad4319fc489871b1ce55a7e36684baad33123457892758d5620725f6cbed24e95a3e24c9226ad1336fc199870115e15a16ae48027285a0184199565f82fa06bab2ed11525a215c4954565b8cce5edaa47d48f022158de3318784a1434284911924b0aea43bab0ac571244156d62498067110d569e031809888ef488c921856b21dd013e0278476aacf0f749e555659052327e1268c9eaa9f20344008710aa9b1ad4358938caa971acc35b938c82b31a0c2b58153825e577a002c159000a054a867c21f268d2ff62b8856b219d2c8e5fe8b22aa8f09540b195b303f53d3633c8f4c90eb00cc43a4d09849a342247fc5f511fd04f60fc813c9c371b7470d4b39904e2ce2a94c8312ed5548e3b89764aa430ee4b7d41838ede060aa60c7712f61333e3d88ccea7a71eccb42530f8f5a5c8a80fc7772dc1349e35796c089ef18ec27b469f901a201434f87031a4e1f8a694c4d521ed318e631901f1a52345280fc3af077a336a694c3b7199115262a494c09a4f1d5480f45498e06349c9f681a30d3e4c3c2a4880d100a4f4c69486bca9831c0c406880526d54ffeac4920d228e0c3c84246a98d525b4a282c5052bd14f4e3aa8382a1834304863d0c709a6136c26090b4a1ef43dc9ff93d31a294ffe1de83c117614f4e1dd8bc0a61f349c2a486f727fe543c40993d30eaa4c3a9e9c80d100a1c0c3f1530f8e921d34b2d81ad261e4f4c1f6548389a212fc90e547f808a5b22a3ec2b9111222f2863d0c70986135495a50c7a17612f4863546d8022006404d546580c657a2a01c043288d4ffe03093baa25318143088d56a0bf417c17c9128a75b4ffc179830b20fd328e9d68ca32805511e34880dea617136426f921ea1434284879856f21d142862b98571244d349e69390a0a3934c3498591c8a8630ef45e94c438766310a987d30f07d9505e354829aa80f307420b8cfaa61f0da41d54c4196fe31441d88c4098c7318c62883b318814c2e98582f7261d472684a915705ea47228efd1df05fa0c3c7e344ab8ade11ca055c0ab09554ffe89d82f920d141de18582f320ed4f1e1798f96a09f15bc2b1904ea1f34f1c1f650f796fe318c1df8c50a1eb43d487c856921ed3f6615a8fd8a7c30e0c9e3c395070146de25e91b6a7771aa414e5391a7221a043419226a4f74eec2ba856b24f54eee935856d24c9161e02d826101564ef209ec0470b0e04f29d6d4030ada15d49104f21801e3c829c7c7190e85349e2a495030e061bd437b87072f06349c2bb939d271e5ae261ac33718694e3e95c8adb0a4e0cdcba1538ba016486e7e482f71fcd407e3a686bc9faf3f5c90f901f1ffd3f5e7eb901f092e40027ebcfd72009407e24d849d2435349e37b97830e0e1c0c2a4944d23de407c9ce8d26a03f513438391ef0dee5e0c3458d279a4e407a9bcc1d127b94dae3f192e18eae4b82977c2850b994b863a685cea45325f419a812529f21e128f9c5cf0b8a05fc2dd51ef8dea1184af48019069f203440287e3069e1d24a0551e5882e2f828efcf9705ee3e526d9cfab1b663f52869c2fd210943162e7825519792fbe3998bee9c3719ec96245498d761c0c402880d0a92024c6734ca59a4e34b22a4c6bb194a1adc2a44ca58dea1c0c40688050b9e1d5c65287e11c3657a4ab890a18e0e048270dc8132d9e1c1c4be4d279c36349a80fd005243e3f5e24c92289f9f481490384991ff53ede912922d0932402a7bfc41714d13a86b628303219a0c04b624e6ba2a20c3c8474d27a44a48b424b923e9a17349c6854e658982134c90e4e1b9a6a125c70ad1bf05ee452a69ad14d05ee4702696d23f238a0bdc8a84d298e9a1f8a693d2ed23920bcc8ab4d21a37a0bf490b4d1d85f24bbc8e44d0ba37a485c17b914899db203440287e3069e33b2677c80d100a1f9a676c74927e1339e2e787570fc5330e168907e998317ec69b4cbf84ce09dc0134cbdaf1a06ba65bc5cf2e6617325fac3b926f9112665b8bf482a320a40a884489977106c6744cb7877e2d6a643c011003e03725d2c41527f92cfe7db8c87077e2e9259bcb3f166d32be0db85fb1fad32b61d983bf174532a684291bb05ea451a59fcb3f077e3a8203dc07b0329329640688052e0d328e9bc90ec993f51f49c04c97a3b23fb424e91de934b0efc1d989a4992b0934649c82b28fd32461e497851cd532361e4978503125b84bb28e6499135044bce93dc985330a426884bf250130a694a84bd25092ff66148419084a2ff2614cd0b082e30a25facbf507622dd2643cfb719cd15360e5854c966f2cdc4e04c858b163a2263cc24b18f1320e39e860b2a91256e862814512b6138c26f92b49903262c28e8988894353c4aa684a098f3032463c478193ae0cfc4e6415182a21e0263fc1b727a90a3602d828c98eb163c2e74c7382da080a61ec619290530ee410938a967320a459c49098bfa2422619c61b16a530be1259718985b09343254c0992661f2a603d1e50c91229641388a497df051c2ae4beda03e) (ReplayFast.packedGroup 6 0x1774231861d0aea15a47228d7911f23e0467f81f9008e18c406b80ff105e377a67fce0706123b1a47ccd7908c618cc31a96111c0e135454b8e4e8c3b04c423386351a72134c26a861d0c6a10d46b38d7d1d0a02a439fcd6d1ae233fc1f88d748c3b040c23185410c6a2acc0988d3909a636bc2ee86330c3a35fc7c0461d8206118c2a08635156635ac098804f1a7213542698daf0bc214fc47c88591c2e384430e863103aa07e4726803b26b5187631a8d3909aa134c708853f11de24c438c867f0bba18cc3de931f0e7e1dec24e85cf23e637340bf861c9c2f040c31a8ab31ad618cc9ae4daf8206150409885e108c618cc25b93891c2e007c26984d51c22359c72741378022008c0b74131826215842f185e10bba1504081804f08ea3cbc2b68e351b5e04dc70b4daf9aee18cc37a81ab0342068c9988daf0a16398624d8f22826f35dc231863b0c6618d49c48aa71cc104c62f185e10a82118c081863b0c6618d4098858b1aee04dc9c48aa71c2e39866fa8d6b09b64d7479e48c9906e16d428596a8826f013c2ee85e10bc604c42c58f2f0a7e23c44758d770c4216fc2a08463020618cc31a8137152e232479e8e4f9ad64d72464c635177e18ec29780ff00fe36bc38a809d059223246fa41378a52013c2ee85e10bc604c42c58f2f0a7e23bc498858f1c6a35dc2a084630206377c38481371e793876b5b96ce9bbf1bd431986352ca220743b785b30cea57344c94131820618ec31986351a9604c43b584751aee1e5c37a881c8263040c31a8d390c76352c2e7847502fe35dc294813116b9150636a86cd0da215042578ddf1c3a385c31d86351a96187c3708d529c3b377c70b84d3020618cc2b08e1d0b8211d46bb81aa9c3b013c31d86351aa21cf46a98519105e1c4270bc63b0c6a34c26efc1031d463cf424b849d1eb65a1c6e645418db21b3408186370c6a15047558ea31e7a377c2de96ef1a8214a424e8b631b9a51d41618cb91d9e0c647474ddf82063a8c79e804f0c6e18d46a08d570c5213542ba8e1103f239322a0c6cd0daa040c027863b0c6e18cc31a8d4f1a82134c26d8ea31aee37d46ef85610afa3cbc29f852911de2d8c49895cd0a8216cc3d5862c9bbf189c6e9c82f0fc5363e9f8850f0a2a02d407c80269b071b3433a4d7f8dd21bd441787ad103a35ae3b78d6a965f4c9ca2895d108ea360c0f18b2e82071a240814b2f8afe3702488c5ad1ef9040e081804e91930c3c73046b98aca15cc79793df1c6900162ba80048d2f04b41c38fae8a7f18dc31c87190a7d19de08b94f88c3b00fc9c3850b016a178c9b382368a8307e471a81379e9a3c2a098c25529f1040e08186851e7a1a2c73083031d71040e342849d092e1504597868b0cb6195c31b86350206363c6da803d026237049ef85ad1b12124c2ba935f002e23349ed89110afa18746e341318c6e18e409b41038d1618dc31c81311cce00f40818f4f026f15a438c8697127d040e01e865902060c3c6fd41038c6e18d409b893f118e233446b891102063d1cb048f550c3b1f0c30e41378ade15d47aa8e3b034604f2098c68b0cae5a1cb0285ad026239d409b85610aea3914b2a81a30d7104de01e86572c0a16b403196b5127e231c46488d711d6040c7b3850b026e0c3c70341379af2197c32e86370c6a00fc05a8027026e025c2df81a926ca355a09bc63b0c6a03fc297413180c6197c32e86770c6e18cc31c85690e3214fc47a8003119a11cc9af8959005200f470e8ddf026239b40d180b50a16025c0138117026d2cbe34586850cee195c31b86391eb639f46e69605007a16b47c085690e3211cc34bd4550a7d150632f865d0cb2195c26a84d3097a38446be8f5b1b9a3dac9c4850b007e018cb5a9387016a009c9b281a9022e025a027c04f0a823d0a027c04f1afe18cc24e849709aa134426984bd1ba63d7c70b8f8d1f223dbc35196052c2e16cc2f0935c8a83013c2a0868f1f22136c26b8e172d563e322a0c04f08ea51442c58e1709b23e32254c0af016a221a081c63b0c6e1b0c254404f809e393c0818f430076127424b8dd31ebe1a8c03196050b5a3e142b5854111ea233423986770d063a0c16480430d7a170404d4103809e393c34b8dd309363d7c34486a3264e002c02584931c2e16b40818f85165e15042b09456965f18ec31a88f111d614ba34bc0452be63e4499386971d060c0c76a45418c6e18e40978540809f2cbc7a1804f165e164c7a14e9182da0372597cb2f2e1e374a597ced5165e385cb8883011d052cbe76a80411afe18cc28c84971ebe59540d1846100c65a1c35196b52c0a0b0c165809701e2407c74893371e0a045cb72937f026e08dc7579311165e0c6450883871dd55c46b878dd3092e3d7c1649654ae1f12749978f4286a31c841a8570d90621132a38c24d28e13dde02180611eed5c1e21b876d1039340605f8d00a6db05fc9b69440adff14c407796a7268d5bee35a86b10ce915de2bb931aadeb004400f80d8a5e34bc415056d98dee4d1cb6c832eaddf198432c86bcad675acc9a356e9802a03ccb70c29f268d1cae397872b103945d62b29174a30b15a48c256d981e60b9a98ad3d10d461e14036934688034c5420048ed8f365162465c8ed11955b4e392872310390afe0d682bf01395b36160940c91ef1c6c09a8faf11ee150ab65c15f02d6)) (q (ReplayFast.packedGroup 6 0x1eb455486391a9a1fec319820d290a17a42f785af0a9e08a40e785c11aa2598c68c940717c22c4466e83ad2696407a0e7c6390c6a18ec6a6854f0b5e1eb45548aa70c6655e43cb87e12c1e2072098c0370c7618e431a8131039e1cd46a68d4b1aa6151c30f8d868e6b23d40e78037020618d446485bf0b7a1cd2464c51915662ad437a88ca8e6b14640818037039e04c431a85cf2af21bd4443850f044e11842f588cb0c3e2b420e7c0370c7618dc31c86350a3235646a78d570b7e16f45e68d5f11921422098c037020618ec31b86350a3223d40e78d4f1aae16fc2de8bcd1abe04c463788c90a2216b439a48c98c6a18dc31d8d4f043e03c45b1807f11920eb41df844b1a491cd631a8637158a18ec6a78ac70fe2144444385b3101a1be49f88c8d0e6a33941a496eb268654820e7c103006e23d43de863b0c6a2cbc5538d4b1552151c0e785eb0bd20894405852f0a9b1a8c2dd41cf8c6a18ec2de8d510b7e2f140988c670a8e2aa455380370206146431095e30d6614bc2f8854d039e4c4419a4b2f8a32040c01b88f50c6a1bd4443850f01e211844658993932614a454b48f58c7218d428c80370c76353447a888701e223e65b085291a7d23d631c86350c761bd46a6419190ce21740c8849d1e1523c679384d11ed123ae25e84bf1e6d04f6268856909aa12f42ba8f691bfe38fc09e8f669197143c44385ad0912089c29785f08d7316cc40e455196d6143a297c7b10f6a19d2284c6f5110d00de28481030c6a146429780372bea513459784750b7e2efc03f812116a500de08184630a1218d42978a970c7634c431b8d41095e35ac2588037009e146435c88f10aa223d469c85bf0b7a167c5df8d450296232c09883b918c2323466c45518c7618d469886371a8212c454b8509006e118c081804f0c6614642d685510bce151c2a78d3927e223ac2b785151c9235ec706821f01e24eaca928dc691e318ec31a8d310c6e350454b88f10b5a15442a3854f1a72363c475856f008e3922478c63511e234e447ac5690ade3df2478c635152e16fc2de859f177e35140a58047119604c499183b918c2324466c46b9809e118c01b85090a5e18ec31a8d310c6e35042578f370d723cf43e18d470f5a4dba35ccd770c7618d469886371a822a5c08186331afd14be28480370206013c31986b909a2135c26c88f5289a35dc79e961711e202d468196170d9a35dc23186330c6a3cbc2b2852f016a23e2488c6810aca1f1c9c748f588c618cc6fa8e111ace4c9c366800d002223d235cc509006e118c08186331af61ae4a2693271c1a003400884db1f121b3447acd031afe12e235cc0370a12118c081804f1e6e134c26a8f891c1a1b3405a9617271223d429a86b911f3167c0238e9091eb585c01b8d7b0a1218cc7be88f18b5e17949ae46b99af618cc31a85690a5f2acc6bf45098c6a18e447c8d5511e218dc6ac84af157a34fc01b84630206013c31985c50a5e11d43b384690a123cdc6bb879711ea1ae247cc8f10c6e18d431c8d59095e2af469f803708c6040c28c852f0a522d8447c86a30ce923e633193852c0a0cd247ac7b1103923c631c86350c763532475c5750ae63cda465c7fb041a085c3f896448c5715cc2b689111ea904c604181308a8311ec9978d891c8a126c2d68e3a82630f044644037806e04c4297c63b0c7218d469f8d4d0a5257345b04131806e18e431a8d3f006e118c081863b0c6618e431a81310bc2178c2a08d4d157a142c284852916c214bc35196b5046e09542e68767267514be08186a31d4658142978d768a831984257848c826300dc31b86390c6a356201bc463020618dc31986350a32150409880370c564e1c25984b9001a007c05c93271aee37d46b586f50a2a14fc6a0852909b62d8c79e825126ba1f5c316462b8262150430e41f58d46145201bc1310a8207d401b861d817a12e20fac13108c6040c027863b0c6e18cc31a8519043a087c1108ac51a9e187433b85150b66122424e88cb1aae15d42b48dc11c8a068c0fa862a919718d40988637043e18ec6a78519043a187433b8515093a12242d9854108c6040c2df85bd179a357c35e88c90772323467248c98ff6083410b87f126a118ae31588990b9d19de40985090b751876098863b0c6e18d46a7821f0a3216b49d940378262150425980370b5a146430e82331036145230ec0370b62150431982370172596229fc5b50a1608da01bc04f0262150431b8635270e12e405c80371c0e13546a040378cfe15a429f88f5119a187426a803708e518763198d67046e16d424b8dfa8a5f12746b241319b5e013c08185410262178c2f084630c7618cc31a85190c3a15842c785bf0b7a1884465853f11e223ac33b8d6911922a5c2978d6b19fd23266b4863309a613547268dd926ba16cc6b595cd16dd19de098804f020636bc30e858f0b7e16f42b088cb0a7e23d4466862108ce178c2f0851926be134c26a8497093a19dcae68dfb0e2a36d233bc6a30d7a19dc05682c91ac919de2da85b30c664d744648dcd0cee3842465c61d0c4216f42df858f0ac236bc02781310cfe178c2f085dd0a82040c722803b08c623e46bc86330a32232c67fc0ff119123e62d984971e9d232637a8e1d11922072465cd790c7618d46ef87091f02134c23988cb0a5d18766d784b1009e040c2a081310bc2) (q (ReplayFast.packedGroup 6 0x323247cc6350c72094447c48f58a5e19d425785ee8bcf00dc2cb86350c7218dc6ac85e710d318e431a8f190c3634fa2cbc0230c6a18e46aa86371ab200dc30f86211aba308c2cb85e7884a107c6918d0503a21ee420783690899165e01b80230c6a18e46aa86371ab2187c310874b184634fc6ae85970be62af439b87f7042608343f887cd12a221a4ae181e916c2135426d84c32b9a3cf479386a30bd50a561d9894f127a5de20a8c3b32f55008e14a877b0046158401b86370c7218d46ac85e711ea054461189490eb61a4c3468c8d1a7d252639287272c55054631c86351aba158431986191af61bd40a848f58bce0a543bd8561006e23d4b1d86690d1a1ba247ac0370d0e008c31c86351a7e158423a85e7052a1dec2b08c910dea23d22f3c6370c6a18e40118d59052a1dec2b080370c6614643d685e70c461f7c69f89490ae62dac443850f046603c402796d327b6003c328932b21812dae31c8635006e1f7c55e8abf19d9252601b86870c6e18d431c80231ab212bc28c8037052a1dec2b085e71a7e1f7c3d68abd157e1d2433a96030c663244b2845e78c6e18d431c8d590f5a2af455f85610c6625242578d3f16d6308c30b8f190bce56dc68284171a46598c2e445e79e3218dc31a86391ab21eb42b096350ab6179c724840f029e34145e484172cc6348a5b5c7ad0fce1a340e3931f0e4e58d433a93f103fe087c11092750a292526b7c8727020525160e887b9081d0a5631c80230c6a25146118295179250dc01b874d07ca35744a48425279a348a4a4c023286e18d431c8945184600dc3a68d5d0c3215843188f18928b18d40118639052a2f24a1b80370e9a058cb608d23187a093c31b86350c7235640e381ff03f6415c69f84691e150a560119437006e18e431a8b6b18462af455f86371ab21cdc3fb8633042608343f8874f0e9a1d14b608d5d27e2348c61e8cd9040a341467f894912a622b446183ff128a0d241d683bb076231b46719707074a0a542974cff8f9a185469f4cd98eda338c69f83b10c2a392c2224c3d8c7218d42118d5c96d718e431a87370fee084c10687f10e9a35742138c3c932754bcae145b98d465812011c5b9004618dc31a854c8d73127473045b98dea1464011862b0b72143c25784630ee608cc31980372da603c401b863513262daa2dcc80b0b72013a315c0f1046608b43198519103a18ac2308489006e18d44c986870a5d18ae2dd85e50a1d12c61d68452804718ac0118519006e1ae423085ad0b66122c37a888709621e4431a820519ee00dc2b09603152e173c6a28cd91ace071c127815b266233fc6b44d678c6a351c2b08c170c62186420f8f1899b318d41028cf70c6608343d6931f103a305c21984371a26479466c46b98a324eca315c0370ac2580c011862b0f5a18cc28c86f508d214546bb86b899f7197c338875a991b323467d4d6587724d3a315c0370f2218aa681c633191a324440e85e119f73cdc2698f888c5700dc2b096030b9e1bd4011862b0962118c2b080370c66146428a85ad091633ec346875b0ce21c94b6982291af235dc2f6856b0c62056c6b44cff9af215ac6bb4cfb91ea32466bb84d31af930f630c952f1879323626884d71e7923d601b863302a35b4c5b740238a32142423188f50a32158401b81510aba16b401185150d0e4fc25b7c6870eb51bf637e84890a2905462b08b2f006e1cdc31b820d0c6a357c2e78b6f086610e421b8b292c5e35b46928cb919ca0c641d9815096df00dc47a86350c6e2b1428c817f0cee145424485b308c618cc40e86d516d71a1c33a4b2f8f2200da47ac0370c561d1401b856111ea173c39387290c6e18cc31a817f0cee5b4c21b8b291ae235a46728387034a35ca47ac0370e4e196c2b086332c0205fc33b96d31af215ac23a8d768c57146428445eb88c61a346c14573806e1a3434984c11ed612f479e45418a5e2074443876f095e19d2260c4c109a63c9a027c2270a1617c201bc519006e18ec31b8635009e353c2a0854f910e15360788b630a5235022a0c635009e18dc31d86f51a9d14d62878511102611ee11685ba839f089c2f8404f965e013a0e5c7ad0be1064637a88870a1e03e4aed413d8dea143a098c50f0a222034a9541038bd217ac4069534809f04c401b8103009e18ec31c86351a9a2a9c55481cb1aa61cf46a8876b027a06442f485eb0a5e08942a64191809e040c31c86350c76353409881cb1aa61cf46a88561027a17045e280370a6a153c0c8847b0a8215cc315849b1b8d064631d8635290a33ec5548aa703223074a4687b52df5064630c8190827b18ec31a86391a9a013c09881cb1aa61cf46a881cf0a9e177c47a813c8e6b502c0d5413d8c6a18ec31c8d4d0ed617045548aa7026200dc081804f0c6634c409e88330e6906460a7819091eb04c42b0810308e9079e0e894ac8323084c1068217083e06440f341cf8c6a18ec02781310396354c39e8d5115522a9c2b08037020618c45fd86b10a5d072e31d863515522a9c31c8d4d026200dc081804f0a324c3c3d681cf1a6223d42f88ea3044e08a40e58b6b26da4bca5b5c6350c7630742b08bc5027a053c7938e35098605bc0238df491eb18ec31a810302621eb431c8d4d0b5e153c3f0c63b0c6a34c45548aa70ac218cc23a8469105e1cd6a058d771039073e31a863b261e) (ReplayFast.packedGroup 6 0xb2434586bd0ce320cc38846338f2251ba315c24504922b8a2f7c8c1123a56ba2a8c3cb2931098e02693a4814b098c05288388a7f17bc79c853f1cf24fb42a845ef8a7e3a1c73c45e780a24c9a2cbc63f0c8200da2a8c5511b9115ce3c891f28aa318fc3208499006e3d5a2a6c5691d5a50f49c745478d023d949c7453f9e360bfc765450d825e15b438c85448983349c07d96a6842f184c120954884270874229420d8c361b84a4e4103848251da01bc6a30919008e10985470c7218d431d80231a9a00dc28c85ad020616342df8bc50c7618dc31a8d4f2b6e5a9c5548aa72d0e1a8c29785ed0bd20cd498a8b59195658b403f8d971b260c646cd4103842618e431a863b004635342d996a7020630742a386371a9e00dc39b87fb041a085c3f88d4b0f221a8c6a885cf0d7a1df46ca95c71276337468c88a107662f84b268151280e0d249bc8d52842718ec31a8023098200dc08182130a8e18e46a685bf0b821d6cb318d191aa2352c31b8d4f0e6e1fec10682170fe21df449d88a10a1a2c44a0381d127ba5c041a4838f19b91436011863b0c6e18d46a787ad0a8e18e46a683b319ba1ddc3f044c18c6a008c31d86391a9a00dc39b87fb041a085c3f88bc5165e35442e7859129be1ae46b28cdc842718d431d86391a9a18dc6a787250e4e1c8c2dd82250bda16343a291f28207084c31d8635004618dc6a781031a6218846a586230a8e2aa455386391a9a00dc31984691aee130433487b50eb6170439a44c1804614349c484c10a7d1436286853f8dd23cf2286c4db09a637d2109c0230c7618dc31a8d4f02061884b0180368207040c2a380371bf200dc08193290c7618d40118d310c6e353c0e3821303f9040e011863b0c6e18d46a781c7020634c4100821384a24bca081c037004618ec31b86351a9e25240e385470c7618d40118aa9154e18dc6a780371a62323447581030cc24e2447841038a5e17ac2f74023806e008c3c782130206201440088030c7218d428c850d1a7e14fc2a3882f0eb514fe54b8a990b0211ec0fa84af09121d6433a450d806e008c3c782130206201440088030e6e1fdc10687f10c6a146429f85910b02163423d95b70bda58ac6468463095e0894113868d0fb220dc591854d0b7e1bf433a826904da2b345418ad113ca0eac4d2861b0a19153631a8023106e2c8c31c8c2310d2357229fc03700461e3c081882f16dd084e31a8637004614fc2a686391ab2084c2df8bcd077e20dc692454f84b2112a109c6350c6e008c29f854d0c7235641d6877b100600dc3fe87f70426173c2a78ce526c6407c1a4827d0aa234941de8c6f2d1a5c741b78cb91a0e15cc5b1833f129a20bc4498d61115e10641ff45738b9e024c862454f8c6a18dc29f854d07661544692454d804618dc31a854d105e35822a6c53f0a9e250c461893b1142008c4008637041a085c31a85511a4a15345924551906e008a2a7c0370e6e1fec3f8877e8a9b109420c8c251a0e4bd4bc383492c9a339229fc023006e18dc31a878f1abd14363e688d51649040e31a81030c6e14640118803100a00dc39386391ab207d433488090c6635042948b6301e220cc44384b9017a14fc12a850d0b9d040e2a68023100200dc39381032c5617b4286822710121e3cb018c8d0fb220dc338866f0a3217142e794c126da14a43fd863516ba2d9c5b48af5165605445a2454d8046200401b8727020656dcb15850d0c6a34e467b882f1acd14363a58036820700dc2c68023006e1f6c3fb820d0fe218e431a81030c6235746aa8737106620dc6ad8d2327a65b0c67f895311862c941df83b317925304671447b8a1e013c4434103804600dc39388051002200c319851903ea013c44385e30fb620243c781030c6107d623d8514820714fc12785ce804700dc31a802303ea040c2a7865b0a1a15342c688c88a1b00dc08180230c6e18d428680370206163401b854f00461bd439187290c6618d4b6982052c5e1cfa2a7c10303ea008c01b86350a32153c2a8858d1566151c9f888cb095e19d43b9862b0df91546232846308c215422a7c1030046153601b86370c6a14362c68d56820707d401180370c6e18d428c81031aae2b14286854d09121d2c2f5934c8a9b18dc01186350206355c01b874b020618dc31a8547158a2b1c28c93f10a9a14522a3c687006d14360818637004618d46ab80370e96040c2a386350c6e2b1456393f10a19151e31b86350ae63502286c635020618dc28c854e820707d428c850d020616b4098450d83ea151c113850d0c56202c2d785ec8a8f12bc0fa8023006e18d428c86fd0a8e202c40687250f5a165c008865f152e4c9c3748d028b2f118c01b86350cea17ac3498d030eb234e22a3c633006e07d42cb85190dfa12bc23180230c6a19dc2f386750d26151c6468d388bcf008c31a85e68cef18cc01b81f50b2e146437e80230c6a17ac2f3c5471565165e39385ed044a08a433b96d28a8f07d431985190a8e17b411282290cee20742d9851483eb008c01b86370c7218d428c8d59157e2af46aa85970bce35743a387ad0ea64fc4a9b84af0cea07d431a86390046355401b85e71aba18dc6ac85970f5a089c59045e78f7a165c01186350c72355455e8abf0c6e356401b86870bce308c66781c711ea05b447c81fd0cc200dc34385970c7218d469f86e928a2)))) (q (q (ReplayFast.packedGroup 6 0x3234b538c7905fe0c041818cdd1e2a42c24d8cc23052210e476c931918b6047440e8c9109821024ae48c8d2d4e31e44d893a12dae3c5438683cb013a598420749b198460a4421c8ed92632316c08e881d2d4e31e41378c9113621c34ac449b1ae3a54ea357c291192230f465c8c232d4e31e466c84391db24c6462d811d103a20cc253870f281a1a1c3578ce52cc226c4158826f26320e142d0830106065ef4ac490bb21aa15d49d0909911ee16b48684ce5856209bc04e83cb2b11338e127956c99b3308c65c96a7052231e461e8cd899bb0eb4b8e4cd9a7da59ba08ed31918b6308c20486d70239333e836907299730a44aa09686987b0a44611840908723b640318ccf0d9e30f4419881d023a55045978cb90921047661184091922572421c8ed908c20472204d37709820cc208ec4c10d5e4c640c48c8d05ce55a420284090239333e1488c231db2506433086ab0d5e5b6465ccd9f1d790afe15f83a698f3550498c8c5b28b603ec64895c900c61184bad803f18f10afeb3995412742308cae4806308c206b415f975b2dfe5984ab4840e87a3095c41b83d108a532ae20c8c82992336fcaa0848e991b018c230800d2aea31e604695a696d7170404e408d887209540469331035a02ec5b594a68fbb5504af483328bcb20742f28c788a831f743eb881c8523150404e8afb106e0a4263cc72b0ab931be38886a3283131b65ed970918c9316e35587772c09311e0da86110836033c0814c1f88325712404c5f70c22182460f467781e214c409145418a82018c23086a32d0e5bbca0c8c232c0a1af40788b210a6219dc32f931b1012311cbad936d270d311e078812304aa55d4a8f930c987b1aac3b596048a83150429896868a833b6403184611066308c98d87110d465a1cb0280f116421704366975b2aea51b409182210a8212e2611c6f528c9307636486cb10392f560b983b92b012f4e1a28c58979f225cbaf4b6b8286009a58ecb6b08a11256aa0901f163a125419986ab2a4d2f3619395071e292f2e2108af897931bfc33a86cf06612f1e1a1834518b52f161ce96ec975f542412882370246034499048e5aa82239409c832e974f1c9c2ae40f3887203cc05e8236971320042084b2f8d9e2cba5bac51f1a312dae10f833296cf4ea41bc43538e360d4a5b0cb0107662bf25accc5907663112597cf1505c602dc1994b2381de0cca590c0f10dea14c44434b118d9e4e9a571c17d2d7d2b369e08f931a3925564aa82ff2cdd25564aa91570616425234ac7772e35069e34a80de823b08dc1d3811d034e0272562c4ff2d4d2af635a876695673404a2d84b4954f02e428184b4937f0a7c9e78065066126c60308041292e3c0404c80ef26c1269627f84908fff1a2475147f3851e0cca3e7c76d2d75196e1248421018e523a245c1b5083e07a2144c6f509161452130c12704c21c6c096887710720a247d7429184ae1ffa0d9c1b30dee10e44e089bf105e196c5db834506822b945c4942128ea0a441478bd329162e9c41587cf0f5e0b743f993730a3214c435b8bc7134a19d23f9c1b30f9e1ebc32d8bb70dee0d145728bd3105650841a08b89051e2e9ca458291105e10e44e089bf28661fcc28c8531178e26964a995151795254e31f94f28fe706cc4e0865b176e0d14572942106822e2414889bf28661f3c37b882f0872533410d822329d64f723e7c65b176e0d14572942106822e241478ba728ea522c5e9829101de06cc41789c1137e2ebc3e786e50dce311c5e093a7271a1d243f285f30fe6252409047f3905614642988649178e246448a89171202241c43294ab29665d845e58bcf2f4e2dd23e7c65b176e0d045c481b3105e27044df954b26d5196ea8781b315ca0d0c4d843938cc6196c35e41b3954e2edc0d9834515c906ce5e98bc10a4e2f045ea8bd3134a2a9c5db84230dc206cc5ba8bd3154e2edca458bd52b062f3c0e380ef04a210e431e823702e21bdc199827d10461924a0a89190fe61e743d288a3175e0d045c4828f174e5db41c941b38dee03bc19882cf154e2edca458bd317aa184c2128ac50f9e0a8c28c94d71782245c06786e110ca223446e96d509d63f4c18a972f08d606ccaef47cf97aa2a9c5db8bd329162b144a98bb7084a2af409080c30dee03bc199828f174e184c19882cf04fa208ca3894d72daa0eb448c89170296228c432888d12663f4c1078ab30f9e0c5471387f304de1cdcac74ac5954e2edc1a08b88957b1bdc0779590954f2a9ca878ae495671b845e04aa786862e2454bc8372ed5239ea7583628417128c3d381bf29661764485820b11ce13ea4d8d529171126963078bc092a7149c5e0494f8e3204bcaf3494da37647e41f8920292930b0c3818332822309440ff410b8216082c088486d885e05cc43648f9965236341568e5491eb089420748f18bee128c2ecc6492a361762475c4c72665235641a960691970ce4071810c919320dc22648938f665dea434c52b18f1096612c95a08ffb55541c847fb868e0ef49c042a9854e0aa47fd47f79fb246623f8d27b21e91f865f782848f1f29cc53880268eb326c44d7802686a304d41a8474b8d9a12e239fc66d0cbe1ba239ac423082a33e237ec76d074d1ae61ab83a2894f1a24a2c428b894e0a2a326c26100ae063cade431b86363cec75b830905e219346f946778d46) (q (ReplayFast.packedGroup 6 0x5712625c0250036008400984a30f1d24963808924987b294c3d18bd383ce2a025b5c481120652aa492c46108c603ec28b4781844a08740ff45d58baa0d1c19d89788bab25d419f89f28ae7113c2ea94e90ae6171c3ee81630d5e089c5e289248ae715cc3c0846108ca0a144d885c10ed616ec112821d260607fc3c88b6a978b118423186f50a2d2dae00d845f08c211945e28b6b25aa126435d93d720a52f1622f8465250a2f1482986bb0f3619cc93391b324460abc79a4bc580361aecbad4b6b80361184232856925a2125c24c92e72c92412a4d8c5cf0cde19743ad846108ca0a140128665049e058c0ff81c506c60df41f086bc8ae715cc3c0845f16d626c45428a6915321054234928496d714fc0108435038a1ebca7f8a9b0dee1abc0d549b18fba0084335845f05ce26c4234928523ce0bb491149b1804219ac1738a9514ae29cc24a8d09131251d450f45738fd253f42b947eb93621fac8c5457388c211942b949b185e60c348fa414588be118c0a28a988f031f743c08ac70bfa2a623c0c7dd0c1217d454a4495905612522eac44f08c611944f385d50c1617d44f78d8713c517562278b6b13ce113c5e28971049614b432289151362008422f801308c2118c23292bd25564acc79985d513ba1bd428b89db01ae087c07d90b929c6539c3c045d593ce18d4230846308ca120427a89e1050a17044e789eb23e6209c3b0880b124617a42ea89e2978b26c44f3845f08c2118c23295cd13ba2f144ed846925564acc24084a313c2278c2e085e9178f202c8f949b193ce26c45e2c60913b526c62308025002605bc4d895cd13ba117c231846516d64acc44285c70b76276c11284a32a86278a5b5c46913b526c64ce801b08be004c4b8809700fe26c45b590370ad63f025b5c5670ac63ee24d8c45f08ca3efc82585712069249622f8465124a11a44d88b6b154a2a8c2fe853725792dae234845f08c61204b858aba9363117c230846525564aa42b39104924b117c2308465152a2a3c5498537090259723eec1c72a851bf630a85fd159515364c38339143513ce1a2833712f1113e22789de8913117c231895b1521113e08e81c71562071452f8227004219ac55a94e914f20b9c684945d14490a46a8b94b91cb10806230846301c60394148411d956a1abc4da854d0402297cb8093dd1486113c53c8489023a20ac279411d8f5e0472279c7370e9a2adcb3589b0889f20c412987dc84031abc4da854d048e2abcaa18ab10c6e1184231842d037e1e9c1008a79089e20c4b60804514064f2c55b814b07820f1c1ba882703265a6c52187e510b6217428c8761101a2104492850f09e62a82100d54315620804323c5f715210806415954315621e9c0df83ef085a1abc4da854d048e2abc10086370dfa514c48a89071082526c32388050a921f9c4c68b1101c60394512945b15412abe230846502e605d420446fd8f4e06fc21682470c6e1184232880b101a514c48a89072936191c420817102ea16ec557464788c2118c07085171542128c548454daa862ac455c85f90c8e2adcb60854d14f1191e37e8a5f2a862ac455c85f90d5e26d412386471242230ca748a7908320efc4624b6181f6450a37ed54315622ae42fc86af136a091c37e8a792d822adc3238919114626c45acd2f5287526c61a483552a42290a3eed57f27951bf6aa18ab1157217e42a646af849e058c0ff45ef8042004c06c454d957219743358a910dd2108c37092a28913080433583ad077e0ec41dd8ab71486280c3b68355074a102c1478f408403080c100816304a626d453c8ab50bde297c244854d08462ae233bc3550df915369ee87af06de0472244d5431562117c23184650cee2ae4b8093dd0912290c1b383b124c2495c92e9259213619fc2a6467788be118c2fc90af250a4a542648a908bdf080455a825314f220ac128898d092b17bcb62448988c611943a68375156e0efc9c1925d0ba64962204ca43050a2aba148caa12286289208ec82f0fc902361e9844c808b094c0ff40419db20a4421c8c23192212240208833103a0474a108b6a8083018c23082911846572402080ef1922122420494212632023404d8043008a5bfcb538c792cc219dc12886af18de20bc41b953b023a12543ee93a1081d207e6368c608fbb1f745ec8305087a41923eed06722d6456c694916480830a44244809d03520102244c6ab18b659cc15fd3192a81010676c82910872308c204806301320034a738043007e02743578c910082550407d8489023a4cc440e881f105e1f7462c8b0118ba56b448a88ad057e3c5462589550f4a4d5a15fc439013a324498c817f1846102476c82be8fbb308c14884391db20104aa0809d192203ec98c84890d5e10240318099001a010c022803f02fe1254ae48461068a1f7432c82e7057f2f1415f47dd8fba1b3c36c8ccf16051f76bd8867480831abc76c82911846018ca738bc700e21244b5386570cc2198c3ee96d901c2367c02089b1068a2c145858b0f0a425ce24d8cc5916024b3c0658c508083018c04c804300820a44648809d075a16fc3ad8382892b1abc148806300e226c4aa087dd2842038410f94e717a60eb424a8301178e2d649678b6097a70bfc1808bc7187a2f4c5854bc7978e2c3261ed2cf160a5bcc58049b193620a4464893191846316c26084092b92) (ReplayFast.packedGroup 6 0x24cca7894ef1502079c529848b099e316a195ca850482208c539861b03aa1ef4010845f0026118c232898701ae14ac4ad86490c5a245c0f388651972294a084c8db191a27ba046c08d2a1e0234010866b08c611940848a8103ce0aee1739474821304244eb8a8504820aec4928a770bf61484322891711ba1b7453984a3019e13a215dc46314e60084009810901ba275c0678a850c2228c4120808d0cd61194a1094750c8a0b9c48b81e710ca2a049a98955057a50aa084c925011a543c53b80ef0cba19ac15d832b151a1bdc3f98a730dd250ac37081088657023407789390576008433594752f0e0b9a15dc08d2a1e249453b865d004219ac22f846108c61194a1094750ce60b9c53981e71502128c27a8a8d0dd21b8408492cb256a0aec19544f5811a03bc010866b28ea0b9ca10867304a224e4bb894cd0e16023412894210ce620bca878a8504fa28f435d87e305820b0c544836f0eae257c65e89ac865712648234109804219ac231846509ea04248b8929705d60cac8f1410988c6119417f841d2302042452944f5804219ac23184651a1648dc195c2e70213079c6258a80811b13d404681091a0a0e1419589250036199468c94e913ba27bc4f3852510462a5c14f89c9268e348c10f899d07ba112a691c07d076a5ab268ec83508993466418801b0cca1144a94821f2dc1341608484f51a0a34261e388c89a0b53a44e7439b87ba4f0a084c4f5011a0e6c084463b8c6a18ec554410983aa008400980d50656249406381091a0a2b4c6848a089a0b031c0ea8021002603542f98d05155a2804684c4270686421a682c0c7047a1974335845f08c614946828343211a4224ab08a9f0dd2131c84a4d0588c61194507842729ae245c432848b26a6247e4fc81e7140d042619580c7047a17cc492891f2b8e04246848aad1366109c411852d00fe56a41088c0682132aa452489bd1a0a0394291807f0212213442e86bb032a0ee45674d09847a342421380e52b8e031c2f9846308ca149441194d7180e245c432848b26a601fc4dd81e713513426ae3891f149e2b4c4e285250d762b5c413977c9a0f0754316439b89ea2324a94883108a21bdc21c821f044624e49a3881d073619ca437c23d155229a44de8ab50c76039421681b51a0a21bca8e4d0588c211940b981751a0729241428abe99032a4c4368285147d229e10f94e690872494640432b906e0084335832b05ce517410f845086570cac4b8801b0cca118c23281e71322539c464821f268e229c4218bd70c59229e464891f07d225ec4538996987725ec142898e86570cac61d4cff904e190a61dc253106e112c98b8cfe8657094cace408d89ea0cac0468c3b07a2118423292ee987725ec61d808d132e513c66789711322229e4ca8827106e539ca1c821f12da4d1c13e88a7137130ee4bd808d132e265441b899b29d2539ca1c89710472087c4b68c3b268e246413e88a32b1933fe33583db0ce65b62046c3df011a006c332844b043e4d1c67cc6bb053d023641b808c99db25c43ee8990865713d4195944f19da0f6c9e14ceda7861f7421c866f0036008433586650dee20dc98b82e70f765b64198829f0736510a195c4f50042004c06b832a991b32345694ce5940e17ec5044cdd939e0a144f04cd990021142646c5fb159531e67cf93c71f2924e6010866b101a1ebc17383308657323449c8c91199e20c400d866518f20cac5eb88c929ce210c867432b804a006c010866b0cca5b6417381d3053e517410f8235045a114c1cd832a98f3008433587af05ce31e4a734ccf88c611946c34c918cba19ac374451f8a56147c5544c8d88be118c4ad893913b6117c231895b13fe50ac4aa8343018e421a49cc9251272197433595290dd131e610f945c92731bdc299893897af20c4bc993dc91b7236c3038613158d236e4f385f913c51fbe3f786190c262ad23f7c9df0c16279a27ac6f7150a261c4928a7714e6147c337865d08be11842318465049631e42f98c911502079c52987ef11b62a3441187a50c92245c432893317ae13d46468a891972275c3108a790eb61cf43e584c7255932e6064848a991b1fbc4928a7717ae13d44c38a730a3e006c00984610d7614cc4fe8099010240f25ebcc790be6261c4928a7714e6147c12588db151a208c324891508ca118c6488a8103ce294c072863b17ae572c646848114f932366468a8918f217cc4c3892514ee29cc28f824b11b62a344118649123221742308465050a170451e89ad2c521aec4fe4c8d88c211943b0875f147a0a1453e48db88ca118c6488a8103ce294c216863d18f217cc4c3824b124a29dc539851f01ca18ec21c882f263e1eb44eb881d036a236c5448827188d236eb83876b147a29f40bb94da8fdf31e42f989870496249453b8a730a3e039446d87ef09f62384a6c48db930e249453b8a730a3e31e42f980e50496236c64684e70c92301c48a88e10932564a646c92514ee261c0728a730a3e092c63c85f311b63244540845f08c6030c06489d70c4229e465c86dd191932e623484e4992331e42f989870496249453b8a730a3e03942518c910dba236c06584e891b7236c46f88e112363a7c27d4c91924a29cc22f84630bde323629990c098f3249453b8533130e29cc28f80210026118c96b8a810fba275c06b90ca98db05b42cf4c5b883e))) (q (ReplayFast.packedGroup 6 0x250c48e88c3137211145ef841714dd000e2b084b1008a1634001471788c211945098285144d13de2308465140a0a144fa414d88c211943af876119b9000e39b80210cd61c5c27b814d011a08e41b9836d05ca000c676840b081a086c40084528e2f208c31a846108c6119430988db133a27ac0f395430bd2091c4e981b1044a089c405879d101a10b428b85bb13ba27840ba875f0e2e27340469745077e24da38bc6ef0e2d053641180210cd6118c23284f7011a0b9400184270fd633b44ce86dd03ce091c4f194530f461f2a001c45f08c6119410b879d0f461e7c2f48ac913c626ecb8a814d250a4a5494f80030a8913de2318465049a108ca129549122e24843ce87a31266230c2f48a611375011625887370b1a1f7427b814b10460114a1294530472092c123950f12d901163ee8823122e248449988c3008a091c5308a81a9d208e2530c4232e8a2a0456440458fba26ec3d187cd083a108c4d48239038a0112258c58d096205b453087dd10461cdc010866b220217e456489bb048e30241df808d047228ac02281c514ca0b4417290e098131184232964726fa2aee55d8285148d29863ee88230e6e0084335841d0846023411c82e5008a071453289a90f4617e412390e328a60bec3e5cc09122d13de2fc860f152912c62ca84b0842f085caa48247133912c6411846108c6119425890fd21f638bc87f91010c26236c4ce95430bd2091c0d88225044e202c3ce880d0b76145c4f084f713b912c6411873709620424213899d13c6091c3d19453122e24cc3e5830721dd12c6411846108c611940f395430bd2086c112880b100216ec258841f083226744f589e1047205d4123875f08a60eb4b8f44b1904629ac4d489d314c21d7c0ba8247084a5c7c258823899db109c20e89d2991b02344d14c4ba89e08e2412c82b104a2b4a61ecf7f13cd2f4e0788516951b10ac218808d145d2a265548925145d257e07280e312bd2a1623095cd132a032454c492f894624ba51ec3ad14792a063d188250f991e561a280c70f2915ce4f38573132929f6115881c94f31a0cb6e4a778eda0e92539c3af1425294e0e2840a947b114c59b4a318a56092ca6e4a1b83ce18ba4ebcdeb047126b621e8d1d0471261e5028481140123d61aa83a50746202c47a495f943e249454748fb924a28ca471c5f30c1e17dc56b8ccf159120c62318465100220c42f48aca851b1a74146484986ee080a3c7c80b0fc5196e2bd89250a6515ee125882b09ea192c48d884f0af601c427a802108be004c230865b0202036485b84992179196e22f84611fad15ee4fe857b151e0d14324c0cb021517be5278285158515ee0728345021d15ce1a2865a89eb1464292852b065727f454742918be6184c2fc8cec847315cc4eb8239151a023450d80210cd6117c009846308ca0b941488a8103ce333c30f8a5314f229cc06e82d108d2033c83f4291811a286c1488a77150a15cc4eb824106561464012801b0042004c2fd8645122a238427a4291852215e623095cc8ae71184148857314ee118c11c8a8d01e2152428b457384722a34046857309d2294a2b9c08d1436118c11c8a8d261e2a041958519150a009400d802100261e3c2a6c5f72a0113a6010866b07170b94a7f432b950a0a4411c8a8d08be11842318b1914ee1484539832b13ae4c3c54084a325ae4abc312846914f10cae5398a8508c20a442318b1914ee14840468a1b01d21bbc31a8239151a10c433780250036117c332846504821844322891511c213f4a788481150229f40f38ccf0c3e072c142836314f206c41508a3d08d221048d8838b24a10a46012801b0042004c3c78239151a023450d898701c617bc2b985f3150a092c274829114ee2f14113821f045a191448d884f0396153453c862513ae032419541cb88c611940e5454d84722a3454285f309d2092c322891911f611a42a68561122e23742308465150218a40fd857b0296202c2bc85bb0a6e29f22bdc239151a20bc3f186dd01965cb22a6c5610be6118c23287370faa15ec2f8814b1c650a46542898709d2092c0468a1b08c611942a680cb11960a4442482d111c2294ca788bd28ae717bc046845f08c6153470244a18bfa128227ad4f10f1d13a628c852513fa29da195c54d021908e611c86e114e508e65188a8514e6183c411832b13ae023450d846104721f74540895f122a2384a788a772b9a2f144c380e1044e087c97c824b0ae607fc0618165180e01fc4d64239950a29cc30787bd011a286c11c85d10c4e13d432480c313fa29dca7884a311c6237427449fd88c2118c09e44f58f7a08e42e8862714e613d4324c64912bf3e9454246498656275c0468a1b122a2384a788a77178a089c10f957689eb1ef411c8a730656275c046865d004219ac22f846108c6030c0fc84f5130e2c8408c8a7705ca1ba42518fb723e20bb494b44f5950a183c411832b13ae023450d80e30496301c3248071122a246c470884f29e2043453b833d178a27f4116807f135a0f849f24239950a29cc307832b13ae13d423184651502079c3108a5314f208e420e941484732a1430788230472091c4d68643122e2374b9780c30656275c0e3893982c607ea27ac46308ca1e9461e432b8f7a3244230832b2b9a2a14120882314e6186c0468a1b08c6119453b8a310c92245448b88e110ca) (q (ReplayFast.packedGroup 6 0x93c226844b04711136001823f13de093c56b85bf15861d7c0228827042205a41a98bab0c9611341d989191236266c52788d3109e4cd40389461121a2ab44928a3686a7146429089fd155908fe00185bf15862b5c022823f008a2b5c413800304220f840b4844d13360ffc1d98a4f06a615ec2998071178a087cb2f444d95ae09540499335149e0ecc1ffd5c704710e6e049941286a7266cad6891b109e13d4486865b146d0a2e37794ae847f09043af846108c62e545cc88a5155a266c28c8b18821309345d588a50ec22912022c04513ce2b4c10884270211084632e86650d790426001804513ce2b4c567882102d20424ae38239047e2f841088a4915524cd40388093132a051629185728213087c12a8257047226544f38ad31042118c2328bc51552051453481e702122b1c0db8794828b265411c83e10b7e2afc31c812b104205a422f84650f4a06d40a2877d0e6e167c2f987948423118449295cd150a27f451789950a32528a022c045000505160958a8d128224ec48288ad12465bdcbb983ff0dde05c45248349145e0a3c1d14045808a0e6c11c4045842e05145634003800601144f38211158e085e31087dc8423011400189e71502051654c8463028a2c8455484a315322b4c32e866b08c61ba43708423252d083628c89fd0a3d05164ca807b15322b4c32e80210cd6117c00984630dd2036486394fa8263543c4ca412b88c211943af87611a0503364cb8aab01c623ea022c00315a6000c0228a9880f703940718a88808b000c5678821137a08ec0ea846508c6186c022862d03ce29a4067820c808b197433586e92eee0512001c45f08c61194001804500f607540958211019a079c316859f029604c45648b6d011a0d4c11c40cd842204ac022807b0c26208c1209453122e24cc4328915115a07542b0828b04721094b8485db14d61e942459539283a085c9ac80cd2bd50a2e30988230482514c48b893310ca2464451828b14d6232421d808d142e0f1c1ed8a3913f209fcac6428b883e122c62d86dd25f50846095804500f6184c411824128a62454456800308c61194108828b011a287c54a81e729aa295a1e7c35506f90d4e30988230482514c48b886512322174230846506a629941e7819311b205cc55d43cf804219ac1d6844b089a0b9410d8b8886a7107ca0d428bae120efc54e421183aa117c23285d10262052c45d41b988c211945208285154505362308465187504c641186130482514c48b8865084e32ba095c04500f6000c012801b0042004c3ac861310460904a29891710ca075422f846308ca04ac4b68cb9019226a40f389bb0c5a06dcbc5859e8257118409595cd136504ae30988230482514c48b893310ca245448388e1115a118c232851d125e26ec0f389a90916534c62d82cf099e53bca3a89a280f701144118003004a006c010845f0026119403d899d02da167c2f986210eb226ec3d1812b136614742518643122a238448394f12912268c103808d08465252095c925134610c44e0863508c2118c23285cd0a4e0a1432189a7122a246c3b0884f12461bac28b80f112da092c06588ca80f70114411800308be11842328247025627ac0b6859f0be61884a298a9d1592246448a87a310ba228c47096d115820a14525807b15562f142308465050a292c10f822d01e216ec4cb8803147a541203dc5272c5205cc4b4824708aa23c4a7884a3042206e40de8a3309f213ec0468483090a1fe41d8839100f60a2a095c247008a208c001863508be118423184650256216c42e88fd12325ac4a2985190be6167c0b6814d11b6079caa185e90262274c112880b13ba572c2dd84f12b762782095c0450006118423292ef02560eb41dc8b372786273a095c2471046117c230846506a6167c2f99453123224f40958bd5032a05c40ba8a450b761d743c14353829605b40c98173139d04ae41196eb104604ac1e7856108be11944e7816d0b3e17cc3108a3f148e0d4c097802d02ae214c47797470a850f3e38e87390efd0d4e123882328a62454483846108c611940c988d902e2083c52294890b76128c4098a4100fe145c078897a8257228c123845f08c21194095819302e6273c0b6910b09324452095c2471046158422a845f08ca052c016859f0be6514c48a84b10256055c42981270bde0f3c0df81bd06a6259c03a883886a71d84a9083530efd17be22a846308ca079c31089d312c2273c0dd8ee52b1912c648385f3286a0f3c310814d0f050f3eb758a46808b27141238ad7104e01142f99453123224f423084650b9a0a14b758a4e808b27140228ad7048e000c22f846108ca167c0a5816d13de1fac48c885d03260ee49778a4e808b1184232817502e617ba001c7370006271456b8247104e01142c687dd15960f3ca2985f7153d0f3e48c893d09620eb41df93c3047101160018ad7138a1cdc4f7858d104e091c31a846108ca01140468239146e10c43cf894109620f041dc8a0f149e0a1456181750fd624544188c3901c2038c074899b155a4bfc1e7483188622b2c4189543079e06c44cd80e310811fae413824728a6184454f479f904e091c230846308ca24744dc96b115961464aa185e9026206c4112880b155a587c2dd8175158512c6413846108ca12c2022c827048e118423283bf008a12c63bf8fb3088b1d842f740459282) (ReplayFast.packedGroup 6 0x2b242318bfb1016000c8f94109959e2a7423081092b9a2aac28e8003156e182422f84630946543c11c9425122e237423484e509ce0c44940421182122a740018ab708c208443148ac92b9a0114555421188c611940f38a6b04222b3c4f582410212000c55b8a9d0c121184ae68aab0a3a530ca8793f8842327ac0678a9c82232f1c0664109932e2b3c54e852b00062adc304824b0c8a246c42780cb119628cc492808d15560d14a8b40cd88c611942f88ceb0bd1011622f84630bfa128c23492b28007011456780450422265c001808d1466038c08889c1153a238c03f80cb1461000e0848045159e0844022823d019a2aac001851913f908f60228211132e03945678525000710ac21d804502222704001844d15921184232882b2d2e2cdc1428445158231fc4f54211822201145678211047a28cc046843b04de5a5c11f895684df0114567823d14660424046423f808a2b3c11e8a33011a10ec0888003166e0a3c2a48b22847b084402281111382091ca878239105630b4084833727f50846022846108c6146458c8aab0a3a2a72088c00309f60114567823f105630b449088c31232240412685bf158204249898341066e070c5058a3302220d144cb411189e203bc3f98aab2956292a084c0450006108422289ea808b04442df826f047a000c022898f088a14ea022c045047a09bc08885bf0006095408483d5012605a4b2f4109940a13ec08483bd06825592022c23d04de04442df8109008a2912084c4630a5a14844c78b2115450116022823907660422088c26f047a000c226846108c611942e6828508d6146410896b1122a238448384e90a7a2c84bdc81108ae723bcaec453d8a325ac448c893d08c2119414288272dd601fc4bd44e9800608f4137846108ca1734142846b042214f428c88272afa13a44bd8533178a28fc07080cb23d513a622685192afa291cb58891511c2118c5908a41147e17dc25194f1208a1c5c31284e9011914f628c96b1122a241c470844d0036004c2318071012e55f45908111948e290451f85f729e252cc38b8a39011a0444274d6a30842273a108c003089a09bc23084650b9a0a1423584e912da08444d3851f133e2e64a948b368a3f0edc5cc44e98a32118c59084e888d7000c23085cd08c6119429a882f050a09bc413823d089a197422f866511d21af423584e92d62246448a893d11c25bac5238a41147e128ca7892c7255e1c5c24c80ef26e6252482144e9904e009400d8021002626ec4d389b30eb217dc3218919122a24f4470851e88d7209c012801b0042004c04b846b1232245449e88e109d226ec4d389b30eb2147eb8294f1191913a623196eb148e25ec5208a3f00fe128c821446bad6230bc4b6426f847a000c2308465157e0a142df8a49137a09bc2358245090b543c11c446b88c62c8455483b902e611345638637151a11ac450958d04fa508451780e9108206dc0df89e709d229a2235c8b908d629a4242844513cd1216a878239082e2c92235c11113ce543c11c842116490446312811084df16fc4de846108ca0a1452483b902e611345638995048609bc42d950484df265403d8637151a228442084852c9a06fc1a4977114d108f6001844d08c2118c137846b158e265428f823d13fa2a64a318aa889f3117c231895b153108f6001826f08d6265428f844d158e008433584f90be618944f38a990a66033c0db823d124a2f1451782e5044e232c42588652b86106c9e48a688a3f083454c446b84de11ac2968527131111aeb68800308d6147cb6880030c4a14ee41395ad1242230c3ab966302d208e424a834527020ecc44783ad08420df44e98355139d147e13796d1000611344c884f90be618944b8898909ea13ea27cc0032da211ae22f84650eae05a42cf426f88c2118c235851904dd11ae27c8003089a5b44563818b0f7a158422f846108c611943ab81690a9213c45548a990902128c96492cd22224a9c29d853d007611ac73b44fbacc608e227cd6d10006209c226845f08ca1d5c222966302d2152411c859f049a30b42f98919122a240447084f10a3e13ec27a89dd09465bdc240821509f113ee278882704aa1d7c55284812ee613ec523451f89e2209c12a875f151e1204bb98a3f09f74cd4038816089eb1084baa44f188c2118c5e944b1904e26e2245c3ad2e1912164f38a8d132a06dc03d88408907039407189dd124a2732226c61f199d1116312845f08ca1d5c6364111905e008400987af038a1f942ca8203022203621ffc46108ca1d7c2224315a376451c17b920c84df2c64474423f88c2118c28c852d0a42265c58c8aaa842319bc32e866b0cca1184232875f0ec226dc14289a6808b197433295c70d79000e0018045042208fc1ff83e109062494211824d0b7e05a433586f7089a0d14137899713165bcc1d9897b051e50241aa96d884df249441183e10b7e05a4010801304aa024c07794b728f6334cb2f944101860b3c28c864b01ba246448b86af120222342c6838304de0c543708a93147e52ac547448387c205a42df84610846113419b84f31466095404995cd2cbe288c50983b32de51136211882308be119422393fd117a23042f9893d123a167c61687370a3214844fe8aab2b7e2a8a1ffc00307fe084211fc00304220f84022823f049a56e411c423f800608441f0823f13de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc3028421019e040c55a40cd800604ac0668ab9008a297c0988109004219ac0e294ff2ee2047417283490be61bdc55a94251232228c0f58341068a280c4c68b2304fa0a3c52183b3071907ae001804514be042478483b32e02290a095c0030212023411c8a252a1e26341068ab4819b000c0228a5f021220843de86e108ca118c0f38ab10c061e8c31b813108c22ad431380cd0962245448b8907126624bcaa98aa1084a249411c8a250862248c37588a70a2d0336001844e808b04ac00181eb13be081c084826f1042011400d866508c62ad4307842d0dc2105c0468239144a113c31380cd100232449e59567078e0f6c4da8a430542280c13f91b72b3d10b6022800303d609bc0848821040e04ac55a860f0dc22ad44ef83ef0cde0094010866b08be105c046823905d2113c31380cd100232449e5928723d20f1c1f8836324a5105e60f9401284910062318c9125c90a5630784bd098e1f2c7d2412b840e09bc337865d000601143ad83ef0212009400d80210cd6115422f866508c2118c232873d0c2a08fc1b1812b011a0ba41508401021209bc1038615047e04ac11c8003008a189c31880cd100250ea095c4170256208420b9767052a2922200d2e325d24b0c96a925523ee46e4390813508de11c434e86c70b0d08fe2308465050a082e00185c4840f082c0f5810904de279c00189df0e7a1fbc41087a5047e107464187cd040e100211fc1eb021209bc4f3800313be105c04682d11399082e54c823f0fba09bc337865d000601143ad83ef021200843358a91152a082c39e8417011a0ba450f82d123ed08fe13780450212000c230846308ca2a4454c862717f6202c2268285047e10b2226c46308ca000c022862717f62004084826f15222a6420b82392ace1722216c02500360084009846108ca0a142dd8a3f02fe1d64215c3b91b59105e3d2824d19550ffe2f987dd0df909be0228ad3008a07ac4f7810900062ae41378acb11fe2b0c31389b084df01140f589ef000611842318465178e2fea100c3b3118907ae02283ff0f4a107c13783ff083e1e9402281d50006120c31784890cde19743ad810903d60ffc20f810910421e940da8003156a090459995a90dba030c10041eb9042117c23184650e7a4b8c97492c30f9a13242b581eb12a10ffe02281d50006120c244842d02120084009846108c6119455c83ff153e2b2c3d38ad3104e12c447f88b5122a2b0c375890729662ab429a84f10a2e035c215821f0402105c386844c8913122430d86171571122654f86191521120e022800308c21194088446ba9024a5c94384c52545113622882388857008400981d501ae080436e81b5008a0424001826f08562ad456989950c2e208439e8992885706d4413824110d22ccc4cd426f8212000c54c8a9f152209046414201800601140ea86310212117c23184f90912256c1208a9f083e320a022c04508ca4c7c010801301ba080402281cb044e086c001865d0cca047c2e780930d7908060228ccf0be6072c0d88465263e10b4084820113ce276c4b888270496514c29589211186120c215826f133910ae31a846108ca4f544368cdc84df209c23542018042011400981cb044e06c42168109004a006c100826f153226244138241187e257c49088c3085611343ac846bacc65b1411c444d8c6a118423293d5190110ae23084630a3214942888a8e84df011466785f30396089c1f78109000610ac1378827178a1132137c0450396086c13793b1047111364ca80c910dd10ae084842b105213ea215d663047209be20b8045199e17cc0e581b10f2a311c4ca4201808a333c2f981cb044e08940d8842d0212000c55a8a91131a0804413824110d214ac0649345180e105c9608aaf00e208e40a5956f1369053622f846308ca4acc96d856b223904c6084800308c21194137407b868a0232022c109000601145588ac7152a209c304807b132214ac125820d0c9628ac490808d11865b1203dc3ef004219ac17384612b9a543ca3a8aa5047228ac28e8415066e51ca022c04500f608e4a8780450212000c413807b011a08e409888ff0042004c06c9529285650a401083ef0cd60ba42308465029a287c54989ff05a20a142158a3e829b50a401083ef0cd60ba40a6871712f227cc222c7610a3d0536168820d12ea0534215c27f232641dc82f420d8a56092c61780cb1236213c46541319522311ca2789de80f7000c1058463284a2454483807b296604c44928b2109e62e9203dc003041604242308465152223fc549828500f628fa105c5f50c8d04c60848003154223fc0dc807b876610549c140458006006c22f866508c2119455a8a990bfa04c4105851900f6573455484a3296654042348045121628bc18d86290b8a173c46f80ef2842094414284e726620a7c06180932cf501ee54c820b0a320424414899500f62142105c1091052000c55a85fd07de008433589fd155252cc105890f0dde230c51782e72d8a51d44ca413195322ad42fe808d047228bc21589fd15525404106813088570234517802107de19ac1748a990bfa117c00984630a3254045548b21132a11a406c80cb1985102629b971284df1d7c3b08408847f1d8451f423d8a3a1532108c46108ca1d7c3b08aba841708442fb851d041508462168109000604ac4848ab48213118410884650212) (ReplayFast.packedGroup 6 0x2dac32589f5122a1db447084fd0ff21fd42d585a7041e14dca96891e8213000c08480cd02de24942218441008a25b44ba898b0b820adc4c789950902210c0b0416f89e604262218441008a000c0668579021205442e0816f140a2804504828b13e505be06681092852000c02281510f9e0cec5394151933e0cec4d14109819a15e42218441008a19bc32e866b0cca11842328151133e26cc4de82b7075e14840b089a7090204220a8c003019a1994a10867315c651d41d680210cd6053633b82e682130a144db410393ae000a022c14d075a000c022823902060eec35d8a088207091c2308109070a0534081818b004219ac11c83bb1056033427b95cd27b20a2c15d89f2829f0aa43fb414d8206062c00d80210cd6004c04b80cd029a0ba4a14942b029e0eec1da8239075a000c010845f002611844198453043a094c03d80d512f6284c8e4833d0e163f5a0a7c0210cd60ba400d80130316025c4fc897513e601fc16883391fcd0536066801b0026062c04b8925011a10ec1d883bb27b213dc4ba848100fe11841a290008263477c6d94111901a1f92081c0250762040c1d68025048a0eec098800306aa29dc1478677044a008433581108263000c1d683550eda0c84232846303ce281c50787a3141217e4a15837b08461cdcaa4411185ca102a084c0250762040e1dd89f5019b1aec001407b8eda0ea2022d6af000500961d682391a3a000e084811100060efc0984003804a01ec4ed807b00062a4402280cd2ee20d2408881030212053402280cd0f5e01ecbc38a3e829b091c413876102e62182022c07b008a295a012c07b008a295c01280030222062c00981d502de040c1238109104e01ec22f846108c611940f38a910c52053c3069125221a17242b4828517ea28fa098c0cd091608e2088c07b02121184232811102622a640a689db0962248410588c3050a28fca87823908420802098c11104a2033403d80450006009400d80210cd6004c52b8759086a53fc0e282e501de4cc42e241118222081c127807b008a00840098a5701b2071449c411180f6276c03d80450212000c010845f0026118c2328a5715222a640a6898901ae079c3008827036e14b431480c721722ff4960410380f62a62066c103021204c403d8a99019a04420a6c07b008a118c2328a5703ce2a52066c109019a040c3058cff123224f441380030212118423291f30eba1df2081c07b00062a42066c07b00062a4408181eb019904c639e811180f62a7a066c0cd0cde1974001875b092e118423281110ade15a4968411188c21194969856325a9040e03d8a9900f6040c54f814d0fba03340d885190cde1974001875b0212117c23084650c164b5489392e909de052c4fe81110a6e2a92081c103026104462308aad155206e40a889b3092e127488c81a32081033603d804508c61194066807b0212044428c866f0cba000c3ad807b08be1184231846525764afc1088537151e14d4549421180f62a520f5c07b008a000c23184651436295a0d8c66f0cba000c3ad807b0212117c23181b102224ada0d8c66f0cba000c3ad8463029a118424b92cc82a31d84215414d80f60424088c73d153d040e03d804508c61194066c1e714ad01ee03d851913fa23a203dc0cd0006040c03d80cd008a0424001866f0cba117c231846502221d6c0a686270c62079c537873d08024b7c95b93e30ad607e48904111819a01ec088814d08be118c23281b125624adc2b6910702a242d4940845f08c60c1490e41b188c611940d892df0aea446c0a890c324660c1494941b188c615a42b5912102a2432491c83052531053622f846308ca4acc96d856925c5044603d80cd08c604440a6837722fe4a5417f9234822301ec22f84630fbe044495a928108be118c183921c82a307e4bbb411188d2033203dc0cd000601ec081c5f30206333c0f5407b819a0114231846500f6079c534811108d2119423181e7008a4c7c4e98241039606c43d68109104e190c48b88dd10ca119423181e713a6006c22f80132b0e5ddc067907f09d60bec0f4411188ca01ec0018461022101ee03d8925040e03340228003004219ac0a88a6908d2084411f838b0c5108fe23095cd0042117c00983ff13ce035c54297028423033408480030cde197422f875b0c4e249c569415180f61184ae6800302a2189c32e80210cd6117c00984630dd203644ad4151978a089c49280210cd6054417293c882a31184ae68925008a04244c1820d142d01ee10380cd008a0424001826f104e190c48c890100f6296c55281510c52189c3d794ff049e071421a80210cd6004c17281632f0e07ec52080d90ec210240779331154505460848827019a000c337865d08be05443ad8aad0e7a1e8c14a92c282a3011452d9663047213d41ff89dc80f704244138643123224f4103804509460844532823f148e0e3420b89e300f61ebc41787e50e6e1dfcb3183b3047101ee0848211104e190c48c893d019a2b2c0a8977904720eb42a7807a882f011453283ff838a1aba1c6ca470212209c00186290c4e5c14625407b8212209c321891b109e264410680cb145601eca8b426f958e128c55442078006173a0f5c4890c2a0ffc4f741318006189a095c1a506f5047640587e4820718242fe8ac6819b0424095882900061194231804514be079c55880cd13be)) (q (ReplayFast.packedGroup 6 0x9b400f866d0326272c50e873f2dea32248b98a15145a288425b882b049a14749878a29037e1e9c478419383aa321a0bbc177152e27c20bbc2a3037226840d8801904ce00440bb950f032625da0bbc1b104d209ac0bb9193054a46f20bbc27104e625940bb8a15036206ec50882d905ae0bac0f581ed069a0d2c14041ed84da47ea0f5c1b1039709a48cd41bb878e09b413483a50746200c10941b987ba56e20dbc16306f106c60bb8a15083a106c51a944f1395064e04a807d1f9905de136826b02e3102c10d8cd90819006e0e8801a82df09b4135941082a31d840b9885d114624f40c995210efe052cad1414d8d4a0b0c9f341458b5a36fa099c03b0cfe4ee2084c40f08161b5c7a0410381e257c2072d7471f0656ea046c5c30c4d01ce0399483246a12f49114073a46248f4262921e804b000c3d987b72df5008650680811331006e136826b0f72104a009d08d243a138491b40099fbe46b424c91aa8007000c35d80e50042002403980130036199414f802512f60d040464025800620cc00d8665053e009423095cd2842040c11c833b1426288c517824d1056148432596ad1232054448085c12956289a081c1ed000502360128003011a08e44bc8deb04fe4fac1ef8fdc802701cc004801b0042000c00981090206006c332829f08c25734a108133149205145204133829a09fc099414d945e288c0a2c521028904ce0a68133145d0536012947d270104ce012800308c211945548323112a217445195ab157e17043b585bb137a05c41228194821308e400d800300260424081c0990205042612c800282071e6c0128ffa81cb000c3cd8013003603fc04c8073004a117c23083431f9d01ce004801b0042199414f89f500e625d407285190a4627f450040e580060394081899f029a2822081c02502e65564121885f109e043c9d780e1178a2802072c02501ca267c0b995590486217448c8a09004a227cb738645141e08e42f9944f199e33944e440e5800617046f58a05141208e45b58109140101e60718339021d01cea1089f300e6267c0b984612b9a28040128a090a425b9c242407388c2573450086ef0006170450294cb1411002600d80210cca0a7c001846101ca17042e1810313ea28145018a0900125734a108a0113e61bbca65400982ee1d9431c842f12c6009422a846308ca25d45b5807900e6092c2968a01124a2f144f980e1044e27fc30486451232245448b89011146210449985ab0b5210241c7839102661a7429c8a0703ce17c40e589f90f3a283c1f981bb1046572c00493590dda21ca0a6c9d7028b0094066410381ca008408183e50005040e00d8665053e1184038802508be06e41568fce81cb006c0108665053e009422f846108c6040c0db9421037205bc072926324da053438581b113fd039600d8665053e50840dc816f00e2039423095cd004a000c22f849b0f2205145f641b9804a117c23091a7093246920dbc79b000505be04189a304fe269a0a2c0250006267c4c38a0913ea27fc2de8a030c1215b499f402180060f340104103820606dc4cf410988c6249459085d48207020c03f8974819b20ac64f4021819a040c010800308c21194142816f028a01eca148925021106de040896c828b08b45e2846108ca0a14084d3eb004a11840db8109133e25d44c38144821300942308347131e25b4084898a836f4fac012845f08c23f3a0d8c4c724e50426041810882df0334a1584612b9a040c0108465050a009400d845f0026026c7e78341133e28044c3915f14120bfcb49414d804a117c2309263093a49ba0a2c07f202d042624090168207000c11c8835011a0334a14821300f5008600187cf019a50a41ec817d003600843358013020602640a694748207051400187cf019a50a42e183d902fa040c9f289250006009422f84650cee042401281b0828b000c3e780cd285224942e183d9284e05f4081846108ca0a14012845f034605bc33b836f06d62fb40a281b1956a2a844ef97ad14bd0516072802508be15a42b2814524ae3c2461e416f80060f640d1817d17d50516012845f08c2498c80a915d0566261a084c7910fe10396012845f08c2119493892650932406a022c70b1f6d009602280e5137a042407280cd004a0eb4001801b004219ac0098a09104a0ebc52494270f9e05f41aa942905ce2494a3a8aa9013226545f580810289042607280cd004a0eb4001801b004219ac22f801308c2119408485c114122afc1d78a490e9a1db43e785c3064250a455a82e7124a51d45548099132a12040409031208215a481f410981ca01144de40e58212009412680e51926146429085270655042608480cd2856009402283ad0006108420a816f075e267c4e4874d17cd05be08480cd285601140b787af03622674bc389a6836304243d7846508c6079c066942b075a000c419874d0fca0e0c0b181690c5105be00189a91472274c3a687cf02c64f82084c025049a03340728045075a000c0848a0f138a0d4c1d78c93149e10540be867714dd0426012824d01ca1184231842319264ff428c852d0a420a4430586130bf22c644ee8aa1042e2a92072c045075a000c072808d047220d4b488deb12da0ce44d140e582120334022816f124a18ec2218441075a000c4d6846308ca0d1c4cf8a010b82170c29180e5130e28145048a031206) (q (ReplayFast.packedGroup 6 0xf260588704874b1eac11c438f8d4a09a4343878d0f0e5b4c36b8238871b1a9c93a400380062f221c5c003175d0dbe001954486bb000c55e4353800614ba1a7c0031ad50d3600196848697000ca8643498006542219ec0032a950cee001954c8657000c3b3432580065b2a191c00329610c8600196fa862f000caa342d980060d3a16bc003197d0b56001849e85a3000c1ae41c18006070215dc00327e1021e00180868553000cad942958006566a0adc00302b50a46001937e8513000c37f4287800655a2140c0032a2509ce001952484e3000c841426f800650ca12ec0032815096600192ea84a7000c4a3424d80062262122c003272d0906001938c847f000c9904179800605e211ec0032645009e00180268473000c33a4217842e0baca674217a2820bbc8374211842241d2109c003087258f49ca955a84230c0418190d4841f542c7d7420d845229f2105c65f0cce1af2103c2a5055107b6a8c88f883d703e414441b78dee1fca0bbc83726e505d62c8960282a30934315413783021ae2098c003062e05bca16404588761122010c52d2979007e30b91288037053c8959147055e3f2200cc67b0dc500460b7826b0022006416891bd02de0064010801b003e19b419c8337289e2614541917314e212dc53a930f047a29fa00cc01900225bd40bb401984da09ac00d941114aa0044010816f003e19b48b9950f14ce12dc0988a51261e0cdc53185f728e50046010826d04d6006ca0880190022011420a91730261011602280190042006c0088a8314e245cc28e8a748263299c52c851d14a9011609b801880230064010826d04d6006ca08801f0cda45cca878011096e4c3c0988a51049a299a008c0210036004400c826d04d650440b7801f0cda45cca8784b7261e04c45338a5914aa298c96b84a102a1004600c802102ea09b4135801b2822007c3368119289e45cc25b930f2cb6197c008932702de099c13592ed0262294419b804482eb0064010826d04d6006ca08816f04ce197c00f866d002245cca879327096e4eb4987813114a2295419b84691c0a05463128a5c826305bc20a8a71150629d42a68a7e81e303c4443401983d6105400c820702a205bc4fd8a8302622a1c1068a708033081c0a881eb02de0cf4105801903da28ea00cc20f04da09a434a83cb0416054453d8639036e0a8c0b7820701c607ac2188019002226ac04a824300fa05d4a99826d04d60fd41f98fe8841f054410581b7040e05bc19e81eb04da09ac4a641b7804209b413383ad041e06dc4d5420f875a09b413483b5078228ec53b8a86841710540f541ed84fe07b2103c15103d610544c241eb84da09ac00d941112fe0544528816f067e099c52a96f50196072e83d82f320c5054600d944f004104c600d826d04ce1d341f1837a804304c4010826d04d6006ca08816f05a22744133801f0022054421082f305f22944a8180d520c5054664381768263008417682eb041d0086136826b003650440108151026229420a8c26d04d6006ca08816f003e004409b80d512fe084c19c907a804309ac1338021083644e40a88c87036105461358021083646f209bd5030035008609b826d04d6006ca08816f2a1e00844ea413782de007c00880d5026205444ea89e512de04dc4f4820d13b1054620d8176826309b4135801b282205bc010c337040e46f200dc16f00420b4400d826b0e7e05448f14021826200840b7826704d6294419b873f1a1505461358267003605bc168913906061b746854131826209b4135840b038a321a098c1770037006c010826d04d6108c21381eb14a6275200dc02104da09ac545801b082a10845368a5313d9006e0b7802115160cdc135801b141a054413f8a4d026253dc536415182de008454583370395006e0108a8b04ce006c1d683c907c20f8c0a8401b84da05bc10582d105aa099c1bd879104ce09b41bd837914da006c2c48131149a0084545816f04ba09a456a8cfb07661674927915b2346497492b82870d063c5a105c021151609b4134826b232647348e88387149a082ca048ad5077e270a107c16f04ce09a4135914922720c648974151949a270c56a824510522c940a888bc841709b413483d714ed008e0118f1283db09b4134826b23220fc48cb4171838e1884a434165849e05940ff407984da09a403c4021aa1e0082098c26d04d209ac206840b10165bf2010c02104ce09b41bd8379026e165467d402187b6008203cc3d314ed0086010807902620204108820a8263197c333897303da37ac35e4079841e00840088019013209b4133801f04d604c403c80d518f205c4109c9d1018e25fa03cc26d04d6294c0088019013204c44bf816f049614b403c93251046192a098c16f04d610741688fec8043004400c809900425bd439f8130842309b41358427083a27dc52989c6841f2b44105826d04d6109c20e8a6714a62792105c01f002253a406a8176826f5b04136826707be37ac1bc837b0ea204da0b7c16f04d209ac9bb4207882a10844e8413184ce09ac09842018d2a172a0f6c081010625aa0f5ca8b083a29420c9c52d2ac905be0b7826704d605dc0c98d0b03d60bac19241eb84ce09ac0dfd58b22e105de133826b02ee06c40ddd06705de44e20d8c2eb060241f20bbc26704d634ca0b7c177143210542118a1502de28d20c9c1771432) (ReplayFast.packedGroup 6 0x1dc9f68e571da2379a107c70b018a01dc9f684bf04223b5a053c1530446390c03b84a1097e3de42ba867f00763bec118863f102a171ca07818b0ef6253c7ba8e971dc60e9c11583c5029a0e1c745405b80ee128411184bf018a190431f848f02a61584236940f00b63d842ba8e3c80b715840a9846708ae01dc118863f102a18f4320820f1e0e501470c8e511dae115474b85570ab23bb41d38669003a09940a684bb1d263dc434e805b05560e1c0538584841f15840a9845700ee08c431f88150c7a19042ba8569090a376c72384f11d2e155c2ac8265074e19a4094801d029a12ec7108e4100b60e1c053820e84bf054c341801f0a7e18f46838f8a846b0184161949282a7054c03b801f28fe14fa0a9c07702a64fb4731422380ee007c77f853e82a7054c06284f882a73cb403b88070446190475d84a11de6114c56d843d1e19031676e807788fa031403b83ad003e14fc118863f044600bc15a8153046a15842c7858b0afa06bc2e6877b0b2e132c340825f2ba908d631f82350b8d097e231871909323d4211ac077075a007c29f82310c7a2fac3144153803e14fc2388077075a13aa062c2351b2201dc1d6801f0a7e08c41118153029606bc77480c51cc5054e11a8d911c3e165c99784f480ef08d403b84b502a6139c7314153846a01dc6c880c58b2e127a03bc4b5094613dc3cd815309e6119c22b802f04be007c29f863f093217142e685610b1a15f40c5859709963d4471e812f02b20554214807710aa031441e415389ee128c0a984990b2e37f227bc4b509ee1e6c27384f31c6d13de0a9814b09ee13e677e8df689ef007c753853e8947054c6c283011b39054e0a9847d846a36446d582ff1b39054e25184b5046a007c29f847d0b2e054c27ace63093f126473441538f3613cc00f853f08fa18fc27a8e371e5a127c2e28ebb0e16062c2b0858d0afa0acc96281531e6113d63cd84f30b2e007c29f863f0932127c2e28e3d031615f47a88ebf05660562279c01f11e614fa251c519003e14fc23e859709e6128c79244f38b2e146400f853f08fa12742518db689e318fc31e8e28896b088c11884b5029606bc6d1863f09e6171a25acda31c5a165c9978ef709323bca11ac235096a13c46d184f3803e14fc2c58ef30b2e126477b44b589e2158425f801f0a7e13ec2c5857d0b1e12d427e859709e60adc76b84f7056e1dec75d82b70cfe110c76444f3897e13f42cb84f10ef613e400f853f0b1e162c25a857d09ea13cc2b0863f0c822e145c084cb090238f47a88f250cfe253a27cc4f1003e14fc2c7858b09f6063c27c44fd89e63a0227dc4f30c7e173425f8dd5003e14fc278857d1b861c642c58db10cfe165c6db858f096a15843bd8741094624d4467870b08e6373c26389591b723bc46c244f98b2e13de71e84991c6d13d6279863f0d761732279c4f1046a007c29f858f27e513c600f853f0c7e18f427984f10b8d13ce11a82310c7e088c0d785c689e3058c31444eb844608c40d78f5888a3224c11c4235858e139c345939d04461e6c11a880708a2047c2cb8e81079613ac75d8d9d09323afa275c819046a507c1998afa89d31e6cb6644e7803e14fc2c5863f0f361712272c2c11bad136600e82e688e3166c23844cb9baa3d1424c8f60897f007c29f858d08e112de9af88c7024e04b438d966d0cfe4d7c21488cd077258e225ac4b5007600c46c544b59c6e00b46d84351870e0d42251c4a31e5a12646de44b18f3657fa251c497093636c2250c1ad093f18fc3cd85cc89175bc4a5f8a7888534d7c01d8428891329e434194bf2de111e61de8ce088e31e44a0744558c7e18f4094812f0ab23e1a115c7130e321c6c2ab8ee6803f007c23c85f3044608ac22a847103fd11562f98223045639bc22a44858f3638b2241cb570bf22d4223cc5f304561abc00f446f9a2217e468b4461802a026200fc461003e17cc407880715d5115622a863d08de35046a385ff1a7111c62f9880f100e05b43f2874d27d111be237860b0bea350a237cd3d0bf234da232cf8f1779118622a863d08c2351c6a08607182d11862308c1b0bf23052230c5fb0c26350a00fc4550c7a007c22fc45f0c1a330222fcc150bea304a22ac4650c8218f422a84b308be51342308f291eda13443858f6288bf117c700870b09b23d8a232c6410c7a115425984bf099a132c262846f0e16117ca268f3e88ab119422a84bf099a1314237cf2d289a380a22ac4550d9a11947b184d91c021344a268f2888d3002c45444658e161152231c7190e363cc474b8ede88ab115422f944d08c23db42628f3e88c313742658f2888bf117c70984cd1ed9117e27184cb1c01115632c863d0c824e6c25a847908aa3cfc2718df688ab137426f8e12803f18f400f8c21182e17f4612401f8c7a3bd400f8d38889f208ca63444d8e9e1d1411c4449807e2cb40138117112d110e0c7894e888304bc2b58542886319fc2b784dd0f8620fc49f442d8afe515a215c4e32449105e125810c845308a411096a4882701acaf2440b869207f2204c0bf0db20b92200d61709721b543f343ff849e334c0fd43f581f2009a1f9c24f044a07ec06880d302f1059631081c702c9001e366868f0d464c9c005800d092612e41a7835326b90006000800702a90f8e097854487bb011c1e443d797e22dc460597b91819)))) (q (q (ReplayFast.packedGroup 6 0x3fb402091da800303fc35d80ff01d60bb417f8001060a4184183914503861c2c8a095fd227603a4afe913b0e1645047298011022e044c01f8089092e44f4b4385b9164212a41a5946881ff0c1417682ff0002418418391450e164504afe913b093a125c7e38041227903ae06986bb060a0bb417f800120c20c1c8a281c30e164504afe913b092e44f404380e9893a3f1a043c03f2d0e12a406c406f895a0362000c011000257b436782e300de02143d786e70656054a042c6850dd101be00086cf05c62a6c05d81c300221a14374882f08c60f14350826e8053004435986850e120f1411c4001860e0bfc4aa8e7b2f063d0405986590dae01bc4aa80b305c23d0436b86612f06021c17f830701d2102421e80eb023e03fc2a78181059a3f54139800b0052011c02582a121b645e41c2818f078622ac42b8845010a0164000917d0ad605148c34273860e0bfc8c08955087a0824076829300da01a428b917d04e6114c06e4273823609548c184ef1a36332c1dc8bb28413004401382a103920d7c084418181660b84008803f01120b540c08108823f25540599675023d06061ad8026823f06044aa80b305c23d04330830705fe39ec0438011059a3f5408f820915d2063c86d94a1008e07bc084851f0bea123a104c20901aa05e40e293e50a3e056a104c00b008e597c150411f92aa02cc1708f410cc20c1c17f8e7b0436087410f8109049a436c0c78ae9049e027c005811e8303255405982e11e8219849e1844b013e556c10d800b059a042408fc355054103ae18382ff1cf612ea037c08705fe0c1c07480d3097601ba074c2ab056e44cc11a8fd481a7232457d406f810e10f42a7806f17b220bc17440878bf60bfc1768307060a44dc8b18cfd20c901be128854f2e6200441f98437010e407c2eb8803101603a4298849f00de034c11380eb01da4be40fd815b18e9034e21b82510022047c069822502fa0604aba827281a7094408f801100ee0aa42e6406f886e094406980d10232045411f806f028f0d2403b40e98022153cb9885d70eea200c2bb86bc810f094404386a52891021e2a783f32e6200440438c31077e5cec0be853702320c5a043c54f2572349cae683f32e62004419b8c530dde03a41048c57050a021c2e7858305160e0a043c17d086e09449b182850b7e2fbc0a381c712ba147c03b808702b61502145d7312572209cb9d83bf048e30c4629828b18ae537c2e745d78bae526480f85312e764ae41df8247104e30c4629828b18ad0fce1288011129617fc0b183f327ca0aa4aeb83170186044c05680768baf10dc1d4822d030a25f42eb803f071517fe5f3894a8bfb17ec15882ab056e44bc11a8fcc8bf7456c17583030602474492f8cfd213517e63e187c9243101160228c048beb0d7c16f80268be74564983924c8be33a84735923e8bdf4544847830b2425179611082330245030606080268bb70d4c2f445d59006204c38845ab962a2e6a2d4cd1b0762337a2d3cd35245916968aa91c705ee49222cec6812ca5166e3e185468b2f435c82c830f21e116268b09209054a46a22c3c2ab056244c22c2d6b91a59085ea5280c3042e454417a91c48a5f52643e786a10d79148e0b4837c85d31af4b77846d086a0ba212fc435004a029a0cfc7d10a4614b46334197808e065c0cf84ad0a5e035c0f7825e8af70ec41df8cda8af311c4ab844c3a112487c261921c8ab35134afa81208aaf4b647329237097a48922a6d2291fad1526298934c8a8b14b40664541843e52d229fc43702fa01da29ece0b17dd14ee35196b48a7305740b38130839f12bc3da81cf0a2d14de1e58bea8a6b1a2435e452f802212b4023815b01ad147e034806500ed110638c84408087010c0d344fd83de01da139c27303f513ee352814d0e120a1c11c8771014d13e605d807689ef046c14844f590261aac078849088271d6c39187250e0e1c3c053401f803e104a224c01f08910e3e00f838e871b007c1c643a5803e0e92003c01f000d084e00f821281e7007c07944f3803e2f32278c01f179d13ae00f8c1c89cf007c2f244cb803e338a25fc01f0a810e2e00f838a8977007c99e419d803e067225bc01f11cd12d600f96b2895b007c44b44a3803e1caa250c01f2da5127e00f9698891f007c9784485803e517a23ec01f2e0d11c600f958488db007cb284463803e367a0d5c01f0355115600f94ea88a7007cab64291803e0a420a0c01f028109ce00f8272878b007ca76425f803e4efa126c01f269108de00f87aa8463007c356422b803e1e62111c01f0499083e00f878682a7007c9ae40c5803e4dea053c01f103901de00f823680b7007c2098490803f088c0a9805b003e01dc3209687092e38f202dc1530076007c03b863f0c7a190424b805b091e128425f8ef71ec219fc2ba935f096e23444668ee110b224b47188f51025e1c64256815480b7190431f8077091e007c0a984970c7a134c25e8f5d1c563d2200fc223014e016c00f8e4280b7029c03b93ed1ce2128477d82b11d85007e00f853f00b615f40538f75025e15840a9803b00ee4fb473884bf1ef2151c3de825e814f01dc9f680c50e1608ac1188e130606378202dc07727da054c31f85c7014e062c062805b0e1647242d2820f046237a47098e01098e10a2118c22b0e1601dc9f68301061239fa115c70b018a) (ReplayFast.packedGroup 6 0x4435284fb04720f1419a81c501b50ba634697b485b7093c998420998520ba2014c0010dee021c367830105fe00442cc94212db24d1caa0907905b6089c10f82a529ce1a14384870b00520f1411c86a10d460814b4f8209160a0d14629459980021bdc04386cf06020bfc21c80110d0a1c2435282390942128c85990ad0dd21ef412981530fca1dc40a68f9f005e0acc2a385690ada42942cc905a8a7f1c2434286cf0d4a08e422a870b029a0b0c27d86bd05ce509caba435f81de045c030975b27ce0d340e4853e85d34a6c262929084374a2c8138499250506c6195822281d31f64250409ba19e112a043c2eb05fe0004a2d81b12bfa47649bb96a723b61c2c24b873a80030004043809b086620dc10d966f01d25e0c7a080b30cb21b5c11583db05d1086e04d94e7043620dc00886850e0603a436782e3023f0f1411c86a108c61ba2074c09b2a1e53a404380db0375026e0438001013659bc08f82ed060e451473d84092f063d0405982e10dae08ac0748b210bae198432c86bd05963f5424c849d22fa0d7c8c14449a7a2112402d40e9823e0c1c04d8087000259bc17691451e82198432c97831cf61b5c11586bd05963f5405982e101d2175ea26917881d3198424c849d22fa03a48c1411f810e026cb3780011cba45c4178913908125e0c7a080b305c2198432c86d704561af41658fcd023e2c841228661093212748b3916b06bf123438785b30189047e0438001013659bc8b882f122723d0433086592f06397436b822b0d7a0b2c7e680b305c2047c122d44d22c9047e3308499093a459c8b580e98e1e047c062409b810e0004385809b19fa57f439d8273048a0bb41af80e881ff004407f435f8596010424b913c848b021c04d95fd19fa09cc385873b048a12747e64245810e026c67e95fd04e61c2c39d800105960104122409b810e06ec54d86cf06be5d4c078800d002a026c57d4577809659fa24fc4a1047111260e2957086c30bb41839144862f45a42779166837706ec176830520c109ce8b282ed2275027e59d8337162d021e00082ff05d60c0c1808087013e478c78e90b108125e0c7a080b30cc2196436b82e104561af41658b21205a09cca26870f250e031424c928d0b661232139c2ff060640b418090b1253a12740c0d44d250d027e17f8087013e33f417595fd23b23a6c385873b093a125c18b8fec813f0bfc0d88a9b06be003400a80b701e2026e04d83f2810f0c0418182eb05fe000404391e31e3a42c4bc18f410166198432c86d705c208ac35e82a3059640b432c8661013e4a74a26870f250e031424c928d023f16cc249800b2cfd027e24e9287265e012c9959103013e38e42b0857f03aa4a9495086812e69021e08f808706020bfc0d8840915360d7c05b9079054a1c2c38180f12156221c0cf411f85d60bfc0008afb05960b0407881b11fda57f413991d881e31c0c54d86cf165e02ec01440d39d7a59ca043d4e901b5000600080870812034c0c080f11f9a047c1b082cd289a459459096a70932459a1b0c087023e3d0436b97830302000472e849e823f03c40c080d307e659ba078c087081200040c0916901a6153c2fe83612f063d0408c80f10cc245acb39811f22cd0d86043818101a60d84b37418181a6021c2048001060606042248cfd205a15dc166944d250e2c84b538499251915de7a086d72f063a3424fc4bb2ddd11260c083010606034c00090b107e71c2c09041818606034c2a78087081200042fe83f319fa5e0c7a08119252e03c4330929d2ce64a3408fc4ef0302047a1f9c3010606034c043800121620d8654d86cf001a005405b80bb05c6026c1adc7030051026e04d870b0247095409140d3810e00041ad80d3059a0fcc1af966f01660b847a08fcd06c245aca26870f22ca031424c844922cd0d8624e849b22ca0d848b343f386be0c0c18090b1205a02cc1708f4106be0fcc94e944d0e1e4a1c0628499251a11262d98dbe87e7127424d9287251a0d86025806d01d50d7e352801115361b3c342801501760b8c11c83610f66103a1adc087078600041af8e5d010e0d6cb37435f810e0d7c1e1c03f2cfd0e1601f806101d50d7e000808706060c046f790b106b72a6c05b80bb069759f4142c19b035201da104d0a9214e13bc855411f986a314a075cf410166198410482e0810f000400880eb023e397489c82f105de45c48338087050a0b347e6870b22d60d2c24d916686971a9434296a71b7e16cc590815306a6585a142c087023e000489c82ef20ce0bc48b895fd22ca397408c916b092e0a2c8b34087823e000489c82ef20ce0bc48b895fd22ca021c1398fcc810f047c000913905de419c17891712bfa4594381870b22d6021c122c49722cd047e00082eb060606c48f195fd23b20a1408f800105d606c418191e301d604640498089048a1cea18bd1db05171c2408b803f2d0e16e42da85b3164253e4275930128d109160898119022e00fcafe91d91d36004424b91db2d0e1a8c2dc85b52dca11241228f20823f000417581b10606478cafe91d9023e0a167f682738e16127439d411f8606000417591e3036257f48ec87030e161cec043849723b503ae00080eb22720bc4177917120ce1c2c8b595fd22ca127424b8fcd0082459a07fc287082103ae00082eb060606c48f1870b0e7657f48ec849d092e)) (q (ReplayFast.packedGroup 6 0x17f20e4c4b706f9047e9468309214d03c69438309214903b600082bd27da03b4381870b0d66047c07881c91d0e08261b08605192e127417790aa8393000415e87030d66047c078870b01da4fb417683051f2e4204743849d20fd047e13b801126ee4d1c1b780b70391040e7ce909d0932427a076c001058e0af49f682772bfa03b408f87030e162324359810319fa325c06c809f002a12a4248800904360c642949720823f03b4afe8001058e0af49f6827704f20044a10959519fa1aec38586b312fa0cd409285790aaa2c842488c970c2a002418c821b117e047c2a5820901a22fac16b81371e55082619a897d01ba0824057826f2882548c795411f9642047c65085211935155613b8279016a1b34b0b946905ae08e42aa86e88c2f0e1c47b4615a4b6404c24e9256824b0884119812481db57f400082bd27da09dc17680ed0e061c2c359810319fa036400a84a90922578c7f9410384ee0044b4e937703920dba076c00127da1c2c19a897d0d660af4a108cfd2b2a0bb4afe82c704ee185421e810301da15e41108124820757f430b812502061e1456d8ff28c2f57f4128946916422b6c2488ff28c2b3fac8ea849d23a5183680f85cc8c1713ac3744609849e07ea19bc3371e5631ec1d88b9a808b16a41a084270f4201122d4cd2b176e14842d44605a14a0bbc8ec44f7816613da2ffc2f1251917f674384ec8aef13fc9cc4339867215dc19b8415162517ee73981568beb2ffc1a08087084e2fc22ebc6e90f5208e22ccce8721750f7e28b8532869b06640d080768137026c1b283df03860ccc1978b1d044e0d3459744fb802213ec0af836e89ef3d0436b84f68aef2cc420e8b48897f13ac25f86e886730d1419c8c7d083a326227dc01106660dbc10f957a89ef0b5cacc82e089e740b41788fec89db47641789286882310443db800688a3084c04f43c9a05a0c247cf43c3a0f20c248d741098166042417043619fda0bbc7cf434d9002103a1a1c307060a41740c78faa868333541dc8bb886530044113821f064a07ea148c309020240b20a6c14d068a0ce464c842717c50536148814c85ff0bfc18383052145072678a8029839200a218bc2f123b2131c8ee430384fa2ca422a839f09d608e204fc09f068a0ce464542ffa1360c2492f4213ad020c24b4142098c5a18c41a99736837f3fb40c790e083772ec419b8b92823f30a41049282820f1d3441687e2810f0ee45ad841b168500a616e8007802209e422840018052001c08381bf0166047c0dd8307000259dc7e64001800200a40038107037e084c04381bb060e15dc8b2954109324c548b341bb800e047c08381bf016600a4b3c80010052001c08381bf042615dc04391792a82126498a917c810f001c08f8107037e084c2bb80b30052000421c8011064e0ca403481bb05fe45c48b2803b0d4a021c7e6849922ce0514b5a8ac52d4e45b48b484ed0ad6131c49f88c711ae3b6c8b7830101b50bfe08380010872001c10981bf064e01a4194811f0aee02cc0148011060e45e435280871faa12648be8dbf0b661c3c05380db0dae4e9c0e283c5080a08e434383808427001c08f81190002041c01496ff04260c1c7e69167289a12648b2421382323f548be944d093245e208fc007020e06fc059811f007e084c06c4245802e0d32109c0012842001c08f803f020e06fc059800100220c9c1948061048a084caad4245820e06fc0008329000e047c01f80b32d921a94161835f2dde0b9a08fc107000e00a408f8fd5230612742eb411f860e3f348b5849d0489041e0008107000e004434286f70e124ddc9a386cf023e2c42083c70b020d09ce113821f03fd041e0038001020e1bdcb1e967528ea045c04a41078002001c34286a50e120bacafe802901b60bfc07d83270f0a590439d810704e50c060fb81f100ed01060208341068605320dfc02906c206fa083c02906020bb489f8fc7227a12f4083962086033f348b48317020e12f45a542ff8dee0044a2e8003162207141e242eb802203bc1758002840b118c102862685d71bdca3a8335078a2c42148c4231795093608d8290837700a486d830721b101a605980692941053657684271691025637b963d007e0d3421c801109e608fc0a6404197b210842118bdc800f00a4b37870b00820c14014966f000210e4008906f012a41a4afa8f950936001c8354181894211541c0409580520104182906f012a12747ca409580520104182906f2cde06ec000843900221bdc29f95412d0e125c8354041805259bc385802900020254aa0916b030201047e64181ad0e57d48b3849722c9025601481bb2cde000421c8011065214fc7e6870b008300a4b378001087200448b5849d093645948b38007800e144c98a402980020254a10809506060bfc0148301216200040c08041205a126424e928d2dfe4a72020c11905864a7402084972519025618182ff05d600a48f183012162000404a81812a820f0c8168499262a4a3204ac0b3087200441938329010e40b4ad281810d4a02cc3418499251a0514b5a92a1049a440c2b5812f01b607547c54087807e0b0c030955b010e0252148c04709ee0f2428f4213965a021e127821280d302cc12681f300d20a42014c0010022021c36786f700522c44342870909f64d1c08fc227023d13ee38587090d0a2c4437b86cf0872) (q (ReplayFast.packedGroup 6 0xb9a1cdc78904bd0e3e111860a87131b2c25d43618cfe1a0c70d918e868b02d428b434383320d0216ac6a5091d0b460b382d082b3063c0ac4279a22e12647e140c5886a029c062827885534fb4092833512fa15e4024922904a24f4425480dc81e3202c16a40d18226045c01f82a901a203c219cc82f0672029a16ac6db01ed08f616a823d00ed0d0625680dc86730e34249876f04dd0cde9b18dbe865f128c9ed4319803e124a18bc51f05310c262bf8e88860f046c08a8076860b087c29c933485ff03dc053429f80ca0a7a122c0150489079e318862d0afa079a178c82d08f90bbe56c83b115f90bb61d88c48846308c414f42d7814e08c407b829e85231b2c13cc7b3047109160058244848f254c3b9823884370d0469742138a4a3432104c8850b3e16bc2e641c399a20f5c69541bb848e2b7a0dac4a30b3d06ce1f0864e829b10e41c693a2823f0124b3f41058af60ee46644103871a124207bc7750ee208e2078c17900ed03b636a80a6813f1134365820e81372cbc19740878d9e08e2020c5b70b9900a605d8f14800300040148041010e1a2c9d2939d001a4c141f382e505c21b5cb7784350975021e020800100524ed421c868b27da4e949ce800b260a1bdc022954127a2021c07885fd0791021e00080290d164e740208439260a1bdc02293a5001655049e893ed276a0c1c18290bb2dbe3eaa022d3a5009a1a2c008940d283e1a94022838f10661db423e854b06fa097c36b83530e621eea020c00100524ed49fa9447280600340208a9b0e16082401480010e16511c020800d1536500c9fa93b505da0c147cb907f093a4202020c0010052511c0059403276a10e4385809b0082021caa093d10436027c81184972041027e24d849d24fd021e3488045010d026e04d8d09283d01061828029000210e43819447009a002ca0193f5276a004402080872a820cbc9a38b2f27a21b3c113854111ea224c08183211295021e3848703288e01343488011281a507c352876d060611f411184eb04be0df41a987250f75010601480010d221c2cbd2870327ea0d940208045a81a0f34a0f4041865e4d1c597822706524f74020402980024fb415e82c701da1acc04f93050052021c1e48045203e23d417080150926047c24c80f6808b01140148001058e232415e80ed0d661aec0e1809f1302021c9f683c9029a2ba49828409020a0b84171801d0cd20d8c22882c704ee3a2471c8522820b01140148001058e232415e80ed0d661aec0e1809f1302021c9f683c9029a2ba498281050e1e09dc13c81b305ca02ec00341b3879219a406287790b6616fc08f932b093203c20a6d30508120bfc1df83b900fe2c9c80f88f516820b8400a80b70926145c08f84811679041600093ed079259a424e80f79d0e03c2043c02900020b1c076809f05fe4c1402286b311924fb413c8011010e0ce40a693d3038a08e436b840f06d60ffc1a18ae8810f03b400082c711921aec0e18045013e00a49f68305060e3eac043870f1c1e0bfc35982bd00220cf43f180a706ee0db43a4875728ae0d0c85d8ae90932502485f85b30ef1021e18283070002433424e8598805303b404f9305059e000416382ff008a1aec0e186b311920af49f6827700224d1c1b784fb01c2087c05b80f7026e00a41688add068a021c1e483c3052201fc0828df11bda06cc5d08b5b16860e1c1c481b507f5021e1a28307060a2ffc0438fab00fe2e8204fc0450d66000416388c901da4fb413b821305ae51340dd91d709e60bc4276849905de036c06c809f002a02c405780b508d6124c18b81f703f24cc4881818f15d10b5e02283608427011435d86b300020b1c46480ed057a4fb413b82ed060e5af40dd91d71fea0c64b5a821317d62ba403f818f15ba43941b583a28427011406d41bf867a1f9a0ddc001008a09dcb3f40458d66000416388c90d7603b415e93ed2842011498282ff024210242988e87037e0f2407882130932047c2468785203e52a419b81bb2c4633220dfc00127da01140908e870a621c3c0769305057a50843598307060a3eac85d8499217e12349e887850b660054b2b80c505c9011600082bd28421acc16388c901da4fb413b8045087a475c27982f105ae513408a811b0a6213b424c82ef00b608941ee8309073606fc0dd443d80020af4a1086bb03861acc16393ed04ee004474680b31e820b8433486d711ea17fc4be83350af213da1ebc3b91769011635d81c30d66000416388c901da0af49f682ed060e01148eb8ea9232a3fd421e831907ae1c3c08d853100b612349e88449044a0f7480f80170736439425b818f239e0e1c5d043d7919225f419a871124521044401882f04a209541d485f4808b0c1c00082bd28421aec0e186b3058e232407693ed04ee004474680b308123d041708b210cd21b5c47a85ff12fa0cd4388810909ee20bc1b58471073651341eb901d209210f402243d7860e181421e85a922460f5c0c78427177116a62d4849d0682443c213818f16e11816934849d24ed17fe38781150236029c06e8779047a114a2fec499023d155610f822d0a7206ba2a5c0110482041a1b0c001057a09dcb5e431980024fb4176830723da3fd424c944d23d10bc674d82f11e390c26256807701ba0ff42bb846a837f063c38f81be85df17fc8ed42d780024fb42799665093a) (ReplayFast.packedGroup 6 0x57d406e811b0a9e034208dc001092e169c0d680632eb50376000838481a302cc0258267273e0a4c08a954f01ba11b4afa80d081bb02cc0258267273e04542c280010a6a03449a696730b4e125c1c240d184ce012c9cf83150526000408a9475046a00fc1058803263a046c06880dd18c602d42ab40b380965bbc133939f022a02cc7a093a70dee5084352940d0d120d7c000849f096a1274279d20f22960c3491244b580023f24805830d1ff9127e0009151083b484c186923e86bf00fc1af41138dae0b8a044c11301122fdc20e8c0e8917016402b91ac89031b5c0534471a8622ed2172cf9d1f960c3c80e4267822a04849f6853882470484b7782e52ea6048caba41158096000408a8255273e342a08ac267022a20cc383847d0d6a012c13586d7004a4e9c173800d01be14e2224d203228e0c34906426784ce012c9cf8267022a00043838d0b07371e24419826b1d1a097c25d86d7274d099e12a85390096507ca10870704ce0454419839b089111be6308c9518a111ae0008de51d9a0c3c72a4453899e4bf2224c2e305c2196400680de884700048dd920d05f6480a1fed085241a0c449014115822a012c34596ef274a4e7ca06800d28420b9412acacd000209521c2c52324490c1e000938a822b14e408a82a885ef00042d38fb70a46126490d42a98002342a149c0011d2a3b3417b8e54849b1a843bc411b92960fb418a411580965bbc08a811b1d1a3d049d39421281a093434383830702100c25a42559a424f02049d6e905c5022620a8423180101ae39a8ce9083a345a025c04b011201ac049897d066a1acc09280011d0e15e47eb93d10dea0aa2089c421084e106c6784089809601ac164812080d71aec385809302260a4c08d81150096012429896a71d0e0224a8780010d660b1c383870f27a2123412a806b2ae2407c1c5830708a62fac2bb83fd038e0e14224846b246e4924262922488d7000417d88eb23851126000873508a2344c237920a852714c40448acd2d4e004435b86b30e0e1c3c9e88785091a0054b2b85b30189044e02581131d0e022400086b3058e0af412a8293244a0bec8df42938096044c35982c7057a095404480931d0e0a4a1c5c0011d2a0bec76643858d661adc008833d0fc61b6c24f429380023edc17d8fe70932470212ad4210e0e01240088e8d01663d04af086690dae23d42ff41138126012c0448e8704aa00040894255800208f6279800106223eda089d08906224892044c6bb0112012c00080930242044c7a9920e8227022404980011ffa042624e921281274fb402540898002012c743920f0a623ad4a8786b3058e0af4164870b2406485c04484910f0a12340058187203e024cab8830717d615dc1fe948108a1024e84394a909c21142044c0010129012e35d804b0e16024c04495fd0d66049438486b7002200042a68fd704aa17342d9815309d60cf4374404b8d6e024ca28811300960b04a1080011a1610242ab82a30112024c3598e8d2f0608f419a81091e821b5c2a6825500020da49c8848108d60a4c1a0cfc9093a452a149c001061a122c912423da4263ff424e944d241d044e02582c12842000468584091642024caf08e8d0d66022408d944d0892044a025c0930112004400082cd0d6e1acc025870b2bfa1c2438182eb12fa08f4149830308e20e9c36684f4847b0004b0d8fd681d7484c1a08ffc8097022435986b7059a024c0008d0b047a0e14149828f01d610240258b212d4e3f5a1c2c0011a16514419a80011fae5a9cb0d8b212a76224c9fb4341893a483a11ec0890126513416685312d4e0004089c09500023edc18680ef9f92453424c914a812b48447fe8499241d024e04485490241022635d8088811f02541c2408981de044c08b854b011e0224049950f0022000435982cb0586508411e8cfd2bfa13dc21b838b203e15641a085b9044a03fc2cc859f0b522ffc5af83bf15b51666909857b241d13de11e80ef0586508467e82cb0a9616642cf85a909ee17960008e9505e6395227bd50f0126156427b45a98002451c17991ba8b3f00048a882f323891666afe800124263ad490785592d0e15ee24b92108ab30a2cae6423d858650840778093000208f468544fb800217ba077c2cb01dd072e000855903960c2c17c9134839700040e540ef8a96179429c801101de200440686cb26361acc11c84a106b71cc41bd40ef8a720d6c077894886b70d6c2a585e50a72024ca8780110d6e0b0c0a984fb2b9a2c842dc86cd069d0d6e2a596610a721b3c1ad94d08a3757b428d4559800234ca2a5c1190a931c2c29cc00112aa4524843830f242d13d627a8fd6820725f419a81250af21564aa780010a92040c7eb45238002385218ac0010629146e0008e952726379225ec4c309aa12f484644fb80020b2c654870b042e183427bcadb16be0ec41df84510a36337a279d08b09323e62276d1bb21a64832247c03b21ad12062b081aa88e30e9c07b880310264c6a235d1510916487a228d627020a32b45d84105820a589211ec08f04d63a3405995e1022e044c11e85cc88531acc381870b0d0a00442148238887b115419044298d9a221caf140f781ee0e9a1eec1a307b90fee116933906650b56669965f05a90f9e2ba8428836b16fc3bc84a103690f760d282cc87af088411781ae87930b5416643c38176))))) (q (q (q (ReplayFast.packedGroup 6 0x92c00088cb0216105c03f80e1268e2e442238b9c8437092cad7864b1046086a078d01f066a124c28384ff002a56c4b2b80f08d5f1abc49f46eb862a173480f88c912950c5600083150e161202302c0bf0c090ff607c8b8c862b0c541fe4481a40a1bac7fd44239d1a12049d34315862a0b3402584228dd712749044315adde4e7c00083151e82550498a8fce8dc702e425c46db8a52149c58546d195ba14b40e146c7817201da35cc45509420df22c3c45d025e161a357d36900311ab62c7858d07051aae3a3875304711a9e25680d68d2b01fc19f469189422dba2bbc691077615da348cadf077a2b92305c37b2c960e0a28ec51d05560adc7f0451d9ffe0abc8ce433f96fa0cfc5bb42138a3a084a158c2b1056e3f421b7c6f706dd0ed6ada803685db0ed430582ec8d071a0c06780cb15e51a0e60980c71699131626292368cf71b5c3dd467783f2036a211c11f08450ff600083fc8ceb0aa4a9885388c7f124cb449666889b09ac31f844c8ce7012c299467180024ffc0098c628cdf1a8c18c466da8ba524a335c51505d703e4a49414fa2a2401415a92088037006c175814f1f89199e23682388ccb033c0658ae68cbb124c00a865c8cbf012c06d465d809658c4249465b95b22c341df8b008caf538411c464f8d4a26fa326c55721ed191e053838d0ef119160009225241e0c448444643af464f3a320d00b1f920c3c7cc463f8da61b5c107463d827e0d8a31dc04d01bd18e628f94928893000422442bb8576143a31bd42f0fc9147631b852b0a3a2cf231bcb751689166611285988a471f842e4413f827e148a31ac58d00e518ae9a38afa8bfb43a42b190ec89bf03b425c442b89be4224215922289bf17f426e84df212917f692484e12125004e2fe801281db1b44076461b88fa08c230cc0110445185621b876d09d5177e2ef84088c1b20b43f242ff886e0bfa060c3490181182e1dd83af1751181647285b88c03251468045fd8bfa53d484a45ff928a2f5c5ac862c8bfb131c2fe42bf857e51e22fec4cf21110bb617683b48beb0b9c8e445f3a8b64f145b045efa32e467486e81332341177ea3c81388b7334044a2962c8b5310248e445a796f610645c544f589ea3102199c2bb0a290a2614483328b4b012c04e4599843a07ea034d61900d1165e0178ef884bf20cc12f4211842217ca290c0010b49046e2b6811a8007004400141338aea04ca1b7d5c906dd13de2ba96a084b3004412c42a78a4213da145c2a70515073e37c81ce8a6f05f429b44438e62110a223c001088d162637386e5002208e22c3c02d0c9915ee2b6894e8af301247484295af0a0a5216cc01105b113262c095fa85eb435c86f82f520b1084e59d82131a25130e1a380cc897b12f426192310992423a2bbc3c1168d156607e80768a9f452c912830f211111e60008596876f11e466683b71a3d153601f80d708c3003423044f5a6ea13d22a5d207240a125c904454989ba48f229fcd170c26300a29acb39104634ba238c4710a690e8e008815b0c1103de07b82690745136e26d909528ce423a26dc4db243e138491f44db89b6135491242b3a0320acc8b0443d906609b4381843c88e311c41dd83c11a5514d662c8c71077e2e1a191d7850645070e59f81c28a6331ac6218c548a47050c03b452196520abc1558d9889ef2ca475982ad1b4113d65d883af17450a9e59482a70556395225acecd09c23792145c28b16510ed61da8bb885db0bb45c544a7815a06021c4c011067a0e2224fc49f1f46131c7d5449f89c2132482343f38c1e18446074389905e339a137c6e7105e09bc1208952866b5a9c351901f0919091e12380a685d7053c8a38fcb055a44b2103c6f7282d053e0a7820705660ac47ee428b9d660a9472d41038b12161c08142518bbe189a0d8c33b020d04963d78dd28247057c0b58026822b1e441c140ff82ce057401340b38fa61ba2047c38d0631012e02580b3011e1a4438597a4811f02cc02580010022045407f86e50dce023cafe870b0e06049408481178d463f5a047c0b301fe1b9c372882f022a543c008804b0002046404795fd024617942cf8703022e5734b2081090d4212fc0398adb082a118c67b852119e504260d8941881ff045405980010e160a2cafe8fd70166045414582eb19fa04243858125066a543c351922901fe094404442eb8e121a1438594210d4a0baa084c00105163ff408a80b32bfa483c38581088517012c091808f0bca02cc38186851d7a1ba41c494188247045405995fd0e16000475a920f242615ec08bc0b305160452047c115022e02cc67e808f2841045605983f30166072c367851b0022012c38586850e121c0c29f9421165e0454091445f882a10845fc4443880e050c1b143b598ba0ed466a43b1970e31641d88c44870b343c64a8d3886bf0d54bae432b8656350469c8601182d0cae404845e860f12843ad4267a2b20bd48e5420b903e314208ac32b04bd040e8a8919f054e482206ec5c115e1034632b8661116e037a05dc0bb050a55d2059c11504ce02cc41980d101ba1bd4a328102823700b422140dd8166045433840d181a202cc4198267022a040a068c0b31066012c133939f022a0004afa87112d925e0c65240b380960454133939f016603440008585060e126c24e85a7094e0372068c0b30096099c9cf81150b0a) (ReplayFast.packedGroup 6 0xc0a200c687082502ee05a8400816f02dc05d430b8616452a148c2912ad50c2e907830b2111114697b926a8893211c06d94ff06c5111e2cf9212839b0734363874a88230f54b2f440f8cc61dc4bd1440d8bee2f42120c24120a50fd62e98b5081e3087c07842d1a6322d84168432b8a26349c19543f3a4821f1c91e43df859606b21dbc00f2db50ed6157851485e70bcc8a541ad835a16921cdd22f2d1e40321ccc56f09110dbe944928f093240ba152c2ad054a3f4216fc2df1a4d0d7e91092270aca488a1add45b1a022d821a2c4770ace5852196c3f30a7d0cae288850f01f24eea17bc51f0732156216fd45b2d4e0964b1b832c85b70b6ca35923c85b74c2c84484d1211d07ee113821f03f50b66098833085a3349c14c941700ca145a13fc27f163d0ade21b84ea855f03d41fa42ab80ca1452143c51501ea1d2a088c805022104fe09f84b6823b200c08e42778b5a17320f3c1e715cd080610083ec844b09dc112917522f509de8c6918522ed090682790350aca40ea11ecd3d1a1e106467a40cd98d2033462a42258ade158c8c441e7961e107c57f41d39c1618ba0e6c6cd0c39060e29e95f6822f0d541af880b081903b60f9806e81bb07dc0f884f080b71b5c20284d9096d001e02580070d7603b402d95b90e061e24008825f01362bec38585c10d620374381870b0d6a1ac41ef861881bb0374366808481bb0ed47eb405b800e1aec3c8878901da170c2e0805b10661f3c025801101ba1c1cadc825f0306098c9d2854107ae003c315832f096e328c08b8c55160e31a424a8c4c8307060c29c40dd800e03b44198711269a03740994183800e1aec07685c10d624e7c0c187070cba0e6c17b41838556001a02dc05b0e06001c35886bb1066012c00881830f120d6a02dc0070d761ad40e9805b0c764ffa02dc00701da1aec2e086b503ce037c00595db00b6150402581cc83cf4ffc0e9c449000e1aec9cf41cd8c563f3a0c1c43308720ada0b2d56b00d505761db853081e3089c119808e81a3117c65d8c02812b1b1436191dc80b756e4076401faa824c5200dc68b06fd001e076801b000e1c3c383804b17d605fc117824f044a19bc0b1822d0a6e0ffc35c8533049a32f428b81650689006e32f8007012a03b40ae816706de05a4385804b0cea1a2c00f83770d66016c008870f0e16006c12a80012b721c1c2048013002218c42e285b30b5a03142ed806b0656485205ecf41055102ce81081012149025607680070e1e1c2c2a093470cbe14e434583d70e0e1ae4008801f0d6608e412a86d700b6029c2d9864728120d54078405b8c8a000411e8094803f1a2c35e80d104a9006e12087e2800f0abc05986b300361a2c0768277000e0ddc1b5815d06de00040ae816302d200447eb81a1039a0f7c00f85c5044e1c2438180110b6613ac0a980c504721ec40e98183017a221a00fc1a1069a016c00f80f505a1073607595b90096553c6e984db0c6201ac206840f128a0734113832b2a3e578c91e400781da334c2a083d7000e093c16d866f026502262d983b4800f000405986b301da0f5c044801b055e15049a38cd32b723f5c00380ea811320bc04487030d721622044c82f05b21c42003c0890d66012c0088411050e001c20486f10d9e0b7c8608509076a079ca4f95e30b7e0cac91e41bf905e06fa1fec49d1ff90abe07680b30d66197c5f596b5026700047eb411782660aba059c01b0d1603b431d8541009656e431581170d79006e076801b02ba059c1b78163059a56e40258afb01b602ca00dc0ed0a824d1c16695b9009618ac00d80b381661c0c3848c6f1fad02ceadc85d5293216a4338401b81da0f5c2a08cd30096036c5f5853705b605ec00d87030d0a1c241c184a1049a13ac059815287bf0c6c760849d1b31006e166804b01da56e42a0862b00361754a4c84811fae1a8c24986330b7e16b46518530878b02dc27c43b1878a195a0c1c18300b6124400a81d2871f15bc3e186ae86b71a141c7433f8aee196a0dfc011037d0cd6581807f16fd0c5619e936e85df16bc27342ed892e3eea153d0f71f9d08762c686908393221c15d80f90925070e202867a820f19945ed80c7160503b60e1810700f608b421b86b1043a089480f831910661db453b86b5009600441ac832104ba185407683df0e21041e0e181c90f220a9c21c84330d76012c18a83b105de14b4083870b1d821a546dd4107902210d421c8433020e0bb419a807f067e2df42d38eb4862b10e4219804b056f2bec75941338a3a0adc09942af8a3a17bc157835a85df0bbc58041c98386072418a4389a432485c3e19214868b03b49c34187830e0ff20e4c0110e0e1aec3c4825f09761e4441981c8862b070c18a87030d6a1ac441980110f120e3a18ac8c903861aec4198711269a5b241a2800109020c547eb85a92bd2002c9d2434583860aae02588330e221aecb64934d2f060d12099c2ab1f623f6c0998fe486b740347fc81331f690d169cf801b033e161219acda71ba21f146e54315a18213d20e4c315274a098c00781c8862b0d6c30541c3862a012c00886eb2c7e1acc46485cf0b9a15842d0901f0da200040e1870b0e061c247608fd7233e16b42d9923b09d608e422a84a12402185c920421b815e0d120e1c1c300962b7436883890436246c490884f11860cd40658450866b)) (q (ReplayFast.packedGroup 6 0x9bc0a985cd0b8a05a40da419b8096004434286b30b0a01540068597003a0054381870b2bc6082425483b51e96146c19c40558b2e004434286b30b0a01540cd8087036608262098233096106ce02580db042d066e025805501b619a41a7417fa44612248aa40558d761acc34287030e1200442c2859700aa173c2e29457049e05fc0cd822904de12544a98153098a1ddc265863d03660dfa0cdc6bb2c1a01560b686b304261a142cb80110b0a1aec232822902a6066c12780548337012c00886850d661614109859708ca08a40a986bb0e0601040cd805580aa08220cdc011036a1044048808b00de102a020c5b70082066c208824c898b012c00886850d6616142cb822902a61c2c3848227011e07f406c803f026512c60a9804b00221acc34282390d9a1c2c38484132bc6089c10f808f0279119634286b3010e57f42328413044e087c0fe4465abfa165c10bc70b042d084e34286b30e1219a41098f4a869f1acc3428709069e1ba4109c0110d56084a1a7c0110d661a1435d87030e1217141a780c505ce072c228ce890a650e9e3428584853f08b41d3829e88670994b27438d84c64cbc29943898712133c1c6440d89ba13121f7c3ef08a249f21f7c3ef24f215a493343efa5ee159493242b588ca183c206429383f21fa211ac205008e058c15a4197832e08161028b2904fa10dc219844f265e12c400342058b2e3a3414986bb00962ca413e822f103608cc40b80470e165b1c1ee88870b9e17342c185bb08d24f420e2c00109cd05ee0008510820700ec0ab93b708e503d6343872704b900160b183e5049e10d40e280050ce6040c14280f52cee50fa081c5c30206515c0034103a7ca05ec00286730dea093c2e1965f19f220cc3b482052a7d00960248382800b170ca2b81c5049e10d42e0866f0f220fbc025818b0ef60014a3c95e3000243ac920921f0cfe15d401d86530af648042ad923a800b1e5c2e19457049e1e243c8879b03aa08d400393ed0002012c0c58005086a0044af1934d004a054a002d0eb2482487c8a881030b3a4d5400245d38cfe1d0a2d4c359081d03de36b96b504460d4c0e180f68b4f1c647b942e98a5a0ba21a3c829077a0d1c71141b1802206c2174c8270102557204fc7df0b1a0ba47a58ebd0d92027cb1d459f8706012c33b40dd88d2037406d42a19b7e51e41504287850e38aa2cbce870a65084e2c287e50dd1067eab18213077a067a2c2c6cb0bad0d7638486850022054c236835d0d790ad602581a103321a9a0acc2b502b1039638c812f10aa24b49c781550e8220840c780e48aef503400342758d0200bc15a8274868706841a145738f3650622b3c5dd1a01105e34582c711d906b6163939e82a30b140d6410d821a105c0a8456382da173a2acc8030f1d153e3ed87d50942199a29fd54f1ba514f65a6852d1a7114ce163853c8a1f0dd400344d98096503422fc09d000d113e0d185a487ab1a24a06408f8b66023a1afc03f0232121218fc35f09b2117a183c7df092903a641786870fa61b9438180e90ccd0a9634380a7067a0c1a13dc2a504f50c1602580d8826f09f4aa04117822e23d4167827d063d04c61ea828f036e04dc182809102610ff6411844f042a557a178c33b05e10ede38d812d0bf50e8e1dd84c2874310cc21b894a85e7000400942cb80023b0215bc5750911058623f816085235d4c8e441cda64a042a0e4c04b10d5050e00a800d0133012c04c40c18d46269204bc57109ba1222035c50f0a2a08b40e640558d661a3404385330e121acc2c486bb2ed61a34008870b0bd61d6c043829100d614f435985890d761a343ad816d010e0044148870b0e1217ac11c870300960de402a8259059a030404b82b706c5025e0608011102e12dc80f83a10392050c01f846901ba070404b41438b1a31ca060c01d002e050c42383a3076d01560b68379010e00441488055060612dc0078017108e1ab4060406b85960b1c03580010c6901ae000806b088e0ff417945338096036c29982c7039514ce299853d857a0b24003453380960aae06d81ca80d30c9c03442a1ac360aac1504531801e005c04c451d8c6e0e0207ec05d01f90ec682581e31f5106061c0818106c60ec49e48ebc85df4c6416882ef0b7514468aa9249061e424a267c7c70bf249321c6d2490f8a492a0e1c4550386029a152c2a51fc500a629c8029039509061c68492844b090415a8224893f127c2674343808e0d0a1b0c36125890eae134806d004d0bde24c9112837756dc9e282e70f6a17a20a8c1510376090c5a2423f802208fc17b83aa84ff2cac13f8b0a837705440dd8bb489a3134491244f996763c245a944cfa07240cc2678fa089e3036c0fb806e89cf179475a41bb849606ea179d20f05e646fa076c0db008e03b226cc56f0ac6491a24ac68d060d0ace22b8459254d0ac62d08572829f053c15882b28903309c2408d488923184c3088b5689072bd4577860f15f111ae2358b6309222d4a235c46b090512463018b688903309c61586111ac511ae30785f716c9117e921856924950cce5b38382817302e419940c184064be40af80c085eb000417a42d58002153a11ac23505a90a26008828888531a042cb43d78a3611aa043c26b010d06d640181b4808b586402241098e06042208ac3e502290b561eb82d48827012c214430384da) (q (ReplayFast.packedGroup 6 0x4a32011c217051e1c6c74380330046105c0ea8059058e1e6c3458679005a04b413280a3281a1a64245804b00920b1406b80a1016a02540cd93bc81471a2c1638ddc80b3429424c90a6804719e401186c501463a1c147871b00660994163868b241e1e6c122940d0d321a8c8d5927f08b220ec02c40a38cf20a3c38d821704ca115c2ba891310a6215c43b89350d32573c3bd8244804719e4147871b042e00cc016812d075a03042ba944b0206126421784c70146008c74e8f112c163c3a060c679042e00cc016828f03ae0edc3e180c103ba087464290ae83bb32148f041d78ac23a24060d0a5043a4762051c6790e3600b4096826508ae15d427b89132896040c3e087bf10a6215442b86df024e195449a96710ec6573c43887830d3624ec45088ad0ff900ce10b828f025a0544135836506e60eb474381dd006640bc6d48da504f240842ba80c1059e028c7cf8229058a40940ea84c70205028e2ba803b08ae1c6c09684e104ce25641f381030f821efc46388cd0476075c093892d2cda59c4ae7817329a61d8445888b3115e228c10c89290722028c3608260818305447438033204207741b9902f042e00ec147871b086215d422b826b04f236946d4812d04ca0eb47f686c501824d7c1f38103118e233411d812710ee24b4b3696710e8605cc1fc83f70f82084c17e81e884271d8c43388631146248c34d83908183077401981511fda1b14743902106e640bc10b803b051e1c6c218902b04d609e426984e1098e409c7cf9025009203048149469205e40842ba84570e36369c13281d503ee07c4489885311de21dcaec86990b42121c18c9022818305440198e87204207741b9902f042e00ec147871b086240ac6d380c08067077410b828f02a20dcc165803305f63fda019ce870e3619e43e28213007615d427b82fb0066174c0ea8f97126a012446796e328d23fc2165c1dd02a20dcc16581ad06223eb2165c1dd1d0e0a3c0a882170e3619e43e282cb12621d0c2ba821d05d90b2e0ee8e87051e054410b81272ce2087416582ed86223e82165c7c5083613da0eece87051e0544135821706e64154816903905963fd40ee84f712261f1c429885520a223bc466935f043a127c68085670ba2143482642cb86e609ac0a89055042e3a1c81c8575051e1c6c81683f12ce2227409388571262244c21385d283bb07540ee8fab058b0124acb4033806607741db428f82a20d94162826b201e0b1c9cf828e858b3a1c1b28417000247f424c91fe80b3016434e82ad1c1103062be80c0856f03942a1426f8aea09ba159c931024e106cb3842a190da250cb75428f9f360c4480842798cf219fc943426f8cfe04b438d8cc684d709ac162940284d73a1c3858001082e3f5a10bc68b042e0dc4135826f0e1609e2137c37107be105c135826e84f3179c887426f84de09e424d8e871f7109e6743910484df3a1c884426b882e0f7c10b837104d6105c1ef870b04f109ae135849d05ed09ae1768fbc84cf19e43a1943d12b10916163951084531b6430093a6842f0dc400090e706e20c4410b800120b20876025811e842f00041b890e705f6437a109d02105f63fba03dc3cd00f5082633e88ef12621b849c741d3825a1c6c73b41bf88ba10ca0dac205068503b610280ec80b7200402d41b3808206fa0d5c04b2cfd066e22d82b281ab011c06a818183e6081427e4045857a01120b4c791043904ae0958c6e828313741c7405b901a016a095c0410e21043617182e707f60f12084c04b2bc502e625c80b9096503c6b45952081bf4544244921e81371b3c135868500821c0caf6810906ba1a943d7809b0225037612594bb02190306b0485dd0cd22a9c2ae9633028102ae27f867281330124345944d0a66037a047c469018102263528572810f091404c406b800243ca02ac6f5035501060258055010e0224b4a80550112163404380c31d4a165c0258677015a1aec35986850e061c2c3848011097e036c42385850dd23d2c0fb81f10c421b3ca70808f008201ac06e809b051e0602044c0f1010e030c02a8ea50b2e012c33b80ad0d761acc38180ab011103c604380c300aa3a942cb804b0cee02b434287030e1212fc42385af065d02ae008826f0b89022602a80871d4a165c02586b30d0a1c0c3848011011208e42c286cd189d02260618677094d021e02a85970d7602240438b2904fa0f7463a408780aa02242c785970d761acc34287030e12004405584550276021c2c484bf0b0a03c41b1956b03a503c63bb839f07ba172a055c5970d661a140558087039502ae35d87030e120154044858f060e165c055812b0b9502ae00886b30e0609bc7a5408980221c2438587030d0a1acc02a8ea50b2e066c04480010b0a12f43668239048e115405581ca811301542cb8ea5011200041854089833601542cb82a300220224000809f20b2418c15b90968113165c385808909f502ae30285b902720a3c1504089833601542cb8ea50d661a14381870b0e120a8c00880010b0a12fc04f80f10472021c36682f504ce4d7c46388d111ae22042ce914f226a02ac2778089229903c600086690946254c6518169039603c431f419b8b2e146a0b4c489092e453202ac6850b2e1acc385819b00aa021c000844680ab1c2c3818055001a1a1499380110d6616140cd8f4b0e1219a417f86bb0596) (ReplayFast.packedGroup 6 0xdfa010c0010042323c038828b172e01541dd86bb186d008602a83ad2e1a32d402a80c900422fa2064c3ad27850086658882305162e5c0258b1b0192008202ac04b163632c4142828b009601c46588b1b172e01fc1fe8cb5051a323c35d809d048605bc1478c772a0a217c42793af194e0cec02a428f87a63fea0cac07f0486246448d885d109e065410a8166851b012c58d854519610a2e038804b16360a2c61b8cb10a5a0a3464784c3075e011463b428d9bd601c2145c6bb00e10a162958c9c8193032464e424984920d1a038ccb100962c6c659852d0516323c0388c7707660004ab240719962012c58d8cb3104e56b448d884f0516323c146807100fe2e5c14284210a6e2fa2142c04b1636323c2968284851b32c40258b1b193a14b40258b1b00021922145c1b90b9d0a160008c948427084c10c410d802203a202bc057021909e602b863c81ef015c07b405580ae0152138c057069509be02b83c484d7015c2a7426980ae0d7a04fc057013d03a602b80e884cf015c1ae426580ae0a92120c0570481098602b82ee8387015c0e1424780ae0f22122c05709e108fe02b823e827f015c09f416980ae05a211dc0570601016e02b805a846f015c31c423380ae1132118c05709bd08be02b861a8457015c21e422980ae091a05bc057016d088e02b834c8443015c142421d80ae0ce210cc0570461085e02b83168427015c28f420f80ae1002106c0570749067602b819c840b015c25b41ed80ae12b20f4c0570945079e02b84a083c3015c24241dd80ae4cc20edc05708d9076602b845483af015c11b41d380ae088a0e2c057041d054e02b8152814f015c053407780ae01da0dfc05705ad06f602b882f0f5a11b203ac79b00e906be1c98b6e82ff11dc0bf41ad8096036c3c88b6f0cd24f4c9d3406b8ae201aa0b3c2432991011602b876d29821f3c1ec804b002220cc0b381ad1eee150435d86b506424e9412e84eb0016011433641ad8f9e059c3c893e082cf015c3b68833284e0d5ca6087cf0022059c0b1836b0d761a9413886b5064206d41a6825d09d6083436b91c8833743dc2a88c62817b02f429c415180ae12ea0a3cbb100fa3142044c2c1011103c602b822a81cf1d243aa823881cb015c127814681af0cb4689406f80ae01ba060c38100120df2059c6f528f219aa056c0570d16105c35182bd0d5236fc260940d2632349c38785b328ba03dc25d40a988c6108a035c56f00d5029600090e681430eb4464409580fe2c1a02bc00101423acc00480571da60254ae083d680af39540528e250d0200e40508eb3165202a4b0e859d1b3221e443e888311de24b402b8eb12bf23b1438c812f0ada151c2d385432bbe208407280f10519015e72a80a51c4a02a42ce887d125a21fc42b887911de049c4418b2901423accb0e8d9900ae1a0401c8d6f025a1c6cb3680ad1d8a15b42a381bf07c657649ad85a72bbe20840de80e504760a840738de2815b02542bf94c507ad02a604a95f503d9028604a83ad015a02a40528e25012a57d46cc83ad165208bc110814b031e06bc05083091d123b142b08586814310dc0568b2904fa10d411984390142595c74a95ef05a616aa056c0951d0e02b47698095075a4cbc712877b1652395414586810b3a21e443e8127125a169c76295f90d2e3ac2056c791012a02b40288e38815b02541d680a9965209f405280a92bea0b32054c3ad012a08bc11095f5035e0e82052d32f012b02540008eb4812b0254594827d086a206c0528b2f016600040548b29045e10d411084371d2a3794758820507e202b4712800927da3acc0d78d99070e063c5cf40b386361354000870b1d81029621a8439014a57841c540a5812a0c6c00084b4812b000404a843508723ad474a94d11d1a3b341888de4812b025405280b300023ad471280091d6608bc11093ed1b3206bc0c795ef087e0304594831d1d6a10d417c83131759030621a8439082a2e3a059c2cf0389029600082051d6a0be46f24095859e1b7404a820504a9025636e82cf055200240008e251d6a3acc04a8eb12bf202a41b68ec510ea3b4a04aceb5165210d421b83f1070e331203ac04b08bd01663528642806709a412e86f7081e081a011c08101062b82004c26b0012016474380012449002616380230012085c019802d051e09ac1b9867f0aea127402580a509ee074c0f081db03b201fc0418075160e2c0c58780950fd2187c0d88dd316122c2c586879d094a209c2ec40a584d60b1c10b828f006600b40048023009615d4096836506e61ef4052889d10ae244c0aa81d5084a01fc0418b010002079c2ff8388814b0024011826b058e1a2c02c8217051e00cc01684990aea19fc0969671083e055c42b89352b9e1dec35e86a3000248b202cc217051e008c00487c50e363a1c02c85750ba60acc27b40a38f36173a02cc1ad00b1025622b812d04ca20e441e88531262226c137405984d61912011ce87000205441b98417073500261b980091d0e054420b836e801300cc10b828f02a209ac1b2802301863a1c13c8059012a105c163868b0f365034025920f001202cc17e82ad23b22c0c3028452812b1c6c016812d0aea13844ac826707ce040c46388cd0f82049c496966d2ce2573c22b80752dd6029444540599d0e00cc1358059250d008e1358023035a42c202cc499082e)))) (q (q (ReplayFast.packedGroup 6 0x2e6025809080cf012c03386730123578c07e406782021aec2e286b700821acc00886f501221c3c08880a7045216cc05c81cf00ce189a080c6b70d6600441a9833d0c4d024637a85c50b9e1754aa7934d03d620bc3188627012216b42ee813c80931adc35d801104ca20bcafd4035a65e02bc35b80410d660a8c02580110b2e4cb4a269457085a1ffc0ba80350ac20c5409f816f020205b48e4812302b601240008b57248e1f0c922415b809600448e481230bb608440bc815b09c61f0c5ab4179899a0fd20add18102b6447a091c04b002234041a9812282db02bc9978597289a10b40ba813f006a05b402094570ac251342cb82a302f2000484b417982f6056c23c416f806a05bc7d58fa71f5a166c7ca416f83c600048034101a89a4cbc2cb804108f204fc020817528ae1584a26932f015e165c01a842d04220a8c0b78179020205ee0009062820304040ef91570f8619e47774179a2a60404838416f82b605b4080830f248905b6000909082b7167443f885710f223bc2a3850d0c0e4d6a09fc5970ffe5134020817a824711acb15811f890612446198b68823b010429c41118b8a16bc0f4820d04a2029a07ec0010b2e4544020841c81cb19cc38840d58b2a1aec0d9820e8057010401582bd0a7100ae015804b033206840f68011036a0354032815a80571aec025802b01b33c7c2e7402b8d76173c99782bd0d761adcb6682c3008216542c780010055032610495d8805715849ff842b06c202ec16a817b0422127401584730be22344440827522ae03bc0a08ac50d86453a05dc0010c8102e633981cf0c5101be03780af80820b24052c04b0a72021e01f80d880df1e441c98687014a01bcaeb83df09b2160431985bf2ba614bc02585310b2a16349f6837906c656dc1ef837909b206a429786a10de65bbc1c980870e1e05bc0e182690395021e1ef852f009614c41bc83630d461bcc0578259010e101401f82670a7102be1ef852f009614c41bc83630352118400880af007e02ec11080fd0172064205dc403039502be02581e10806101c13382a8814b1d5c037c04b0f2201bc3198531035e1a8435181bd174e47ca037c2c92ba60f7c3c886870b9e0f74199806f03660b24ae987910b9e0f741ef86870665027e1a0915080df01042c6879101921144037408b8cfe12aa037c0250096036c29c4061830e19ca024c4cd09c64b72021c01104b90096012808a8053435c878830d0149009601480250eae1d343a480430096093c0b1809f06f201bc0308049089259fc01f8cbc80c3058c12794fd0f0209cca9f93ef03da09e401f829500c20ea2037c163013e093c014802500961f7c3c0806f27dd027e012801101d220bc01283692ee200a4021809f19de53f421182a8813f019c012874d0eae0322014c0430116093c0b18609287e00a2021c067004a0044a27804306ee0dcc7bd81a70e9a1d5c1b683ff109207ec005800d0b925dc404f87db0faa4d8c10c894b0002595c276408ba5c20092033c0250eae019a03dd0f10ae24922033c0250e9a019c2e740398072123c8a54039807a00e487440678382058c033859903f6022c1f083fe80cf165c0258677049e0f8402480250fb61f540ed868703e2211c00883790e5211241b182392cfe0b7401f824680af015c91f84d12491015e02b921f09ae488a02bc4d30a91009602b80410049015e417802500220cf43f14049acbe05f401f8244804b0124012801100ae1694417807b04060e0c31287ff274a1a2c033800700161b943818253037d01ee417816d04c64cbc1bd80070d4a019c38181d90b11015e0b183ff27da0e0a024d44f009205b40b1836700ae02243cd820080cf06c42e740498012009429c802504061f5c0244057804a009e0048538804b0094013800f008e0304a178dd300931b941334027804a012c01380490182019c0fb8057035605e41c9844880af20bc02597810ab204940ec81d700ae1122033c049004e0024012804b105e211c28e4049804e0094a27829302c605e41f64027804a009c1c681f902be05b40b1837b285e18342e74027804a012c060838327ea1fa4bc0811f03ee53fc013882f027d009e1c193f50fd2012c1168244804b012c0088025044e087c1168049004e019c12281fe80cf02bc0fc8123023a0194191402780920094057821f044e012c008802703f2057c1b38325023a0abc11f4027879a0f2c0248025015e087c1138011018207fc1ab86230c4a009c033852280930094116821f044e00fc02380490a6e4f840ff807b1669009605d80e5008e0092072c011049a02ec1a480e5022206249d2859e831306243c0816d0b8d044611d80770fd207cc72f40e582fa039205dc3cd0796158c1e6800901824f841cb83550df6000411d95e10fd21c2c088882f284602ec095813d0212111a126c04b08d1090e06a838283bb0d142fe8476838b141c03b41818a7a149c2948b5c82f31c0c0a880110d620e9a08cc68703ce08e2058c0b100e304640088181007e05e4aad80710ce506060318b2c80bb0174aa840d981b202c605780b104e1017e343870f038a076c35e405d80be01740c041c78082099a0b7c24d0886029a064d6ef072600445b786870d3e09aa048c1c7049e11ec8f984930a160772037c03f00dd022e008809101160392038c0110a0e018c0724055a7da) (q (ReplayFast.packedGroup 6 0xde2001c0190b4a0eb4019806100b6018c00386a500b2200c4058771073e006c98d8711000600641d680330b4a018c003806100b2200c02d880b073e006c3bb8001029a3f5a00dc01900be006ca064059803200cc1d693c30002016c02580590662516c07081fb004a11c4033882b0a69019e238833f0186067c06e4059803200cc03083ad00c64f0c000805902a6029cbc3870f278a193202cc0190b4a0eb4019806100b6018c00386a50022200436b8119079e0b9c00693a527c100ce00c85a5075a018c00386a500221e2403386b5075a00642d28063000e00440198019075a012c3c487910d6a20cc2d28063000e1a94008847d04be01ac14e80590226002c00a818500ca0c0c9d28243239101ae00880190b4a0eb403180070d4a1ad4419847d06a61e24012806b0606070caa78331003a0ca2035c019075a1e24008825f106611f435a85a500c6001c352802526c60a7c6df83310be63604339954e806709741ac803280cf0a6c103864f2dd2054412f955680b7158c00c85a5075a018c00386a500ce081c327823304c6054402d837a80cf05ac00c85a5075a018c00386a502be20cc35a8011004a1db4131879100ce1bdc16c80a706a6070c1bd406780320eb42d28063000e1db413186a510661ad4008829d00b216a400a835504ba0b8418182a880c74cbc344944d1d46080a030c3ad2786252a024c01900961a2422f4041809201840208c0280c30eb402e83b3077e0ef45f98b7317b6305c02e804b15de20a40988be501c610ec000852d2b5a325448a80d11122045a024cc170082300c000854500c101060308c1700ba018c1d6804917e600044138041049614b4ad6844b16e6246c10f807f0782213c0878bdb01c606dc5f2406380922fcc02e8001182e209c29695ad032a0f445b9404980c62dcc024804b15de017400083b30326305a031c05d077205cc60b805d104e531c030c04b15dd017602e88c900ba30641e98bf307d62dcc0b9804b15de0fa45ed807d075a305c12580012b02216c42f885d1142213c48c852d2b5a059c9d787ed01c630441c8813717c9017602e8c110dea300c0258aef182e30644ec80010a5a151464a80d10032097c5ed876d075e2fca02ec05d0d76306202ec04b15de305c6018bdb105600040408f0280af0cec0a840498372300a020c257075a112a01ed209200a43ac90f8159247500e60e68c2e803b1aec3cd801d0ce500a628b8b6105d5007600e87070436513435a86b1106600440a8878906a600ac1ad8517044e087c1348237000d0076025801d265e00a432f81f303de1e6c0038dbf2d4e16d40e2401d803a16f42e18dbf0d76513403a401d8096531401e801d002e194403885050d7620cc00b8039014e004400783490d620094b5a86b50f3657741a980070292070c16f403d807a5314419804b0022141401c80a70162006435886b527a21e6caed96b5000e098407b82de807b5314031806d000e0f94036806300c2171a01cc80b0ed6090201ac09305cd00ae0538353046100a60cb805d0e29006601a8533023a00640358035015e00ac2874019808200d400c85d5007a00a4000805700ce0a8c0ee8489007100f6035801101ea1604024403980ce00d40008533003202bc8a8849d1f910066000806b00ce00a401a85330d6e1aec02086b305460044387870701aa046401c86bf011e00648ab90d709ba15c435787c92291006615180410d761adc01a85330052019c03580d50d66012c00887070e1e046404786bf03ce00040578a79007a21ec2b0807b12562dbc26e87bd0031023e35f80010a42455492486d914f248d443d84c7125605fc00c87bd099101ae01480350a660104000806b22aa4924186921480d700040338029006a14cc05786bb00820a8c025809f00d602e401e90a1063e00ac1ee80aa807b29e443f88cf007a00042448b79081a023c7db40b980020a8c108842b073101ae04f8001008200a403380350a660a8c02b806b07320842035c035005200040208057013e019c151804f00d6122204fc001008200440148067006a14cc05786b70d663f248ab91590062050435f86c30d8a08e48a79135013e102437b80bf0e1e07a40dd8ab28157160c2e740918096009406d4067806a14cc020800109e5013e01a85330d76012c01583dd01b100a60208035015600a40009225061a483a014c041006a14cc033858f009e0004014404f8156013c033858d0afa158401a8533015e01041518001007a0d84b6e887910fe21f44778857119e19cc04884ff073602e49158499200d02e638c83e30a8e4d6c2e885a2812300f423980b901d6131c7db900b248a11fc04840eba00648cc24c809081734934b7192388157013c02080350a66019c2c6857d0b1e158405786bb000200e48a5915721ae45648a9812f0156453c26396e3118e23bc22085a10b9a062c1f340ab815603ba027c001009d024638c812f056d013e01a80af1fae0104025804f105e4d34048404f8d66010401a80670a6602bc35d80b9009e36fc2e683e1000d013e9a688370dea5ad4aa7857d009616fc02780fd03aa0404680850b0476136c0b280ea820316341b0857d0b1e15841518557020600a4097810082074884244915282033e2c081914a81fb012c2be954f2d6a1bd49a688370b7e18b4027c62108f6013c12d85e300ed) (ReplayFast.packedGroup 6 0x16602c879b0e16002404980bc80b31e6c00c83930e161c3c383804b00220024049808b0d0e0dd402c816909d20a2429c827301b5022e045945b0ce5022e38383fb00321c2c004879b012619ccaa080fb0a72012c9d380ed01b653a426590f881130064059408780020e12041c00108dd01e629683fc80e701e4178406ba80616940d181150096500c0498087010a026c0e5405fac0a36fc00340558196033c57b404f904656b2026c04d009e23545e0404f977e01340258ae1009e0f6c1e38b7f088a2e8a027c8c9009b2ec45df804f00aa1e24026405597622efc00c804b15c200045e090f70325013e0258ae100021bd43838bbb0a4a003a026c04b15c214b435886b5106626bc00081d3014e097c5e18353175a0ad420c9472808f1464035401b80020144a2b801b001d01160288001001e1a3c00d8474807b0cdc53b403b8062003a01bc6d30dae03c2015c04b002220cc35880190d6a14c404e80b10f221e243cd802b0e0e031402a8045040900ae01680190d62012c04e85c10f12118435a88330022146408486f500560642018c519027a578a017cd27282e1452016c001001d005e3438062801f0064057802f001e158400b94571fad005e35185ad2bba123400b93db0e5e0e4c37a8150801f003c875932f005a00bc05780831fad00b6057800f21d64cbc017879b1fae0e4c9ef400f805e02bc802800f0316063c904879b04ee02bc802800f031e482400480af200a003c0c792090f3600bc7eb857f298a0f54090827b0129003e01d802f015e4014016800f10aa00c40a58155025a4804399826d025200dc01e855b0b62011c5c185c12ade0334a0683ad203e0572023c73304da09ec0a786a5072a08e41b193cf05ba060a01ec02f015e15fc7eb40378d4616b411c855f006e12bc0c8403b815e4014016800f10aa00c48a88155025a4804017803b0b5a156c2bf857d243e020c91e8685274248fc13d8096807702bc3448fd6801f00c4017803b2482160439380b90d261e4471c875b001e016c0de8ba68077454443e80af005e167413d814f0f360f540a28fd6806300bc184802f015e3f5c0a28417000d00be023802f248216542c890eb00be00f2017c047015e4014026803122a209d4904802f0b2643ac2ce82a304f61e6c1ea402f8062013491d87190e6e011c017803b21d500be2c7923d015e40148a882752412487c0178a79086209ec044923e806348ec38c8737008e158405790051d0e487c018867f007643ac2c7923d009e484c03987c71d31013e39b85612426022c05a8578809b013c743804f10f2049c39b923b00760134875404f90fa24b439b804724764544027803b21d6163c91e89112425013e34080af200a00bc43e892d10fe215c43c88ef24761c6402385610b26162c8758dc52479011e91d80af200a03049208719018645440178681008e43ac097856d009e21e443f887d11de215c49683e302ae4e3c2e881d50c0e1ef4317923c809f011c87580c322a2030492080af200a09d42ce9209054609ec3cd83d50075011e05790050186454401780c1248248ec997921f0ad2011c9008135009e467c13d8429050621e41c388ef241257643cd9642809f02bc91d80c12482030c99780472402013c0d280a2809f487c2b49151200a482413a8fd710f20ac46df4047a4760304920932f243e15a406180af01921a94023804f01be0d9c0a7404f84da4cbc26d84bd0d0a1b3411c872d0e62054a023c13b265e02bc0238fd700da5a9c1d5804f29261c0425440c9a65e02bc1b38006809b0dc4904804d274a0dac15e920106a2467a061c0c3071a43aa045d241243e19fc91e82db07e620fc04540c381823a2401d40c18182515c90f40c188ce02e6057805f1fad02be05880af21d502c60d180190b49020e0a2818d000d00f60578fd68077487c91d80af200a490433f80b1007a02e4342923f1fae4904004921f015e00ec1518082807749048a8921f0ad600ec06f86e10a8d020e8a8856b025e401413d8083274236fc1f392010b42032205cc0af200a48ec920921f0cfe02c405c8fd6807b052c01e91511fae1a2c05cc6a300c502c63bd879b02364822057c06f27da0f7c0a5838281571a14031409f8e06015a011c0230669024e330865900c5023e2a993e480fb054403dc1db00c501d63cb878900550146385805080d7515c00dc1090002162c2c9857f0b22019c37a94790a2a089c07c8075039e4e142f6880b03ea089c2f6880b2682513410f81fd045a012c00880672bea4cb400c9493064232dc00d8551075a06e403d8481023e14a406b820b00d61d7c124407b876201ec36d80810a4e126c13f91b480f713e4040820a80eb019c37a8515027a1b8c33086590daa05440314071a88a252a033c06728ad01ae5a7852d1a7d019e34486a3265a018c00585bd2bb5018e00c86bc80c30144381944d0d1200643849419276a503499781db039603042028b2e80a3513499680510a71017e351805b803218ca02cc11900be1a943d796d880674ed42bb401b8a824cbc003400380320eb401980610b4a018c00386a50022000c40686f70de21c0cbc385a904720b8c34582a8800700cc00c83ad00c2169403180070d4a000c14e800b002a4e9400d835505c20aa434287090605006e00c85a5075a018c00386a500060a7400593a500b6))) (q (ReplayFast.packedGroup 6 0x1140058019007a07240148019000e008c0228007001636fc001803d0002006416880490a32232400d8013001e01f42df8145004a00143188020800f000400b802705e60144001c0010032000c195803c800700b40228047000d000601e80010012011437a801900024ed4003800d0065000600b80272392000c00081390bbe4f142048d010a1600dc03481d10032067429d83ed00ee01740354003808a000400b8019002a000c05f81390bbe4f1420480670d46001c029805f005e0a049b1400d8d4a4e94345800d0021000e00b81ca80030004013801704a9000600093c51a021ee428080170032009c02c93ff02a200ca000c00102724f1468087b903a2140c280960b0142054400c8045075a005c0388223000605c4bc7400380de012c02a83bd00050006000960b008a005c7cc908b0932014484440178032005c01f81430609005e00f8017003a20cc01a80170d6a006440686f70086025200bd44d000e1a940158019281a005c345807b070500ae2e78019005608d46698031289a00ec0034031803201241278217012900ae048855528ba06b40158099070500ae37b963d03c9002e00d800680070194005806d1a2e344c296800100060104a6b891b109e1aec628808100e6042a001c00b0d76002c68980650a5a00b400e803d106601b4001824f02c60f9400d8049008a00c40038cd3011a0b442f082128017344c032852d00023454005801918a202042228039199201cc02d8040801701946898d150a5a30bc48d884f04960004026800300fe015c0b3810501c2038c0db8c8a800701340328d130496000403180030a5a345487b80568007018c02680651a26092c00085a50a5a01b468b882300c2013c78183ad09ea246c686801b0eda213c08780e31916002c3808833000e08bc001816116c1000e000800301ae00ac8044073818e019201bc6f5006d00ce022803280db009c0d84015804e0052034c02702ed018e0a3806480c301fc03c405580aa01040638068807755c4a494015803e4cbc00a86b50f2e006422780070e22203437b8042802b0064227932f000e1a9403080630d1601b400a802305ca43dc0bb803b007901b603d85cf00c30064227932f034a06640d08007007a0cac044803b00da03cc039404b8096018202ac04b00a90046008807480fb0044056407b80963c7a039c01101fd01be02581068047012c011406b8096096a034c04b16a901960258b3a80c3015408380cb019e0ef4576405d8f725e1a02dc3cb0091015eb58891b109e028a024c17d17d6011601393ed014900f60848673005900d601387108063058c04740278022009c04e8519021201a4042809d0a32009c08486f5009600c4143801100d21eb40e3402b8bc218b2013c01f00565a9c01a802b004e034a015c02b00321bd400f86850e1201f405386cb045600f498c8035808a001a013c011003e1b9c03380270dea00ac003806d29ca0872015c01900d5009e033801f2d4e5a1c003402580823144041842518c9008611283ee8027007c02d86a5004d003e00986a5001e004404f80aa8027004c00880190042009402b882f0e2204ac03595fd02650096010801900960094a26805d0032012ca488021289a004c099870323dd009e0378175000d00860138020801f0004009882f00964d34af1800e8043004400c8021013e1b9c074806b00c215da010c013002220bc38886f10de6039c9b8802100561ffc00340218e221754aa7801900f61a2402480070372308c00084db0336152a009c01300420144037801f000d0086048801300b200640258051000e118401080930e1604949f685f48027012c01280db00320084a06868b0e16472438586a500b6049402c970d00320004010940d0d16014404982e707864f14984803500ca02dc009936306fe36fc11182a680cb0164b8680190042503434586a500b6024c012804b05ce0f0c9848035073a09bc12d8223070501762a6800680431c1c0088056800b006462f80050102012c5a640058042000469c804b00ca2d340398deb1a1e56bc002891b109e022c08540059a7a343c3bd8087047a1094002805c80e7317c02580010042019400781c9003a34e45a6824b0b4a01347cc83a31a1e01cc0878215011634f444f80030d05022e02580250d0501ce0258b4d109a213c42e891b2c52013c66b80731a79008662f8d3b00ca34e40258b4d01020004413824b05d2192c07080e312322484010888911864d1c3fd827d1a1e0ae40dc83c1009901960258180808750349e788330b52010c23e402f857e0a64032802e802b000426d400b8016005414b832280d3196433486cd057500ee00c8d27011100de008878b04bd007e004801f004e1e6c04b402780b200dc004804b004e026c1554027804e14fa01bc79b004a00240498085003f00640258539055200dc7a093a70dee1e6c1fd805902ee00ec1b48403003e01a419384e521f201dc1279612803f00dc00f403b855214e401b93a71e821bdc025871125ea036a01bc2a9006e024a00fc53905523d04aa093890dee007c072800100961c3c01d4027804e02a405794fd19de002404582a8815f20bc34387930faa01ea013c02701531e4c3468093021a1ba2053c6a30155028ea9e9572813b0004385800e812f024c0424095a89a001a045c82f015100ce34580090065) (q (ReplayFast.packedGroup 1 0xa000c0270002005c001800900b200f4284851301260a42001c0450016000c0008017004e00f40e48005000e01f405d4007803200a2002c0030002) (ReplayFast.packedGroup 0 0x10f36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37560 : (runProg 6 (evenMask 217) (s37560,get4 s37560 0) p37560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h86 h88 h90 h94 h100 h102 h108 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3248 127),(R Z6797 u88 88),(R u1 Z3 1)⟩,⟨(R Z721 u94 94),Z4224,(R Z7494 u88 88),(R Z721 u94 94)⟩,⟨Z1471,Z5137,Z1471,Z1471⟩,⟨Z2355,Z6072,Z2355,Z2355⟩⟩,⟨⟨(R u36 Z160 36),Z3496,Z6939,(R u36 Z160 36)⟩,⟨Z925,Z4536,(R Z7689 u94 94),Z925⟩,⟨(R u36 Z1770 36),Z5446,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2550 49),Z6230,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z365,Z3719,(R Z7124 u94 94),Z365⟩,⟨(R u22 Z1088 22),Z4773,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2006,Z5691,Z2006,Z2006⟩,⟨(R u127 Z2852 127),Z6486,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4003,Z7270,(R u79 Z550 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z4929,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u108 Z2165 108),Z5954,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3095 u44 44) u52 52),Z6667,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3265 63),(R Z6829 u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z745 79),Z4338,(R Z7525 u88 88),(R u79 Z745 79)⟩,⟨(R u22 Z1514 22),(R Z5174 u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2381,Z6108,Z2381,Z2381⟩⟩,⟨⟨Z194,Z3572,Z6975,Z194⟩,⟨Z969,Z4624,(R Z7721 u94 94),Z969⟩,⟨Z1871,(R (R Z5477 u102 102) u112 112),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6318,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R Z402 u88 88),Z3764,Z7151,(R Z402 u88 88)⟩,⟨Z1153,Z4811,Z1153,Z1153⟩,⟨(R u36 Z2035 36),Z5738,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2932 49),Z6534,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 Z604 108),Z4062,(R Z7319 u88 88),(R u108 Z604 108)⟩,⟨Z1383,Z4980,Z1383,Z1383⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z6721,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,Z6855,(R u65 Z63 65)⟩,⟨(R u15 Z762 15),Z4440,(R Z7551 u88 88),(R u15 Z762 15)⟩,⟨Z1623,(R Z5238 u102 102),Z1623,Z1623⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6140,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z244,Z3618,Z7009,Z244⟩,⟨(R u116 Z1005 116),Z4688,Z7764,(R u116 Z1005 116)⟩,⟨Z1927,Z5508,Z1927,Z1927⟩,⟨(R u49 Z2701 49),(R Z6374 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,Z7195,(R u65 Z447 65)⟩,⟨(R u22 Z1193 22),Z4853,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2105,(R (R Z5807 u102 102) u112 112),Z2105,Z2105⟩,⟨(R Z2989 u26 26),Z6566,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),Z4116,(R Z7402 u88 88),(R u79 Z645 79)⟩,⟨Z1414,(R Z5027 u102 102),Z1414,Z1414⟩,⟨(R u108 Z2278 108),Z6007,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3188,Z6744,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,Z6902,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4492,(R Z7642 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5281 u102 102) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z6195,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z300,Z3680,(R Z7071 u94 94),Z300⟩,⟨(R Z1070 u86 86),(R Z4742 u102 102),Z7813,(R Z1070 u86 86)⟩,⟨Z1943,Z5636,Z1943,Z1943⟩,⟨(R u22 Z2773 22),Z6416,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z496,Z3902,Z7231,Z496⟩,⟨Z1274,(R Z4890 u112 112),Z1274,Z1274⟩,⟨Z2136,(R Z5865 u112 112),Z2136,Z2136⟩,⟨(R u63 Z3025 63),Z6600,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,Z4168,(R Z7440 u94 94),Z690⟩,⟨(R u90 Z1434 90),Z5090,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2329,Z6036,Z2329,Z2329⟩,⟨Z3224,Z6769,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3252 127),(R Z6802 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z727 15),(R Z4240 u112 112),(R Z7505 u88 88),(R u15 Z727 15)⟩,⟨Z1493,Z5143,Z1493,Z1493⟩,⟨Z2359,Z6080,Z2359,Z2359⟩⟩,⟨⟨Z173,Z3510,(R Z6949 u88 88),Z173⟩,⟨Z937,Z4548,(R Z7696 u94 94),Z937⟩,⟨Z1808,Z5453,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6250 u94 94),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z375,Z3735,Z7130,Z375⟩,⟨(R u22 Z1092 22),Z4779,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2015,(R Z5703 u112 112),Z2015,Z2015⟩,⟨(R u120 (R u116 Z2896 116) 120),(R Z6494 u94 94),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4016 u102 102),Z7282,(R u79 Z557 79)⟩,⟨Z1349,Z4935,Z1349,Z1349⟩,⟨Z2172,Z5959,Z2172,Z2172⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6695,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3271 63),(R Z6833 u94 94),Z35⟩,⟨(R u79 Z749 79),Z4350,(R Z7532 u88 88),(R u79 Z749 79)⟩,⟨Z1553,(R Z5189 u112 112),Z1553,Z1553⟩,⟨(R (R Z2396 u102 102) u112 112),Z6120,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3585,(R Z6984 u94 94),(R u1 Z207 1)⟩,⟨Z973,(R Z4636 u112 112),Z7735,Z973⟩,⟨Z1892,Z5483,Z1892,Z1892⟩,⟨(R u113 Z2633 113),Z6342,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z406,Z3774,Z7173,Z406⟩,⟨Z1168,Z4831,Z1168,Z1168⟩,⟨(R u36 Z2043 36),Z5746,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2947 113),Z6540,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z609 108),Z4076,Z7336,(R u108 Z609 108)⟩,⟨Z1392,Z4990,Z1392,Z1392⟩,⟨(R Z2212 u44 44),(R Z5987 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z6727,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,Z6867,(R u65 Z67 65)⟩,⟨(R u15 Z766 15),(R Z4456 u112 112),(R Z7562 u88 88),(R u15 Z766 15)⟩,⟨Z1631,Z5246,Z1631,Z1631⟩,⟨Z2478,Z6155,Z2478,Z2478⟩⟩,⟨⟨Z262,Z3633,Z7015,Z262⟩,⟨(R u116 Z1012 116),Z4704,Z7770,(R u116 Z1012 116)⟩,⟨Z1931,(R Z5599 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2727 113),(R Z6380 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z455,Z3873,(R (R Z7204 u88 88) u94 94),Z455⟩,⟨Z1235,Z4858,Z1235,Z1235⟩,⟨Z2112,(R Z5816 u102 102),Z2112,Z2112⟩,⟨(R u90 Z2998 90),Z6572,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4124,(R Z7409 u88 88),(R u79 Z656 79)⟩,⟨(R u90 Z1422 90),(R Z5043 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6016,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3197,(R Z6750 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z6907,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4500 u112 112),Z7650,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1723 36),(R Z5294 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2534 113),Z6200,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3686,(R Z7085 u88 88),(R u15 Z320 15)⟩,⟨Z1075,Z4753,Z7839,Z1075⟩,⟨Z1948,(R Z5654 u102 102),Z1948,Z1948⟩,⟨(R (R Z2804 u86 86) u102 102),Z6434,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z501 90),Z3966,(R Z7240 u94 94),(R u90 Z501 90)⟩,⟨(R u90 Z1318 90),(R Z4900 u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2144,Z5883,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6615,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z695,Z4182,Z7451,Z695⟩,⟨Z1438,Z5095,Z1438,Z1438⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨(R Z3228 u94 94),Z6780,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3256 127),Z6816,(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4318,(R (R Z7513 u88 88) u94 94),(R u15 Z732 15)⟩,⟨(R Z1497 u94 94),(R Z5157 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2363,Z6095,Z2363,Z2363⟩⟩,⟨⟨Z181,Z3536,(R Z6953 u88 88),Z181⟩,⟨Z950,(R Z4596 u102 102),(R Z7705 u94 94),Z950⟩,⟨(R Z1814 u100 100),Z5458,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2574 113),Z6291,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z379,Z3746,Z7137,Z379⟩,⟨(R u22 Z1096 22),Z4800,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2025,(R Z5720 u102 102),Z2025,Z2025⟩,⟨(R u120 (R Z2909 u88 88) 120),(R Z6503 u94 94),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R Z587 u44 44),Z4032,(R Z7293 u88 88),(R Z587 u44 44)⟩,⟨Z1366,Z4955,Z1366,Z1366⟩,⟨(R u108 Z2176 108),Z5964,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u116 (R u108 Z3111 108) 116),Z6711,(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3294 127),Z6839,(R u1 Z39 1)⟩,⟨(R u79 Z753 79),Z4362,(R Z7539 u88 88),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5211,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6126 u94 94),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3593,(R Z6990 u94 94),(R u65 Z225 65)⟩,⟨Z981,Z4656,Z7742,Z981⟩,⟨Z1912,(R Z5490 u112 112),Z1912,Z1912⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6350 u88 88),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3842,Z7181,(R u1 Z423 1)⟩,⟨(R Z1179 u88 88),Z4838,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u120 Z2066 120),(R (R Z5792 u102 102) u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u113 Z2956 113),Z6548,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,(R Z4088 u102 102),Z7355,Z618⟩,⟨Z1400,(R Z5003 u102 102),Z1400,Z1400⟩,⟨(R u108 Z2219 108),Z5992,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),Z6732,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,Z6879,(R u65 Z71 65)⟩,⟨(R u79 Z786 79),Z4470,Z7590,(R u79 Z786 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5259 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z275,Z3641,Z7025,Z275⟩,⟨(R u22 Z1025 22),(R Z4718 u112 112),Z7783,(R u22 Z1025 22)⟩,⟨Z1935,(R Z5604 u112 112),Z1935,Z1935⟩,⟨(R u113 Z2738 113),(R Z6396 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3878,(R Z7208 u88 88),(R Z480 u26 26)⟩,⟨(R Z1259 u26 26),(R Z4871 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2122,(R Z5833 u112 112),Z2122,Z2122⟩,⟨(R u90 Z3007 90),Z6580,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4142,(R Z7423 u94 94),(R u79 Z660 79)⟩,⟨Z1426,Z5050,Z1426,Z1426⟩,⟨Z2295,Z6026,Z2295,Z2295⟩,⟨Z3203,Z6757,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z6911,Z141⟩,⟨(R u22 Z876 22),(R Z4518 u102 102),Z7654,(R u22 Z876 22)⟩,⟨Z1730,(R Z5308 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2538 113),Z6208,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3699,(R Z7093 u88 88),(R u79 Z335 79)⟩,⟨(R u22 Z1080 22),Z4760,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1983,Z5662,Z1983,Z1983⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6454,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z512,Z3980,(R Z7246 u94 94),Z512⟩,⟨(R u90 Z1328 90),Z4910,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2154,Z5903,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6628,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z706,Z4194,Z7466,Z706⟩,⟨Z1452,Z5116,Z1452,Z1452⟩,⟨Z2347,(R Z6059 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z6785,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3260 127),Z6822,(R u65 Z26 65)⟩,⟨(R u15 Z741 15),Z4326,(R (R Z7521 u88 88) u94 94),(R u15 Z741 15)⟩,⟨Z1504,(R Z5163 u102 102),Z1504,Z1504⟩,⟨Z2367,Z6100,Z2367,Z2367⟩⟩,⟨⟨(R Z190 u100 100),Z3553,Z6969,(R Z190 u100 100)⟩,⟨Z964,(R (R Z4608 u102 102) u112 112),(R Z7711 u94 94),Z964⟩,⟨(R u36 Z1822 36),Z5463,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2594,Z6302,Z2594,Z2594⟩⟩,⟨⟨Z392,Z3760,Z7144,Z392⟩,⟨Z1130,Z4805,Z1130,Z1130⟩,⟨Z2030,(R Z5728 u112 112),Z2030,Z2030⟩,⟨(R u49 Z2920 49),(R Z6519 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u108 Z595 108),Z4046,(R Z7308 u88 88),(R u108 Z595 108)⟩,⟨Z1375,(R Z4962 u112 112),Z1375,Z1375⟩,⟨Z2180,(R Z5974 u88 88),Z2180,Z2180⟩,⟨(R u116 Z3115 116),(R Z6717 u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,Z6846,(R u1 Z43 1)⟩,⟨Z758,Z4424,(R Z7545 u88 88),Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5218 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6134,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z6997,(R u65 Z233 65)⟩,⟨(R Z995 u52 52),Z4672,Z7752,(R Z995 u52 52)⟩,⟨(R Z1922 u102 102),(R Z5499 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2688 116),(R Z6363 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R Z7191 u94 94),(R u65 Z437 65)⟩,⟨(R u22 Z1185 22),Z4848,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2086,(R (R Z5798 u102 102) u112 112),Z2086,Z2086⟩,⟨Z2966,Z6556,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z631 15),Z4100,Z7394,(R u15 Z631 15)⟩,⟨Z1404,Z5011,Z1404,Z1404⟩,⟨Z2229,Z6000,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6738,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3420,(R Z6887 u88 88),(R u1 Z92 1)⟩,⟨(R u79 Z792 79),Z4482,(R Z7635 u94 94),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5264 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6182,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3665,(R Z7042 u94 94),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1032 22),Z4734,Z7801,(R u22 Z1032 22)⟩,⟨Z1939,(R (R Z5621 u102 102) u112 112),Z1939,Z1939⟩,⟨(R u113 Z2745 113),Z6402,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3882,(R Z7214 u88 88),(R Z485 u26 26)⟩,⟨(R u90 Z1265 90),(R Z4879 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2131,(R Z5853 u112 112),Z2131,Z2131⟩,⟨(R u90 Z3011 90),Z6594,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z677,(R Z4154 u102 102),(R Z7434 u94 94),Z677⟩,⟨Z1430,Z5062,Z1430,Z1430⟩,⟨Z2319,Z6031,Z2319,Z2319⟩,⟨Z3214,(R Z6765 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3488,(R Z6921 u94 94),(R u36 Z154 36)⟩,⟨(R u90 Z905 90),Z4528,Z7674,(R u90 Z905 90)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5439 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2546 49),Z6220,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3706,Z7117,(R u79 Z344 79)⟩,⟨(R u22 Z1084 22),Z4767,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1999,(R Z5679 u102 102),Z1999,Z1999⟩,⟨(R u127 Z2846 127),Z6466,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3992,Z7255,(R u79 Z539 79)⟩,⟨(R (R u90 Z1335 90) u94 94),Z4924,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R Z2158 u44 44),Z5931,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3068,Z6652,Z3068,Z3068⟩⟩,⟨⟨Z715,Z4208,(R Z7489 u88 88),Z715⟩,⟨Z1465,(R Z5129 u102 102),Z1465,Z1465⟩,⟨Z2351,Z6066,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z6793 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3249 127),(R Z6798 u88 88),(R u1 Z4 1)⟩,⟨(R Z722 u94 94),Z4228,(R (R Z7501 u88 88) u94 94),(R Z722 u94 94)⟩,⟨Z1490,(R Z5139 u102 102),Z1490,Z1490⟩,⟨Z2356,Z6076,Z2356,Z2356⟩⟩,⟨⟨(R u36 Z161 36),Z3498,Z6944,(R u36 Z161 36)⟩,⟨Z926,(R Z4538 u112 112),(R Z7690 u94 94),Z926⟩,⟨(R u36 Z1771 36),Z5447,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2551 49),Z6231,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z366,Z3721,(R Z7126 u94 94),Z366⟩,⟨(R u22 Z1089 22),(R Z4775 u102 102),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2007,Z5692,Z2007,Z2007⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6490,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4004,Z7276,(R u79 Z551 79)⟩,⟨(R (R u90 Z1340 90) u94 94),Z4930,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u108 Z2166 108),Z5955,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3096 u44 44) u52 52),Z6670,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3267 63),(R Z6830 u94 94),(R u65 Z31 65)⟩,⟨(R u79 Z746 79),Z4340,(R Z7527 u88 88),(R u79 Z746 79)⟩,⟨(R u22 Z1515 22),(R Z5179 u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2384,Z6110,Z2384,Z2384⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z6980,(R u1 Z195 1)⟩,⟨Z970,Z4628,(R Z7728 u94 94),Z970⟩,⟨Z1873,(R Z5479 u102 102),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6322,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z403 u88 88),Z3765,Z7156,(R Z403 u88 88)⟩,⟨Z1154,Z4812,Z1154,Z1154⟩,⟨(R u36 Z2037 36),(R Z5739 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2940 113),Z6535,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 Z606 108),Z4064,(R Z7332 u94 94),(R u108 Z606 108)⟩,⟨Z1388,(R Z4982 u102 102),Z1388,Z1388⟩,⟨Z2203,Z5984,Z2203,Z2203⟩,⟨(R u63 Z3127 63),Z6723,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,Z6856,(R u65 Z64 65)⟩,⟨(R u15 Z763 15),Z4444,(R Z7553 u88 88),(R u15 Z763 15)⟩,⟨Z1624,Z5240,Z1624,Z1624⟩,⟨(R Z2475 u44 44),Z6144,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z247,Z3619,Z7010,Z247⟩,⟨(R u116 Z1006 116),Z4692,Z7765,(R u116 Z1006 116)⟩,⟨Z1928,Z5587,Z1928,Z1928⟩,⟨(R u49 Z2706 49),(R Z6376 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3864,Z7198,(R u65 Z449 65)⟩,⟨(R u22 Z1194 22),Z4854,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2107,(R Z5810 u102 102),Z2107,Z2107⟩,⟨(R Z2990 u26 26),Z6567,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),Z4118,(R Z7403 u88 88),(R u79 Z646 79)⟩,⟨(R Z1415 u26 26),(R Z5028 u102 102),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u108 Z2284 108),Z6008,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3194,Z6746,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R Z6903 u88 88),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4494,Z7643,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5283 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z6196,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3682,Z7078,(R u15 Z308 15)⟩,⟨(R Z1071 u86 86),(R Z4747 u112 112),Z7814,(R Z1071 u86 86)⟩,⟨Z1944,(R Z5639 u112 112),Z1944,Z1944⟩,⟨(R Z2774 u56 56),Z6424,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u90 Z497 90),Z3906,Z7236,(R u90 Z497 90)⟩,⟨Z1287,(R Z4894 u112 112),Z1287,Z1287⟩,⟨Z2141,(R Z5871 u112 112),Z2141,Z2141⟩,⟨(R u63 Z3036 63),Z6604,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z691,Z4172,(R Z7442 u94 94),Z691⟩,⟨(R u90 Z1435 90),Z5091,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2330,Z6042,Z2330,Z2330⟩,⟨(R Z3225 u94 94),Z6772,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3253 127),(R Z6804 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z728 15),Z4248,(R Z7508 u88 88),(R u15 Z728 15)⟩,⟨(R Z1494 u94 94),(R Z5144 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2360,Z6086,Z2360,Z2360⟩⟩,⟨⟨Z175,Z3527,(R Z6950 u88 88),Z175⟩,⟨Z940,Z4550,(R Z7698 u94 94),Z940⟩,⟨Z1809,(R Z5455 u102 102),Z1809,Z1809⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6268,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z376,Z3738,Z7131,Z376⟩,⟨(R u22 Z1093 22),(R Z4780 u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2016,(R Z5704 u112 112),Z2016,Z2016⟩,⟨(R u120 (R u116 Z2897 116) 120),(R Z6495 u94 94),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨Z565,Z4020,Z7288,Z565⟩,⟨Z1355,Z4936,Z1355,Z1355⟩,⟨(R u108 Z2173 108),Z5960,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u116 Z3106 116),Z6698,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3274 63),(R Z6835 u94 94),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),Z4352,(R Z7533 u88 88),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5192,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2397 u112 112),Z6122,(R Z2397 u112 112),(R Z2397 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),Z3586,(R Z6985 u94 94),(R u1 Z213 1)⟩,⟨Z975,Z4644,Z7737,Z975⟩,⟨Z1894,(R Z5484 u112 112),Z1894,Z1894⟩,⟨(R u113 Z2634 113),Z6343,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3813,(R Z7174 u88 88),(R u1 Z411 1)⟩,⟨Z1174,(R Z4834 u112 112),Z1174,Z1174⟩,⟨Z2045,(R Z5748 u112 112),Z2045,Z2045⟩,⟨(R u113 Z2952 113),Z6542,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 Z610 108),Z4078,(R Z7343 u94 94),(R u108 Z610 108)⟩,⟨Z1393,Z4991,Z1393,Z1393⟩,⟨(R Z2214 u44 44),(R Z5988 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z6729,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,Z6870,(R u65 Z68 65)⟩,⟨(R u15 Z767 15),Z4464,(R Z7563 u88 88),(R u15 Z767 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5247,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2479 u44 44),Z6162,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u22 Z263 22),Z3635,Z7018,(R u22 Z263 22)⟩,⟨(R u116 Z1016 116),Z4708,Z7774,(R u116 Z1016 116)⟩,⟨Z1932,Z5600,Z1932,Z1932⟩,⟨(R u113 Z2731 113),(R Z6388 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z459,Z3874,(R Z7205 u88 88),Z459⟩,⟨Z1247,(R Z4868 u102 102),Z1247,Z1247⟩,⟨Z2115,(R Z5819 u112 112),Z2115,Z2115⟩,⟨(R u90 Z3001 90),Z6574,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4130,(R Z7410 u88 88),(R u79 Z657 79)⟩,⟨(R u90 Z1423 90),Z5045,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6022,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3198,Z6752,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z6908,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4508,Z7651,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1724 36),Z5296,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2535 113),Z6202,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3690,(R Z7088 u88 88),(R u79 Z328 79)⟩,⟨(R u22 Z1077 22),Z4755,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1950,Z5656,Z1950,Z1950⟩,⟨Z2806,Z6447,Z2806,Z2806⟩⟩,⟨⟨(R u90 Z502 90),Z3974,(R Z7241 u94 94),(R u90 Z502 90)⟩,⟨(R u90 Z1322 90),Z4903,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2145,Z5887,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6623,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z696,Z4184,Z7454,Z696⟩,⟨Z1439,(R Z5098 u112 112),Z1439,Z1439⟩,⟨Z2343,Z6054,Z2343,Z2343⟩,⟨(R Z3229 u94 94),Z6781,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3257 127),(R Z6818 u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z734 15),Z4320,(R (R Z7515 u88 88) u94 94),(R u15 Z734 15)⟩,⟨Z1499,(R Z5158 u102 102),Z1499,Z1499⟩,⟨Z2364,Z6096,Z2364,Z2364⟩⟩,⟨⟨Z184,Z3538,(R Z6955 u88 88),Z184⟩,⟨Z951,(R Z4600 u102 102),(R Z7706 u94 94),Z951⟩,⟨(R Z1815 u100 100),Z5459,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),Z6292,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z380,Z3756,Z7138,Z380⟩,⟨(R u22 Z1100 22),Z4801,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2027,(R (R Z5721 u102 102) u112 112),Z2027,Z2027⟩,⟨Z2912,(R Z6507 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z588 u44 44),(R Z4034 u112 112),(R Z7296 u94 94),(R Z588 u44 44)⟩,⟨Z1367,(R Z4957 u102 102),Z1367,Z1367⟩,⟨(R u108 Z2177 108),Z5967,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u116 Z3112 116),Z6713,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R u120 Z3295 120) 127),Z6840,(R u1 Z40 1)⟩,⟨(R u79 Z754 79),Z4364,(R Z7540 u88 88),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5213 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,Z6130,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z226 65),Z3595,(R Z6991 u94 94),(R u65 Z226 65)⟩,⟨Z982,(R Z4658 u112 112),Z7744,Z982⟩,⟨(R Z1918 u102 102),Z5492,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z6354 u88 88),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3847,Z7186,(R u1 Z424 1)⟩,⟨(R Z1180 u88 88),Z4841,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5794 u102 102),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2958 113),Z6553,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z619 15),Z4092,Z7358,(R u15 Z619 15)⟩,⟨Z1401,Z5004,Z1401,Z1401⟩,⟨(R u108 Z2223 108),Z5994,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z6733,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z87,Z3412,Z6880,Z87⟩,⟨(R u79 Z787 79),Z4472,Z7595,(R u79 Z787 79)⟩,⟨(R Z1657 u88 88),Z5260,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2518 49),Z6174,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z284,Z3654,Z7032,Z284⟩,⟨(R u22 Z1026 22),(R Z4720 u112 112),Z7786,(R u22 Z1026 22)⟩,⟨Z1936,Z5606,Z1936,Z1936⟩,⟨(R u113 Z2739 113),(R Z6398 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3879,(R Z7209 u88 88),(R Z482 u26 26)⟩,⟨(R Z1260 u26 26),(R (R Z4872 u102 102) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2125,(R Z5834 u112 112),Z2125,Z2125⟩,⟨Z3008,Z6586,Z3008,Z3008⟩⟩,⟨⟨Z669,Z4144,Z7424,Z669⟩,⟨Z1427,(R Z5052 u112 112),Z1427,Z1427⟩,⟨Z2300,Z6027,Z2300,Z2300⟩,⟨Z3208,Z6760,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3464,Z6915,(R u36 Z148 36)⟩,⟨(R u22 Z877 22),(R Z4520 u102 102),Z7658,(R u22 Z877 22)⟩,⟨Z1737,Z5431,Z1737,Z1737⟩,⟨(R u113 Z2539 113),Z6210,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3701,(R Z7094 u88 88),(R u79 Z340 79)⟩,⟨(R u22 Z1081 22),Z4761,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1987,(R Z5672 u102 102),Z1987,Z1987⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6456,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3982,Z7249,(R u15 Z518 15)⟩,⟨(R u90 Z1329 90),(R Z4912 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2155,Z5907,Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6630,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z708,Z4196,Z7472,Z708⟩,⟨Z1453,(R Z5118 u102 102),Z1453,Z1453⟩,⟨Z2348,Z6062,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z6786,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3261 127),Z6823,(R u65 Z27 65)⟩,⟨(R u79 Z742 79),Z4328,(R Z7522 u88 88),(R u79 Z742 79)⟩,⟨(R u22 Z1508 22),(R Z5164 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2368,Z6102,Z2368,Z2368⟩⟩,⟨⟨(R Z191 u100 100),Z3559,(R Z6971 u94 94),(R Z191 u100 100)⟩,⟨Z965,(R Z4614 u102 102),(R Z7714 u94 94),Z965⟩,⟨(R u36 Z1825 36),(R Z5473 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2607 49),(R Z6306 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z394,Z3761,Z7146,Z394⟩,⟨Z1135,Z4806,Z1135,Z1135⟩,⟨(R u36 Z2031 36),Z5730,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2921 49),(R Z6520 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u108 Z600 108),Z4048,(R (R Z7309 u88 88) u94 94),(R u108 Z600 108)⟩,⟨Z1376,Z4964,Z1376,Z1376⟩,⟨Z2181,(R Z5975 u88 88),Z2181,Z2181⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6718,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,Z6847,(R u1 Z44 1)⟩,⟨(R u15 Z759 15),Z4426,(R Z7546 u88 88),(R u15 Z759 15)⟩,⟨Z1606,Z5220,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,Z6999,(R u65 Z237 65)⟩,⟨Z999,Z4676,Z7753,Z999⟩,⟨Z1923,Z5501,Z1923,Z1923⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z6364 u88 88),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,Z7192,(R u65 Z440 65)⟩,⟨Z1187,(R Z4850 u102 102),Z1187,Z1187⟩,⟨Z2095,(R Z5800 u102 102),Z2095,Z2095⟩,⟨Z2976,Z6562,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z632 15),Z4104,(R Z7399 u88 88),(R u15 Z632 15)⟩,⟨Z1411,(R Z5021 u102 102),Z1411,Z1411⟩,⟨Z2241,Z6002,Z2241,Z2241⟩,⟨Z3175,Z6739,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,(R Z6890 u94 94),(R u1 Z104 1)⟩,⟨(R Z810 u112 112),Z4484,(R Z7636 u94 94),(R Z810 u112 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5266,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z6186,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3671,Z7051,(R (R Z297 u86 86) u102 102)⟩,⟨Z1063,Z4736,Z7804,Z1063⟩,⟨Z1940,(R Z5623 u102 102),Z1940,Z1940⟩,⟨Z2750,(R Z6406 u94 94),Z2750,Z2750⟩⟩,⟨⟨Z486,Z3883,(R Z7227 u94 94),Z486⟩,⟨(R u90 Z1267 90),Z4882,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2133,(R Z5858 u112 112),Z2133,Z2133⟩,⟨Z3012,Z6595,Z3012,Z3012⟩⟩,⟨⟨Z683,(R Z4156 u102 102),(R Z7435 u94 94),Z683⟩,⟨(R u90 Z1431 90),(R Z5064 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2321,Z6032,Z2321,Z2321⟩,⟨Z3215,Z6766,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3491,(R Z6932 u88 88),(R u36 Z156 36)⟩,⟨(R Z913 u86 86),Z4530,Z7677,(R Z913 u86 86)⟩,⟨(R Z1762 u100 100),Z5441,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2547 49),Z6226,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3710,(R Z7119 u94 94),(R u79 Z346 79)⟩,⟨(R u22 Z1085 22),Z4769,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2001,(R Z5683 u112 112),Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6468,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4000,Z7256,(R u79 Z543 79)⟩,⟨(R (R u90 Z1336 90) u94 94),Z4925,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R Z2162 u44 44),Z5939,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3071,Z6658,Z3071,Z3071⟩⟩,⟨⟨(R Z718 u94 94),Z4210,(R (R Z7490 u88 88) u94 94),(R Z718 u94 94)⟩,⟨Z1468,Z5131,Z1468,Z1468⟩,⟨Z2352,Z6067,Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z6794 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3250 127),(R Z6799 u88 88),(R u1 Z5 1)⟩,⟨(R Z723 u94 94),Z4232,(R Z7502 u88 88),(R Z723 u94 94)⟩,⟨Z1491,Z5140,Z1491,Z1491⟩,⟨Z2357,Z6078,Z2357,Z2357⟩⟩,⟨⟨Z162,Z3500,(R Z6947 u88 88),Z162⟩,⟨Z934,(R Z4540 u112 112),(R Z7693 u94 94),Z934⟩,⟨(R u36 Z1772 36),(R Z5450 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6234,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z370,Z3722,Z7128,Z370⟩,⟨(R u22 Z1090 22),Z4776,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2009,(R Z5694 u112 112),Z2009,Z2009⟩,⟨(R u120 Z2888 120),Z6491,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u79 Z555 79),Z4006,Z7279,(R u79 Z555 79)⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨Z2168,Z5956,Z2168,Z2168⟩,⟨(R (R Z3097 u44 44) u52 52),Z6671,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3268 63),(R Z6831 u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),Z4344,(R Z7529 u88 88),(R u79 Z747 79)⟩,⟨Z1516,(R Z5183 u112 112),Z1516,Z1516⟩,⟨Z2393,(R Z6114 u88 88),Z2393,Z2393⟩⟩,⟨⟨(R u1 Z200 1),Z3578,(R Z6982 u94 94),(R u1 Z200 1)⟩,⟨Z971,Z4632,(R Z7732 u94 94),Z971⟩,⟨Z1880,(R Z5480 u102 102),Z1880,Z1880⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6326,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R Z404 u88 88),Z3771,Z7159,(R Z404 u88 88)⟩,⟨Z1155,Z4826,Z1155,Z1155⟩,⟨Z2039,(R Z5743 u112 112),Z2039,Z2039⟩,⟨(R u113 Z2943 113),Z6536,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u108 Z607 108),Z4070,Z7333,(R u108 Z607 108)⟩,⟨Z1389,(R Z4987 u112 112),Z1389,Z1389⟩,⟨Z2204,(R Z5985 u94 94),Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6724,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z6859,(R u65 Z65 65)⟩,⟨(R u15 Z764 15),Z4448,(R Z7555 u88 88),(R u15 Z764 15)⟩,⟨Z1629,(R Z5243 u112 112),Z1629,Z1629⟩,⟨(R Z2476 u44 44),Z6147,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u22 Z257 22),Z3620,Z7012,(R u22 Z257 22)⟩,⟨Z1010,(R Z4694 u112 112),Z7768,Z1010⟩,⟨Z1929,(R Z5589 u102 102),Z1929,Z1929⟩,⟨(R u49 Z2707 49),(R Z6378 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,Z7200,(R u65 Z450 65)⟩,⟨(R u22 Z1196 22),(R Z4855 u112 112),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2108,(R (R Z5812 u102 102) u112 112),Z2108,Z2108⟩,⟨(R u90 Z2995 90),Z6568,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4120,(R Z7404 u88 88),(R u79 Z647 79)⟩,⟨(R Z1420 u26 26),(R Z5032 u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6014,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3195,Z6748,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,Z6905,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4496,Z7646,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5284 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z6198,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3683,Z7080,(R u15 Z309 15)⟩,⟨(R Z1072 u86 86),Z4749,Z7817,(R Z1072 u86 86)⟩,⟨Z1945,(R Z5643 u112 112),Z1945,Z1945⟩,⟨(R u120 Z2781 120),Z6426,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z498,Z3915,(R Z7238 u94 94),Z498⟩,⟨(R u90 Z1316 90),Z4897,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2142,Z5875,Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z6606,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z693,(R Z4174 u112 112),Z7446,Z693⟩,⟨(R u90 Z1436 90),(R Z5093 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2338,(R Z6046 u88 88),Z2338,Z2338⟩,⟨(R Z3226 u94 94),Z6778,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3254 127),(R Z6805 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z730 15),Z4250,(R Z7510 u88 88),(R u15 Z730 15)⟩,⟨(R Z1495 u94 94),Z5146,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2361,Z6087,Z2361,Z2361⟩⟩,⟨⟨Z178,Z3528,(R Z6951 u88 88),Z178⟩,⟨Z941,Z4552,(R Z7703 u94 94),Z941⟩,⟨(R Z1812 u100 100),Z5456,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2572 113),Z6286,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z377,Z3739,Z7133,Z377⟩,⟨(R u22 Z1094 22),Z4782,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2019,(R Z5717 u102 102),Z2019,Z2019⟩,⟨(R u120 Z2899 120),(R Z6496 u94 94),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z576,Z4024,Z7289,Z576⟩,⟨Z1363,Z4953,Z1363,Z1363⟩,⟨(R u108 Z2174 108),Z5962,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u116 Z3108 116),Z6699,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3291 127),(R Z6837 u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R Z4354 u112 112),(R Z7537 u88 88),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5209,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6124,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨Z218,Z3589,(R Z6986 u94 94),Z218⟩,⟨Z976,Z4648,Z7740,Z976⟩,⟨Z1896,Z5486,Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z6346,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,Z7176,(R u1 Z414 1)⟩,⟨(R Z1176 u88 88),Z4836,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2048 36),(R Z5749 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2953 113),Z6544,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z611 108),Z4080,(R Z7344 u94 94),(R u108 Z611 108)⟩,⟨Z1394,(R Z4993 u102 102),Z1394,Z1394⟩,⟨(R u108 Z2217 108),Z5990,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),Z6730,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3394,Z6872,(R u65 Z69 65)⟩,⟨(R u15 Z768 15),Z4466,(R Z7566 u88 88),(R u15 Z768 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5251,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2511 49),Z6163,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z265,Z3637,Z7020,Z265⟩,⟨(R Z1017 u88 88),(R Z4714 u112 112),Z7775,(R Z1017 u88 88)⟩,⟨Z1933,Z5601,Z1933,Z1933⟩,⟨(R u113 Z2732 113),(R Z6394 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z460,Z3875,(R Z7206 u88 88),Z460⟩,⟨Z1248,(R Z4869 u102 102),Z1248,Z1248⟩,⟨Z2116,(R Z5824 u112 112),Z2116,Z2116⟩,⟨(R u90 Z3004 90),Z6578,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4132,(R Z7412 u94 94),(R u79 Z658 79)⟩,⟨(R u90 Z1424 90),(R Z5047 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6023,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3200,(R Z6753 u94 94),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z6909,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4510,Z7652,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1727 36),(R Z5299 u112 112),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2536 113),Z6203,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3691,(R Z7089 u88 88),(R u79 Z331 79)⟩,⟨(R u22 Z1078 22),Z4757,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1977,(R Z5659 u112 112),Z1977,Z1977⟩,⟨(R u63 Z2821 63),Z6448,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u90 Z504 90),Z3976,(R Z7242 u94 94),(R u90 Z504 90)⟩,⟨(R u90 Z1323 90),Z4906,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2146,Z5895,Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z6624,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z697,Z4186,Z7459,Z697⟩,⟨Z1445,Z5100,Z1445,Z1445⟩,⟨Z2344,(R Z6057 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3233 63),(R Z6782 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3258 127),Z6819,(R u65 Z24 65)⟩,⟨(R u15 Z735 15),Z4322,(R (R Z7518 u88 88) u94 94),(R u15 Z735 15)⟩,⟨(R u22 Z1502 22),(R Z5160 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2365,Z6098,Z2365,Z2365⟩⟩,⟨⟨Z188,Z3539,(R Z6957 u88 88),Z188⟩,⟨Z952,(R Z4604 u102 102),(R Z7708 u94 94),Z952⟩,⟨Z1817,(R Z5460 u112 112),Z1817,Z1817⟩,⟨(R u113 Z2576 113),(R Z6294 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z383,Z3758,Z7139,Z383⟩,⟨(R u22 Z1101 22),Z4802,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2028,(R Z5723 u102 102),Z2028,Z2028⟩,⟨(R u49 Z2914 49),(R Z6510 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4036 u112 112),Z7305,(R Z590 u44 44)⟩,⟨Z1369,Z4958,Z1369,Z1369⟩,⟨(R u108 Z2178 108),Z5970,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3113 108),Z6714,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3297 127),Z6842,(R u1 Z41 1)⟩,⟨(R u79 Z755 79),Z4366,(R Z7542 u88 88),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5214,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6131,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,Z6993,(R u65 Z227 65)⟩,⟨Z984,(R Z4660 u112 112),Z7746,Z984⟩,⟨(R Z1919 u102 102),Z5493,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2684 116) 120),(R (R Z6358 u88 88) u94 94),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R u1 Z426 1),Z3848,(R Z7188 u88 88),(R u1 Z426 1)⟩,⟨(R u22 Z1183 22),(R Z4845 u112 112),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2083,(R Z5795 u102 102),Z2083,Z2083⟩,⟨Z2961,Z6554,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z621 15),Z4096,Z7366,(R u15 Z621 15)⟩,⟨Z1402,(R Z5008 u112 112),Z1402,Z1402⟩,⟨(R u108 Z2224 108),Z5995,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R Z6734 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z6883,Z88⟩,⟨(R u79 Z789 79),(R Z4478 u102 102),Z7629,(R u79 Z789 79)⟩,⟨Z1659,Z5261,Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R Z6178 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3656,Z7036,(R Z294 u86 86)⟩,⟨(R u22 Z1027 22),Z4730,Z7793,(R u22 Z1027 22)⟩,⟨Z1937,Z5607,Z1937,Z1937⟩,⟨(R u113 Z2743 113),(R Z6399 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3880,(R Z7211 u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1262 90),(R Z4874 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2128,(R Z5839 u112 112),Z2128,Z2128⟩,⟨(R u90 Z3009 90),Z6587,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z671,Z4146,Z7427,Z671⟩,⟨Z1428,Z5056,Z1428,Z1428⟩,⟨Z2312,Z6028,Z2312,Z2312⟩,⟨Z3209,Z6762,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3465,Z6916,(R u36 Z150 36)⟩,⟨(R Z888 u26 26),Z4522,Z7659,(R Z888 u26 26)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5432,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),Z6211,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3703,Z7108,(R u79 Z341 79)⟩,⟨(R u22 Z1082 22),(R Z4764 u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1989,(R Z5673 u102 102),Z1989,Z1989⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6458,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3984,Z7251,(R u15 Z519 15)⟩,⟨(R u90 Z1330 90),Z4919,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2156,(R Z5911 u94 94),Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6632,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z710,Z4204,Z7484,Z710⟩,⟨Z1455,Z5125,Z1455,Z1455⟩,⟨Z2349,Z6063,Z2349,Z2349⟩,⟨(R u63 Z3238 63),Z6791,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3263 127),Z6827,(R u65 Z28 65)⟩,⟨(R u79 Z743 79),(R Z4334 u102 102),(R Z7523 u88 88),(R u79 Z743 79)⟩,⟨(R u22 Z1509 22),(R Z5168 u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2369,Z6103,Z2369,Z2369⟩⟩,⟨⟨(R Z192 u100 100),Z3560,Z6972,(R Z192 u100 100)⟩,⟨Z966,(R Z4616 u102 102),(R Z7716 u94 94),Z966⟩,⟨(R u36 Z1831 36),(R Z5474 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2610 49),(R Z6307 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z397,Z3762,Z7148,Z397⟩,⟨Z1141,Z4808,Z1141,Z1141⟩,⟨Z2032,Z5731,Z2032,Z2032⟩,⟨(R u49 Z2926 49),(R Z6526 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u108 Z601 108),Z4052,(R Z7310 u88 88),(R u108 Z601 108)⟩,⟨Z1381,Z4965,Z1381,Z1381⟩,⟨Z2182,(R Z5976 u88 88),Z2182,Z2182⟩,⟨Z3124,Z6719,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3323,Z6849,(R u1 Z45 1)⟩,⟨(R u15 Z760 15),Z4428,(R Z7548 u88 88),(R u15 Z760 15)⟩,⟨Z1617,Z5221,Z1617,Z1617⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3616,Z7002,(R u65 Z238 65)⟩,⟨(R u116 Z1000 116),(R Z4678 u112 112),Z7755,(R u116 Z1000 116)⟩,⟨Z1925,(R Z5504 u112 112),Z1925,Z1925⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6366 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,Z7193,(R u65 Z441 65)⟩,⟨Z1188,Z4851,Z1188,Z1188⟩,⟨Z2096,(R Z5801 u102 102),Z2096,Z2096⟩,⟨Z2977,Z6563,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z633 15),(R Z4108 u112 112),(R (R Z7400 u88 88) u94 94),(R u15 Z633 15)⟩,⟨Z1412,(R Z5024 u102 102),Z1412,Z1412⟩,⟨(R u108 Z2271 108),Z6004,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3177,Z6741,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,Z6899,(R u65 Z115 65)⟩,⟨Z811,Z4486,(R Z7637 u94 94),Z811⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5267,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6190 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3672,(R Z7054 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1064,Z4738,Z7806,Z1064⟩,⟨Z1941,(R Z5628 u112 112),Z1941,Z1941⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨(R u90 Z488 90),Z3884,Z7228,(R u90 Z488 90)⟩,⟨(R u90 Z1268 90),(R Z4885 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2134,(R Z5859 u112 112),Z2134,Z2134⟩,⟨Z3018,Z6596,Z3018,Z3018⟩⟩,⟨⟨Z688,Z4160,(R Z7436 u94 94),Z688⟩,⟨(R u90 Z1432 90),Z5072,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2326,Z6034,Z2326,Z2326⟩,⟨Z3217,Z6767,Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z158,Z3493,(R Z6935 u94 94),Z158⟩,⟨Z917,Z4532,Z7684,Z917⟩,⟨(R Z1763 u102 102),Z5443,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2548 49),Z6227,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z349,Z3716,(R Z7120 u94 94),Z349⟩,⟨(R u22 Z1086 22),Z4771,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2002,Z5685,Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6470,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4001,Z7263,(R u79 Z544 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z4926,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u108 Z2163 108),Z5947,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3092 u44 44) u52 52),Z6659,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z719,Z4212,(R Z7491 u88 88),Z719⟩,⟨Z1469,(R Z5134 u112 112),Z1469,Z1469⟩,⟨Z2353,Z6068,Z2353,Z2353⟩,⟨(R u63 Z3244 63),(R (R Z6795 u88 88) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3251 127),(R Z6800 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z726 15),Z4236,(R Z7503 u88 88),(R u15 Z726 15)⟩,⟨Z1492,Z5142,Z1492,Z1492⟩,⟨Z2358,Z6079,Z2358,Z2358⟩⟩,⟨⟨Z172,Z3506,(R (R Z6948 u88 88) u94 94),Z172⟩,⟨Z935,Z4546,(R Z7695 u94 94),Z935⟩,⟨(R u36 Z1773 36),Z5452,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6238 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z372,Z3733,Z7129,Z372⟩,⟨(R u22 Z1091 22),Z4777,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2010,(R Z5698 u112 112),Z2010,Z2010⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6492,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4008,Z7281,(R u79 Z556 79)⟩,⟨Z1343,(R Z4933 u112 112),Z1343,Z1343⟩,⟨Z2169,Z5958,Z2169,Z2169⟩,⟨(R u116 Z3099 116),Z6672,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3270 63),(R Z6832 u94 94),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),Z4348,(R Z7530 u88 88),(R u79 Z748 79)⟩,⟨(R u22 Z1520 22),(R Z5188 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6118,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3579,(R Z6983 u94 94),(R u1 Z201 1)⟩,⟨Z972,(R Z4634 u112 112),Z7733,Z972⟩,⟨Z1881,Z5481,Z1881,Z1881⟩,⟨(R u113 Z2632 113),Z6334,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3773,Z7169,(R Z405 u88 88)⟩,⟨Z1167,Z4827,Z1167,Z1167⟩,⟨(R u36 Z2041 36),Z5745,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2946 113),Z6539,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z608,Z4072,Z7334,Z608⟩,⟨Z1390,Z4989,Z1390,Z1390⟩,⟨(R Z2210 u44 44),(R Z5986 u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3140 63),Z6725,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3366,Z6861,(R u65 Z66 65)⟩,⟨(R u15 Z765 15),Z4452,(R Z7556 u88 88),(R u15 Z765 15)⟩,⟨Z1630,Z5245,Z1630,Z1630⟩,⟨(R Z2477 u44 44),Z6148,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u22 Z261 22),Z3632,Z7014,(R u22 Z261 22)⟩,⟨(R u116 Z1011 116),(R Z4696 u112 112),Z7769,(R u116 Z1011 116)⟩,⟨Z1930,Z5591,Z1930,Z1930⟩,⟨(R u49 Z2719 49),(R Z6379 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R Z7203 u88 88),(R u65 Z452 65)⟩,⟨Z1199,Z4857,Z1199,Z1199⟩,⟨Z2110,(R (R Z5813 u102 102) u112 112),Z2110,Z2110⟩,⟨Z2997,Z6571,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),Z4122,(R Z7407 u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1421 90),Z5034,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6015,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3196,Z6749,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,(R Z6906 u94 94),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4498 u112 112),Z7648,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1712,(R Z5288 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z6199,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3684,(R (R Z7084 u88 88) u94 94),(R u15 Z314 15)⟩,⟨(R Z1074 u86 86),Z4751,Z7819,(R Z1074 u86 86)⟩,⟨Z1946,(R Z5648 u112 112),Z1946,Z1946⟩,⟨(R u120 Z2790 120),Z6428,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u90 Z499 90),Z3922,(R Z7239 u94 94),(R u90 Z499 90)⟩,⟨(R u90 Z1317 90),(R Z4899 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2143,Z5879,Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6607,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z694,(R Z4176 u112 112),Z7449,Z694⟩,⟨Z1437,Z5094,Z1437,Z1437⟩,⟨Z2339,(R Z6048 u88 88),Z2339,Z2339⟩,⟨(R Z3227 u94 94),(R Z6779 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3255 127),(R Z6807 u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),Z4252,(R (R Z7512 u88 88) u94 94),(R u15 Z731 15)⟩,⟨(R Z1496 u94 94),Z5147,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2362,Z6094,Z2362,Z2362⟩⟩,⟨⟨Z179,Z3531,(R Z6952 u88 88),Z179⟩,⟨Z948,(R Z4592 u102 102),(R Z7704 u94 94),Z948⟩,⟨(R Z1813 u100 100),Z5457,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2573 113),Z6287,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z378,Z3741,Z7135,Z378⟩,⟨(R u22 Z1095 22),Z4783,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2024,(R Z5718 u102 102),Z2024,Z2024⟩,⟨(R u120 (R u116 Z2902 116) 120),(R Z6499 u94 94),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨Z579,Z4028,Z7292,Z579⟩,⟨Z1364,Z4954,Z1364,Z1364⟩,⟨(R u108 Z2175 108),Z5963,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3109 108),Z6710,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u120 Z3292 120) 127),(R Z6838 u94 94),(R u1 Z38 1)⟩,⟨(R u79 Z752 79),(R Z4356 u112 112),(R Z7538 u88 88),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5210,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u102 102),(R Z6125 u94 94),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R Z6988 u94 94),(R u65 Z221 65)⟩,⟨Z978,Z4652,Z7741,Z978⟩,⟨Z1911,Z5487,Z1911,Z1911⟩,⟨(R u113 Z2636 113),Z6347,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R Z7177 u94 94),(R u1 Z415 1)⟩,⟨(R Z1177 u88 88),Z4837,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2054 u56 56),Z5752,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u113 Z2955 113),Z6547,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z612,(R Z4086 u102 102),(R Z7351 u94 94),Z612⟩,⟨Z1399,Z5000,Z1399,Z1399⟩,⟨(R u108 Z2218 108),Z5991,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),Z6731,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z6873,(R u65 Z70 65)⟩,⟨(R u79 Z785 79),Z4468,(R Z7567 u94 94),(R u79 Z785 79)⟩,⟨(R Z1655 u94 94),Z5256,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2512 49),Z6167,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3639,Z7023,(R u22 Z267 22)⟩,⟨Z1023,(R Z4716 u112 112),Z7780,Z1023⟩,⟨Z1934,Z5603,Z1934,Z1934⟩,⟨(R u113 Z2733 113),(R Z6395 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z472,Z3876,(R Z7207 u88 88),Z472⟩,⟨(R Z1257 u26 26),(R Z4870 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2121,(R Z5828 u112 112),Z2121,Z2121⟩,⟨(R u90 Z3006 90),Z6579,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z659 79),Z4140,Z7421,(R u79 Z659 79)⟩,⟨Z1425,Z5049,Z1425,Z1425⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6024,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3201,Z6756,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z6910,Z139⟩,⟨Z864,Z4512,Z7653,Z864⟩,⟨Z1729,(R Z5303 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2537 113),Z6206,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3697,(R Z7091 u88 88),(R u79 Z334 79)⟩,⟨(R u22 Z1079 22),(R Z4759 u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1978,Z5661,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R Z6450 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z507,Z3978,(R Z7244 u94 94),Z507⟩,⟨(R u90 Z1324 90),Z4908,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2153,(R Z5899 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z6627,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z702,Z4188,Z7461,Z702⟩,⟨Z1447,Z5101,Z1447,Z1447⟩,⟨Z2345,(R Z6058 u94 94),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z6783,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3259 127),Z6820,(R u65 Z25 65)⟩,⟨(R u15 Z737 15),Z4324,(R (R Z7520 u88 88) u94 94),(R u15 Z737 15)⟩,⟨Z1503,(R (R Z5161 u102 102) u112 112),Z1503,Z1503⟩,⟨Z2366,Z6099,Z2366,Z2366⟩⟩,⟨⟨(R Z189 u100 100),Z3540,(R Z6958 u88 88),(R Z189 u100 100)⟩,⟨Z960,(R (R Z4606 u102 102) u112 112),(R Z7710 u94 94),Z960⟩,⟨(R u36 Z1819 36),Z5462,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2577 113),Z6298,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z390,Z3759,Z7143,Z390⟩,⟨Z1129,(R Z4804 u102 102),Z1129,Z1129⟩,⟨Z2029,(R Z5724 u102 102),Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R Z6518 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z593,Z4044,(R Z7307 u88 88),Z593⟩,⟨Z1370,Z4959,Z1370,Z1370⟩,⟨Z2179,Z5971,Z2179,Z2179⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6716,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u120 Z3299 120) 127),Z6844,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z4368,(R Z7544 u88 88),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5215,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6132,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z6994,(R u65 Z232 65)⟩,⟨Z987,Z4668,Z7747,Z987⟩,⟨(R Z1920 u102 102),Z5494,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2686 116) 120),(R Z6362 u88 88),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3849,Z7190,(R u65 Z434 65)⟩,⟨(R u22 Z1184 22),Z4847,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2084,(R Z5797 u102 102),Z2084,Z2084⟩,⟨Z2965,Z6555,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z622 15),Z4098,Z7375,(R u15 Z622 15)⟩,⟨Z1403,Z5010,Z1403,Z1403⟩,⟨(R u108 Z2225 108),Z5996,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3165 127),(R Z6737 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,Z6884,(R u1 Z91 1)⟩,⟨(R u79 Z790 79),(R Z4480 u102 102),(R Z7633 u94 94),(R u79 Z790 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6180 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3661,(R Z7039 u88 88),(R Z295 u102 102)⟩,⟨(R u22 Z1031 22),Z4732,Z7799,(R u22 Z1031 22)⟩,⟨Z1938,(R Z5618 u102 102),Z1938,Z1938⟩,⟨(R u113 Z2744 113),(R Z6400 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3881,(R Z7213 u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1264 90),(R Z4875 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2130,(R Z5843 u112 112),Z2130,Z2130⟩,⟨(R u90 Z3010 90),Z6588,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z676,Z4148,Z7432,Z676⟩,⟨Z1429,Z5058,Z1429,Z1429⟩,⟨Z2318,Z6030,Z2318,Z2318⟩,⟨Z3211,Z6763,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3467,Z6917,(R u36 Z151 36)⟩,⟨(R u90 Z904 90),Z4524,Z7671,(R u90 Z904 90)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5436,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2541,Z6218,Z2541,Z2541⟩⟩,⟨⟨(R u79 Z343 79),Z3704,Z7112,(R u79 Z343 79)⟩,⟨(R u22 Z1083 22),Z4766,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1990,(R (R Z5676 u102 102) u112 112),Z1990,Z1990⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6460,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3990,Z7253,(R u15 Z531 15)⟩,⟨(R u90 Z1334 90),Z4922,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2157 u44 44),Z5915,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3063 127),Z6650,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z712,Z4206,Z7485,Z712⟩,⟨Z1464,Z5127,Z1464,Z1464⟩,⟨Z2350,Z6064,Z2350,Z2350⟩,⟨(R u63 Z3239 63),Z6792,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3264,Z6828,(R u65 Z29 65)⟩,⟨(R u79 Z744 79),(R Z4336 u102 102),(R Z7524 u88 88),(R u79 Z744 79)⟩,⟨Z1510,Z5173,Z1510,Z1510⟩,⟨Z2380,Z6104,Z2380,Z2380⟩⟩,⟨⟨(R Z193 u100 100),Z3561,Z6973,(R Z193 u100 100)⟩,⟨Z967,(R Z4620 u102 102),(R Z7719 u94 94),Z967⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5476 u102 102),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6310,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R Z400 u88 88),Z3763,Z7150,(R Z400 u88 88)⟩,⟨Z1150,(R Z4809 u112 112),Z1150,Z1150⟩,⟨Z2034,Z5736,Z2034,Z2034⟩,⟨(R u49 Z2930 49),(R Z6530 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z602,Z4056,(R Z7313 u88 88),Z602⟩,⟨Z1382,Z4979,Z1382,Z1382⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨(R u63 Z3125 63),(R Z6720 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3324,Z6850,(R u65 Z62 65)⟩,⟨(R u15 Z761 15),(R Z4436 u102 102),(R Z7550 u88 88),(R u15 Z761 15)⟩,⟨Z1618,Z5236,Z1618,Z1618⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6139,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3617,Z7007,(R u65 Z239 65)⟩,⟨Z1004,(R Z4680 u112 112),Z7758,Z1004⟩,⟨Z1926,(R Z5505 u112 112),Z1926,Z1926⟩,⟨Z2700,(R Z6368 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7194,(R u65 Z446 65)⟩,⟨Z1190,Z4852,Z1190,Z1190⟩,⟨Z2104,(R (R Z5803 u102 102) u112 112),Z2104,Z2104⟩,⟨Z2986,Z6564,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z634 15),Z4114,(R Z7401 u88 88),(R u15 Z634 15)⟩,⟨Z1413,(R (R Z5025 u102 102) u112 112),Z1413,Z1413⟩,⟨(R u108 Z2272 108),Z6006,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3182,Z6742,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,Z6901,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4488,(R Z7641 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5278 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z6194,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3675,(R Z7068 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1069,Z4740,Z7807,Z1069⟩,⟨Z1942,Z5630,Z1942,Z1942⟩,⟨Z2761,Z6412,Z2761,Z2761⟩⟩,⟨⟨(R u90 Z491 90),Z3885,Z7229,(R u90 Z491 90)⟩,⟨Z1273,Z4888,Z1273,Z1273⟩,⟨Z2135,(R Z5864 u112 112),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6599,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,Z4164,(R Z7437 u94 94),Z689⟩,⟨(R u90 Z1433 90),Z5089,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2327,Z6035,Z2327,Z2327⟩,⟨Z3220,(R Z6768 u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3495,Z6936,(R u36 Z159 36)⟩,⟨Z922,Z4534,(R Z7688 u94 94),Z922⟩,⟨Z1765,(R Z5445 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6228,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z353,Z3718,(R Z7122 u94 94),Z353⟩,⟨(R u22 Z1087 22),Z4772,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2004,(R Z5689 u112 112),Z2004,Z2004⟩,⟨(R u127 Z2850 127),Z6478,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4002,Z7268,(R u79 Z545 79)⟩,⟨(R u90 Z1338 90),(R Z4928 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 Z2164 108),Z5951,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3094 u44 44),Z6666,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4220 u102 102),(R Z7492 u88 88),(R Z720 u94 94)⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨Z2354,Z6071,Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R Z6796 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37560 ok37560)

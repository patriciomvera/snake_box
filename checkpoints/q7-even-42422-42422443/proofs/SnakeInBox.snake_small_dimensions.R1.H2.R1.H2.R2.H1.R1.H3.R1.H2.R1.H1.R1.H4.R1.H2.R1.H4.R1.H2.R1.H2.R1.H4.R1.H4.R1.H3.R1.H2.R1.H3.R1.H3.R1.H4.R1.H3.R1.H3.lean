import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s22254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810731500105793560) (lf 57349) (lf 57349)) (node (lf 61026049810471) (lf 860280996711710732) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038389123694614) (lf 8707709960891962720276) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 68727329235005)) (node (node (lf 15944059559941) (lf 9297996768450533867548) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968418967) (lf 115461539381286) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766813) (lf 129749620293670) (lf 139103053766813) (lf 139103053766813)) (lf 3178773)) (node (node (lf 14429659287) (lf 9298167918430513791028) (lf 14429659287) (lf 14429659287)) (node (lf 1564855) (lf 909835982755938374) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 1098999263142838328) (lf 7986798631) (lf 7986798631)) (lf 3359067)) (node (node (lf 221199) (lf 1135026961187029056) (lf 221199) (lf 221199)) (node (lf 893003) (lf 909804095509299212) (lf 893003) (lf 893003)) (lf 13724918087124272316468) (lf 85766202163216))) (node (node (node (lf 7158066364012550996100) (lf 837753097870065688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 105012756545548) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882121) (lf 1098959680724336660) (lf 66526426882121) (lf 66526426882121)) (lf 9445872513900345131228)) (node (node (lf 1224996691971784716) (lf 136349911810076) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11511308769138242404404) (lf 882803389875388466) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 106390194929471084095537184) (lf 972870983906426922) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3260709)) (node (node (lf 10805780629) (lf 927841586313281590) (lf 10805780629) (lf 10805780629)) (node (lf 109964384813188) (lf 115455701016658) (lf 109964384813188) (lf 109964384813188)) (node (lf 7181262891) (lf 9002983988851651575868) (lf 7181262891) (lf 7181262891)) (lf 3285391)) (node (node (lf 2214830097) (lf 8265123239698251857992) (lf 2214830097) (lf 2214830097)) (node (lf 7315431437) (lf 882782499758440460) (lf 7315431437) (lf 7315431437)) (lf 8121147479) (lf 927841584031383568))) (node (node (node (lf 4765048839) (lf 927825093638864920) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299827) (lf 972882532805312532) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709622395033) (lf 882808885621522468) (lf 123709622395033) (lf 123709622395033)) (lf 2105535)) (node (node (lf 14161436819) (lf 7379517383576880857140) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 129755190755384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 9003074055346641010738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211577)) (node (node (lf 12550627467) (lf 1116994970222854202) (lf 12550627467) (lf 12550627467)) (node (lf 127007486173319) (lf 129755190755432) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211023) (lf 8707836088069808390212) (lf 7584211023) (lf 7584211023)) (lf 3391869)) (node (node (lf 1400995) (lf 123159664394326) (lf 1400995) (lf 1400995)) (node (lf 647185) (lf 1062926485121990668) (lf 647185) (lf 647185)) (lf 66528306077753) (lf 13422362640))) (node (node (node (lf 1812045835) (lf 6862999529118679597084) (lf 1812045835) (lf 1812045835)) (node (lf 134702859460787) (lf 118760074313764) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956933029675210) (lf 1062960569982205988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8657838145)) (node (node (lf 702645114753925252) (lf 98963563216948) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916399665309) (lf 891820491177246788) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258181) (lf 108858631045176) (lf 7047258181) (lf 7047258181)) (lf 3342661)) (node (node (lf 121506572230797) (lf 1117002666804314176) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047159881) (lf 76969572335628) (lf 7047159881) (lf 7047159881)) (node (lf 7986896947) (lf 8707854105766852788298) (lf 7986896947) (lf 7986896947)) (lf 917539)) (node (node (lf 10994736874783047434250) (lf 1135024762163953750) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7584096273) (lf 8707664924895688933396) (lf 7584096273) (lf 7584096273)) (lf 8389615675) (lf 1008923970718318608)))) (node (node (node (node (lf 155659) (lf 810731503327019032) (lf 155659) (lf 155659)) (node (lf 32439284441139) (lf 882810539720867852) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 882786897804951572) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792886373586534460)) (node (node (lf 10537246853) (lf 85769423683612) (lf 10537246853) (lf 10537246853)) (node (lf 135252682399894) (lf 129749620613158) (lf 135252682399894) (lf 135252682399894)) (node (lf 138553297944732) (lf 945863679390810150) (lf 138553297944732) (lf 138553297944732)) (lf 3375385)) (node (node (lf 14429642887) (lf 900819985864589366) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705568800) (lf 1062958370959122502) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 135255904018630) (lf 7305793462074738245692) (lf 135255904018630) (lf 135255904018630)) (lf 3490145)) (node (node (lf 1319067) (lf 136347495825472) (lf 1319067) (lf 1319067)) (node (lf 5033730061) (lf 76972793724940) (lf 5033730061) (lf 5033730061)) (lf 136905641320629) (lf 1134992876326060048))) (node (node (node (lf 4630618117) (lf 927825091357048856) (lf 4630618117) (lf 4630618117)) (node (lf 6863008549520194945170) (lf 1098983321835044876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287234073) (lf 97860293378084) (lf 53332287234073) (lf 53332287234073)) (lf 9335178535360133824700)) (node (node (lf 5570207763) (lf 9298167905236374257692) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 1062947375842844722) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714764448) (lf 1062947375842525234) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326247)) (node (node (lf 972865490711134356) (lf 136351656640566) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1630279) (lf 990910678095855704) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 7969885260326791331908) (lf 15906726059) (lf 15906726059)) (lf 3195253)) (node (node (lf 4362346521) (lf 9298167929425630068808) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 8707754992490189996044) (lf 131405532717255) (lf 131405532717255)) (lf 16712130791) (lf 1116992771199516688))) (node (node (node (lf 1630343) (lf 123155503644696) (lf 1630343) (lf 1630343)) (node (lf 33538930286629) (lf 1062954525352886292) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905540248) (lf 1062952873400696868) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2023663)) (node (node (lf 83417800140907063963435012) (lf 819754095744565300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723839311931) (lf 882808887433527356) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1062952873400696888) (lf 1876163) (lf 1876163)) (lf 3277117)) (node (node (lf 1286173) (lf 9298059835337991585850) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 1099008064269221996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 1098986069003403332) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 1315106069256880132) (lf 14630649946) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7584096335) (lf 81367618846740) (lf 7584096335) (lf 7584096335)) (lf 113643749955258445950943288) (lf 1135017065582231568))) (node (node (node (lf 9597722763) (lf 8264952078723155656732) (lf 9597722763) (lf 9597722763)) (node (lf 134153036538034) (lf 129749620351012) (lf 134153036538034) (lf 134153036538034)) (node (lf 9224371956382669815962) (lf 118754235842596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304157634784)) (node (node (lf 810733705035423876) (lf 109963242962996) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 139100906021021) (lf 945863686705791044) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 111057654333496) (lf 7315693605) (lf 7315693605)) (lf 3342663)) (node (node (lf 121506840682637) (lf 113257214492736) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564270277) (lf 945832893064970252) (lf 14564270277) (lf 14564270277)) (node (lf 16443662547) (lf 9003002015344788996178) (lf 16443662547) (lf 16443662547)) (lf 702645106632753168)) (node (node (lf 15771984011) (lf 9298276025712291807322) (lf 15771984011) (lf 15771984011)) (node (lf 12470512453668770955282) (lf 972858889278521364) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16980599019) (lf 1117012562409111568)))) (node (node (node (node (lf 1138821) (lf 7379517368183718068248) (lf 1138821) (lf 1138821)) (node (lf 92487031319406406334308386) (lf 909832137485139980) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8191327264458147414166) (lf 9002902902068126203924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105067180253)) (node (node (lf 5301739535) (lf 8265042150715703230492) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558553) (lf 891817740988891178) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1098986069003108390) (lf 778331) (lf 778331)) (lf 3490077)) (node (node (lf 31338296188949) (lf 981884780365217846) (lf 31338296188949) (lf 31338296188949)) (node (lf 680003) (lf 111057654505546) (lf 680003) (lf 680003)) (node (lf 13282160193960349040712) (lf 8707746011679214305340) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178857)) (node (node (lf 1269911) (lf 117661166649416) (lf 1269911) (lf 1269911)) (node (lf 761925) (lf 7969840193544191967244) (lf 761925) (lf 761925)) (lf 136905641205941) (lf 900818886352863248))) (node (node (node (lf 1155205) (lf 83570400428056) (lf 1155205) (lf 1155205)) (node (lf 8929061901273685835922) (lf 860280997248581652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900403601495359512) (lf 103358120001572) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1007727)) (node (node (lf 10134659219) (lf 1135006070465789998) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 107758515421240) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 9002857882564526833714) (lf 843877) (lf 843877)) (lf 3457327)) (node (node (lf 3959644179) (lf 9150566945342316298294) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 1062968272133914712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 7969903274725300846660) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 6510092321) (lf 123159127523406) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998051014) (lf 8707773006888699510796) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577880247) (lf 109955995140112))) (node (node (node (lf 13490135175) (lf 8043744270026546003992) (lf 13490135175) (lf 13490135175)) (node (lf 64325255864357) (lf 12818104356) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 945863679390810148) (lf 1794139) (lf 1794139)) (lf 9445859000902036996286)) (node (node (lf 86321931657363) (lf 7379535397975390371892) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738221977629) (lf 945859282216828988) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 945863679390810168) (lf 1892515) (lf 1892515)) (lf 3440961)) (node (node (lf 85835946946058649289785356) (lf 8043744288718243676218) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166964805) (lf 6567707499954620760076) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194665) (lf 9002983994349209714758) (lf 7584194665) (lf 7584194665)) (lf 3539327)) (node (node (lf 56628540203047) (lf 138553498501216) (lf 56628540203047) (lf 56628540203047)) (node (lf 925769) (lf 81370840072212) (lf 925769) (lf 925769)) (lf 141303956283609) (lf 113257214492688))) (node (node (node (lf 11476787339) (lf 819740898383806492) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 105014769303590) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1098999263142838308) (lf 53332555816989) (lf 53332555816989)) (lf 3260675)) (node (node (lf 5838675991) (lf 9298059832039456702516) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 990899682979577924) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 990907372917112888) (lf 16443613413) (lf 16443613413)) (lf 3342675)) (node (node (lf 6936696433977169445004) (lf 15033172032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410416439435) (lf 1098955282677268492) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 1062968266563846232) (lf 16846315731) (lf 16846315731)) (lf 900803493189845008)) (node (node (lf 1941675) (lf 12818571302) (lf 1941675) (lf 1941675)) (node (lf 133605361344659) (lf 1098959680723943444) (lf 133605361344659) (lf 133605361344659)) (lf 16846315707) (lf 136347495825424)))) (node (node (node (node (lf 1204359) (lf 8264961083723387158552) (lf 1204359) (lf 1204359)) (node (lf 100617462112403) (lf 972882532268441612) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 8707836061681529323540) (lf 1777753) (lf 1777753)) (lf 139104664527069)) (node (node (lf 13892706443) (lf 117658213859356) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023605) (lf 1098983323848310826) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 1062968266563715110) (lf 1827035) (lf 1827035)) (lf 3522847)) (node (node (lf 10330573028833030774806) (lf 1135007169977516086) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1728707) (lf 1098989367538212938) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 7969903270327254335548) (lf 1925227) (lf 1925227)) (lf 3342697)) (node (node (lf 1564823) (lf 136352864600136) (lf 1564823) (lf 1564823)) (node (lf 761869) (lf 7305793435686459179020) (lf 761869) (lf 761869)) (lf 1135043461982863540) (lf 98963563118608))) (node (node (node (lf 13221601413) (lf 8043681219631762702360) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579221) (lf 882786897200971796) (lf 31339638579221) (lf 31339638579221)) (node (lf 136903762043081) (lf 120952453529636) (lf 136903762043081) (lf 136903762043081)) (lf 115457138689183988937637950)) (node (node (lf 12013723795) (lf 136347495432238) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 122610042732600) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 9002920932959310135346) (lf 942183) (lf 942183)) (lf 3277107)) (node (node (lf 12550643867) (lf 900822184887844922) (lf 12550643867) (lf 12550643867)) (node (lf 113812943986823) (lf 120959097700444) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 945863680867319876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506553)) (node (node (lf 303139) (lf 1008919573745631310) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 8707836057283482812428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9150697582724241866934) (lf 123151745286160))) (node (node (node (lf 1646725) (lf 9150593950447406153752) (lf 1646725) (lf 1646725)) (node (lf 64325524299797) (lf 107764957872164) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 972886377069330468) (lf 138003542139091) (lf 138003542139091)) (lf 8658067521)) (node (node (lf 99516339658901) (lf 9297996781644673400884) (lf 99516339658901) (lf 99516339658901)) (node (lf 11658630518499585720348) (lf 103361073111100) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8929278100447367282850) (lf 1062957271447273528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821)) (node (node (lf 85837127663781805736230924) (lf 13422362688) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745223) (lf 7969660049559096819724) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986913395) (lf 945866979402203210) (lf 7986913395) (lf 7986913395)) (lf 548928)) (node (node (lf 1400875) (lf 981902374027870294) (lf 1400875) (lf 1400875)) (node (lf 925713) (lf 1062930883167961108) (lf 925713) (lf 925713)) (lf 136905708437720) (lf 15033171984))) (node (node (node (lf 13624500363) (lf 7379535384781250838556) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508519) (lf 107764957872166) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 1098976173398310950) (lf 68725987057693) (lf 68725987057693)) (lf 3350935)) (node (node (lf 5838921751) (lf 12080513076) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 1062957277017636932) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 1062968266563715128) (lf 7449944167) (lf 7449944167)) (lf 3211609)) (node (node (lf 8117414155484147122316) (lf 981902372551442496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053955576127045770) (lf 6936777489418304241676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007157) (lf 9003074078436385194076) (lf 2007157) (lf 2007157)) (lf 83570400100368)) (node (node (lf 1941645) (lf 666609717040283660) (lf 1941645) (lf 1941645)) (node (lf 1089990970752647314) (lf 7748479269057321205780) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2072701) (lf 85772107743256))))) (node (node (node (node (node (lf 90117) (lf 7379508360984463310872) (lf 90117) (lf 90117)) (node (lf 11142328850567594852390) (lf 860285394758287372) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441748167) (lf 9002857866071852417044) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700)) (node (node (lf 1946296333) (lf 900805692213428252) (lf 1946296333) (lf 1946296333)) (node (lf 104465887019158) (lf 118760074313766) (lf 104465887019158) (lf 104465887019158)) (node (lf 139103322218653) (lf 134148203675686) (lf 139103322218653) (lf 139103322218653)) (lf 3277077)) (node (node (lf 12282159251) (lf 837769590544482358) (lf 12282159251) (lf 12282159251)) (node (lf 70922862567481) (lf 972886377539240006) (lf 70922862567481) (lf 70922862567481)) (node (lf 6912794663) (lf 129749620686904) (lf 6912794663) (lf 6912794663)) (lf 3490139)) (node (node (lf 778267) (lf 123152819290176) (lf 778267) (lf 778267)) (node (lf 614413) (lf 945832893065134092) (lf 614413) (lf 614413)) (lf 13724936101522781798452) (lf 900805692213133328))) (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (node (lf 133603213631667) (lf 76972794044428) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106505241) (lf 9003074038853966594068) (lf 48934106505241) (lf 48934106505241)) (lf 9445872513900345131196)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750364184) (lf 891817741525762098) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 141302345474265) (lf 846774590507515954) (lf 141302345474265) (lf 141302345474265)) (lf 3309861)) (node (node (lf 119307817394325) (lf 9150512902146787754038) (lf 119307817394325) (lf 119307817394325)) (node (lf 1026930679425286276) (lf 1062964968028889170) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 9003002003250161090620) (lf 16040960235) (lf 16040960235)) (lf 3457393)) (node (node (lf 4362346525) (lf 9150566955237920948296) (lf 4362346525) (lf 4362346525)) (node (lf 7315628045) (lf 8707745985290935238668) (lf 7315628045) (lf 7315628045)) (lf 8121147447) (lf 12214255632))) (node (node (node (lf 9666409167489918418951) (lf 9150512885654113337368) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 29140480991253) (lf 990873288258060308) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930329) (lf 945859281344233508) (lf 136904298930329) (lf 136904298930329)) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 129749620613176) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 882808885621522488) (lf 1892581) (lf 1892581)) (lf 3277113)) (node (node (lf 14698111115) (lf 1135009369000771642) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 129749620686943) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 9002983993249698086980) (lf 7584210991) (lf 7584210991)) (lf 3416479)) (node (node (lf 1466531) (lf 14362214486) (lf 1466531) (lf 1466531)) (node (lf 6510207049) (lf 1098955282677825548) (lf 6510207049) (lf 6510207049)) (lf 66528305946681) (lf 1008916274136809488))) (node (node (node (lf 2885787659) (lf 810733699129049116) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573461) (lf 120952655151140) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191345281055680184474) (lf 972892974139195428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050873)) (node (node (lf 810733705035423890) (lf 1116991671687970868) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 139100906021045) (lf 891820484734795844) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047258149) (lf 1062958370958917688) (lf 7047258149) (lf 7047258149)) (lf 3162439)) (node (node (lf 88521223348365) (lf 1135017065582231616) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502125765) (lf 846753699786424332) (lf 119310502125765) (lf 119310502125765)) (node (lf 7718199347) (lf 1062960569982451786) (lf 7718199347) (lf 7718199347)) (lf 1335408)) (node (node (lf 10994736881380117200906) (lf 1008926170815397978) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 9002812830075578630164) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8255332411) (lf 117655261069328)))) (node (node (node (node (lf 548883) (lf 9150395792063801491480) (lf 548883) (lf 548883)) (node (lf 32439284424723) (lf 882782499154460684) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 9002893894868871446548) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245805)) (node (node (lf 85771370446980) (lf 1116978477548437532) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953558581) (lf 134153237332006) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295900) (lf 972885277557686310) (lf 138553499295900) (lf 138553499295900)) (lf 3424537)) (node (node (lf 14429905047) (lf 927841584031465526) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 1098987168514957382) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 7453367414664683094076) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 1319063) (lf 138546787516480) (lf 1319063) (lf 1319063)) (node (lf 7315628107) (lf 1062926485121597452) (lf 7315628107) (lf 7315628107)) (lf 139104664576181) (lf 376848))) (node (node (node (lf 2483200005) (lf 10201071640) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273753084066) (lf 1098955282677751820) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526963769369) (lf 846774590507466788) (lf 66526963769369) (lf 66526963769369)) (lf 9445872510601273245884)) (node (node (lf 3422740499) (lf 1134992876326748188) (lf 3422740499) (lf 3422740499)) (node (lf 67624059232307) (lf 1098983324385181746) (lf 67624059232307) (lf 67624059232307)) (node (lf 9445746397716005191840) (lf 1098976173398360114) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162411)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (node (lf 56630687883271) (lf 990910671653404760) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 891820485338775620) (lf 16040943819) (lf 16040943819)) (lf 3277173)) (node (node (lf 6509830169) (lf 1117002666804641864) (lf 6509830169) (lf 6509830169)) (node (lf 113813078204559) (lf 7969903243938975268876) (lf 113813078204559) (lf 113813078204559)) (lf 16712130775) (lf 102258876825616))) (node (node (node (lf 13355835527) (lf 10201464856) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 1062930883168428052) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117015867454570648) (lf 1098981670956531748) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2023615)) (node (node (lf 10182728842672787832836) (lf 9150404814656219037748) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064504349) (lf 891817742196850748) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 1098981670956531768) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 18143888187405) (lf 123157785346106) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 1099008059235991647) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407344877774) (lf 9003074065242245660740) (lf 131407344877774) (lf 131407344877774)) (lf 3408255)) (node (node (lf 10773348927598900822020) (lf 136354072559706) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6510206993) (lf 846758097832935444) (lf 6510206993) (lf 6510206993)) (lf 113643749955258445950812216) (lf 13825064976))) (node (node (node (lf 10403029131) (lf 810733702350274588) (lf 10403029131) (lf 10403029131)) (node (lf 134152566751380) (lf 129755190755364) (lf 134152566751380) (lf 134152566751380)) (node (lf 1810525) (lf 1062968266563715108) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 1237015) (lf 8043681235024925491252) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 945863680263340100) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 1062960569982206008) (lf 7852564549) (lf 7852564549)) (lf 3162451)) (node (node (lf 121506572181645) (lf 1117005965339246656) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303684) (lf 972854491231846412) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 1098993765584797778) (lf 16443662515) (lf 16443662515)) (lf 810731499300257808)) (node (node (lf 1053944578863022218) (lf 1117015860944175200) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 990873288056438804) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16980599003) (lf 123152819290128)))) (node (node (node (node (lf 1204357) (lf 7600878297068635340824) (lf 1204357) (lf 1204357)) (node (lf 92487031301390908245950482) (lf 909804096918732812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 909808495569223700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224719085)) (node (node (lf 3154239499) (lf 900805694897848348) (lf 3154239499) (lf 3154239499)) (node (lf 66524816023607) (lf 909820589593149482) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 972886377069330470) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 48932092846101) (lf 1008906378532094006) (lf 48932092846101) (lf 48932092846101)) (node (lf 1614019) (lf 1062960575552520266) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004680) (lf 9002893916859104002108) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211625)) (node (node (lf 1269903) (lf 119860189937736) (lf 1269903) (lf 1269903)) (node (lf 892997) (lf 846753702739410956) (lf 892997) (lf 892997)) (lf 139104664461493) (lf 927840484519739408))) (node (node (node (lf 1220741) (lf 1116976278525181976) (lf 1220741) (lf 1220741)) (node (lf 1482805) (lf 860285395295158292) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 107756703383588) (lf 123709622509769) (lf 123709622509769)) (lf 1007711)) (node (node (lf 10403094675) (lf 100059853537326) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 115461539381304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 9002893911361545863218) (lf 876645) (lf 876645)) (lf 3522863)) (node (node (lf 6107389979) (lf 9150593966940080570422) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 1062968266563772504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 8117477227315245695044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424633)) (node (node (lf 10805813401) (lf 13825343566) (lf 10805813401) (lf 10805813401)) (node (lf 999912930287337614) (lf 945832894541742092) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577781975) (lf 113254932676624))) (node (node (node (lf 1646727) (lf 8265123213309972791320) (lf 1646727) (lf 1646727)) (node (lf 64325255864341) (lf 12818251812) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 107759119400996) (lf 51133398278219) (lf 51133398278219)) (lf 8658067577)) (node (node (lf 99516071190675) (lf 102266661453876) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723839311925) (lf 972882535489667132) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 972885277557686328) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 85837127537679366701088780) (lf 9298167921729048674362) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 666609714423037964) (lf 57729259987013) (lf 57729259987013)) (node (lf 8657969257) (lf 8707854103567829532742) (lf 8657969257) (lf 8657969257)) (lf 1335312)) (node (node (lf 56628003266567) (lf 16643981424) (lf 56628003266567) (lf 56628003266567)) (node (lf 598033) (lf 1062930883167944724) (lf 598033) (lf 598033)) (lf 1153058410315284696) (lf 1117005965339246608))) (node (node (node (lf 13624270987) (lf 100066027552796) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 105015306240038) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 129749620686884) (lf 6241869853) (lf 6241869853)) (lf 3285391)) (node (node (lf 3691175955) (lf 927840486801653812) (lf 3691175955) (lf 3691175955)) (node (lf 1135011022429913244) (lf 990899676537126980) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906676933) (lf 1062964968028782648) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 8117288054694580748428) (lf 917568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509461643) (lf 882782497342275596) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 1098997064119681112) (lf 16846315699) (lf 16846315699)) (lf 927825091356721168)) (node (node (lf 15906201741) (lf 107764958093380) (lf 15906201741) (lf 15906201741)) (node (lf 1089990970954113218) (lf 7231970434992514236436) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846250203) (lf 138546787516432)))) (node (node (node (node (lf 1335431) (lf 819738702581776408) (lf 1335431) (lf 1335431)) (node (lf 133602945179827) (lf 972854491702034444) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348809) (lf 9002983966861419020308) (lf 53332287348809) (lf 53332287348809)) (lf 139104664527037)) (node (node (lf 13892706439) (lf 119857237147676) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119897) (lf 105015306289202) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827031) (lf 1098997064119549990) (lf 1827031) (lf 1827031)) (lf 3178789)) (node (node (lf 10268893333) (lf 109963377180726) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 972892981051457618) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 909830485801779260) (lf 7315742795) (lf 7315742795)) (lf 3195245)) (node (node (lf 1564815) (lf 138551887888456) (lf 1564815) (lf 1564815)) (node (lf 892941) (lf 7453367388276404027404) (lf 892941) (lf 892941)) (lf 1117027414004498612) (lf 1135006070465789968))) (node (node (node (lf 13221666949) (lf 900803495874592792) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 909832138022010900) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441666201) (lf 6979780644) (lf 119311441666201) (lf 119311441666201)) (lf 2105595)) (node (node (lf 14161207443) (lf 917550) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 120959097602104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 9002983983354093436978) (lf 942187) (lf 942187)) (lf 3424565)) (node (node (lf 14698127515) (lf 12482773050) (lf 14698127515) (lf 14698127515)) (node (lf 127008023060679) (lf 120953259155548) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 9002956971651933814852) (lf 16980484331) (lf 16980484331)) (lf 3539321)) (node (node (lf 319523) (lf 9150593980134220103758) (lf 319523) (lf 319523)) (node (lf 647241) (lf 9002983962463372509196) (lf 647241) (lf 647241)) (lf 2039929) (lf 7516717072))) (node (node (node (lf 1646745) (lf 1116976278525575192) (lf 1646745) (lf 1646745)) (node (lf 64324987297813) (lf 107758515421220) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439131) (lf 108858631045156) (lf 121510733439131) (lf 121510733439131)) (lf 8658034753)) (node (node (lf 99516071190661) (lf 900818886352961588) (lf 99516071190661) (lf 99516071190661)) (node (lf 11658900736126696767540) (lf 1062954528037240892) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1876069) (lf 1098986069003108408) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 86322065875085) (lf 981894675969933376) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286981) (lf 666609717644263436) (lf 5973286981) (lf 5973286981)) (node (lf 8255348851) (lf 972888577166475338) (lf 8255348851) (lf 8255348851)) (lf 13825761358)) (node (node (lf 32438747488267) (lf 9150566962934502342742) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096329) (lf 6936741465019331723284) (lf 7584096329) (lf 7584096329)) (lf 140754200477912) (lf 917520))) (node (node (node (lf 7453250302387237781643) (lf 102265050841116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633258023) (lf 107758515421222) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369885) (lf 107756703383590) (lf 8389369885) (lf 8389369885)) (lf 3408135)) (node (node (lf 10268893331) (lf 136351522422836) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 1062957271447494724) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1098997064119550008) (lf 7986815079) (lf 7986815079)) (lf 3277145)) (node (node (lf 8117414157133615890572) (lf 117655261069376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173196812426) (lf 801717706465624076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867061) (lf 1099008059235991656) (lf 68727597867061) (lf 68727597867061)) (lf 1116976278524854288)) (node (node (lf 15906349197) (lf 105012755988492) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 7969840197942238478356) (lf 1761367) (lf 1761367)) (lf 70926889558077) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 105012756152332) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415315) (lf 7305793440084505690132) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792889672121417788)) (node (node (lf 9887580933094851559428) (lf 10469507100) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135252682399922) (lf 12818645030) (lf 135252682399922) (lf 135252682399922)) (node (lf 138553499295962) (lf 891820483057057830) (lf 138553499295962) (lf 138553499295962)) (lf 3293461)) (node (node (lf 14429642899) (lf 102266795671606) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 990900776048754758) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 134148204068920) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 778263) (lf 1117015860944044096) (lf 778263) (lf 778263)) (node (lf 6241738821) (lf 972854491232010252) (lf 6241738821) (lf 6241738821)) (lf 13724936103172250566708) (lf 10469212176))) (node (node (node (lf 1409392645) (lf 9150422813661565763608) (lf 1409392645) (lf 1409392645)) (node (lf 133602945163411) (lf 1062954524816015372) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882073) (lf 103358119854116) (lf 66526426882073) (lf 66526426882073)) (lf 9445872513900345000124)) (node (node (lf 1543675923) (lf 8043744272225569259548) (lf 1543675923) (lf 1543675923)) (node (lf 11511308769138242387992) (lf 972882534818578482) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 123709890961569) (lf 972875381952938034) (lf 123709890961569) (lf 123709890961569)) (lf 3326245)) (node (node (lf 14563877013) (lf 123157516910646) (lf 14563877013) (lf 14563877013)) (node (lf 1026930679425286276) (lf 1098993770618060882) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 1062952873401057340) (lf 16846266603) (lf 16846266603)) (lf 3482023)) (node (node (lf 6509830173) (lf 1008916275210747976) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 9002893890470824935436) (lf 1695823) (lf 1695823)) (lf 7986667575) (lf 1008906378532012048))) (node (node (node (lf 1171591) (lf 117657945423896) (lf 1171591) (lf 1171591)) (node (lf 64324987412517) (lf 105013293416468) (lf 64324987412517) (lf 64324987412517)) (node (lf 136903761928345) (lf 972880879511109668) (lf 136903761928345) (lf 136903761928345)) (lf 2056431)) (node (node (lf 1220629) (lf 7896026217641687826484) (lf 1220629) (lf 1220629)) (node (lf 35738222026805) (lf 134153237332024) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 972880879511109688) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 14698373275) (lf 109963645616186) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 134153237332072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 8707854102468317904964) (lf 7449731119) (lf 7449731119)) (lf 3539325)) (node (node (lf 1315079680977813508) (lf 136353804124246) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7583948873) (lf 9003074034455920082956) (lf 7583948873) (lf 7583948873)) (lf 70926621024313) (lf 109958679560208))) (node (node (node (lf 5033271307) (lf 7379508363183486566428) (lf 5033271307) (lf 5033271307)) (node (lf 134702859460757) (lf 12818645028) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675162) (lf 1062964968028782628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050849)) (node (node (lf 810731505810817156) (lf 1135006070465888308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107357) (lf 909834889686761540) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 972888576092618808) (lf 7852630117) (lf 7852630117)) (lf 3260743)) (node (node (lf 103914654638229) (lf 13825065024) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490512069) (lf 882782497342259212) (lf 13490512069) (lf 13490512069)) (node (lf 16577896691) (lf 1098989367538286666) (lf 16577896691) (lf 16577896691)) (lf 917571)) (node (node (lf 12550758539) (lf 9150593986731289870426) (lf 12550758539) (lf 12550758539)) (node (lf 12470404365078690807826) (lf 846758097833099284) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8255135803) (lf 1135024762163740688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6863008534118911098904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 63225878470707) (lf 891817738975625228) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211661586583) (lf 891794097059708948) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245789)) (node (node (lf 1171471) (lf 1134992876326354972) (lf 1171471) (lf 1171471)) (node (lf 31339772813337) (lf 860290894329774122) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 107759119400998) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 7896026202252887867526) (lf 12214337590) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 972888583004946506) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820872) (lf 7969876248729490063420) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162467)) (node (node (lf 1319055) (lf 1135043453861691456) (lf 1319055) (lf 1319055)) (node (lf 6241738765) (lf 1098955282677432332) (lf 6241738765) (lf 6241738765)) (lf 139104933028069) (lf 819754091852234768))) (node (node (node (lf 4630683653) (lf 981868287690801176) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 81370236092436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426767385) (lf 1062947375842476068) (lf 66526426767385) (lf 66526426767385)) (lf 1056891)) (node (node (lf 5570256915) (lf 819754091852234798) (lf 5570256915) (lf 5570256915)) (node (lf 33539064422427) (lf 105015977410616) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564941984) (lf 7231970451485188653106) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244331)) (node (node (lf 3959660571) (lf 8043744286519220420662) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 118760074444888) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 8707755023276515573828) (lf 16040943787) (lf 16040943787)) (lf 3309941)) (node (node (lf 4362346513) (lf 117661569302606) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717199) (lf 8117477196528920117260) (lf 131405532717199) (lf 131405532717199)) (lf 16712130743) (lf 12482723856))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (node (lf 64325524332597) (lf 1098983322371915796) (lf 64325524332597) (lf 64325524332597)) (node (lf 1117012018962432152) (lf 891820483057057828) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1958111)) (node (node (lf 10182836929063844724740) (lf 9297978767246163886132) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860085) (lf 909830485197799484) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 891820483057057848) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 33537319477261) (lf 12483166266) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 666609713080860684) (lf 1646665) (lf 1646665)) (node (lf 7584211049) (lf 8707773038774536716358) (lf 7584211049) (lf 7584211049)) (lf 3473791)) (node (node (lf 10773348927598900822020) (lf 15033303136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583948817) (lf 882786895388770324) (lf 7583948817) (lf 7583948817)) (lf 113643749955258445145505848) (lf 963883575726948368))) (node (node (node (lf 11476770955) (lf 9297969746852769595420) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574676) (lf 129749620613156) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321755) (lf 1098997064119549988) (lf 6510321755) (lf 6510321755)) (lf 3187075)) (node (node (lf 1677910023) (lf 8265042163909842763828) (lf 1677910023) (lf 1677910023)) (node (lf 16980091061) (lf 972885284470063172) (lf 16980091061) (lf 16980091061)) (node (lf 7852564517) (lf 1098989367538040888) (lf 7852564517) (lf 7852564517)) (lf 3277139)) (node (node (lf 121508719730837) (lf 14362001472) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 76972793561100) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 9003074072938827055186) (lf 16577880275) (lf 16577880275)) (lf 819738698689216528)) (node (node (lf 1548459) (lf 1135030259722092640) (lf 1548459) (lf 1548459)) (node (lf 133605361377491) (lf 81370840236052) (lf 133605361377491) (lf 133605361377491)) (lf 16980598971) (lf 1117015860944044048)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (node (lf 92487031319405306755432466) (lf 945860934504169484) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061472918) (lf 9002920916466635718676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224719069)) (node (node (lf 3154239495) (lf 9298059818845317169180) (lf 3154239495) (lf 3154239495)) (node (lf 66524279136281) (lf 972882534281707562) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1062960569982205990) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 10330573015638421454868) (lf 100063074844726) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1630403) (lf 1062960569982378058) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044872) (lf 7969885255928744820796) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3260777)) (node (node (lf 1564827) (lf 123158724870216) (lf 1564827) (lf 1564827)) (node (lf 565261) (lf 8707709956493916209164) (lf 565261) (lf 565261)) (lf 1135043461982863588) (lf 12080021520))) (node (node (node (lf 1613957) (lf 1134990677303099416) (lf 1613957) (lf 1613957)) (node (lf 33538930286643) (lf 860290892853379092) (lf 33538930286643) (lf 33538930286643)) (node (lf 136904298930391) (lf 115454224302116) (lf 136904298930391) (lf 136904298930391)) (lf 974943)) (node (node (lf 12013707411) (lf 12214255662) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 118760074313784) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 9002902918560800620594) (lf 942181) (lf 942181)) (lf 3162419)) (node (node (lf 10537361555) (lf 1116992771199991862) (lf 10537361555) (lf 10537361555)) (node (lf 118211393167559) (lf 1098997069152944216) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 909834883848290372) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 15100813469) (lf 138552290541646) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998050958) (lf 8117540246923703418892) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577781943) (lf 524304))) (node (node (node (lf 1253509) (lf 9150566928849641881624) (lf 1253509) (lf 1253509)) (node (lf 33538661720085) (lf 105015977410596) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357895706) (lf 1062957271447273508) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067569)) (node (node (lf 99516339626131) (lf 8264979113515059462196) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311901) (lf 990895278490615868) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 990899676335603768) (lf 1990851) (lf 1990851)) (lf 3522881)) (node (node (lf 85837127663781805736280084) (lf 1135009369001164858) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5973286983) (lf 6936642381429482881036) (lf 5973286983) (lf 5973286983)) (node (lf 13577380161132323242088) (lf 1098987168515031110) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1597456)) (node (node (lf 10847144907794593103878) (lf 16912449648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 925793) (lf 1098959680723779604) (lf 925793) (lf 925793)) (lf 140754200477940) (lf 14362001424))) (node (node (node (lf 11476885643) (lf 9150404801462079504412) (lf 11476885643) (lf 11476885643)) (node (lf 65424767508531) (lf 12818251814) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389402717) (lf 134148204068900) (lf 8389402717) (lf 8389402717)) (lf 3293443)) (node (node (lf 3691175943) (lf 119858847760436) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 107764958167108) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 990910671452045368) (lf 16443547845) (lf 16443547845)) (lf 3490135)) (node (node (lf 8117414157133615939732) (lf 16643981376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173398212802) (lf 909804095509151756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16309182643) (lf 9003074076237361938520) (lf 16309182643) (lf 16309182643)) (lf 10200743952)) (node (node (lf 1548429) (lf 12818645087) (lf 1548429) (lf 1548429)) (node (lf 981902380672499858) (lf 7305757411287486660628) (lf 981902380672499858) (lf 981902380672499858)) (lf 16846250171) (lf 6715317487938654404632)))) (node (node (node (node (lf 1204363) (lf 9150404799263056248856) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 990896930777956364) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526963769431) (lf 9003001981259928535060) (lf 66526963769431) (lf 66526963769431)) (lf 139104664395965)) (node (node (lf 113259295359110) (lf 123155772080156) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524816023577) (lf 860290894866645042) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 134148204068902) (lf 1827023) (lf 1827023)) (lf 3195173)) (node (node (lf 119307280507029) (lf 900819988549009462) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953940559313576148996) (lf 990907373118521426) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 8707773033276978577468) (lf 7315742763) (lf 7315742763)) (lf 3244397)) (node (node (lf 8191210140627507527822) (lf 8043744296414825070664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315628101) (lf 7969876222341210996748) (lf 7315628101) (lf 7315628101)) (lf 1135041812513980596) (lf 100059853537296))) (node (node (node (lf 1105927) (lf 9150485864056349065240) (lf 1105927) (lf 1105927)) (node (lf 33538661834789) (lf 909808494965243924) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903762043033) (lf 129749620293668) (lf 136903762043033) (lf 136903762043033)) (lf 2105591)) (node (node (lf 12013756563) (lf 6863008549512073887796) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 12818645048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942147) (lf 8707854092572713254962) (lf 942147) (lf 942147)) (lf 3424567)) (node (node (lf 12550627475) (lf 1008908577555349562) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497927) (lf 1062970465587028060) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 8117540277710028996676) (lf 16980484325) (lf 16980484325)) (lf 3187075)) (node (node (lf 352291) (lf 1117005965339525198) (lf 352291) (lf 352291)) (node (lf 794703) (lf 990868890815528972) (lf 794703) (lf 794703)) (lf 66528440295481) (lf 136347495432208))) (node (node (node (lf 109961364422788) (lf 9298275989428408090648) (lf 109961364422788) (lf 109961364422788)) (node (lf 93091568025198314593222676) (lf 111057050353700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003542139083) (lf 1062958370958917668) (lf 138003542139083) (lf 138003542139083)) (lf 8657969249)) (node (node (lf 99516339626117) (lf 12080119860) (lf 99516339626117) (lf 99516339626117)) (node (lf 11658900734477227950108) (lf 1062952873400983612) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315726437) (lf 909835981346619448) (lf 7315726437) (lf 7315726437)) (lf 3260741)) (node (node (lf 103914386186389) (lf 1008916274136809536) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047028805) (lf 9002677717688710758412) (lf 7047028805) (lf 7047028805)) (node (lf 7852679251) (lf 8707836091368343273546) (lf 7852679251) (lf 7852679251)) (lf 15033720928)) (node (node (lf 58827831894059) (lf 9298140915524447191126) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510157841) (lf 801722101290909716) (lf 6510157841) (lf 6510157841)) (lf 140754200461528) (lf 16643981328))) (node (node (node (lf 1155085) (lf 8264979100320919928860) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 108864469516326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 118753161838630) (lf 139103322218715) (lf 139103322218715)) (lf 3293453)) (node (node (lf 10268893319) (lf 138550545711156) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 1098986074036666436) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 120953259130936) (lf 7047274567) (lf 7047274567)) (lf 3293529)) (node (node (lf 778273) (lf 1008926169741606976) (lf 778273) (lf 778273)) (node (lf 614469) (lf 9002812825677532119052) (lf 614469) (lf 614469)) (lf 112434676557187077582389300) (lf 810733698323546128)) (node (node (lf 129754989936780) (lf 76972189581324) (lf 129754989936780) (lf 129754989936780)) (node (lf 48934106587207) (lf 8117414150532183326740) (lf 48934106587207) (lf 48934106587207)) (lf 68727329366109) (lf 83567179055128))))) (node (node (node (node (node (lf 155655) (lf 8264952076524132401176) (lf 155655) (lf 155655)) (node (lf 1466419) (lf 860290892316508172) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 7969876226739257507860) (lf 135804250415303) (lf 135804250415303)) (lf 114852565098911132447113276)) (node (node (lf 10537246859) (lf 1008892084880932892) (lf 10537246859) (lf 10537246859)) (node (lf 1107989974220161174) (lf 129755190755366) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123160135155868) (lf 909834881834975270) (lf 123160135155868) (lf 123160135155868)) (lf 3326229)) (node (node (lf 12282159239) (lf 9150422830154240180278) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601568) (lf 108858631249990) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1099008059235991608) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 86441664369572614215221262) (lf 1135030259721961536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315480645) (lf 990868890009927692) (lf 7315480645) (lf 7315480645)) (lf 139104933028083) (lf 1008892084880637968))) (node (node (node (lf 2483134469) (lf 900803493190172696) (lf 2483134469) (lf 2483134469)) (node (lf 133603213598867) (lf 1062926485121916940) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769417) (lf 107756703236132) (lf 66526963769417) (lf 66526963769417)) (lf 9445872513899808129212)) (node (node (lf 3422724115) (lf 963856089681149980) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 105015306682418) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942040) (lf 990889780730855474) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162407)) (node (node (lf 14563942553) (lf 12214730806) (lf 14563942553) (lf 14563942553)) (node (lf 125357547602052) (lf 1098993765584724050) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726091) (lf 1098981670956892220) (lf 15906726091) (lf 15906726091)) (lf 3539313)) (node (node (lf 2214797329) (lf 9150593976835685220424) (lf 2214797329) (lf 2214797329)) (node (lf 5302214727) (lf 891789699013197836) (lf 5302214727) (lf 5302214727)) (lf 16712130803) (lf 100063074762768))) (node (node (node (lf 1237127) (lf 119856968712216) (lf 1237127) (lf 1237127)) (node (lf 64324987412501) (lf 81370840555540) (lf 64324987412501) (lf 64324987412501)) (node (lf 1117015867454570696) (lf 990895278289027108) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2056383)) (node (node (lf 29139004497941) (lf 8264961099116549947444) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026781) (lf 882810542942093372) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 103361072824376) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 8043618171440365453450) (lf 900822187572265018) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 134148204068959) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 1062957271447568452) (lf 16040943823) (lf 16040943823)) (lf 3359103)) (node (node (lf 1315106070263537698) (lf 123159932829786) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 5302198289) (lf 801722100888141844) (lf 5302198289) (lf 5302198289)) (lf 66527500640313) (lf 1117002666804314128))) (node (node (node (lf 5033517067) (lf 98966515908636) (lf 5033517067) (lf 5033517067)) (node (lf 103366241173652) (lf 6980100132) (lf 103366241173652) (lf 103366241173652)) (node (lf 9224371956933029609626) (lf 990910671452045348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018081)) (node (node (lf 810733704834072708) (lf 7600959377255090946100) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091067) (lf 909834883244310596) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 990902974870536248) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 121506840682645) (lf 1008919572671742016) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270279) (lf 909804095509135372) (lf 14564270279) (lf 14564270279)) (node (lf 16846332147) (lf 972892975212986450) (lf 16846332147) (lf 16846332147)) (lf 1597552)) (node (node (lf 15772115115) (lf 1117012562409291866) (lf 15772115115) (lf 15772115115)) (node (lf 12470512451469747699730) (lf 882786895388934164) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16980599027) (lf 1008926169741606928)))) (node (node (node (node (lf 1106053) (lf 819738699360550936) (lf 1106053) (lf 1106053)) (node (lf 92484965266054652776169490) (lf 891789698409218060) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061571270) (lf 8707754996888236507156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067245757)) (node (node (lf 3154255887) (lf 109961632350236) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136309) (lf 882810541734133802) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 1062957271447273510) (lf 794719) (lf 794719)) (lf 3375389)) (node (node (lf 1253401) (lf 963870381587300406) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 990902975072010314) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 882808888037507132) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342691)) (node (node (lf 1564833) (lf 113263120072776) (lf 1564833) (lf 1564833)) (node (lf 7315480589) (lf 7231970430594467725324) (lf 7315480589) (lf 7315480589)) (lf 139104933028021) (lf 98960341893136))) (node (node (node (lf 4630814725) (lf 1008889885857677336) (lf 4630814725) (lf 4630814725)) (node (lf 8929061900174174208146) (lf 105013292875796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12691900407449987498056) (lf 1098976173398310948) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1056863)) (node (node (lf 5570453523) (lf 12080021550) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 107764957872184) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564909216) (lf 8707709977384637136946) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359023)) (node (node (lf 6107144219) (lf 8265123229802647207990) (lf 6107144219) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 118754235899992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 9002902928456405270596) (lf 16846250187) (lf 16846250187)) (lf 3342709)) (node (node (lf 6509830161) (lf 119860592590926) (lf 6509830161) (lf 6509830161)) (node (lf 131405532684431) (lf 909804097522712588) (lf 131405532684431) (lf 131405532684431)) (lf 16577880279) (lf 102262098051088))) (node (node (node (lf 1253511) (lf 138548666662936) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 1098959680724262932) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454455960) (lf 909834881834975268) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1958079)) (node (node (lf 10182836931262867980292) (lf 837768491032854580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 945860937725395004) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 909834881834975288) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 33537050976269) (lf 138550948364346) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899528773) (lf 666609713215078412) (lf 4899528773) (lf 4899528773)) (node (lf 70926084186217) (lf 972886378143219782) (lf 70926084186217) (lf 70926084186217)) (lf 3506559)) (node (node (lf 30239724199943) (lf 136354475212896) (lf 30239724199943) (lf 30239724199943)) (node (lf 794697) (lf 972858889278357524) (lf 794697) (lf 794697)) (lf 136905775554777) (lf 1008919572671741968))) (node (node (node (lf 13624254603) (lf 6863008536317934354460) (lf 13624254603) (lf 13624254603)) (node (lf 134153036538004) (lf 134148203995172) (lf 134153036538004) (lf 134153036538004)) (node (lf 68725987057755) (lf 1062970465587003428) (lf 68725987057755) (lf 68725987057755)) (lf 3219847)) (node (node (lf 3691192343) (lf 900818889037381684) (lf 3691192343) (lf 3691192343)) (node (lf 139100905971869) (lf 972885278027612228) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778560549) (lf 972892974139195448) (lf 6778560549) (lf 6778560549)) (lf 3293523)) (node (node (lf 121508719730829) (lf 14630469696) (lf 121508719730829) (lf 121508719730829)) (node (lf 129207314800843) (lf 1062926485121433612) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 8707854113463434182744) (lf 16577880243) (lf 16577880243)) (lf 83567178874896)) (node (node (lf 1400973) (lf 105012756471820) (lf 1400973) (lf 1400973)) (node (lf 120410953375891) (lf 1062930883168108564) (lf 120410953375891) (lf 120410953375891)) (lf 16846315739) (lf 1135030259721961488)))) (node (node (node (node (lf 1138823) (lf 8043600154838469885976) (lf 1138823) (lf 1138823)) (node (lf 102816619602099) (lf 945832893937762316) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 972858890352525332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224653533)) (node (node (lf 5301985295) (lf 113260167282716) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542169) (lf 105014769811498) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 118754235842598) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 84628054252200188107210772) (lf 1116992771199598646) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663171) (lf 1098989372571549770) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860028488) (lf 891816087292264508) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3309929)) (node (node (lf 1237135) (lf 13422690376) (lf 1237135) (lf 1237135)) (node (lf 893021) (lf 9002857861673805905932) (lf 893021) (lf 893021)) (lf 9298276040563618513076) (lf 1008905279020367888))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579237) (lf 882810540257738772) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709622509721) (lf 118753161838628) (lf 123709622509721) (lf 123709622509721)) (lf 909407)) (node (node (lf 14161191059) (lf 524334) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 118753631862840) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 909824988243640370) (lf 876647) (lf 876647)) (lf 3227955)) (node (node (lf 10537361547) (lf 9298276005921082507318) (lf 10537361547) (lf 10537361547)) (node (lf 127007486189767) (lf 1098997064119607384) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 8707773037675025088580) (lf 8389533805) (lf 8389533805)) (lf 3473785)) (node (node (lf 15100813465) (lf 963883577471844430) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998018190) (lf 972854492306014220) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577650871) (lf 119852807749648))) (node (node (node (lf 13490135173) (lf 9298140881439586730008) (lf 13490135173) (lf 13490135173)) (node (lf 64325524299813) (lf 103360468844580) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439179) (lf 1098986069003108388) (lf 121510733439179) (lf 121510733439179)) (lf 8658067553)) (node (node (lf 86321931657349) (lf 837768494254080052) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570810909) (lf 105015977771068) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 107759119401016) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 927851479636181056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028807) (lf 7231790286609372577804) (lf 7047028807) (lf 7047028807)) (node (lf 1990771) (lf 9003074066341757288518) (lf 1990771) (lf 1990771)) (lf 1135006070465912884)) (node (node (lf 10847144912192639614982) (lf 8265123247394833252438) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 794641) (lf 882786895388786708) (lf 794641) (lf 794641)) (lf 1153058410315284696) (lf 14630469648))) (node (node (node (lf 13624369291) (lf 837755296893321244) (lf 13624369291) (lf 13624369291)) (node (lf 31339772698647) (lf 105015977410598) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 1099008059235991588) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 5838659591) (lf 123157382692916) (lf 5838659591) (lf 5838659591)) (node (lf 532543) (lf 107759119622212) (lf 532543) (lf 532543)) (node (lf 134156258156740) (lf 118754235842616) (lf 134156258156740) (lf 134156258156740)) (lf 3178841)) (node (node (lf 8117414157133615939724) (lf 16912449600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 981897982089117834) (lf 1062926485121449996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056519836713138) (lf 1062970465587101788) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008889885857349648)) (node (node (lf 1941693) (lf 860268902083624972) (lf 1941693) (lf 1941693)) (node (lf 1089988771729391762) (lf 7453331363877431509012) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16846119099) (lf 702645109048705048)))) (node (node (node (node (lf 1335443) (lf 9297978751853001097240) (lf 1335443) (lf 1335443)) (node (lf 133603213615283) (lf 990868890211549196) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348761) (lf 1062930883168501780) (lf 53332287348761) (lf 53332287348761)) (lf 139104127525053)) (node (node (lf 1140973581) (lf 10469900316) (lf 1140973581) (lf 1140973581)) (node (lf 11511056563710617616408) (lf 882810542271004722) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843297) (lf 1099008059235991590) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 14563877015) (lf 9150485880549023481910) (lf 14563877015) (lf 14563877015)) (node (lf 125357748953282) (lf 115461539561554) (lf 125357748953282) (lf 125357748953282)) (node (lf 8255266859) (lf 972880880585080892) (lf 8255266859) (lf 8255266859)) (lf 3260781)) (node (node (lf 2214830105) (lf 8265105225299742343240) (lf 2214830105) (lf 2214830105)) (node (lf 6241689613) (lf 8117450174931155845132) (lf 6241689613) (lf 6241689613)) (lf 1135043461982748852) (lf 900819985864507408))) (node (node (node (lf 2617434119) (lf 113259898847256) (lf 2617434119) (lf 2617434119)) (node (lf 33538661834773) (lf 945860935041040404) (lf 33538661834773) (lf 33538661834773)) (node (lf 136904298930377) (lf 134148203675684) (lf 136904298930377) (lf 136904298930377)) (lf 2105583)) (node (node (lf 14161240211) (lf 819754092523339828) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 6980100152) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 1098976173398753330) (lf 942115) (lf 942115)) (lf 3506487)) (node (node (lf 14698111123) (lf 102262098100282) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 1098999263142862940) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 972885278631592004) (lf 138554371817700) (lf 138554371817700)) (lf 3219847)) (node (node (lf 417827) (lf 119861129461846) (lf 417827) (lf 417827)) (node (lf 925775) (lf 8707854071681992327180) (lf 925775) (lf 925775)) (lf 66528306077785) (lf 138546787123216))) (node (node (node (lf 1138699) (lf 6715425576528734748700) (lf 1138699) (lf 1138699)) (node (lf 103915996995733) (lf 115455096930340) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510733373595) (lf 111057654333476) (lf 121510733373595) (lf 121510733373595)) (lf 8657969217)) (node (node (lf 6641530511650192507012) (lf 1008905279020466228) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685107381) (lf 1098983325056270396) (lf 12685107381) (lf 12685107381)) (node (lf 7852597349) (lf 972886377069330488) (lf 7852597349) (lf 7852597349)) (lf 3293509)) (node (node (lf 121506572230805) (lf 109958679560256) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745221) (lf 76968364376076) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852679219) (lf 990902975675990090) (lf 7852679219) (lf 7852679219)) (lf 15033983072)) (node (node (lf 10994520702000933650442) (lf 1008923971792142422) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583899665) (lf 6936777493816350752788) (lf 7583899665) (lf 7583899665)) (lf 2056315) (lf 16912449552))) (node (node (node (lf 15944059559947) (lf 837755300114546716) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 111063492804646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977949) (lf 120952453529638) (lf 123709890977949) (lf 123709890977949)) (lf 3490065)) (node (node (lf 12282175639) (lf 1008905280094470196) (lf 12282175639) (lf 12282175639)) (node (lf 1564859) (lf 1098986069003329604) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1062970465587003448) (lf 7047274535) (lf 7047274535)) (lf 3342681)) (node (node (lf 221207) (lf 1117012562409111616) (lf 221207) (lf 221207)) (node (lf 761931) (lf 882782497342423052) (lf 761931) (lf 761931)) (lf 13724936103172250681396) (lf 837755296490422288)) (node (node (lf 25841409253391) (lf 105012756004876) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215052822) (lf 846758100785922068) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727329366077) (lf 6715425574329711493144))))))
set_option maxRecDepth 524288 in
private def p22254 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37161808dc49c0700ec6cd4e0182da038a345c7350d1530d66198c35005a02a46ffc0cf19420c7237ac70b0de91af639a86bc9bfb04e40b84dfb863a1b7c3964df98d0a1cb26fbc4f3064d37d60a180e8863b0c2c18e4df3860216b407f82869be3123c33084a09b1305046c443f786320fda6f7c1a3058e04b40aa46938dae1a4a6f6c5ed057537ae18080ff05051cce39a87328c4318f432186209bd30c2c01680cd19420c721fbc57507ed379e09b808702e1379624d85b3067610521fbc0c107ed378e18b853109b10af617f82bc9bc302dc1fc4213837e084a6efc319016e0fda6eec5ed0579376e18c83f684f714042b0827b0982075c33c870e857f0bfc15f4dd985fe17b415f4dd7827205da6eac4e10a25238e1fe8430919706f403181e29017202c4658b9f070e2efa465c80b11960e145d148cb8716202e5d88bad073a2e6a400c399072a0e0c69947ff901e1ffc40088bf053a232a400c291052a238a3ffc80f10161ffc14988009ba7190c31d85da9ba30404209438d871a0e246a24067837a019c0f146df8e0a1b7a6e6c0a90056096c6dd8db301991a1638286849b8f18742cc4ca18dc21a1e365868698fb19641824b8589d214740de80631b9e07846d2869a8d6b1cf435a47318e6213b42748d4a8e6331542728c568e1313642c3853e84fb0bec13e42258042245c112828686ef01bc1bb46f3827604dc1bb46af8e921aba376c5e90bce1362355c52b0a951a9e03783788d1317ac24086268cef01bc1bd467389020bc4314466d8da61c2c38445dd8bca04cc159417b8aea0304116417982f206240bd41cb89c6072a2ecc50300820cca0e4c1c919ed12fe36c831c881b177431e85d888171bcc3a48688864300dc0b5808a83931bb467d84cb0992131c2618ab50392005c00e805f064212e425d84bf0aba157c6778ca50ce6334c61b867719ca01e40378ca1170a009c6e3869b0cda1a9c35581e3054e31f4118827103ae010466f83650692103420582888cef19cc66984f3070233e2339c1c906fa339403785fc86430c8467c867303f22e12339c32119f213cc1ca8cd28bfb0e545c24321986e0e046728c7d039201bc5c2802700f2328428e85350dda13dc0dc801109b6132427f8d830d3619b438684c1061a337c1b2832083931bb467d84db0996132426281c9186e06e4398867719a613cc01a8cf9004237445f4802b1ba631f427f8dcd0d361a8433686730e1a17f4187851b098117f62fe8ce49ba715742af8cef018232922fec5fd06f537460e484cb09921bb467d8c370e6219dc66980350042028c0dc84db098a02d4652855f038e1a6c33686b5042a0a9c6e881eb1941374661b81b90dda33ec0e484cb09921cc433b8cd3006a008405a8ca50abe136c2798cf9038e1a6c33680b719de1c34188851d098213fc63e41c78372071a6e7c1b9004e0732398c4cb0992096c1228be9194a00cc05a80208cef1cc435186770dbe30dc017830b09b60d7418e4731986e00bc0dc84db03951c760dc8257039919be0d981288393072461b8027170a19bc0fa8cc48cdf072463e81bb0dda33ec26d8c37005e095c66984f319f219bc0e346e38e621c720e4c6e3186e31f40dd84db039137360dd84db039230da371c019007a012466f8dcd19a613cc67c869b0cda1c3435586a718fa06ec27e830d001e1bb467d84db0996132426384c5156a075c13886e319421474260855f194a08c411682a703c6018c0338b8519ca022c1bd8d8d05d617dc15f4dcd8d4619dc36f830d09b60d4c18e46e38092337c27e869b0cda00f4371830d0cde33e427981f319a62e141a98331074a0e246d68ce48cdf012466f84db06ae19ba6e5c2570e2717fc2c1466f8d3a19bc389804919be13f42a885108ddb13c43768cf89b6f1b7c33b86a31b051bb627a839319a517f6376872b1b6e160c2fe8cf49b9319cc39585829b8f136c6c14dc58b6e042c1434dc386ba33da6e0c121023606726dfc4d5098e0c9a6dec0a9019d36ee276825b039936e62db810b082536de228845719de36d6188855d01520fa26d9c6a10d071c84341432380720c8a6d8c0f10b4204642e68daf8d1a1c2c39c40e98bd61192071c0e90026038a257c497095d36b618b853100f20de26d3c0b3016206726c9cda70d4d18ae18983208c5318a431d862a8d53070c1318d92876b12741da46798cf21aa2373c7050dcd36ae18983269b5319b43714da78e7a1c426cdc3131b35369639e86aa9b4719cc3764da189fa0cc26cfc5131b3b19bc38946b98ce61ae2192c3130649366e27a83269b3302d407346b78e7a1a9a356c6b70e621ab26cbc4ff0a25365608281090041245e0838103004120ce07e80fb004120762f5813b08c90c1e17b83068b3f01c40f545998b3e131c2cc480f903a20cc14d828f101d20ce40e8917051a20ca40ec29905160a5c40e4d93816a15ac1164d91831606440bb4d8f9b1e33541c48ce69b1f0e341cf8cce9b1b04dc09d837a9b17362c67583a1199d362e1c7838919b136160c6819302ed360e0dc81c8847736146c1823b189608dc6584d898c8218ec0f282be9b0b36141268235049230ba6c3c6410c7604e415e423b847609446154d839b0636166c2824104ae30a26c2cc3f047a32aa6c1cc31194609146654d81998e15446644d7f80720c9a6bec1b10609) (ReplayFast.packedGroup 6 0x2dc0724ea7860229d43ff8ea71d5219043258a850bb6072c34e8d9d1d5a29e4758c4f51d5f0da418f4ead86021ffc2dd8eab06ba0c0446088030522236a755c34d06ce375427e8a7c9d5319043258023005e29e427a832506d2176a753c30114ea1ffc752c6410c961752750c2ff060208ac1148e650ad6028c5178a8b04b600ac27681cd0d461a843428721019a3a8408785bb0ffe29d2751c1cd0b021c843504ea185fe0c0411585570ad616045454e9f85fe0c0405180a7045229ca719c5691bc10be617c85e10d2d15ce2b98e329d3b00ac0e24e9b810606840ab4e9989ea0c8a74bc3a1180d3a560a285f708c93a463338e909d2704b42f082b29d2306d42554e8f88f2055a349c47b0d251c36363870c9d1b1a9434a4e8b89de0c72349c2cf0d253a2648b802104320a1a743c21d057909fe14a80ef0b4609fa742ce851a06170c6bd4e858b7e171c6834e83884a270273dce7b10993a0608584169cff16842e54d33826a05c205fc80b071a34cc1d08d60817702fc05d819c9cfb35745dc83891a8110a621489989cf7109c41b49eb85fe04e40ce49bb82720afa3f6c7ed13d61fc41e589bc8fdb1fb41f083cd13751fb63f683c90fa5169607c85a4934f0f844d34e7982ca369a73bc2331cca08ea73ac6c70d9d38fe1748e3e9c1f17947074e719ce21fb41ea87f09ce704e46ee4e7187ae0f644f54e6f85161ea2736c6430b6216dc6ef84649cd700cc02e4e6982060a0a733c2090bb9399605a82289cc7042c20a4e618202105272fc13902e916962d2827c9cbb18ec31f846703260ed2349c12d0bc21a4c0ab4e5b82021d0a075c2f90d8a19d415980eb040e0a1a72ccd9d0db5395e32386269c6b0bfc71a4e5580661d240104e53806a18aa728c0ff0251393e09d847f02ed393626284d30b35390e0f28e429c9710cc1f94e49898a19da723c30702ae391634886d28dc31b8418e4e4384420082720c135026e008271fc1391bb138f631e82889c7718f432186269c7307ac0fe4e378b5e194271ac5f1057a38ce2b786508a8b15141024e318a2638be6ce869c9c5b012402e4e2b8bea0afa714c5eb08fa189a713c66b0d3607326e6c2d51b99389627a83249c47196418386051c431cac3674e1f81ae03440104dcb8cca372a70ec2890ffd386e01c862a8dc31a943704e19836e12aa70bc917051138562fb84689c27122c2334e1181fe0a1a3a2c03701151a4e30286930e89383e09984549c1b08841414e0b81fe0a22704c4f3063d1d463a883069c0f03c408c4dcd8cb20c1a6e5c1b5090612b26ddc13b08cd36c619a83b29b430cd41db8649082935f60d18c7d8cbe0c1a3a8c67f0da51c9e36a87268e9f06dc22084ae8e9b1a34369474b9b461b723a4c045008e06723a3c1870d311d0e19a84148e8303042ba822e8e7f003c00c80e6897f13ac25f422586020892384c4f10e1109ee0dd827a8e7b10946d8473589da372a1c6c38f07190c9e18b83268e4b0bdc63e471d83723732385c30d1b411c160158dba8e0713b438e41cb8372072a107c1bf041d07160dc81c486130bdc184420585fa08120f1c1bd03c507860de81e0865b0c341964333861a0cca13fc2fb04fd075e0dd81d683ab06ec0ea420385fa080a0efc1bd03bd07360dc81cc842b06fc10a4211837e084236bc2f71af90c1617b830487cf0c441f3432f861a0cba198c30d06610f8e18883e287d70c441f543e586220f9222ac49108a919ee36b867a8dab1b5c36a46b38dae1aca0c3c70b030d1a4638586908d971c2c381467f8e1619fa346c70b0d191a9636586a4801b1c1400646fd8e0a1bf233ec7050cf91bbe38286ee8e471c9439146b18e4a1ac235dc7350d751cae3a187408d8f1d0c36346978e921a5a33ac7490ce91c063a487008d8b1d2436247218e421caa37dc7210df51b2639086c88d871c8436146f98e7e1be2360c73f0d81130639e84c08cd71cf433546eb8e7a1baa31cc74d0c711c3e3a886388e1b1d2c31c46998e9e18e234bc7470c71130638684c08d2b1c3c26041878d2e061a33dc699030d19d634a8186808719ec021400d8cea0032338c671001919ae335800c9bef00ec6d542b385f20aca200c49308010ffe24983fe87d30c441f444a1891e1282189c3131bed37d624c8df49be306c46f84ded85fe37b2074c49901d135fe1898d7e9ba3126c6e84de38382378a6eec2ff1bb9378618c8de080cf148403346f3862e1bca1bbc31706ed19de18b86769c0b13a46e745dd85f21772353c3170d4d176618685d89b7f00e46df432386260c8a40ec48110390ee624e83b88b3f0c5c6bf44618932118218fc313063d0dd618b8374876712741d943b1893a0ec21dbc49d076d0a16180828485130c0414443f386320fca160c2ff05810aee17f82ba85730bfc15c43f58382167a114c1c3045108b60e1822c86930c641fa4315862a0d2220bc49b082d105624d84148827126c209428386020a0a143c301050d08c60e182308457070c115422f838608ba0f5c1c103d50d2e18a834a868f0c541a34343862a0d0a1a2c31506890de618b837886f70c5c1bd43f986320fe2207c49b081d104624d84108957125c2554469893211a2232c49908c9118e24c846288cf12642334d8d862e3632254c4970951129e24b84a6895b125c2564db9893636e20bdc1c302f5)) (q (ReplayFast.packedGroup 6 0x3b4c76582ff0602148439a8b17005e3bac50a89f701521cf45a48a288e7b2c5c39a85211dd627dc7658a15015200bc12d855d039a1cf435186a10d0a1c845924eeb9d96291458f8eeb04b602a401781cd0d461a1436f80cd019e0c740878149069a27c2775cecb163e02a401782ff06022d145a4c56b04622d240098019039a1a8c34286df019a0c74087834d00b93ba6175826e93e300c44f84b4985fe0c04119824f045615ac5624b25819a16041808295053a243239ec25b0e792c5e2908af48e7b07342ae80a90d361a8c35086eb0d0a1c841f38dbd019a16042c1819f0ca61cf2389c55d0e251cd6290873515e92a66164857c949b07440ee84c08e6b0c0417f8e65046600bc39a82750e5d1cd6510830105fe399412f8eb90d522d1456b85570e6a07e45a0452185fe0c04774802f0a422a647324a3f8b821602290cee90a4227dc01782ff060228fc526856b04562a661198a98947f3b2c51f802f0616024c27f81bb05fe0c042ae8b17046608a4115801d09a607ac518835d097e130428e81f9149114867748521162f00bc54cc1cb0d461b7c1ae831c945f004c00e808a8a433ba4017809309fe3b2c17f83010466096c114822b014600742ab84d30ad607ac5148a99164a360c185809303761a6c37584c107d214742908451169228bc58b4ee9840e0bfc1808ee9046639946ea825b146d3ba67658ae90622282404984ff03760bfc1808ee90452399411580a3003a28dc2ab84d3005607ac0e58a8f0d361bac26083e90a3a14842288af9145e2b92774c1c714121a8c34e86851b3a07e457c85511d962ba404984ff05fe0c04288850f069a3ba457e82630ad628dc118802b003202a4018805d021e03326e4c2ff0a523722774c5c1155d3b9e35281ca9dcb13f42a883570a213b8e2e385129dc3044c0664edf94022a1c5084edd89fa144276dc5691bb53b661548a8e9daf242414a896080cb018c0328a8f150e2b9276ac25103993b4e76984e309c22962769caf509de2992768c4cd0a7d3b3e1378eb904d13b3645b87189d3f13c474f4ec58c3214fa75cc2ff06023aae05a82309d4f18042c14e9f8b2a134c29f4e318b761ffc557459789a6165a716c00f003203926eac2ff06022bf47618a9e9b9301b40f54a8b8d4a360a543c2ff150b14c403c81ea950738bc2884a818a3a130253cc4e3049e29e253fcda30dc929f62718a799c62072a53bcdc90d4129d62768245039929ce3b682930edd29c600686a294a329445388b350b822cb2538c5c70b862d12528cab5157a16fc5624a2f8a4e19da4ffc365063d27c602e88b9802e022a13ac6a50399024e0498a79072a0e4c13a4093812628bc327819b0c82192c01d8e031bee0c4c54584c50c562a1c542855107360e044ff8a7f0d4e0edc1b18a830ba616fc4e948b78d4a071a459c5f909151ff637081cc8eb313f419645c588ae19da2a7c40304db012418a40939d9a294401580931d3e08cc180826d0d461a843428721019a153c3ac8a8b14ea044c148829d150624a42c885c48eb3024c74f82331d8a160414e8a748d7f0b1c16a894e8b8b153c528802b04da1a8c36f8eaf14f20c741ae8a848a9f29442718a8484db294474f82331d39024e13680931d9d09b62a7826d14f216f601a83128a9f2a1c1cd89fe84ff16fc2c0426d93fe09b41d08a8684db024c753420385fe14a4189801103d5024e10180c51d3e0b0c133827f14a22a142718e9f0466080c01581cd0d461a1476680cf04da2a2c5288a8509c63a7c11982030056073435182cf01250a9627a8d7e84ff0bfc180826d151615ac118801d002629445428e9f09c608cc101802b039a1a8436482d90292053c04589fe84db0b0c5288a8509c63a7c11982030056073435087210d461a1406285791d8a09b47658a811b7a053c39a827593fe07e45434203945e29d454282750b8e2a0c2de85c51d3e09fc1318a7304ca29dc4f882ff05ea0c0409282a50a9e0a5448182ab0552080c48a454f85fe0bd441082ab0552080c41842a5860222cc14a87fc84eb153c13a82a51171153e17f82a5128109d674f827f04c629cc53a823314a22a1427181c70d421b0c150827504ca29dc15582a90a9e0a96320864b0bb629d45288e9f04662a1427181c70d421b0c152810f0d3a367475c803314f23aac6ea8e2d14f9153e5388a8513e20bd40f88989150e153c101427f950a29d4320864b151617542e0898907b21ef2049c6851d9a294401581b91d3e08cc4f882ff05ea0c0406680cf033e25dc49d88b7121a1d642c7812d01de25d413f86bf030e0254049800c9d9f07d453b4ec58abe3b145394ecd8152029c5408a731d970bfc1808ec9818215d41184ec78a4e14fa762c2ff0602155c2ae823101822a02356c6e30a71000e001800503c61ab410a46b393120a5448a42038a86080c359870e9d8715ac1154ec1858e2362750c51d11953a7e5288ea114e63a7c11b8a749d4f07dc53b486d82e2053c431c86310c20b244364e9f94ea3a9c74f8a791d7223ec54285c100b62a2c75fc4f5063d3af601580cd1d7736cc0e64eb98c82192c75ac5d51d62176a74fcea7021e13bc01781cd0d461a1475a8a2f1d3e03326eac35309fa375275acea7024a3ad275bc4031bbd3ad65418a751d5a23ec2e38a849d67158c05783e69d5b190432585da9d53) (q (ReplayFast.packedGroup 6 0x2e027a6c1191b5e172a7a5c10b05113d2621a85da9e8f006402e48f3878e23ca356c6ad0d3d025628180949e8b062c20a4f43831612ba7a0cd6317820e246a3472583460b543924f3f8056360a79ec79d051e1e3a79dc9d312e60a4c493498990620a6c4c44f3788422112794c047082d2dbe7948c55072a2dba3f5cf3713a50ef63e883bd0fd50f2e4b483cb13053ce65a485cc9e6f212c21589cc9e6b15ec4ea4f33809a102418a4e7b885239ea793c0111e4d398621b8e609e6318fc32485910ba93cbe05a822c9e5b17046ba4f2b8af60a646654f2987260e6c5b24f27802e0172792c049068d12fe09a80c286170c2c25f40098ac6002226ac52b06f5089626a8224947f137c51f420b8a42082a056c02701593be62708ef88e27096438949f7848a27da740c0271d0124ae272892a9d1f06947474eff80563bfa195c4ff06553b160128ec49dcb13747724429885610a2749c1070511393e1678e929b9b068c6e6481d836a393a382c1b90e091b5e33086d68933126440e4f2386ae0d746264f2188ae0dea78fcda701cd3c76019812501c9241627089049cc716dc73142a3846e0a8a13ec5a304f93c6e09d84649e3306d425447cf8322062c0b943c387860f1c1ef89b887870f0c3e783c50fd50f0e1ee83db07861f4278bc04b03390f3e1e78f1587a60f443f54f13869e0d746aa4abd81262af454b8aa7055209cc001420b84162822788c573045d1da60d181ad03521da2787c88511ba031c4154f0d858a0b1c4344f0b8a6201e4240837a9e13151c26c4f0780ee117c1bd4f058bda085c17182bd03220a0a781c29305222162386c02b04b61c32759c3fd1d653c060548ebc946700ac5194eff849e073277ec6e70d452a2e54587189dc302a47704efb80b6213277cc02f06be1ff26dbcdb706392a0601787fc864713cc191474d8e2214320dec1bd09ba2a0208bc1170e9a0c1277bc2571b9d3bd605a80de874f0e9c7754df18d6a08426cfc4ff0a212a2e2718a8a8cdb06c433083090cda37c2394cd9f0e513bce05a822e9de3009c6c14dcf89c6373a777c56b016a098c1174eeb8082140c198470d8aba1c346de4e8380720c4a24ec42b1d05125e24b849d1dd63bb64d889cd079a1f62775ceeb07920f2c3ed4eeb893a26cc1f087ca9bf313cc6fb4ca18152094c06648cb909220fc1e4884a8e5b02d4072470d9bf2160a04bc0970a89032e65080ca8df31be436d45e58bca1c3473346c78a4e0dd21a2c04906891a062fb8145057d0fa61718ddc86570d7c2708ee284ff137c13f41d38e5a160a07bc6850dde033421283e6812b01040ea40438982018c0de8da51196078418886eb0cd60fa41f380f7012a074c19585dd0d8e010a067c681019d38be0dc8e2e8d030fa437586809dcf16fc2174ec584b2053c6de4ebb89c6360a740c255029e28ca723c52706f138be35287049c4f096c0e54dc98a620dea056c4dd1dca38bc6c14061862202b4030866a95b7121409d848a950f12142458a1d827611a250ac5f902921222500cee70de124ae12c8713029e1cb43428dbc91a714dc4cb427584ea1bc2457c0cd0b020f9c08786b987f616ec22646958c8618f42c986228a5301dc03c82be890716dc740445380920d2a057c1e502820ae2004c0af047a085449581cc8007000c25a81c70d36369435a80088007084400186b90d420712105ca03041608dc502420b8a52281c241826508a63b7c17f83011186234c10588ae88a72874323819506da119c71984531429120e13282ff02da120a294c02f09de073434d8da50d6a1a545008a871dbe1adc0498647032a28141398adb0426155c2b18a151bc2119c1c38a2509e214a47624adb8126001c0eb84ff14411a5604982a90d2a0022524c4571bc10026108820f097600240f14a0d89de241601781cc841b0c145a485ca83b708340ed890493ef13b42af81cd042624ae35a869a920b07d450441db841a1cd429080930332063c180802f09de07d450189f70486029c0ed8a01140a09cc0e6869b0d6e1ad410984b90aae158c0eb8a15007a01045068905143204a40898814920b0bfc1b38403062a376c266801d03d522d61c38a2483b7029c12189ef09de00bc18588af140a024c0dd82ff05ea0c041398905116a24340e682af03fe076c17582ed0d460034439892b007e068c6e686750d9922be04982ff0602230c4698a49115d2a361b3805c949b068c7234a4983b613bc017830b0376073c7134a339d76033a518c4ef005e360a241c61d05e5083639a852109062b1c503820d07262b6a106c02f09de2a7451a8243039a1a6c1858dc9151a099c106485f89e21672106c09303760bfc18088c311a622bc1068a4c89071cd4290818f032a120c5018171047a099c42f405f812606ec17f805e90bf024c42f869584e6281202fc1d1039e1a54335851900be07aa241c7350a42120c1338521153e08f404982ff060207bc54782a9117b22f41398aae854709cc151448384ce0bfc2418a33047a234c1548a3089070bfc0c7819504aa234c46e82c70592219c47e8175090628ee3ca83d711ed28c65188a871b9228ec1c38a4896931b5439d4b258b961cec36a8308962f196c184445388a623d2535c4c509a6165242fc2ff060222f445f82c710bd1cf6167893a8a43148439ac9fb14b20e4c0fc8a6a8a43) (ReplayFast.packedGroup 6 0x9cc0e280030d3612ec6f850078b0e16347845005860216b43284dc980f23722801c1b709510bbe1778628a00316ac2ea4a7794ee07327ffc5b3082910b621688048af7266c474857b13313a8e2768ea28ae304bc74d456d8ae215b43284ffd8ace15943284ffb8bda0b0255cc6770bea14c415f40c3857a030c2fb85f107e52ad655c8ab50339169e2d485a709b13fe63118fab8a763eaa7fbc5ab1feb0cd43a18ff3832e0eda1ffc0f1084a0ffa08cc1a702313fc652888fa9fdf28141ca8aae9fdb16ac20a4f8d8cce10fc253434386863e347f5c5070ca13fa627983249fcf199c22184aa91cf0f7c1e688e6859b0b34169893a9fcb06b41834db3805607346d980c88ea306b43a880a08097012c1d84fe38ad20fca7f0c56b0461012e18a804b07693ce679c83089fbf00ec3154fd18a5e0dd27cccdcb07aa1f9a780c2ed0c513a1e0db8a71888626a633384ae931713bc780495d94e20712455c079150a3a1c0104875859222aa32ec8751f31195e32e8657131522464d4895d05aa22423fac7f519ae0d3c670470d89da1c32389c4e50e2524ae012892a9f8707947e84faf89de3f0a7b8c1a71f5d3d662f58f588b430a542d04ef189d23bc27a5c5b11ee136ee2f58dba9ce716dc7a542e985d239ca07bc0a901ed3ca60248f289fbb187c30c826e97632ec41c9839b07022e6a5c5cb8b1fb70e4c1cd8b7e971733641ca8b8a9e8b0e046674d37893a3d144e7441d932a266420e899097632ec41c183951a6d2ec65d1837d17613d5e7ab89cc9fb337842408d189eeb00cc7ba4fd7869e0d7468b4fd588e611dc4e34fd3872a2d8a5b3c37d16cd3f460a08fac97f315745fc4fcf8842270a7abcf5710953f361cd8381175537d66fa8e468dc32834277802f0dc13f2e2758c749f9302a46f44fc784de3e1c1344fc589c635ea7e1c4e709c231ca7e0c37d072631827dfc4e309d213bc6a34fbd86fa32527ddc55f0b053e762ae858292170b1c48548138526204a355c3a90d553cf62ba8f3c9f2313a40e64f379a5a3bac6474ee58e223b92781c59309ed39ee79b8e7a921704b452647fb852a242a3fac35d06ae33321a4c7f50ff502ee05d83488feb0a743fa4e7b906e3e444cc49379e0624dc14e8818885339ec21488489f0f02d40704f538b1e17527a2c9c5083e2132393c4ff14f9155632f85550e4e31f224ec49d1f0e21224a9c50b0aa921d643a82c905aa21f243ac953058e22a23fdc87505221fea49bcf03126520964128291120d21767a2826e9017217414889368c9b14147a9452d85e21a221c6c64f0c9a14b40f58f9d00e2067205fc80b017e0e341d1839f1a6d1efe3df82d70f1d3ee63a084828f5701040eb4117884a045a3bfc77f0f020b3c3d54fb7831612aa7dac335082d223616582cd11193ece018808a82b3031c0ac477f85920b543bf4fb1886e04a27d7c1a9033e1e027d6c2df057d328e5f28ca3048630c27d5c53d09b13e961ea87ba9cb710ec72d4f619f4a209a79ec0c107f11ef679e877b8ef61ef414d876e8ef70a5c14c877a9e7b23ec3c7829d0ed539be7378f3d0f7939be737829905261e32737ce6f11f53d1616f8f6094e70bac06c826e8f533d14257479b806201723c4c78914e60a7414a879c8f131ef43bd82910f511df63c482d305aa1df23c4c78905a21e6a7d4c18909593e9e0da84ae8853043c73d8429085a265245cc00f11713e9614d88da9f47062c1444f6987c21f2267bc2eb01aa05c2410c6450c923da23fac7f705261fd2406c821052620325accbcf004e2d6266fccdf19ee0d4c6694fa1859624e27cfc58b043609a27a8c64f0c9a02e47a84f9d80ea3e3a7cdc02f0056301a182c65b06093e66443893d059e261a68cc0b701c12e465c88d190712343249fc2c910f122262b5822c90d721ac470893f0596222249ac81b052620c2359c9350d653e5e6728cf9070e334a7cac95f13560a7441d4f939d263a227c8c42513213cde79b8423085a271279bcf3710993e3e29681ea88e311c44c94989931223827c6c5050685152e261854a9f1708fc6554f8393162224167893e844b3a4c1124881858a0b441698880992713fc649411781e2045a401c29d0532200a795c299123d391632d865f135505661688f831c8a05622a5c4c50a95235e1698f2a90d73e2c43582c711ad3e2e16882c510fd3e2603580690339082610485a49f0f107442244298852273a7c2c01d01c121ce063887288a7114c1b54f8383460b441824f818d02121a7bfc4cf09a6152a7bec29711f53dee0c584129ef3085c15e4f7783860a12784c5491e11087e10f82bc9eeb193c3268da701c139867928e60822f06a406382d1022d3dce31f86490b1217527b8c21b1c213dbe12c8c6c9d2f306474b8b5882e704ec0b94f6d834a1e027b5cddb08d13da62348191082d28ce0548a329e273c4c6a483571a5d36ee2408dba85f7124417d4f67803a006404e4f65842e37122f2c89f018e23e217dc2fb0bc93d8e27e85129ec308c41354f5f80920eca7aec34f18a524d614e82911269102e205811887d3085c1f445a181de09f2230c46708c204fc6ed43ff8b420ffa7adcde11ba13d6623e84669eaf107c4e1491d923a257c14989aa9eab369c08645cd8b460a542e64f53866a152a7a8c0bd033936be6d781189e9f362c5c58b7f070e)))) (q (q (ReplayFast.packedGroup 6 0xe5c579471b84ea1b941858717872e0e6c6d58039143d1b96373827507260c2c37283570e2d1b96373827507260c2c37287179d5e2b8a372c27507021b9c1f2839306161d643728da30e2e3abc1f18aea8e2f3abc38d8ae68dcf0f9413a83930aa2137c18589fd14260e0450b84fd0eb21b9c38b850d0b7e0e6c4ff8aee942f2b8c5808035064d284e1ab8361160527f613a855113fa0d841f285bf09be290c37d87150a2d27fe6bf8a1a93fb09d41c98aef137f0c2c4ff474d8922124c4df42758e9a09d24fcc2d51c451ff629384d88e9b0c2c2a7c0351b5513261cc8a2684eb132413a854f07ca137c3a6874b005e29b23a6c74d06fa2c523a6c39116461c6c59e454f87ca0e541c881f906fa153c26f8a1f0e36285c3a5802f15011c6e22b8afe8a9f07e41ca8a1287d70d9c2a7427589922bec13a81f914160f941f58ae30eb21ba435281f714b62b24356c0270e050fae0fc8a0b07ca0d9c57781f714b62b2477b86a30dfa290a13aca5b15f613241f284df04ea2bbc2df83eb0d3a367428984ff14f50fae1f28a5b09be2ac412881c684eb0f9413a8aeb07d628e4356869b1b521d643a68ae287d702dc3a68f1d15c608cc3ac86e90d4a27e426f81cc84eb0f9426f84910926157413a8a390ffa2b8c3ac86e90dca1a946d183eb000a1c6a13ac4df04e91ff60248b1889930c2c1f2834d06ba0d5c1b0831f15c62bbc52d874d09922baa3a6c54f0806133c1fb8ddf1bb629ec5508a39014600ac4fb82731561132626483e30de21a94024834d0d5a2c2c51c471b9daa2ac2264c3e30de21a940198a390d5a296a185c30b0e36132238fc665094d1c6e1a68e528d5b00ac713457d8072022a264c30b07ca1ff44fe83e509b6131418587fd0e9a299c2798a570b7e10642a88039099613241cb838114ba2c3c0fa8acd0bfe095c356806d1526147429c871f0e361c846ce857d147b12e428646ad83ea2b342ff808b03de05ac5498a3d0a3a1ab43824a5d8072123c037867714ba022c0fa86731e322b542ff89ec94bb19dc03780390b8a297423f808a94bb124c24789a513be0d945374a578aa200e424783970702298c52e81f500de19dc52b808b0bfe11fc24089ec93fb1d3453389fd0eb236a477249fd949627f45814a6789e61d3426d8a6714962cca533c5bf14861bec38a851309fe2a22525c3691c35291e00c80e0945b0da431549fd86ca386a3a6ce530e9a15442798a2714da28b44fe474d93fa13cc26d8e53148e0e6c3a64a4794da289c516c399167a291c77b8dcf15ba096c0b68a4a93fb13cc5168a6d073627f2516c4f309b628b401a8a270aa218ac3a6c36506d2283c50d84fd0eb216fc6d4874c948f1a6c6d4875906ca2c22516c4f309b60e6c516869d1b3a2b0c54485c11b2d28b61cd84f31b9e08cc12d82451496291c55447fd86161ff45168a22948f00ec6cc4a2d89e60e6c5a14a0186ca18aa3fec30b14ce13cc5a184c507ca1ff40a4839707022cec58885c502d605bc5908a4715b217fc38647fd861600e42798b43011601bc1c08b1086170f9418587fd09ee28042638af714b607e4505838315ce07dc5648ef70d361a8c6d486850dfa1d645218ae315de28b45758ec51472012458ec367163300cc585c12500b92c162a88af695a3170c7514a6f9b2a1042521c493091e3b9a3fec30b15e60e5c57d83990ff927e601387fd83f2282a185c3e514de27e418546f987262cf2185ca0109b60e44531802f06161be43fe8b2a8df3124c24785bf0df20c723fec4db005e1d2c58e84c71d6e290c12d87fc861700bc58287591b520c2a540c1f913f9292620184c70986376c00c8367062927e61ca89f8945b115c20183f293f327e41f28a0109b627f4524874b005a0df45168a5d14bf05ac5274a4993f227f42628a5f0b8a0df452e46f98df210ba4fcc3e51402131c26284db005e13dc3a5839506fa292412b825b13f207ec56685c515a1292626d8a8093f3285c4fc8a49142529be1f28a0114dd2bfe24a84910926123c4c989af137e271c19a843306d529be26d8a67005e1d2c1c8839506fa29ba3a5c31d0e960f8a537c4c514462cec58885c516410f8e24884930aba0f8a500c4c3069a28041ae835b069e2cbc583804904da100c5908a6f0926157424883e30de21a1c0878125148e2afc0168ca094df1e6c1ca8a2294030d34261849109262bdc1ab836115c62bbc024826d08062bac2ae8a6f00ba008c0198a3914b6096c50083e294df123c21e8437156217044e74a4f8062402213ac25b202600ac13a4a2b80de00821f2cb372016293c248849316162bfc016839507220e4c1be8a2b167e2d2c58c85270b8a2c9c05483e51b461b7418e84ef14dd2c2e01a8dab168e402c52784c509e62d2c1cd8397070228ac59f8b190b8a2c9c729836516161d6453f9012a01b01a403783b48eb312542498758966f2cdc8068afe966f0d348058a4f006a403c59b83250986136c5a38a6f06ae00ac585826d08062c9c80a8da3202540563508d82a027124424980a907c9404605b8020a01f0d845a3500ba016403c58c500ba0162bfc1c09010a01f404c8078a2aa027402c57f839b2021403e8058aff00de403c0b58b3f072e40466fc8b4aa01f402c57f803b011540361ae8b46a0170e54515803307220df459f8b1902d64026037808a9be3) (q (ReplayFast.packedGroup 6 0x17343a647c38526384449646038922124c16182d5059222946c38950860b180c71083048ebb15e431a817d0c5e2c922e6c3ed030609d42b4863f0c7a1d7c19a85cd1d7e1c6a2e6c49113251026247818309220fb431e863f04ea15a424989d70ebe0cd43f3418384ea15a41f6863b0c7a124c247818308ca06442e6840908262702204c3ed0c7618fc13a8569030611940c983b709a6102437c8613134917361f6863b0c7e09d42b4875d030611940c48193076e131c33284a91d8e1be4204c3631d7d060e249848f0812060c2e6475d8762284c1da418388120fb413a861508d6060c317849308fe1d743e1897b114e27bc3f147c389260f643ea440987da09d430a846b0ad218fc31d863d0c6612340be875f066a284c1da845f1d7e10244d8847f0e36265c447899b12b21f0c4fc49b184ea3afc247871b1329102630a86410ba2128c204848a8ebf1d7c1db4409866a10240d9844e933b031c47b43ed891e0fb43ac496f83de1a024adc27509ea1c6a1f6c99107da0f4c4ad8433133a0fb24adc4af031606346d0895b1f4e0fb4513846b0922223c4c9895908fa26c44cd495b87a60fb651382750922123451c84af031606340c787d707da13d4197871b08ae1f0419a89fe908f124421a89cb086e211c20c82750af218d40be81850c5e256c4b74a39886628e2513c4a7132210cc5138a398f820f443ed4a279322129c21983d3133b0f644cb48518922124c4bc829d10a10dd613a84f509861244249899d04da0dd250fc14507c60fdc50f44c989922cf2511c145143f17dc15e4159852e056250dc5ab08721d0a50bc54f06d527862418f3d1b8926d61ca8a2692230c245a485c88df3244437c49a589e214fa4adc29d1e9924461c8839715f51be637c8af2880f101c4d148d3853a256a3fec549067e0eda1bac37506ba0d5c57147e9852a244238dc71b15de0d8457b4317862e13c43fe47c387262c1238dc35d06b62cba197c27509e213d4185c8d3162a0df457d4275934a1c6c1978275095e063c0c6818b0fd22644185848d136a0fb63aa87530f8627843248f0907da104a4f0c74b0ca20ed42d7836f09b126d638d832f04ea1fa4253847d08d63e9c1ec889f12e627544d8c1830c5e27ba4d2c71b0fd20cbc13a84a708fa11ac7d38495030618bc4b289b5112e27bc3e54275892a09d44d9899f87b21f2a469c38107262b9a3f2c495131e26cc1ef87ca84eb2644197830b0fc20c7c197899104ea1f8631f863d1fe91f0e26784d1067e286a13ac30b0e3619943e18ec704ea26c45a188d313351f0e1858275132218fc1d88335063e267a3aec7e507b2278238dc71b0f86124c24787e10eba1c6c1978493091e26923aec71b0fd20cbc1858493091e0c643ae871b0f86124c24787e08ebb27041f6875d143526964ff89c08fc30cd44e045cd8b9a1f8209fc13f00411f0e2478a170f860f644d24a1b9e120ec41db836f032e3ffc26c4a1786160c7c4d84a1383260eac23449ff8822103c0cb89f58c920eda410c9a90b563dea3f4c74d092212543f4832f13fe208419a89ae9043125424888210316063420a8649076e26ba410c4af0c7a18fc20a8ff3104126c61978275136127be16a8083149926c6597835b15ed1fa624887e91325208624a8491135d1d7e0cb84168807064c23443e3828a3852197c30b065e0f8c4f789b9092a124424789b10eba271c3af8335080620841f68f0893df0f8c4efc493091e270241bc665106d267e588837d15ed0f8e1f1899189261f541ec89c2906f11f47d48f5888070ec41da8403067e064c3a584688fd31f5c1ef89c88e9717bc2f984d887c709d420c8433086e10d437283e313311b961e883d30fb50f8e31a817d0c5e20dc1f189588c0313b430082571f390cbe197827506162cec1c8839915ee167c51145cd87b2277a203c9e707cb0f7c3f443e3853a3ce21bacb07069e2bda1a1c03b06490cbe1a183e504ea0dd422b8367069a12542498b0716420da457b84eb0e960f8c0008a7f065d0dd61ba874c86870dd41a1830b063e09d42498b0715ee0d3c4c8434386ea124c24784070686267c1e889de868711741ba827509460d0c1d4826d091a141c4fa8650868712344fa8342880f0dd42488493133a0f444ec437584ea0c2c37285cd06ea0dec0088407064a2bda203c491091e10cc2438485080e278a1bac5cd0dca27bc1ba8a0f80ee0dea4ffc48f0922271a4fec6490752105a4f7c5cd0922123c25289c6925f0a546e2892e86eb17343728491091a123c33b8375138e10cc1ca899313de0d3c507840988120eac0ce45cd84ea17344df847f072a293c51149bf891e1d664e683d90fb11b9e0088f848b9b115c373848f0b9a10e43ac45cd892a123c4d8841904ea05f40c2862f139e26e421d83351092120c49285cd052a36ba4dcc48f0eb33c544ca46e784ea0c2c373471b892a123c4d846e788660c7c57b46e58a4e1b9413a8b428dcb09d418586e51afe0e6c51146e584ea0e4c57b440787b23e6213ac491091a123c13a855107261b9c372871b0eb227cc1c0839b15ce282c4df840713fa14bc2958651094626e419a836f0fcf26841e987e69373125424789b893fb10244f9848d0d4e19dc1d5845f033a05a452749bf8926270a38dc71b0eb326fc372471b84ea0e4c3ac46e584ea0e4c372871b0eb3) (ReplayFast.packedGroup 6 0xc041308265153e28dc55782af0562029c1398213097a1584335803f000a052c0888db2800b061c3698699000a246463e8538800b196432982a080070bfc0018a8f150a07c40f78ae515f20e3c5044003826208cc52c809303760bfc180800305522a7c764852115d201940138311000a2bf4777856b155e28dc118814f0152004c00c81c50d361a8c335868500823b840648ae115da043c546400580060aa454f852114b2009c18082ff1d922ba4098823309da1c0c2ae86a10e421b0c5578005001a170457a400d95320a82002ca5900060aa454f852106020bfc7648ae9004e1c0c35186851d8a28dc05a813104662abc1978aed01261a6c35b8da50aba13b418880650376001426081d103c1001604984b703ba075404a803d163a2b82001c30105fe000c54f8ec915d20c4452c8521004e01940988233012606ec4f982f5155e071434d86a30d42369433e86c903be078c10081ff0a3e00140e7827904ee003403080a3046215ac57e8205029a061c34c83030bf60b6a102c2dd010a0b642fd81ad0e8d00162908131155e0bfc32083010c962bd4002826307c9001603e82c305fe063c0ca8301146e05c40a7886e800704c41198a59012600145578273038e12cc0014005826208cc52c80930d361ad455782731be20014107413194b2024c17f8301081204c41028ac7047a22f2102c13114b207b40fa81f7151e282457c8ea11b4a1a6c77841318812296417f82051412009c0988243048a08f451b8afd158e07dc57c82ad05e6187415542ad83ee2be40b682ab87462bc2102c1ef03ea0dd2098c30105ea024c4f98a5908122abc13981c5115a22fc34d86b70d6a1e3446481ad011e150c32f82050426001c09880ab03ae061c33d85010da61c3c1558fe4840b023c0d684b90bc615840eb86390d2e1c3c01f86cd0d6219ec7f282ad0409102652c82ff06022a7c6ea8ec90a4239941158ae9004e28dc2ab871d04b6043c7188ea287db028c17f83011d9208a412f8ae9015228da1f2cafd0baa170448343759db22b1a197c2ff060208a41318eb915fa155c5684319872a0e445df430b9b4e00cc78f80e502be370213ac1a9035a1dda106c1b7025104ee09d81b508fe05d20bec5ab081d03a607489bf02fa1254249820d02fa1f92106c433135903a60748275028713d42a740e982fa125424889af01d209d427884c502fa0cbc353814281d326fc38d827501d2133c106818b02fa12544c88de5131d03a60be8495092603a418589ac862f11fc78c430b84ea15942b4856709a626fc18b817d1042104c0c884690d4e3a7c0a140e982fa12543ad8493092a09d40be89bf01d20c6418b874b0616136218bc66508fa129a185c493092a09d40be89bf01d208340c7848d0b2a199c25384570616148c32885ab135903a6106818901d2165441089ac81d311f4074420d895e12a44d486150b29050e10689b515f504fe0a1813e860b00c4515420d87360e4c50541838e960c5c233417d83060fb410687e102fa26e2106c17d13bd060e13a83ed0ba205f40c186150cd10616227844b066a1d7a0c1c18507da09d472e81830df213c43098ec683070fb40c28e5d030609d427a859f0e2e165430984c882fb06140c183ed04ea199c332817d094639741b789a50df213d42ca417d93220fb43328667030609d43f0859512b6266413a818307da199433381850b2a3a7c3f08ebf041a1be44ad82750af218cc0be862f08d611fc4cd8959111e0b54182420d84ea060c1f686650cce06142ca87e112b609d474f8ebf065e1be422b8db912360a4c4ac418587da0f943328185041a16ec0c182750b2a1024423885108820dd2204c3ed07ca061410681830922256c204885100b60dd2204c63d08121f844698838880f371479e8db887cb123c24883ed041a06143f38491091e124c4eb863f0c7a0cd472d875f10a63cf44974185841a0fb413a85790c6a12440be862f0926123c0c289d707ca26843f084190b961cec36a830912f90f960c2820d0922123c1f2897d0b9a278a1f2c20d07ca1cdc39181850c6e1244317848f12a6278a1f2c2750af218d431785cb06c217220c2c20d092612440c289d912f2173413a840709e22b0a0c2c20d04ea15e431a849102fa061431783e5083210dc2e5873b0daa180c7a6882c8c0705f4317830887cb0fb424887e107ca264a2e6c2750af218d40be862f0aa22442203c3ed0cca08342dd81830b2a09d21f2c3ed0cca08342dd818307ca09d2106c18307da101c2e6820c880f0fb4203863f04ea124424789e50ba23fdc3f345cd880e18f4248866712fe102442a82911ce624c2204c437020206dc7ad8128841b0fb410684078922124c24789d70cce276a106c20d07da18fc13a8491091e27942e88ff713422afc1b08ab6841b060c1f682750922199c332820d0fc2268c1f2c95b0b2908361f686670922279c21983e51345060e1f6863f0c7a09d42bc84910ad615a40c184090cce19942e68419041a1d7c19a84070812173413a857907da15ac0c186670cca106410684370922180c6e2868d053a0a4c40b468d8fd220b2301c3ed0812199433382750b9a15e42b581830832083421b86350922061431785cb0e721a343ae882d02321eda106c63d0c6a12440be862f092627744bc89db0c060834249849112f21f0c42845cd8306))) (q (ReplayFast.packedGroup 6 0x393a361c4110c7a3d0a358c5ad05091a9e35b866a8d3f04e415c46979a2a0d4c68f468d869e0d746a7467d86ae34fa28dc1b909d2146c74681cc8c07095c12a8c1a86eb0dd466945fb8c0617ea33dce7d0cf634c41c78b9c8cf70e1c1d08baa8427085c14282830c86084a335c5030f55194e2ea82158c86188a0fdc21503f5078e04181e28c8f06dc7f346398322062c0ba4637836e12b231ac75507b21d9a319c13501aa05d2317c1b313d5180e16a82028bf7080c4408ec082e706cc0b945e38ba219a22e6cc5719b6093c60545cb8b96095c0fd45cb8b962f541208bc68b9708fc12c8c2e8b93185c30886508b8b1644206459f85ca37f22cbcb410742288223bc46d08ee226a2c1c3a107122c4a2b4c5230a4a19422b3c39107322e7224dc4ef0935158612882491a41150e2d685398cc6176a28fc59109ed14767c1851d10fe0b544aa451d858e21d2280c16b1e3113ae2758c5506fa3182275c3930702313a273c4c50b2d12463338fa688cf119c2488291051a2382264c24f0dc10f9608283e4897b2a1416f88aa896f192431f85da85eb026417a44b39f7e3ebc62a84dd18a5128e2c3858d09b1126e0178db6892b31a42e08c6c89273cb46b8449190120a2c418448f85ae250a246c1050825119e464881b052e2452205c16d01cd10261cd8b7283ab07542048bc087db0e4c1f6440983aa0e4c5d043ff9bf6160a1f6c3811a690f962d58412874706dc2574375872633e21b9c37d19d10cbe1ca8b88864f0e545b0431989fe31fa189cc3b0b7e30fa181c0870dcd0bd61b983b485bb18644d242db884a03c420583fe85b313fc77142b18a5e11741bd42af8ada0fe2156c55d1d450aae27a859c853f115c1fc4215848a095c12d8bde83f707ec1218255196107ee601823d17c5078e09682cf02ad018e7dc8dc480bf1314269859c801300240318ad280130024001818f032a0b0c0fd8a4100be08540f1814f054a286210ac2a502e1078e14f81e305fe19040c78215095621a4150c3d510d5085610a805f0586002400182ff054a186450c8b3103fa2a141c78b0c853f07ec520825514c1085602f81fb14820b0c0f1800900060bfc0c78195054a28640b8814f0407218c440888d10ed017e0fd8a4103c60bfc1808b3504b2298401584ed0406073434d86a10d4a1c8410a8b310bfe1c4c46c8757119a22c458d8ecb154a029c2af82a900bd08560fd8a41166a096410182a10429080e16180090006191c320862309e635fc32382c30c82188c2fc8a6103f6290459a825903c6002400182ff031e065450c8171029e21843868b1b1d962a9410182a9152908560fd8a410586078c17f818f032a21b450c41fb94c200240018e0303f5017e02f8a9483f72cd417f81e306023994552823d0586002400186470c8237e459886230bfe23f20f9c8b70e5d078e0f18aa51d962c6c11981990336063c0ca81fb166a15740f98ad304be29845208ab509da00ac0e686a10e4228fc59641f383f62cd40f18aa51d962c6c119800900060a7c59885ff042a2904530855d03e50a7e14f82a180123a0c001429f83f62cd40f18aa51d962c6c004800314320a7c5988df91482009476286830d421c0c530429f83f62cd40f18aa51d962c6c00480031256290410aceb9098e37da0fdc1e3154a002400182ff060213d42b5823100260c4c1938b3107022c320f9c4ed005629da0f1c1e300c6081c13341e38012000c701806300cf081c134406383ee2cc40fa839b143100261c98b3103ee07ec530829f154a00bc277839316622b4c0f982ab054208f40e6869b0d6a369403182a903c6002403384bb16362c3410a856908ae028c1fc41f394c20a7c5528ad3047a0e4c598802f012606640cd818f032a28640f98a95055237c455a42ab873e2ca20fdcb35072a07ea150c1f1152907ee53083931662286415081fb15a50a861c98b3103e62a5414f8aa50abe091401784ef0e060aa434d86a1001236943908b1b00ce2c3429385c51d4e2ca214fc31b072a148213dc49b1c6d09e6263853e84ef1acc42d40cf81523a0412a84b5019d087e01990108427064415e420f8be2087a105c5ad0bb507760ee8bc507262e92102cf3d090508061b48e5283ff0e641cb8ba283c3138c0e341df87060e5462741dd872a0e6c6a541d5872a0e6c6a341d1838e073e77e8eea8377149c1bd414d9a1e0d5c684414b841627ea098cf55033904460888b7f06fa2e02088c3950706333a064c393063102ae79e8e3304d1025627784e319ad021627384e109d635ea032c4e11f9501861cd83931739010e1c18d62807f3f345dc83831ab900662d68286801b0864141400b8b5a382a002ce4102e1000e18082f5012627cc52c81310466000c56381ed03ea07dc17582ed151e282457c8065001a2bf40058aaf0a3a381434d8da503c61a7c37186a10d861a8c33e86b5170a07fc10084e9004e0012005c00d15fa29640018ac703ea2824098823303ee2be4702869b09d207b4547851d004e024c0dd82ff06022a7c76483ed15d20c442ae8042800b147415782b10abe09cc109800b000e02ac13d80050032068c0cf829e803302140d68870801b000c56381ed151e07dc57c851d03ea28240328a59026208cc702869b1b4a078c34f86e30d421b0c35a8093170a07fc10084e9004e0bb40dd89f305ea) (q (ReplayFast.packedGroup 6 0x2e3a50cc367089d146e31a8a18861f0c3c28d4a6388ba1212530c801173d29660c8807b103504c642a81308df30afc09e897b0575052e0a581da8d1b04fc50741df83be29645b2437f87320dfc1c88b9a821b1d24086467d842e38421a5c01706950d561aa868d0cfa34a21aac35b06aa1be252ec02d1699296e1ad8dc28b6716cc284433b8b660cea52cc1df16cd295e1c88395170d290e1c08bae923f08cc2cc45958986133c2ca48279f7a323a408c91f107a20441498826923f3b5c148829d123d290601d8fe8885710ac47b45d38b4e174a51cc9b91e4d28de1be8bac945702e44bd4a279e463d7462d45e58bca212a50cc04d0629284e48a859b098616e2505c9fb0ca1150661e854117dd26862d68736919b233441048a591be229441745f18f6a1dd414887a28a4b14942f884d884f709ec2d984d88f1f26844c2478d8f1e1dac148878c93e7113c8008448931b20ac4b6841f12e120d641a898c86770cec28449138f6a1f7414987a28fbf244c4f989848faf1f5c23787de835706ac3b744939d0a124a504c97310960a4449349ff8c6a0d1a4fdc5b50b6213621dec3d5077914be2978650877b0f5c1de49f98e4228fa2a0c24319510bee2a082fa92132424147896093e70a5441749e393c627cc69385c31a3d27ce2e085c71a4127be0d9817093d70d74661488f911e343c1ac8d08911f0d441af8d16829b3f5c0a64471932a11c444749e78b4e17524f2c11d024606724f1cccb198e16fc66249df8a121bb23d3c7a705221eea48cc9df0c861cda41ac919052a20d2231c463090d277e2c786630c4527760c9818d02e9276e321863b0ba927660b481610339275e22285b893970874010442f893e10ba4e2c24f1d790436086819c9383332c12d8be4937f184c48a49b9823e049c0ce49b584a6312a4d8c855033926be05a8020935b01147af49a38eea1e5406387848cdf205c337479f8f3e1f1c14987b093430a3c489496b827e119249ac07b00411ace127825318d909de359893504ed248e4b582911245264639d841092ff01dc03988e492af255c1e6895e92fb096c690497b8ae608b20a0c14112bb04f40104121806e046c090891712ba022c0ad874892f30c0407f819c848f1a0479e41fb83f6091c5e5440386de17cc20183b892bb1d4c48b8037105a022a4adc66508fa12aa4aac1b702023ec2379c1930de636342a383b692a7137c6cb49519bd6250e73983f6927f0074072493182b60672082c4131ba20414072492f80ea0672496c5ab0872176a24bc4e9038d013624b804c8c6b125c31a4755892e1d522b4c4970ad10abe24b82ae8c5f125c31745c9892e1722098c49702610c2e24b830a8177125c05d492b892e3c4248bc4971f1115b624b856c922b125c7fe4911892e4012472c4971b8115ce24b857291b3125c73c4821892e2082469c4971c691d2624b8748919b125c6d34651892e19420cec49703391ca626f87290b012326270831c917f07d4137441b883627121ffc55d07fd213e415884f0592208a45ec69d1b3a3b7245bc4cf0b35102e05a840a8edb0a2c3b648b18eda0a2c3b748ad8066016c77a48ab8066039a453c1131bd11a9e353869a914b0a34489488d8066037a160c2c105e522061fe85d890ff009c75146f589da09147dd45ef8bde2252200c6f5080115160158a7c884310844e04091812215122ebc6490c7e15242a384ef0bad17be49f888289df16442c484d887ff13bc01783fe886b199c1da83b1031a12bc21f84350629078e0d0847b03c50fc62f783f11e3501360268f1690ef05142fb82df1ef121d60a285f71d2a0fdc15e42479896091c615486f81360082171c2e310c6079c34a84d890db0224043873a83e713b412881f3147d219e00080070199145e324863f0ba906e60dc895c8a2b0bc40bc44b18a2e12c428a46358a0a3faa25ec6350979128e31a84a290c718d47d5421f8c6a087a0c1c63503050c1631a830490c318d47fc474b8c6a1d2a09fc635027d001631a800490ab18d472045a78c6a169a429c6351c2d214631a9006908f18d472148398c6a3e4a419c6351e1120c631a8e88905b18d470f48218c6a3952384c6350e111bb631a86ec903718d448b48178c6a20ca39dc6351b29008631a802089b318d426c401f8abe1cea00ac01f002a03923f4c38f0742321a3f3c1ad06111d6e32c875a8b970b0c2e544d788723fda08bc65b022d089626b82248cc30994700406589de019232bc4e31dfd09d60d882748afb01bc2be400d8206003217ac6610cad06a62a382f4822f0a7408b415983520562112c5b104491f96162888c8f8704d467b47639bb612623a9c75307b21d8a3dbc6651c51061e07481868f57199c256476783861ac23afc07d03f91d765e9823918591d6e1648fe48eaf17ac3124609838607041718dec8c0f182431686068eab173c2e886508e9b13fc27185128e8f16a428440cb805a02a4065831c858307b4160473b848a3a8a39cc2cf11c906960d281a303421ee2231c46908c617ac245414f829e0b4c16888a2829f23f416a8866819f053c06747378cc63d4a360c6c10d391cbe32286248e47199c21f85da8e3b16b4144471b9b1e2e1a38bc6430c491c4e16f821704cd1c3e0d981710e07064409446f986c234aa36ac1b70da91b8e31e84ae8dab199425746c99cea) (ReplayFast.packedGroup 6 0x37d4363433f867e16ca477c9e9082523b6477879107c223b2583c16702be06724efc9df11dd2bde20e8db8927f004449f4a9b8d8e391c40e86e694a7057c06e873b03391b96372899707b21f02507c1df09360e0a39dc07b0e75277e1ec8790929f1d4c29e894e92ef0f7c47c4897913e1e163c283cd112d258e3328636929f189432289de9293019427684e31a910cee322833a85770aec15c863b031212aa47ec56d1bbd23d64a4896288df23f423788f4859b0b344bb82c5129d11de23b8af691430404209863d114127ae6dc8d369143190c324827a883b228479e441b88361072450c6810e8108ae13c84890d0208aa44cc899114127a632186490c9609ea210c527141d106e20d8420932b265c3e083e1132926063708b6b073e319a123c2471d910ade47c83d90f2907ae03c82b703d525d610b867d0c860aea494c47508da260414e89e891bf311c1278bfc8c4305b431048d391be234c14c828b1251237e469890d051e25d2463c3930702342a3c7c1930336146a149c78f11f6237c14988c691a723ec46e8293118516e64698b070b7124ce37686228f1f1e3c1458299126525864fd8e0a921315ec0ee480390062ab2460c909118124be038892e918323ec460829311b516e646985b8925702d449549038b563d22426c84d10560a644024295852a240a458c8b10f1923c65c6839519b50d2e0d4834a914739cc73d844d00c1222e0da844d095d21c62d488a29007294c11e8a9a8f7f288c242478192c2200c4f588fa8efb1df43df878083ff07fc4784349869221c43fb8295111525867b08960962701cc1bd48a991520e441c98d6e9623122c1bf4a59832e29624c2c0730339201e6808beb04b630e21c5c80705370a6c1c5882e85370a6c14b8984939f26ec3408fd090b3090412c8bdc900f23ec46f829d100d0e2e14c8858870b0e141c5839d139d2c3e3218508870b336467f838519d5272e7e189cb057512361188ec909192c36044808710a50e2e66a838b199d2c2e48b808a9613079c7d64b0783ce1362582c2691d5609ba581c00f06292a365468f4519b12c0667485bf19d92bfe1328dc69133109444c4afd8ac21f72540c5510961291e4fd82889383364c4a948a38b560c522dcce2b09b1161632886350b7115fe0078a46856b250c7644147856a051a25ac585096a15fa2b0c561188a09346364895938230c23eecc37198a095c67d473d817a08ba35fc83307610b5e1ca8d10829f053c54088dc83ff07fc4b182d711050bce74a82f285a71afc451873d12ed07fe16982d11129032606481fe8d7f1afc45147d58faa1dd421287dc83ff07fc6a2839b173d267e1df899e8eff197428e83e10efd2bee013872695f3252c70789c695ef3f5444e496d92da25d4212882a95eb10e47f64af389da35ea578c55118a5174e29d85d28b97172c0fd42db9386212c16d89d28707342c1c18b8e95df184c3058a0a95db19a42b44a9f83222a7a102c20508952bae0168dfe95d31cec2098367082d02f605c80bc890736e41b3848286770cec3764acd8cce19942cc420b8cce082a38dcd8f0e362b341c28b8086a30d4466f429f9e42134c14f4ae78a560dea273c2dd0c32139a179cf1b05e52b9633185d48a5f3dfc48a452b8a5614ba571c4e713492b8634e8d9d0e992b761a78c0c95b32a2c3a64ad580be2692569c29d1ef90e361d983b1031a065c1c64ad189863b42566cd8f16fd0d465668cd706a233824f3c53d13cd2b361ac835f19992afe0178abe9593198c4f34a0b8602282a49ac85512692b1e5068abf0389174e29e85d2958712040bc491985da2462418c5ad106129760148a5c957f009c0158b56956f37245118a848aef0edc32486450aee20ca49cc2d512712ad61fb82668ba7198c2e948a390f6228c1648884883f227444c841f0ff12ac641983b6955f190c3228508955327ec429427989a609e2552cb59004a2daa550c6e11a7d2a7e0c58170800b1d4c0024a2b833228aa201c54708052a660818e0c952b00bc74543f988ae13141bd801d098e0fe209ec05900a61d4c01040c3827a030a067c02b019d211e0e1884690633ddc418454589fe1512549cd3700110cbe1978cd6951f095412b8bf080c301846a0839517712a361c9837d19d52a26298868d097924f60d98de70cdd2406544893c915335041cb8d3c90d322a448082d305aa21a2400c2871eee206a1ccc39907222e3a1bfc37f10012a261c8839719b1261e1938c329203237c16b8886915322a44c382d112012a064bb82d7110929fe6ef846890a73ddc4294a7b8aba07ca530c29b12e9295e14c8297109927ae14b883c921324241458f2a91ab295c46a839916fd24de61b849b19a5207e14e8293103d1f7e49b87de93a327ac66348a5914a20664e88807051620624e8c291052e231a4e7c38719cd24f667f839319a902f605e819c884310844e740d381a604a246aca5719a921f643e88d511be0b2c49e48d59e1a0b4446a487d910e3c3443e48cf827a0ae23f2c9d112960b244b845678ace2ed41ca8d3c8e731ce4467448f8fca123a107ca85041e378a51bc73b0825252616389488837109c20d48f190ca236c16a88f0900329844008a3694ef16ac29c427b84f61942537cf510451174e2d385d30c161942536c0d501ba008206dc0db01a60082533c3930736))))) (q (q (q (ReplayFast.packedGroup 6 0xfec140814f065e0e544c388f118f6330c66686ad09fe3bf419642818fbe0f5c3c441df960a25f473987630d8d061606781f903be36140f881770576035406e8753030a3b1c03d80530041061606781f903be36140f882bb02ee03540c2807b0279061626281f9019e077c6c281f104f205dc15d80dd0ea636340c28681160a39b4102c3ff1071061613482791bf208cc1a680ab0d8e061458282051b7234dc468898103921f94494884e830b3eb43218645076e061419a8d370acd077e0fc81f104f205dc76782bb019e1d4c0af84850d022c140ef827915a23b1c29f874b0b6e29fa0efc279090a1a045828ecf04d219a406a80dd0ea60a040ef8b0685030a041cc881a857709bc0bb4223811219ba0bbc05b02ed077e43783bc82ef0adc1118279093a08ec7798ad10ea6033c0f889bb0a4a13cc34081f902ee24fc0dd811082ef0aec067822304f2127411d8ef302722b441a6875303e207e44dd86810a4a13cc23681b502ee24fc1588a0f0492077a236c38b090a237c2e58475125211b442b45cb988e0944691449d849a0ada15dc8fb11c21ef2126c2bb0b9609344da8bca849b09341258bd4857722545478c3f04b22f22028c05700a20082150c63d13d1088e02d80cf1b9628ec11d822305422bf40f88e3f0e8227ac73b42a18446033c6e58a3b04760ef40f88e3f0e8239dc24c820588960cd41024223819e372c51d83bd1ce2088c6e58afd03f21ca454f8da10939088e0678dcb147608ec1de875303f214f429d817915862a7c30b844b1e7a27a47da40cf8c9a033c15d88cf0446201c44a877d07ae21a2111c0cf0c9a233c1de823b0ea617ec15d853b0a7a25f411182a092fb27ec26c883312db0cdc284494f87160f5c3de48df849a09246388c57073e2dc2467c2bb00b6038a150c80705422252403c0cf0c9a39c414c87f993060f5c7d247dd835e3db2326c0cf057628ea301c525057d09066628cfb048232922fdc2bb019e016c3ff80e303e228ec44a82a10d02121c23b88068b97093c12482511805152e739844a883b0cd41de43ff86e20ef21ccc28914b211741b8854b0ca108ae61b8cfb19a60ffc677414f96c22e345bf83ff1705033e115805b057610740fc836901c619341a680e308661ef44cf85cb07ee053c2448451019d053e0a7839911bd0aee02d897c84571f74137805b083a08ac0f882bb029e17ea294c285050618f47db422b8fba09bc02d841d045607c430185291cd204f2301c4890d020b4c2fdc2b70c0617ec44a422b8fba09bc20e81f10456172c29488fb027a278c4678202857708ec0f888fb05761fe23eec05b00b23f1c02d841d115a223405981f105721f72476cb0119c921ae3c48083069114a611d80af0a511fe610189e28fbb08ec294c20313c623ea20ec52912fa1072294c6650e9d1076332841d0a520e8a2b0ccfb198a09645f4441d8a7614f429481f10ac20adc11d87dd0cca1d4c071841d112a21ac3fc89e90826103c515486b81c622543ee886b0ff325b416887f890d72bdc6e245618f7a267c2b0823b0bf71ffc20e8db914ae25b2294c44112fa110407181f906d219341b4844101c61d4c47686650f7a267c0fc81f10a7a14ec4fd83d900b20d9c4a782891552184452c852910d617ec128824f1805267e47d88e187b2238414e880891db23b4220897d84de00cc7e348ff8f120f6413b48ed86d211043ff80e303f2193615b8895164e23c2301c8ed0c063dbc5e7440f8c9a103a479c43f09211e3e1d883b30c7e267a3bfc19b0c9e0ed232ec18d0f1d14763bf851d07b6197209bc3370a920ec203dc13700f523be4dd8f8086770cec0cc8ecb11dd23b65fd897d1889239e1da83b30a920c52448c8ff11d9223e21f889107691fc60c9868d07651e660db80bc8f271e4c47388f28f271e4c1e287988fc73bf41d347cd8f9a10943e9c7d307b20f044de47d38fe20efc3e947cd8f9a0f641e089b68f9b1f8c1df87cc8d871b0c207453f95da14fa3ecc3cf13291f5e3eb87d88e931d4c13c8ec70d7e0ef234bc88f0d2e34320b2c16502ba1d224a4c35d15b91f460098f4680cb25240328c5709be314a1ddc3d107760f4c3e847ef8fde0f541eb87f2963721bc1db40cf819e2c6c2fd839517e6096c68940cf964e2ca469d8c0b174a033c62b4b2989360e545b84b2784b2095c5a68395179923fe593879907ba23fa593c3df07b61e5a592c2ff04510f261e487ba96470cd404e42db92da1f540d682da9643079410e813c963b0c2c0b84b1190de0c141d949ed831a12ba16dc3d905b5267e0c684ac9133267c3ed83c113651fe644c87f892773b1c588438d950a0e321e4c3c90f7124e6001849b0e6923d61da83bc885710ac47d413181ba04c219dc33b04f5234662286e11a1922460c689a8910b2c1c2bf4613810e0224010452f8c2614bc2cd473991a2236c16388648597237449d82cb11090ef61de8eec85430a8443e4729832606340b845ef80e6391a167c93f01ca206c05a8286854f17bc47a8939054e0b3c2f745fb9fa63102247c4ff0e51080e39c82030bf6123a1e4c3c907c21eca39cc5fb0e72080a3bfc8910a3a1dfc7b44967879a259a4c1c98307b21ee23f7c7ef07b227b2437c09910dd21e616288788e5f18fc3974981930234f258dcb6309362e3a58ac63f0a111c5e31e87168b67) (q (ReplayFast.packedGroup 6 0x34425f473987c21ed213ac275061107461788dcb03a21f6210ac63d042906060448daa814306b40504157863e18ac2618b02813f060404f815686270c4c2e385c318e91cc639887388e4710fc39185c50b4d1cee39e8f67045d108e4ab87b0823303c421181188e7310cc19a87e113da0eda398c3350c7e192421987a88e5f175c1db44098812323a38dcabf14b91b263648dcc8b07160c45a8a108d5b0a4449046ab87262b02353c25f1b3119a602e8f291cf6113400442479286091a04ec045013919363268c931a9d193e4cb898f079a1f020a9c1a10106054a1c4c389191d141628286aa8c9b13f42818c968c1720b4094460985d21efa301c63f0c8a188a069c0fb01a517ee634855118d517d62f6859d8cca188a2b2c40d0a7216720ffc1ff1bba15922f9c6350629159639c856505a221e22f7cb8b0bde0442061c21d018515a62e885cf0ad21c2414285490c161d52210c6190841172e1fb826a8b673dcc7988832868713d41a144698ea6180a05ec0bd04590ea62348645075115ce739800b088d159e26188b688c317ac2304085810a1cc22b2cfa1110514fe3208e56817b3dfc0ae4075860225e405e8074828f051c63984e518e9051e27184df09ba31da03ac075028d14be0e68f9115e514263458e06835709d40d541a784ea14240d387b88a1309d40d5882e85af299c16b44e78c462c3c49942d785ae2e521e5cc1f07422d6a1e4cbd907422d3a143c3f71bb6040c14341af87920f2c1f08966835706bc0d5415d964a25ea06fc15d01bd128e1728eee893b1da43fb4499902620a2207c1f703a10ae631e8b14815f0ae4057895c87531944284874a84570c0c190420586ce2ac20e8c1d109e608141b28a1683a308ac0e8849903f207c43a983a90c3214ec02d8059093a23fc46a43a983a23a7c24c422b8ea612640e88ae300b2016c29d84e709e207e40f883a904561ffc38d43a9840a12640e88ae309e20ea415b875309320744571853b00b613c457787ff0b3615ac40189be8753193c29783a906d5074624c820503f207c43a98ead096e174c251858900b2014c25b84f115a23b1c0e88399111e114a19dc4e31d9a144a0e8c7531d8e2b440e8840f127507463a98dd30676074450d83bc8a4b2b840f044db9eae26342f883e1103112f61f088a4867712142458adb143a0cec55a44a3840a12dc75687530ba62b5424cc205081a0192102c3690409123e41f884b079a1dd2207c1791b0a035449a42859d3e26942e885cf0ad10816207820503f2016c142848f093214ec251449d89e2127411544a38ea623541bf88ff093b162c2788e73001a25f476d85b28933123c74f840e891f0a141b3840f09e210fc2c78748850b016c2078205091e13c40fc859b0aca15ac14287ff11a9123e20783670ea610fc56a853b09461d1c2a483bc88db09bc01d8fc6881f103c0328445087e01647e382ad1475103e0fc8065040a361428b843f06ce0edc1de420583f21d4c2078439087e08142e885cf08d911d63d3877888df119c45283e10be111b630c84f11d8e0b74245848515a22b6c13c85f30ad23dac19d818f1a6508163a9840f0842276c21f843903e223bc242848b15b6081423483f704d210ae11d8a3a840b1d4c2108279085609bc58280dd0b5a0812215ca3b049a3bcc11d44218a76185c4f3440f80ca186474f421b8436248a1ffce7704990ee66d689ce867f152419f41eb8a6207aa1ccc66712050cf62fa8b088387070c4d7433b8e9629fa19cc63d14250cb60e084bc85c71824171418389e2060a193c75310c10b6e23788f685771cb411d42ad849a3bd411d422b94b2291a10dc29d0ff5077e19c8b1a83a306440cb873a830b0cf4591417787c223e20a7c66508fa1d5a098cb7f0dc22d82085c421130a06ea067cef31e5e03fc317407b88562012032c177019e29cc067807b1b9605dc13781f91bf2042c03288ff022101960fc810b02ee033c137807b103a02ac0f88df901ba06d43a98a59029e0194098414f9c7a12ba098c23304e20d341b3814f0221042e0bb82791d9e033c137807b103a02ac6fc80d501ba06d43a98ec71536149c6c681bb074a21bc00b819d02162c140988d8908663e9a085c4db04660d34138810b030a0744194836705b607220e8c1df186631ec0e88ccc83bf126c1934185869a053c1b3821b03be06140e3869d1b3a08ac15d8ba11a7e34e401385c3055908ae6448a7b191906166288c53030a309a0efc1df04372ca46a18c57174a352464885c715f5053e0a781df0436071c34d869d0d6e3674115866b1a560aee2e089528457323464285c11ec5086e6298c27189a17044e0866a83bf0e5424d8b6916da2d7c0c2c55d0b82123a0a7cb2918ae324469786a7038d01ee0bb8269030a033c0f88e3f03f20aec6fc80dd0ea6053c0ef821b077a36ec05585f901aa0374119834d10de01ec01083390772193c397816714a608aa0efc863160a16d452c8288829f033c0c2817704d207c471f81f90a7a14ec2fc82bb1bf20354119834d0ea6077c10d856f0aea1264363814f1b223ed4115c44b1a6e0a04115414f82ee09a43a980cf057603540c2853b0a7a07c471f81df043615d424c81bb002e0374363886f0ade07e42fc8df90466059c30b814f065a193c2078130865b15cc19d8a92829f0e941a6844b06ce) (ReplayFast.packedGroup 6 0x10521a7c05b1ca50cc609283ff1fe1089e1138331024a19040c784af0fb10cc6113833102d600dc3e880e08663089c0c78641095a1f62113ce0300fa0d3449c40bd836629c204ec1b3017a0274094817583661d4c172859f1bce022440b40bd81a204e417f81b3017a0574472806905ca36120aec753104102f604e813902da002c6e982bd0d52103204ec13905fe1d4c221843d013a034406c80d713ca21bc0ae816d0c120ee41fb83e3090a198c00580bc82bb1d4c04e80d102720bfc4f280d710de03640d982e51bae002c0ba815d0c8a3dfc79782bc82eb18ec0f782be82bb0b940ae81ef0d3d02760d9875305ca167c6f38089102e18bc04e875303660b946f3859f0112205c317843d027205d4221860907ee11144378227069e0cc44b78484866304e433184810bda2ae4198434f8c7e19142a483ad150e214419343318cba0ec206fc0b301bd0bbe2a88c3a85d3009c56c428f84de093447d42418d2a27ea0c2c55d0b01048e091811d1615000665f8001069a0d7465981851c362df20c2c18507363302102c0a30199061665f800106c232ec1ae8204800330bc120802f004e32cc5be8185185e09040138b7d00562f8c0178cb30002008c3a98c79197e13fc2718aab0aa214443888da9051e0a8465a83a7066232e41d2806f0afa0274379816311990a86024836500b90a3e1208c2f004e2df40158be315560482120cc79197e13fc61784e3048233042a8828e848309040fc8b7c848330bc65f8c7909fe138c120828f95161442120ccbf0aa23304120827583ee08ea120ccab18f232fc27f8c2f14fa171c65d8395040b32cc2798eae83f70d3c24d41859d0633020b3c4e3117a3cfa0b0c5ad15c902fe03b8a3880f713fc3748da90cf21a9438881d7039a0a3c3a6406382f204c403d8fdb02c2018c09880bf03a205e44808a8d0902183433b83771c9a151c3aa86ab000501ee09881d100f6074409882f1199202fc0bc8dcb187a24040b58a3b04aa2fba0b0c1d1026205840bc837482c3058453b816700c604c405f81d102f224042408e4d0cee2a320b0c16700c604c40e8817905e21d4c6e581850c7a192471d852d08d6058469b898d0b1a16a42dc8a8d1eae0db432f82750da61b2c1ea8af8830b372c29c8d3682cf04c40e8807b82f22e2a031c131017e07440bc82f11b9618a4339821515ca018c20c8d3700f608145c587530112021c0b58a3702f607ea031c1d1026205e41ba81671b960bc40e8821515ca112c22780630c8218a405f841d030907ee0fd88591f162fc20c2c185082e05ec21541858ea606440c5819710da2c720b3cdcb05e2074410a8ae5089e112c339841d13c1018e6e582f103a219cc10a8ae5030a081431185e70bda04c405f81670482113c225841d00c509061208ef30ac1081620c84071a6d059e6e582f103a2085457280bf00f604c40bc84f702cd066e49f8de6830b074405f82f10c46372c2f683ff1475059e10a8ae50c061d4c2738a1906e904c605f81311b9611ba098cdcb0262152c17886630b5a17540b3860d0b5a2c346c8871c82cf198c0e880bf05e2189c2d68301161a1c740c8818b032e2c72098c543017e0436426810d14ae2982086c8fb053a237206ec75310da2a7a05fc2f103a2037405f826702f23c0c48c87531b961f641408219027a021c0fe8a9f03d2291a06ec0dd090202fc17882671e7a07440bc84b3123208cc6e58149021a113c1a68131186a2f22098c49b17ce28cc668410d81ba120405f82f104ce3cf40e88179096624641198dcb029204342148c3717d228cc677410d80b2372c0e8891901ba05e424080bf05e2099c79e834d126e34dc7818753021a192c15081310a6207f40438377066a2642098cf4f010e21b4208818513b1043606e8481017e0bc4133817904de18540e8891904661d4c6e5810d03fa04c47858d8a821b3cf403e80870a4228dc5738d371f2d037605f81d1123205e417887531b960bbc71d85150c7227742c585930112021c41c826701ba059c0cd810d1a6e12343a183b90709066e3a982050779059e2278429021b334c67c839d19e9037605f82f10a2a02243a9808703a238ec41c89191b960a0205fc1d105e21d4c06a80dd0a7e02fc043816302b6208205fc1d101ba0bbc13182e905e205e40fe8a85017d037606e810d09a63f640b3815f02d603540e8891902f20bc46e5873d089e112c3a9819b1042192c574473d8ea61cf41b580490336008239ec42900121d4c410819b83d207f2086c16702be03540e889190ea6372c0cd810d085200247938820821b05ac0e882f10e7a0bc40e8816b1b961d4c0bc80dd01aa066c1b5804900421d041de8db102191d0603881fc833707440cd816b05e21cf678581fc8337074448c8dcb0896113c3a980dd01aa0ef44378db0821b0bc43a980dd01aa21bc0b3815f03a224640bc8dcb1a6e00240868f031f3e25f20c0c40f0fb105e62de819b02f213d40c041798e7a066c27a82f10ea605e43948dab03fa0044785874109ea0ed44198f8f0ad60ba239ece0303370bc431487571bee13140af81670e9207f43a9873d033601c41fa82e9016a208239ec2f10c0618a43a4873d03f91d5e17886030e9207f439486290e7b3c2c39e474985e219cc0c084c50cee386c301874106ca0ec23a0cdcb07791cf66e588f4897f))) (q (ReplayFast.packedGroup 6 0xc340cf8c0103b62fcc38881ff17b60e6c0de8381072e2d545fb8bfd054a00ec5fc834e83ff2f2c0cf8c01015a07bc5aa41db833e0e4c600419f83f22d542078e09072a2fca0ccc249046a092c5e341958aba02a4457418f80061e643e841718626125461b4009809e01540a0400380060024729414b8b820d3a049c21b0932210a004c00306d2024c320864b00b63ad400440938c82000c0c78369095d00a60cf8f710939001e02780550041000e003800303b606645104003805207dc001807d0b2e001e003817100fa3fbc003c003005207d41ca814b0e6a001c1288a28800f024c27f80030a42052c39a81db005e072c0cc869b1452280c35b8273000d00a6001825703e200a40fc8395140905c60ed8199140900a6769825700060bfc0c7819500522b5c532802f1b061a6c35a81ff0a420e7c03e821116723a94777861902e20b4a108cecb15ae2994124825700060bfc180864b07723b2c58f810f0422262c5224211860204943548eb9168a29442ab887e83ff092454b8093154e2af413982a909760842014c00306a600a41ca82ff060214840a581db04d20cc2014c353021e000c17f818f032a0c043258ea51d5a110c222814b024a01f4014817103fe3b2c76182330e6e147418741ff824a11142dd810f032a099c151835d03fd0d4e00183531d4a0e540a5435386ea095c001809305fe0c043ff8267081e2044735827706a601242858acb15462a4413982a9120d0dd612b82ff0602192c765837507731ffc20787d1046215ac13780330cd10dd617f83011d4a15ac118840f0fa10c3e52a8a3513162b3a151c09314aa2a7475d86c10545095e001825706ea052e0a5819903b5095e00180930772148439a81db005e06645038a211406289451481fd04ae13fc2af81d9061e3b7a1dcc00306eb01f417f875f150a160a14fc86f0765075e2b582aa827f068c58b400793ee001c0eb40f789fa0d6428940cf94923aba036c39b00372db400f8397177a006c5d9803b87f236ac0088013053d006e00d81431785006e00d8b5b00560e5c5de84e904b603dc22887050d461a8434287211b7a28547ce401b9fbe006c1b48bb68037033c5d3803b1c060e5c5de8fdf1bee007c1fc801b16f62ecc5e1806d1d661bc43528496819f0d947ef401b8996131c5e18397177a007c29a80b5019e097c5c985ff027e0ee403c8dc90042006c31f86031f1e1fbc39883750e9e3e1a1dcc535003e0e5c5de84c70996033c12f81fc827f36b40fe40cf816a36640728ef302da0ee443780ce80db08cc122825716f6102c5c9401f87020fb420e8e1b07da10741cb8d5f09020a946b2843300da304c1fb81491a3617fc6df8c5f0e1a356400f8d5b0fde04ec725401f803e1072036c753054a00e40b58dbf0916122451788b901160384073813f00da01a40db897907fe2c12219c1f5083910be373808a87ef10741fb801f1ab50fde1f6841d072e357c1528d65090200e43158dbf0916122462f843308a203dc6ac8a2f1bb503de6da8e2f0de1007e1c08c5f00560e041f683971abe0a946b2825b090213940e680f71ab2007c2e18ce8803f386c1a682a51aca13940e686a10e421a8c37e84b5003e17fc65b8d1b1e7a0fdc0b7845b08b2384c1fd842e81ef1a8439086a30056096c2ae80f7030912061f682a50a6a12040fa8602890305e401c808b201a226220ec39b14850f8e16f841c8673192419c41df8ece0f8a067c0d9019d006e00d81de8243066409042a1806a0a8207dc0fb097d06ae18d871a834f069c24f81aa8857058c0cc8930836306c43ee41c183822a22167c0311621005600a82ce88531d4c2dc441d8ea6272a20bc2ff0df10ce6325833883bf003c0ef4407869a1e4a1ffc1450bee3eb21f1c5ad10710dd623f82e510e90d1e1c9839106fa35820cfc19f0342068c3b74341882610442838346826f0c7c09b8ad10a920ec4283877f09a2174c2b48ae4826f0c7c2a483b1068204dc1ba879b1d0e1f621bac13706e90c7e18f81370fb10e76137837781b639aa18fc549076a06341d885070efe0c7c56886650b9212b218fc13706ea0ddc2a483b10682130c09b831f0a0e1e6c7058385951a39bc1e988c086ef15241d88341076a026409b877f06ea1e6c7d981211b961654774437589860c7c5d8434f86ea308c1a7839318150dd61a78c0b03f20e545ae434f9ca60d3c5ae8c21006a0d941b48c1b0ea6103c611855107023054037857d072e307418b8dab07f2264402d8f56862f0c5c7248daa869f00d43158c210b7a308c5ea8365015a3042190c06f0ea600c45278193102e276211ec3f704e60002113c2370001064e3cd89f1008a011c4ec412383263634473403783320c8401b816b02460c0a0ccc1f500fa0664290822705fe0c0411e812507fe09a47528ff0847b08f4320818f069e05ac256434f833207d403e8521044e09a4071423d83ea01f40cc873500fa06642908003044e0d3c0008adf047a0dd21a7c07d03321484001834f153a095c1bac3cf0dc10d3e0cc8003005e0d3c0b58a750d421c8445986f4869f01f40cc85210006089c17f8301006e1cd475281f514620ffc13486a111f61c8452881251d521ffc5598ac5155a180455d4199844e3a94320818f0332292c2574199844e19041a7800906d227ca004c1990c96002469b842906ca) (q (ReplayFast.packedGroup 6 0x5820e9c53d0ea614ec4b0411d934e26aa085c7a50f720a443bb40bb8ea6108420780bb0216113c2078e0903f2044405d861f0a7618640a78f2706f5042e20781d30ea6108430c81f9039238244cc88f10b7e0cba05dc40f01761b543ec40bb83f207c430f840f0a7638240888f071bb21f6429d8f070a7a187c3a986170c2218640a781b7086e1b1c0858b1306ea03fc08e80bb076e15dc1378a6e84f7038c78782a484b306c40d2888683a70d3424a853d0a760d3430f87530c2e184430c85f91c121fd41898f3307d609b4792832707f609ec2ab89fd075e0f3c6e584a5086e3dd415283731986335c66d8cd109be02a41f386ef04b2074a1b9c35d06e5125670481c914b60d8466b447f88fe0f843b5447f88fe0f843b7447f87c21db208ac11501e203bc4628297121d07260e4847f0a9e334a23fc39319f207e42fe443d87ba265a1b1c3631ca5089e12882268857199430c84a6852b0a5421544358f9a123a18dc78904ee0f7c40842a5887a2d4c18d8be71d0610f45a9831b17ce2fbc1528434887b10f41cd8bee86370c6c21e8bee86370c6c1c98be6887b103c704843d17cd10ee21d89d688831d4c26184cd12c110f61ca81f916a510d65f681f5049a09bc2a888f8852b203414e8294885720944a0441d8c1a18540b14409876a026c21a440583121c0a1f9c6651c310f462bf8e6a870b103c0fe427f8b7e00ac12d870514fa1a8425c872104fd0e0e0928047808a011c20540179d7e1032008c011002e125402e41238242048c4f8435b889a18dc223434191820a4e73783dd05250a8e12782a28603031c168819e8437186c10d861d03ea032217cc05b0ae50bc62b582610b35086e130856b05ce08bc0098d9a82bf10644f540fb9b96018c02d87d88007074417880028197366c0098eda8007000c04e80628007032c001830100c61ca4285400381961d4c2c6806303fa06cc06880fb0b4e38ec0f4815f000503ee03181b3019607f433185870b1a163c2b2811d091a3e3c25f81628197198c34487530b1e00c403180870196002c21e8ec31fc603ec10d40e981d20be2075c0e901d50c860748674863f03a434c4301953e18743e742fb8b16164c41942158c420852112c3691fbd076e0238e6a82eb33fc2a88cfc82e704f41364123824639aa0b6c06900d6125a0aec35f1191048e023804508550406180841d1bc2101422c8162817f01cc05f40fd82ba1022065c12102e9030e210858f0e2e1cda05ecb050405001607e8123017a080408f80fd088210dc2218dcb036605243a9810f000a00c418681f901961664535823305d60dec546804f004212cc13380a30432030c2758db3033e04040b5c79f07b22472080c3d307a21fcc3d782c90f75032e00280fd117e02f422184370882080400281b3023e00c40fc830d01960fcc269822506f60e12065c0bd0402372c221844101fa040400281f9010a0524087816b0af60d3c4ef824d0b9a05bc1c880cb1ad105ae78987f5144e094425a4005817a047c100800501fa11042218dcb0a161ca40fb859903ba15ec1e884d0800b03f40d9804f00aa0bac002412388fe04ec0fa8172820302f42208437088606cc08f804904da0d14266812302b60eac18f40fd824a02f602d83411ca606cc3a980fd032e0114288812901b205ac0b6882d092a02f40808dcb0b32076c4cc88e912b2235c4cd41db9b96101c7d38d89059904065c8838306b6193a07ec34101fa08d4080816f02eb00c40ed4101868203f411a81b3025206444f7810106420d1407f817505d6394c1aa82c3068211fc05e82fa864306cc1a080fd046a04a407f81910202394c6e584911f4e239c31f8321076e27bc1368ad105d6234c5c540fd8ea6003c00b80fd07f219ba11ac75301ae046c11a451183661d4c0cb80450132182a285c75300aa013c11a4341836612a2185cacd0745040623f8753036604044aa80d901a2035c185804510de0d046f084cf0b5e3982283c8bb07b21e2a171c2ed1e9625d4171867c89e721244ce889c87df00841f7896a89cf139c40a828b1009139e14b82911185139632a869289a323e479a89d2899725941e687b4897f17a43078e388977072c29744b592ee1e52159c5dd056604b444d42fb91d2246c4cc8959131e264c4cb89450b46196c17d449d9c16017224cc34504da133409b8f0707560d4a0aec39507262dda001c00302b9125e0018a388643000c19041938006064a24ac00312fd05960018164817f000c05f448d800624ba240c0030e75116e00185f28753000c1d44451800615a2142c0030509042e001810a8867000c585441d800623f2205c00311090fe60018b0687ef000c45043ed800616121dcc00315cd0e5e001852a84f7000c13d43758006146a1a9c00313710cc600189fe8627000c31a430f80061d52157c003055d0c2e001830a8177000c05d430d8006245a180c0030ad90bfe00189148553000c472419d800623620b1c0030ca1056e001819c809b000c0ad8a6d02c60132151c251069d09ce10385a084af162c2c984d8846b000c0d989b08437013c01042118026088440041ff85be084a0edc753127906f6001863d0c86192415f892a833f2ffc0ed8bf3006a28b40ed8bf3006a28045fd8361033e30042a881db17e600d45e584e917ea13f40de850d0b7e366c1a741bd89fa) (ReplayFast.packedGroup 6 0x147c558829108ea0f1c4b486ad10810a461ef83c5052102ee3a984071636192442980ba81170d341aa87f505ca0b84513824f03f212cc0b680310ea6043c0278021014636cc0a4808a85231ecc3b982910f410b961a6812285c325246028357181108f60f08a0d1d3a30220b2c7090a2d024e3c48277079a024a042c44d1ce60c6a03dcedb0b9501063e88e6b02ca223201ecc7705c20214020823d055e00f401a8753163205b41a780211a0e0a8c18b4041855e35ec11e803d05c22f1401382e51aae0d5c27e8d07193e010403d8eeb16320d3c1df82f485cb02141b182e0810b077401e823d0f3608f401e8031010a0b840878125023e049c3a9816d069e341c01082a3014636cc0a48432807b013c172834f0056327c0248d57007a0b8411e8d070546140c6bd82af06ae01ec53e86b90bb10b9617083231a960e0c1728d788647089417042e5847a0e7c0918bc485c335d46bd836118ee0b845e28d7b05fe0ba464f42e19af608f464f84ff18ee35d4091834f06c200ac6bd8d0705fe29e211ecc7700b635ec683823d1a960d3417084c9069d0b8611e8d4b005e341c64f82e11aae0d9c0ae8d7485c3327c683823d1a9600bc042834d008201ec38582e10d3a36741df8d9e85c3341c11e8d4b00662414119872d044d08f6683834d06d20a846ba82ff1aae35ec15780f70e2236a435b8c9f0bb2220433583fb047a35b2157c4e91f890a4e15f8aaf08d108d64d5829d12bd006e00d8bc0842b103447d41bd85c2084a0bbc4370da9041627e84e305e9039e4638d1d06fa344206cc4cd069501ce7268e3880bf017c0398125081a1d4c02d804f1d7e048441680111761017e03980d9024a0e7420680e700be1d4c38440e78ea6000c57280e70429035e564853d09ed03460bb879480e7049402d800501b204140278753024220b411a80230366123406880d710de01cc42a849d064637ac17281bc80e701cc2cc82930af623045c68d05190633b40e48c3f071e0ba47428a410bdd0a4e14981c90786109c3f6410581a2035c06c800503661d4c092805b009e008c4168235091a01cc4378e3f1b760c8c157810508360d040e44105820a10546f084cf1e490abe011863d0c86192419882af0822106c19c81c9042a230452083548647013c02d849d1bd616c4240431781461f440878ebc85ff3a1424981c885c70b8c33e41ab8b52176a012c1ab0049084600e821085071094284403980720c5a120c7530481027e0d0809e815f1d4c0574217842e0a0a17aca830cad0bbe1778c3c85e707e469242e38b6a0b8a16dc68d06a5097629b84e482af293c0fc8157003e340a0abc15703f22a320abc1570702097410083610391097612e83651d320c8c10081230392341c13f82a484bb08040ab81c91d06338c1ac8a2f09c600c4640825d054a1f8c79f415782ae3a0c675415784020b6c1b281571d320a840918955081a23b473842db8aa228bc1008031039233741b08167054a097609080e083b70a9412a8cc88353094c1288bd282bb13840ae41a79236256414588e8833b262456988090532216a0bac3e1071504561dc8bb081cf14ec29e85a681cb0324763837e81630bfc42f408d9f3e218a011c11b03b50066073801906ce111421f83690ea60cbc011808d01620354072891909160322072c40f01cd02c6073840f01ce00641b48367088a008c1978753011a02c405a843f147608ec70080c881630cbc0738019088a038c1b3836900461d4c04680b1076200742e88003061e0dcc17f885f06f6117406440b1865e008c3a98445011a151c2a48517081e13bc07180b1075a2ec2058c645016202dc059801d07660fe423284d4811b0cec072407790de008403b83b480331034073805b00a61d4c19780230af206a41ba80e31d521cb407284910006215405883e51ba60064011872d127e103c04682bd1c71023601180e51d52038c06282c31c020674179808d022a3d5c4c6865f034e136c0ba41a7834e263418386d10d760b6c3eb84db0ea2009c12e4115834e03140e488a508ce0bd423f81150d161c1c1f087d709410dd60d480e70ea6171427785d70b4e25b20d4c0e700b6014c1978023035204f40e180b306e609940298dd3057a0e14207838d065a0d945d8437381c6000c02f40e7865e008c1b983750756039c0278e2c81cf017415482350166039a1d5c373031a26a43ec439d8986133c2d4856486ef026c1d5813706290dd63a983750132026c1bb43758ea6175c39783b5009200441bb4373865e0494011875300ba1f440248e2d067716cc58d432f83560094197820102b50cbe20c81ab004a008c15dcd9b0819056e5ac802b1549009655f8b65004a2f3203bc07702b50a3e2d6885284732744055c5bd1ca60d941b4803500b6366c6d5840d13c608e426380ab057623ea055c23913c6103402d834d0ea608cc1348fc7016a0a3c1978501103a3e9c055863f0d862c6c21a432f84d2103402d80530ea634dc30981fd1cc62c84582428f8c9a347c19d8c44847310344f1828e83e707cc25c833a8447067c651824f047230aa0e9c75304461c3a0b0c113138905761af82d91cb2057205dc46707be1e32032c0bb008e1d4c210831a808f0cbc0e9861f0c32058403287531e4e0e74023826e865f074c30f861902c2019405d8781064f0f4c3de41618c32)))) (q (q (ReplayFast.packedGroup 6 0x84c153409f835a196c18386d30d2219fc04f80830141043e1ec89aa82131f046e5866502d6042431b846b07b2391444989ab01060a6448589df1e0a251a084c3d91f2903e602a82da804f28c40e281e1004e2e8207ac22303320a9412a823f185103ce1c98fc107222dbc6378a5f17a500863a9802081e30f6c4ca40ef89da0aba00bc05b0402005a076c41b088e0722075c0e309e60a92074c01f1e81037673d81c8819b097c06640d78e9625aa066c1f90e59031678c8d3681870ff447186f70dfe36a43438867066502ee3ae8c3c813b093c11b8be0804300d401040919a6e39cc140408f951a01bc5c5408d894e12a431e8fa2810f0bac0fe408184ca0b0203fc7d3091e0efc1ec829d0f6501f61ec806792e6019c04887db00fa23e41458133124d019e06e808f13a6020404680671f9e03a2033c08f13a603c436986910da21ccc32d808d0102270c076889f0fb639fc03388f909a20b444b1846b08fa03ca033c08f13a6196c07886d10e6602044e18e7f0af21af404680ed113e01fc04389d50b4a0bb4033408f811a016c3ed899702623a1c046c0ed011e023403e89d2811b212c04089c305ee03b444f811701e223e436886d30d7a023406189d4810303b444f8081109603144e980f1013a17e406180ed09a2166407185e5069d027606289d301e21b4435e86d301020bdc4ea808d90961f6c076889f0342023c04e82ed011a249c07780bb030d031606683991399020604080cd1d0e2732040c081036e0372040c0dd010203144e980f10da61a44076889f0fb610dc06b89d507e6256c23581531391035e4e980ed113e035c03f88f881af020411980b7886e035c05b86e31ba10206075808081e715c44e440f181da04fc44f40ed8fb60b7407689d5000a212c07888f313a603cc4e18973053a19643ed81ad0fce0a0c36840f38e622262078c7db07a6265a076cdcb01b903ae3ed83dd01d3016c4cb40dd939a03361eb87da8123274c14c821711f1023e07185e5054902364b9850705fa1f6c0d6808f011a212c4d089d3053a2c5c3698063113e03740668186811b11044b987db0ea6023448c89d30cb605942838091113d0376095812d07d22532066c0f11ce6270a05dc0bb0fb501fe3ed87250186212c05d807e81871b4435e86d305aa1f6c0d682f7013a030c49380bb030e03c44e18f650b6e03ac4a640c38d9a06b417b80ef01760c8204ec12d025e25344e482df10ee288c139892680ff1c9436886bd0cb6021c03f817f025a04bc13e894d1392081c16f8a2280ff196c04387250da61a4416a87db035a0bdc0c3809d01e603e44e1807f02a23a3c062808192aa273203fc10f04661d843b2808100fe19c40dc868318620334152815504ca11e40b884371399027607680f51096021e0ff892680fb1f6c11987530b76030c4b989d5035a021c03e8659129a0c2416486d30d9a1a4404e82eb03c6227a04eccc718620784271869d1b3a143c27d84f901d101f60438753018627542dd823305be01f444f82d5047101f616f80870fb606b43a980c313aa196418486cd0d5e1b4c33f86d10d16141c04e813910960cf408c8997081e1c8c03e89b301ba270c7ab8e0681bb10e4496833515ea05f46c48109043e037208cc34d023208141cc89c28473331c61881e10d3a367411c84b0810f1d4c0438217113e030c12089d48187246417680c284831f6c283808f0cb20b540418750842f021c44f89d31e760a7432d884b03ff03fc3ed8507012227546f58217040e07fa048cf4b08821d4c17682e310c625341638fe50da61b3433f86af0d8a01f44d984411c1639cc6f589510482081c02d826d080617744e4407d811e02440ec81fd00fa02820ffc6c9129904ce00580bb1412212c14e829713a623e42d6808703fe227c4a6812d058e03ac4d089d481d706b42f0875b01d61b32043c9730fb6021c504805b000a0812098c3dd1399021e17587db0a0e023c148894d035a05944258131053a27544e9829f0eb617842d686cd1d2603ac04381331392207416ec3d71399059600282f902c90a461758290853f0b0c16a82c9113e2534148c29100be02743898f3a8523084c5044205887a27320a9c12f02a507e602f86a68283050415f41d38092116a0d9c6630ca5065e07189a3054905b674383bc823b04743e34127824e1234003416580be06cc6f381d2829b103c5c540d780be22aa044ce730112382c1448449089a062c3d540898c7a16b41ad40878112021c41840bd825e020c74d8a4d0d1e18b4380845480bb1f44793875300ba20e4437804913e902ee0478506810b244c1ec8f3a8083021402081d506ba0d5c696808b87362e62020ca2706aa1fd402083bb010a1d4c04580bb021e049402a804f05c2009456387f10d460d4c342820510dd02ee3a983bb069a0d541e780bb1ce6113433385ad08a2175205dc7530776022c1e781f7010a0d3479383550fea1f4405d81bb103a07c4340814d02ca114406b8279017905961a6831a8177022c3c7829f07660ec409b82dd0066065c324816504de3872045c4c509a6149c35f404186aa0104127812505c10106119834d0492093c0a6804105c102161a683550fea05b4018808b01760a3c04240bb869a0d54172803102da1fd41708a27049e022c3e880bb117e07d4133856b00ba01140fc87530636) (q (ReplayFast.packedGroup 6 0x346204bc5bd187a025c05b85bd1a06025c0e48361187a02c41508ebf007a103417f827f023a002415240b18b7a320468181c906c230f467183a70dd236a435287110e9a16ec17f84f501620d0c0e581db05e2027205bc5bd1a0632040e4836109c60d9467183a70dd236a435287110e9a0bfc6c180b18056380c15240978b7a3ac401e82250b7a30f4152825b00560da468184e30e0a1a6c35186a11b521bac3428721012e338c067819519e5025e2de8d0306ae0e9c64040778aa2019a004c1b7024a00cc03b82a90012034c0fc80ae801304940db8077055204847ef80b7015e0ddc1858009081a1b54020890880ef04941d18033036e046c059863f015e081402480768107000c206405785da011e00186630366276c0c0840f0c4a3a1c032400f846e32f2001c58d0b1e000c33180b101a2020c007861d008e049c07882ca808f003c30e80b10cc6020c0b1858f061e011c48885ab00ae36040334057825e005c097805b009e069c22d8696801f025c058866301062444068800f0ff20a2c3d181911249003e2c680b101060c3c33181630b52000c2c780d1122216ac04b80470c4e086c0e480c7001e161c6ef873f0196061c28c805719fa329c67f8cf109ba072461c80d7002e335206bc563062206fc1af8a950db20c6426040cb8066035a02bc003012e11da007c0030b1e03440588663010624440b185ab012e0c3c023862704360724063858d054a032c007824308ee329a007c5ab0b5230e4075800f00ae00d4438835108e103ae02d8471064a09b41a840cb8006163c06880b10cc6020c48881630b56025c18780470c4e072406384050b0e11842328a4f01962352063c2c301c609ec075841f054a1b5c06381ad0da2211435e820905ce062a04bc0970b1e02c404186631222000c74384e700fa065a093c0f1024d025e0588663010624442c780031d0e04bc13d40838b0e16340bf80670996000c041846b012e191c2c780d100fa1dd414b8196812f16342c3817f0779020e2c3858d02fe0ef42c3858d00ce05fc265818f02f6161c2c680670a0e05fc2c78003034635f436986cd0d221abc04187cb012e076474380e31346067c0aa8def043604ac7fd87ac8107063c2c3858d00ce197c0bf80d1010605640b6848e831f161c2c6817f0006225a0bdc5870b1a019c0bf80030f0a161c2c6806702fe034416884ca81e324440b1841703ce061a068c58f056d02c62c7860d01621e5406888f700ce3e341ef88e881a3163c06880b18bda163c00180b1024e0b2a058c00302f602c407886c50d9a019c3ac8c7d0e7105ee07886c50d9a17b4307860d0b1e000c3238029031e019c0938c7c81e317ac2f6860f0c1a177c2c7800301e205ec32380e3031e049c0cf818b0566081c0d241ad90e620520d2c64701c603d2078c5ed0c1e163c00180f101c6063c093819f134606461f08066831f038c12a418b9046031c43d417b92e2271c4a5887d113a399c2ee8925040e37cc07183011091049e16282d110f503c632186630bb6019c24f844501e1043e08f812680bf017c0e240dd83a21a2205cc233055900e601c857c816306940d881ad04b102be1dd864e8013103c0fb80b1112202c44ef80b103e20024023810f01720154002804f015e1b5410140b9808e103405888fb064e10b40e440b1808e002413a4047808e10ac0c040478b32060425b8667016100260048047017208b42b784c7099e2224114817b081e07c40fb84690322104c06e4009808e02e411684c709a6133c114817b03d6103c1368009098e07c40fb829281bb103406e40b9816a02e42078181041a1f42023c40f0302082c7398047051a18f470580dc808f011c13c81810312062c0c682890c86063c11781f103ee0afa146c4af0301011e0c08665051a011c255428d830239cc10581b701bb043406e42838fda0a74465427d8f1a22c414b828d0f3909ce0558c408297052c1524271866e0ae2056cbbb1aa200f463680ad1ae5097e41383930702321a12bcd7118d630642a28c98817b0b0c43288eb11b61e4423980bc835b06b43c342559e1e0b2c0cf40518ea6014207cc75301f1035e3a980d6824f1d4c09340078ea6001a122c75304ad01de3a9807684831d4c2d9423f8ea6184a11cc75307dd08d63a982fa84471d4c536404d8ea60132004c7530011036e3a980da843f1d4c39142178ea60ea210ac75312f908163a98b1a83ff1d4c16741f98ea621ba0f5c75307ed078e3a98a0a838b1d4c33741b98ea613ba0c1c753030506863a9830483331d4c42a41878ea6169a0bfc753106505f63a986ec82cb1d4c40b415d8ea6136200ac5ad0029054e2a8806c82a309ec33680ea817733a42a88cea813b150404e80ba828300b40ae413f83d62ada09cc245195104ce27184dd189104c662480ab07263102097c4e71056243414688dc825b298c1874119861e09ba08bc0ab1a1e045c1ca8b92822f02ac687839305e5043e13489e3042904263a9803103de0502050c4f505e1027e138885d045902263ec8089013e0a7441d8089013e0a741ec8770813f1f1c044883d07b208d2044c089021e1f1a044c16b0212196c00280890f921e0c16a8dcd034611ec367872b0f8a14dc30286070c6217042aa4089853200140508089013e277a044c46b0112400a050c3d91125027e002809f0586) (ReplayFast.packedGroup 6 0x8aa010c039005a19940688021095e063444c8235076900860078021015d00e6332871f095a063417680571e02003c2c9862702fa0d6c3fe80ae805b00b417687b6805b199423e84ad031a062441b80390c36103c0168371015d00e6176814e805b17ac31286270b16060c723854906260eda015c09306361cc41404027906a207c40540198136103c0008027003e003c1b583290002103c0b8809b069a00ac00c8066805703cc0158147005a01dc63b402d805a0c7436d8d9d0dba1bec39081850b0201e42ac855b0bf615442a68553114e044c534831f014a1004218402b98a60e4c639401f8002026c207801f004f02ec03b8bd104a631d200fc01f001e00040b8840f081a23ec0138c73117e01b2013c8fb04d609bc1b2809b001e103c1a6807718ba2f4c27e81130186319416f80c11d92398c03d401f86ca003c0008171081e051c206809b069a31ac6368bcf0d6631a462c88fb0aa213f428687150e420614631826b0aea03041b2800f00f6398c42e400181360a8c007840f015a0bfc013834d016e00041b2802b00ce027c1ec801f07aa22fc01c8796813f026c007834d081e0bfc1b2806d005717042a881051aa1000604d80ad0b8e0d34007840f05fe02dc1b285c31aaa009c01580ef0546058425d80a30152029c34d8d6b00021adc2ba8c9d013e19aa05bc2a3016e170c2e386e11a9102de05b85c10726350a05bc2a3154102b604d82a3001e103c1a680b7015a2a847cd82a314fa1c9c25d84b90d4227e464d40d783ea0182056c09b0546003c20688fb016e103c077826f03ea056c0e6869d1b3a1a8439082df06ca09ac1a68257015a0ad40c28a811acd02de05b834f01360a8c1a681f301ae02dc04d82a3001e103447d826f081e307c0fa806c81af02dc04d82a3069a035c3708c0881af0d3477c852517ad02de04d8113001e103477d409b881e019c1778017069a126a045c0610b8e0752021c19d0d62119a013c2a5069e052c2e18c1680332bc462a400f801e0da41a6804303020ef45c580190466009a00cc18101920ef451d8b6f04a209240ee82d71b8e16ec00c80308087010c2078369001e2ec4064843f16de022c119825103ba000c2cc408b9132009e007836901fa0d9c5b7834d074a026c013869b1b523bac0458f3681370e541c98a0d039e2ea2021c00f06d20532018c1d516de2b6407e400f80620d9c007805b00a6010c0c4818d01360ef40ff83b3076e007451786490c7e19140b483b9047211941f8844b050e090409780168137010c1b381b5094a293c3c788988087014c02d800f06ce005c021843f013607fc03fc48f0fa60a7403f896907821eea04dc01d145e0434175822304ce086447f4043801e005c029805b00620d9c1de81ff003a28bc09a806303ea0264147812f044609bc02185910482026c2f185cf090a02dc10b409b844609bc0218241025902664a78037801a0a02007c393081e0d9c1b4834d00b6014c04d800f006e126c27580991892092c61e403787220e4c6a981fb18dd003e259839106fa0e4c01880f301ae00bc6c1869b0d3a36a46ce80db006e0c0c0e1800f1201026e207836909660e441be839306ce0d3404d80f3141a1a6c34e8da91b3a035c06d80dd006e0d1a06ec05300b6103c1b4806f149e297c1118901147610fc08640db981e3b741df8eeb17b1035e60f8d7714be358a04dc40f06d2014c2598367069a026c52781a10292028c57540cb827e0cb204dc37d0726358c6a684eb03c2059c34d83bf1b523bac12f409982de293a03cc253147e170451e4073850606ba028c40f0dc900863ec8ebf1b96000c30c89ad0042239c04c8fb31761008675f8dcb000618640bb89f11761000e30a861d01a2037452780cb0fb2000c068802108be18740398ddd0ad6166c27a86190c2a1834065845701ba01e4726837908d6026c1b5841900a2035c140815081af000c06880210ace117c21d8353075a1072028c48304420144225409b8ad639341bc85670a0a0cd41f68a9902e501ce00186190c3a0084039807980f207f2010c6150c3a034406e8a4f0b16164c065860d0c2a187430c800303fa14c403c8dad1bc608d419f831303c60edc1c6809b156e08740e0802100b201040b580ec81a3032c07d8486819f1d3c00440cb88fa37246e5861d0c32293c0fe40c7836a397a062c00d01c102ee15181a918ed02de22c8101023102c650f8488812f1fa41c48c94812b2dd45bb838716e5017e1398c431f92067a021c633047d006e074801f0086006a00bc011002d00ee2788ec70221005e3728cd7081e33642a8834d1866025463d8d9f07361c645bf86a51e7e2a344808a5f0549004601a80110402072400b85bb0076025c527806f02f2017c01c87ef0a6e1faa04bc39b00ee2e2201dc0351b360e04476401780220e042de80170176019a00bc011002e054c0334017806a0aec01c8e70802308042de8d0303920d8404b8ceb187a02c400b80490542004405b82a4802300d42de8010802f16f4640803519c600ec02780c5054a00461a180170022036c0e1803d05fe04e447d40c58b7a340c0e48361016f00d413f8e25007900ee01a8e25007502c602d85bd06ca338c04b8ceb187a00d46408d9b007716f468181c906c2138c01a803d081a0bfc13f80f7054a1c446d485d911020fec679803b018a))) (q (ReplayFast.packedGroup 6 0x6e415b401d8f860ada00dc0d5056d00060008bcc803300045e9401780022d32009c0011849004613182b6801b0004622400b800209ca004c00100a6026c02d8085001a00240d084eb00fe0a840ff4009800e016c04d8085001a04f41098059070a2a140f4800901c2000c04d8019048a04dc039400981360214003821300020b4c0984007800200240fa800716dd0026004805b0016003c009809a8017026c02d894f003a0062004c1ed03ea003c04d805b001200cc132840d010e0b7c17680c5004d002600081f516de050c00c4007801e00d415d40058002045c099805e8003000415b86e501360014003824901560d34029800b0022126c004401180a622b405a823e8017000415b809b049202ac128840f00162e5c01e83a11a25002e00082b70136001c0198249015608dc20783850016029c004400b9dde211c35440058dca026c007800103ea0014005801100b6004e15b8e01033a0234407401180020adc04d824f046e103c00f80a10021002e372805b000a1b94007803503ea026c000800b01c63804748801508dd002e00082b70136093c11b840f0016004604e839b16a1002e007840d0002020c0eb40058dca016c008800500020adc372809b001e067440787bd00262bfc005852902e9004e0198001056e033411340118dca016c00080050dca003c20680831ba600cc04d866101be002c3588081008609f474884bc8017128c456400583ea0094372800f081e026c00082b70966360c35186df049e0d34002831d1812171c6034005804a12cc6c1869d1b3a002c0028e9680172d5c60482e917ad002600082b7002e092411b8cac800f09240324001800e016c000800700121f62003c00100160894701840d00220a840038033002603547d3863f040a01fa009c0e1001a23fa005c2330016003c20784b3038e1a746ce809b00a60d340008033004200a2005c0011cd60114011840b000239ac0248041000e004c091803300162352009ce6b008a008c04f83d0800f06040008033000e380c1128011081a1f640298dab0042004c263822301aa0bac0cc808700da032c0f28231056a057c01f40078302000401982330966071c34e8d9d0fb20d34007805301360084003801305d6066404380cb003619ec16c8097012900a604581d50e9a03f2003c00100661f6404d800f0b76103413186b1000d008621783030445001e1a68233030212cc0e3869d1b3a0dac003802f006210bc181804c800f0dac1a68007077a0cd40104013806e0382005c08902d60174211400587960cac1e44001800a00040a1800500b6004c0058005013600a4398807e80530014007809b0016004c0298003081e23fc389800d027a00a403e87d48053018406b806f047e0b4c0734013800a003c005821f073212dc266800311e63e34229848906de1022005c00500b6001400080591b360014005809b002639cc015401380a6003c207809b1a6e39c404588a903de07d402b8247013204f40d0823f00d6118a005c005001e103c28f8a17096e08cc11e869d1b3a016404d8001001616ec207834d077a135c00980219eae0f541ec810a8027001c1c982568017162428f81df1ce6036410a83bc800f34fc3a68c8a800b394c01d804f00aa1f64009800b00422554002800702ae3ecc804806902d6239c03b40078fb2000c01d8955002609bc025800b000e008602b826f036e001400180ff1ca208640108e9f021e07f2009c7d9007600a40fa81f7000f25540db8e87000e004c016816b171500b6027804100ee0ddc18a88e7099a00b2003ce87000e023c0ea8bb102d602fc1b08060805307b40fb81b71ca23d2c02a804f088212746f5800d0c8619241308007017e0142013c02910d6009c1a4829504ba09da01dc0ad0fb201d43e8803b036a01ec054807880f739cc03d82890c7a222a01dc0ad04de1f6403a800313e202bc389831b00762e2a057c9f11e4e1f4403c8e73009607f471c85311761012e4d28ad1015e148c293804a815b1f6403a81f703ea2e2c45188fe80eb0e6433385bb1e4e000c03a826f015a06d4248813b0f560a142e78193022902b679385bb0cce0e6403a826f0b221f4400189f101ca122405680b107fe05142fb8dad041e074c1208746815b199c0018079041616b41428bb1072e38e203ac1f703ea00945d880c900620ac403a40a9818e064c2cf400b836e09bc33384430016164420280d3096e01e40d58428814f2de41d08cae814b16b47498211047d028e03d871c811b1ef41f0808d0715027e0da840b0f5501e603c803880f7040c083823f153d01e67f0805680ef0d14020407583a60102036c26904760ada032c24f033d015e13380f5056d014629984f702b900e6126826f056d007600185988027004c00e87d102ca0024094402d809e03e2001cdcb005a06dc36a811f000600861868fb280071994016874f1ca61b5431b81770932010423e800900a200846e58bb116de2e2c1b68003017e0ac415180bd0b3900b601086e5001e020c086809a80431994010840f005a18dc0048fdc805b008420785bd005a372c4f88f2700ca06ec1bf402185da00e4332802100ae008403b806d1b960bb433286230bce17a42fa802d03fa0fd42368b0504d206dc03a407785da199431185e9005a372433b81fc80db0bb4332802100722ec402bc26f019e) (q (ReplayFast.packedGroup 4 0x2400680010742005c01d80a505990036007840d008e00ba004c005081e026c003800f0006002c1258019081a015c2b580531ba6011c0048025000204241d08016801700340cf8117001605040094009881e000c002800f081a001c023802c800b103c001800f081a374c003805b00a60014004801b006208fc0fe81e90052007c0d582710779002600880590dce038405982bd1c061d1420781fd150a2ec2002c40f0006026c003805b000a028c03383d90be100162078003001e374c00380570012026c023834d0009002602c8053004e008a002c057056a0b4c006819f02260012001c0030136103c02d800700121dec01a8053003a0f8414d401d80c606d4015891f007208ec01981c28013000c04d805b00a6002400e8099047d007600480030136103c007805b000e07f41408037150a024401f40098006026c007805b1f4e18f40048b0d11fd0026207800f00063e9c31f863b036a026c02c805300b6001c0fe801d004204f403883b5012639cc21a803e8007103c004805b000e026c02c80b9007a000c48f400980120ada01ec233129d00561198014807708cc0974037837a0ada01ac233033900c611182b6805f08cc0eb402d84660aaa015c233033500a610f82b6804f2c8415b40258466080a011c3e3056d00860e082b6803f) (ReplayFast.packedGroup 1 0x6e50006016c04d800500b2000400a803a8003103c04d8003000a003c003804700b6015c005824b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22254 : (runProg 6 (evenMask 217) (s22254,get4 s22254 0) p22254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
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
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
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
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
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
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h42 h68 h84 h86 h88 h104 h106
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4968 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1142,Z6042,Z1142,Z1142⟩,⟨Z2215,Z7126,Z2215,Z2215⟩,Z3196⟩,⟨⟨Z258,Z5137,Z258,Z258⟩,⟨Z1383,(R Z6270 u83 83),Z1383,Z1383⟩,⟨Z2384,(R (R Z7341 u83 83) u92 92),Z2384,Z2384⟩,Z3412⟩,⟨⟨(R u79 Z545 79),Z5583,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6571,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),(R Z7684 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3733⟩,⟨⟨(R u15 Z732 15),(R Z5746 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z6974 u92 92),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,(R Z2989 u42 42),(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4991 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1273,(R Z6090 u116 116),Z1273,Z1273⟩,⟨Z2250,(R Z7171 u116 116),Z2250,Z2250⟩,Z3224⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z5176 u42 42) u106 106),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R Z1416 u20 20),Z6411,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2477,(R Z7429 u92 92),Z2477,Z2477⟩,Z3493⟩,⟨⟨(R u68 Z602 68),(R Z5629 u120 120),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6663 u116 116),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z7726,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3823⟩,⟨⟨(R u15 Z760 15),Z5779,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1943 38),(R Z6998 u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z3024 63),(R Z4830 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5033 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1295,Z6150,Z1295,Z1295⟩,⟨Z2286,(R Z7238 u82 82),Z2286,Z2286⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z452 65),Z5511,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R Z6486 u92 92),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z7632,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3582⟩,⟨⟨(R u79 Z658 79),(R Z5661 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1810,(R Z6702 u116 116),Z1810,Z1810⟩,⟨(R u63 Z2814 63),Z7761,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5839 u42 42) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z7034 u116 116),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,Z3086,(R (R (R Z4861 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5103,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1321,(R Z6214 u82 82),Z1321,Z1321⟩,⟨Z2342,(R Z7270 u82 82),Z2342,Z2342⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z507 u106 106),(R (R Z5539 u96 96) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1532,Z6534,Z1532,Z1532⟩,⟨(R u49 Z2544 49),(R (R Z7657 u92 92) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3641⟩,⟨⟨Z706,(R Z5715 u96 96),Z706,Z706⟩,⟨(R u40 Z1835 40),(R (R Z6905 u82 82) u92 92),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2927 49),Z7813,(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R (R Z4661 u42 42) u106 106) u120 120)⟩,⟨⟨(R Z1046 u22 22),(R Z5861 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2050 40),Z7105,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u63 Z3128 63),(R Z4890 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4976 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1236,Z6062,Z1236,Z1236⟩,⟨Z2224,(R Z7134 u116 116),Z2224,Z2224⟩,Z3203⟩,⟨⟨(R u86 Z290 86),(R (R Z5145 u96 96) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z6287 u83 83),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7356 u83 83),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3432⟩,⟨⟨(R u79 Z556 79),(R Z5598 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1631 u24 24),Z6595,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2645 u83 83) u116 116),Z7688,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3762⟩,⟨⟨(R u79 Z742 79),(R (R Z5750 u96 96) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1931 38),(R (R Z6979 u92 92) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2995,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5004 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1282,Z6098,Z1282,Z1282⟩,⟨Z2260,(R (R Z7215 u82 82) u92 92),Z2260,Z2260⟩,Z3228⟩,⟨⟨(R u1 Z415 1),Z5189,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z6443,Z1452,Z1452⟩,⟨(R Z2502 u104 104),(R Z7576 u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3506⟩,⟨⟨(R Z614 u92 92),(R (R Z5636 u42 42) u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1765,Z6674,Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z7736,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3843⟩,⟨⟨(R u15 Z764 15),Z5785,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,Z7007,Z2015,Z2015⟩,(R u127 Z3049 127),(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5038 u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1299,Z6162,Z1299,Z1299⟩,⟨(R Z2290 u106 106),(R Z7246 u82 82),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u127 Z3257 127)⟩,⟨⟨Z480,(R Z5518 u120 120),Z480,Z480⟩,⟨Z1504,Z6495,Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z7641 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3602⟩,⟨⟨Z671,Z5671,Z671,Z671⟩,⟨Z1815,Z6710,Z1815,Z1815⟩,⟨(R u127 Z2849 127),(R Z7767 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5844 u42 42) u106 106) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z2038 40),(R (R Z7041 u82 82) u92 92),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3093,(R Z4867 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5111,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z6225 u82 82),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2347,(R (R Z7284 u82 82) u116 116),Z2347,Z2347⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z511 u106 106),(R (R Z5544 u42 42) u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1536,Z6546,Z1536,Z1536⟩,⟨(R u49 Z2548 49),(R (R Z7664 u92 92) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3651⟩,⟨⟨Z712,(R (R Z5729 u96 96) u120 120),Z712,Z712⟩,⟨(R u68 Z1859 68),(R Z6911 u82 82),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2946 113),Z7839,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4733 u72 72)⟩,⟨⟨(R u86 Z1059 86),Z5868,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2108 u42 42),(R Z7113 u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3152 127),(R Z4896 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4981,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1257,Z6070,Z1257,Z1257⟩,⟨Z2237,Z7144,Z2237,Z2237⟩,Z3211⟩,⟨⟨(R u15 Z309 15),Z5153,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1400,Z6314,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7361 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3456⟩,⟨⟨Z577,(R Z5603 u96 96),Z577,Z577⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6619 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u20 20),Z7695,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3793⟩,⟨⟨(R u79 Z747 79),(R (R Z5768 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6987,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,Z3006,(R Z4816 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5009 u96 96) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1287,Z6110,Z1287,Z1287⟩,⟨(R Z2266 u42 42),(R (R Z7227 u82 82) u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z434 65),(R Z5430 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R Z6455 u92 92),Z1465,Z1465⟩,⟨(R u49 Z2509 49),Z7587,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3540⟩,⟨⟨(R u15 Z630 15),Z5645,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1788,Z6682,Z1788,Z1788⟩,⟨(R u113 Z2745 113),Z7743,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3854⟩,⟨⟨(R u15 Z768 15),(R (R Z5819 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2024 u104 104),Z7014,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3057 127),(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u68 Z176 68),Z5042,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1303,(R (R Z6170 u82 82) u83 83),Z1303,Z1303⟩,⟨Z2295,(R Z7251 u82 82),Z2295,Z2295⟩,(R u127 Z3263 127)⟩,⟨⟨Z486,Z5522,Z486,Z486⟩,⟨Z1512,Z6511,Z1512,Z1512⟩,⟨(R u113 Z2533 113),(R Z7646 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3616⟩,⟨⟨Z692,Z5693,Z692,Z692⟩,⟨Z1820,Z6888,Z1820,Z1820⟩,⟨(R u40 Z2871 40),Z7790,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3886⟩,⟨⟨Z935,(R (R Z5849 u42 42) u106 106),Z935,Z935⟩,⟨(R u40 (R u38 Z2042 38) 40),(R (R Z7050 u82 82) u116 116),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,Z3109,(R (R Z4880 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5116 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R Z6234 u83 83),Z1341,Z1341⟩,⟨Z2352,(R Z7289 u82 82),Z2352,Z2352⟩,Z3323⟩,⟨⟨(R u15 Z519 15),Z5550,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1546 86),Z6554,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2572 113),(R Z7674 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3706⟩,⟨⟨Z718,(R (R (R Z5734 u42 42) u96 96) u106 106),Z718,Z718⟩,⟨Z1912,(R Z6916 u82 82),Z1912,Z1912⟩,⟨(R u113 Z2955 113),(R Z7846 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4741 u72 72)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5891 u83 83),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2128,(R Z7117 u92 92),Z2128,Z2128⟩,(R u127 Z3163 127),(R (R Z4901 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4987,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1264,Z6082,Z1264,Z1264⟩,⟨Z2242,Z7165,Z2242,Z2242⟩,Z3220⟩,⟨⟨(R u79 Z341 79),(R (R Z5172 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,Z6346,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7390 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3467⟩,⟨⟨(R Z590 u4 4),(R Z5607 u96 96),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6627,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z7707,Z2700,Z2700⟩,Z3800⟩,⟨⟨(R u79 Z752 79),(R (R Z5772 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6992,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,(R Z3014 u106 106),(R (R Z4823 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1291,Z6131,Z1291,Z1291⟩,⟨Z2276,(R (R Z7234 u82 82) u92 92),Z2276,Z2276⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5462 u87 87) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,(R Z6476 u92 92),Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z7611,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3559⟩,⟨⟨(R u79 Z647 79),(R Z5653 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1798,(R Z6690 u116 116),Z1798,Z1798⟩,⟨(R Z2775 u22 22),(R Z7756 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5832 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,Z7029,Z2029,Z2029⟩,Z3068,(R (R Z4855 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z5052,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1307,(R Z6194 u82 82),Z1307,Z1307⟩,⟨Z2327,(R Z7260 u82 82),Z2327,Z2327⟩,(R u63 Z3268 63)⟩,⟨⟨Z497,Z5531,Z497,Z497⟩,⟨(R Z1521 u22 22),(R Z6523 u116 116),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2540 113),(R Z7650 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3632⟩,⟨⟨Z697,(R (R (R Z5710 u42 42) u96 96) u106 106),Z697,Z697⟩,⟨Z1826,Z6896,Z1826,Z1826⟩,⟨(R u49 Z2914 49),(R Z7805 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R (R (R Z4527 u42 42) u96 96) u106 106)⟩,⟨⟨Z1023,(R Z5854 u120 120),Z1023,Z1023⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z7066 u83 83),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R (R Z3121 u92 92) u116 116),(R (R (R Z4885 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5128,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,(R Z6254 u83 83),Z1350,Z1350⟩,⟨Z2364,(R Z7331 u83 83),Z2364,Z2364⟩,Z3328⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5569 u42 42) u106 106) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6562,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R Z7680 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3726⟩,⟨⟨Z722,(R Z5738 u96 96),Z722,Z722⟩,⟨(R Z1920 u102 102),Z6960,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2965,Z7851,Z2965,Z2965⟩,(R (R Z4748 u72 72) u120 120)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6031,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2134 u106 106),Z7122,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3177,(R (R Z4914 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4969,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1151 u24 24),Z6050,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2217,Z7127,Z2217,Z2217⟩,Z3200⟩,⟨⟨(R u38 Z262 38),(R Z5138 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z6274 u83 83),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2390,(R (R Z7342 u83 83) u92 92),Z2390,Z2390⟩,Z3417⟩,⟨⟨(R u79 Z550 79),(R Z5587 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1619,Z6583,Z1619,Z1619⟩,⟨(R u49 Z2610 49),(R (R Z7685 u92 92) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3739⟩,⟨⟨(R u15 Z734 15),(R (R Z5747 u96 96) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6976 u92 92),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R Z2990 u42 42),(R Z4758 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z4995 u42 42) u106 106),Z35,Z35⟩,⟨Z1274,(R Z6091 u116 116),Z1274,Z1274⟩,⟨Z2251,Z7172,Z2251,Z2251⟩,Z3225⟩,⟨⟨Z406,(R (R Z5177 u42 42) u106 106),Z406,Z406⟩,⟨(R Z1418 u20 20),Z6414,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2492,(R Z7567 u92 92),Z2492,Z2492⟩,Z3495⟩,⟨⟨Z604,Z5630,Z604,Z604⟩,⟨(R Z1761 u102 102),Z6667,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2727 113),Z7729,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3829⟩,⟨⟨(R u15 Z761 15),Z5781,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1944 38),Z6999,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z3025 63),(R (R (R Z4831 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R Z113 u4 4),Z5034,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1296,Z6155,Z1296,Z1296⟩,⟨Z2287,(R Z7242 u82 82),Z2287,Z2287⟩,(R u127 Z3253 127)⟩,⟨⟨Z455,(R (R Z5514 u42 42) u106 106),Z455,Z455⟩,⟨Z1500,(R Z6487 u92 92),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z7633 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3585⟩,⟨⟨(R u79 Z659 79),(R Z5662 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,(R Z6703 u116 116),Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z7762,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2035 40),(R Z7035 u116 116),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3087,(R Z4864 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5104 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1324,(R Z6219 u82 82),Z1324,Z1324⟩,⟨Z2343,(R Z7278 u82 82),Z2343,Z2343⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z508 u106 106),(R Z5540 u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1533,Z6535,Z1533,Z1533⟩,⟨(R u49 Z2545 49),(R Z7658 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3642⟩,⟨⟨Z708,(R Z5716 u96 96),Z708,Z708⟩,⟨Z1846,(R Z6906 u82 82),Z1846,Z1846⟩,⟨(R u49 Z2932 49),(R Z7815 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R (R Z4662 u42 42) u106 106) u120 120)⟩,⟨⟨(R Z1048 u22 22),(R Z5863 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),Z7106,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3137 63),(R (R Z4891 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4977,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1247,Z6063,Z1247,Z1247⟩,⟨Z2229,Z7136,Z2229,Z2229⟩,Z3208⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5146 u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1395,(R Z6290 u83 83),Z1395,Z1395⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7357 u83 83),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3434⟩,⟨⟨(R u79 Z557 79),(R Z5600 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6599,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,Z7689,Z2664,Z2664⟩,Z3763⟩,⟨⟨(R u79 Z743 79),(R (R Z5751 u96 96) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1932 38),(R Z6980 u92 92),(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z2998,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1283,Z6099,Z1283,Z1283⟩,⟨Z2261,(R Z7216 u82 82),Z2261,Z2261⟩,Z3229⟩,⟨⟨(R u1 Z420 1),(R Z5191 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1454,Z6446,Z1454,Z1454⟩,⟨Z2503,(R Z7577 u92 92),Z2503,Z2503⟩,Z3517⟩,⟨⟨Z618,(R (R Z5637 u42 42) u106 106),Z618,Z618⟩,⟨Z1785,Z6675,Z1785,Z1785⟩,⟨(R u113 Z2738 113),(R Z7738 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3847⟩,⟨⟨(R u15 Z765 15),(R Z5786 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2016,Z7011,Z2016,Z2016⟩,(R u127 Z3050 127),(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1300,Z6163,Z1300,Z1300⟩,⟨(R Z2291 u106 106),(R Z7247 u82 82),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z481 u42 42),Z5519,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1506,Z6498,Z1506,Z1506⟩,⟨(R u113 Z2529 113),(R Z7642 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613⟩,⟨⟨Z682,(R (R Z5689 u42 42) u106 106),Z682,Z682⟩,⟨Z1817,Z6711,Z1817,Z1817⟩,⟨(R (R Z2855 u87 87) u120 120),Z7768,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3882⟩,⟨⟨(R Z888 u20 20),(R (R Z5845 u42 42) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z2039 40),(R Z7042 u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3094,(R (R (R Z4876 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5112 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z6226 u82 82),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2348,(R Z7285 u82 82),Z2348,Z2348⟩,Z3317⟩,⟨⟨Z512,Z5546,Z512,Z512⟩,⟨(R u86 Z1543 86),Z6547,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2549 49),(R Z7665 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3697⟩,⟨⟨Z715,(R Z5730 u96 96),Z715,Z715⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6912 u82 82),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2947 113),(R Z7841 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4737 u72 72)⟩,⟨⟨(R Z1075 u87 87),(R Z5869 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2109,(R Z7114 u92 92),Z2109,Z2109⟩,(R u127 Z3153 127),(R (R Z4898 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4983,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1259,Z6071,Z1259,Z1259⟩,⟨Z2238,(R Z7149 u116 116),Z2238,Z2238⟩,Z3214⟩,⟨⟨(R u15 Z314 15),(R Z5154 u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1401,Z6319,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7365 u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3458⟩,⟨⟨Z581,(R Z5604 u96 96),Z581,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6622,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2671 u20 20),Z7696,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3794⟩,⟨⟨(R u79 Z748 79),(R (R Z5769 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6989 u116 116),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,Z3009,(R Z4818 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5010 u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1288,Z6118,Z1288,Z1288⟩,⟨Z2273,(R (R Z7228 u82 82) u92 92),Z2273,Z2273⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5432 u87 87) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R Z6470 u92 92),Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z7596,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3543⟩,⟨⟨(R u15 Z634 15),Z5648,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1789,Z6683,Z1789,Z1789⟩,⟨Z2750,Z7744,Z2750,Z2750⟩,Z3860⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5820 u42 42) u106 106) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2025 u104 104),(R Z7024 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3061 127),(R (R Z4851 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z5047,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1304,(R (R Z6186 u82 82) u92 92),Z1304,Z1304⟩,⟨Z2300,(R (R Z7254 u82 82) u116 116),Z2300,Z2300⟩,(R u63 Z3265 63)⟩,⟨⟨Z488,(R (R Z5525 u42 42) u106 106),Z488,Z488⟩,⟨Z1513,Z6514,Z1513,Z1513⟩,⟨(R u113 Z2534 113),(R Z7647 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3618⟩,⟨⟨Z693,Z5704,Z693,Z693⟩,⟨Z1821,(R Z6889 u92 92),Z1821,Z1821⟩,⟨(R u40 Z2876 40),Z7792,(R u40 Z2876 40),(R u40 Z2876 40)⟩,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩,⟨⟨Z936,(R (R (R Z5850 u42 42) u106 106) u120 120),Z936,Z936⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z7051 u82 82),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,(R Z3118 u116 116),(R Z4881 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5120 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z6242 u83 83),Z1343,Z1343⟩,⟨(R u38 Z2357 38),(R (R Z7290 u82 82) u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3324⟩,⟨⟨(R u15 Z524 15),(R Z5563 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1549 u96 96),Z6555,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2573 113),(R Z7676 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3716⟩,⟨⟨Z719,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z719,Z719⟩,⟨Z1913,(R Z6922 u83 83),Z1913,Z1913⟩,⟨(R u113 Z2956 113),(R Z7847 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4743 u72 72)⟩,⟨⟨(R u86 Z1112 86),Z5915,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2130 u106 106),Z7118,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3164 127),(R (R Z4902 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4988 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1265,Z6083,Z1265,Z1265⟩,⟨Z2247,Z7166,Z2247,Z2247⟩,Z3221⟩,⟨⟨(R u79 Z344 79),(R (R Z5173 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1410,(R Z6402 u92 92),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7391 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3488⟩,⟨⟨(R u68 Z593 68),(R (R Z5610 u42 42) u106 106),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1712,Z6654,Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z7709 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3811⟩,⟨⟨(R u79 Z754 79),(R (R Z5773 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6993,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,(R Z3015 u106 106),(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5018 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1292,Z6138,Z1292,Z1292⟩,⟨Z2277,(R (R (R Z7235 u82 82) u92 92) u116 116),Z2277,Z2277⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,(R Z6478 u92 92),Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z7626,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3566⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1799,(R Z6691 u116 116),Z1799,Z1799⟩,⟨(R u86 Z2788 86),Z7758,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5833,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z7030,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,Z3071,(R (R (R Z4856 u72 72) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z5054 u120 120),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1308,(R Z6195 u82 82),Z1308,Z1308⟩,⟨Z2328,(R (R Z7262 u82 82) u116 116),Z2328,Z2328⟩,(R u63 Z3271 63)⟩,⟨⟨Z499,(R Z5532 u96 96),Z499,Z499⟩,⟨(R Z1522 u22 22),Z6526,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2541,(R Z7651 u92 92),Z2541,Z2541⟩,Z3633⟩,⟨⟨Z702,(R Z5712 u96 96),Z702,Z702⟩,⟨(R u40 Z1829 40),(R Z6898 u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2917 49),(R Z7809 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R (R Z4622 u42 42) u106 106)⟩,⟨⟨Z1037,Z5855,Z1037,Z1037⟩,⟨(R u40 Z2047 40),Z7071,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R (R Z3122 u92 92) u116 116),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120)⟩⟩,⟨⟨⟨Z244,(R (R Z5131 u42 42) u106 106),Z244,Z244⟩,⟨Z1356,(R Z6255 u83 83),Z1356,Z1356⟩,⟨(R u38 Z2368 38),(R (R Z7333 u83 83) u92 92),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3342⟩,⟨⟨(R u79 Z539 79),(R (R Z5570 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6563,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z7681 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3729⟩,⟨⟨Z723,(R (R Z5740 u96 96) u120 120),Z723,Z723⟩,⟨(R Z1922 u102 102),(R Z6968 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2978,(R Z7852 u116 116),Z2978,Z2978⟩,(R Z4749 u72 72)⟩,⟨⟨(R u86 Z1122 86),(R Z6034 u82 82),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,Z7123,Z2189,Z2189⟩,Z3190,Z4919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4972 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1153 u24 24),(R Z6054 u92 92),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2218,Z7128,Z2218,Z2218⟩,Z3201⟩,⟨⟨(R Z268 u22 22),(R (R (R Z5141 u42 42) u96 96) u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z6282 u83 83) u116 116),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7353 u83 83),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3418⟩,⟨⟨(R u79 Z551 79),(R (R Z5591 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1629,Z6587,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R (R Z7686 u92 92) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩,⟨⟨(R u15 Z737 15),(R Z5748 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1929 38),(R Z6977 u92 92),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R Z2991 u42 42),(R (R (R Z4761 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5000,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1277,Z6094,Z1277,Z1277⟩,⟨Z2252,(R (R Z7177 u82 82) u83 83),Z2252,Z2252⟩,Z3226⟩,⟨⟨(R u1 Z408 1),Z5178,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1420 u20 20),Z6430,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2493,(R Z7573 u92 92),Z2493,Z2493⟩,Z3496⟩,⟨⟨(R u68 Z606 68),(R (R Z5634 u42 42) u106 106),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R Z1762 u106 106),Z6670,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2731 113),(R Z7730 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3830⟩,⟨⟨(R u15 Z762 15),(R Z5783 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z7000,Z1977,Z1977⟩,(R u63 Z3037 63),(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5036 u42 42) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1297,(R Z6158 u116 116),Z1297,Z1297⟩,⟨Z2288,(R Z7243 u82 82),Z2288,Z2288⟩,(R u127 Z3254 127)⟩,⟨⟨Z459,Z5515,Z459,Z459⟩,⟨Z1501,(R Z6490 u92 92),Z1501,Z1501⟩,⟨(R u113 Z2526 113),(R Z7638 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3589⟩,⟨⟨(R u79 Z660 79),(R (R Z5665 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,(R Z6706 u116 116),Z1813,Z1813⟩,⟨(R u63 Z2826 63),Z7764,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3879⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5841 u42 42) u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u40 Z2036 40),Z7036,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3089,(R (R Z4865 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5105,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1333,(R (R Z6222 u82 82) u116 116),Z1333,Z1333⟩,⟨Z2344,(R Z7281 u82 82),Z2344,Z2344⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z509 u106 106),(R Z5541 u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u86 Z1534 86),Z6538,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2546 49),(R Z7662 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3647⟩,⟨⟨Z709,(R (R (R Z5725 u42 42) u96 96) u106 106),Z709,Z709⟩,⟨(R u68 Z1848 68),(R Z6907 u82 82),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2940 113),(R Z7816 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R (R Z4663 u42 42) u106 106) u120 120)⟩,⟨⟨(R u86 Z1057 86),Z5864,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2105 u42 42),(R Z7107 u92 92),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3140 63),(R Z4893 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4979,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1248,Z6066,Z1248,Z1248⟩,⟨Z2230,(R Z7142 u116 116),Z2230,Z2230⟩,Z3209⟩,⟨⟨Z300,(R Z5147 u96 96),Z300,Z300⟩,⟨Z1397,Z6306,Z1397,Z1397⟩,⟨Z2401,(R (R Z7359 u83 83) u116 116),Z2401,Z2401⟩,Z3437⟩,⟨⟨Z562,(R (R (R Z5601 u42 42) u96 96) u106 106),Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6610,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,Z7692,Z2668,Z2668⟩,Z3765⟩,⟨⟨(R u79 Z744 79),(R Z5752 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1933 38),(R Z6981 u92 92),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3002,(R Z4813 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5007 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1285,(R Z6103 u82 82),Z1285,Z1285⟩,⟨Z2262,(R Z7225 u82 82),Z2262,Z2262⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z424 1),(R Z5418 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1455,(R Z6450 u92 92),Z1455,Z1455⟩,⟨(R Z2504 u104 104),Z7578,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3521⟩,⟨⟨(R u15 Z621 15),Z5638,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,(R Z6678 u116 116),Z1786,Z1786⟩,⟨(R u113 Z2739 113),Z7739,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3848⟩,⟨⟨(R u15 Z766 15),(R (R Z5817 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2019,Z7012,Z2019,Z2019⟩,(R u127 Z3051 127),(R (R (R Z4842 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5040 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1301,Z6166,Z1301,Z1301⟩,⟨(R Z2292 u106 106),(R Z7248 u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z483 u42 42),Z5520,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1507,Z6503,Z1507,Z1507⟩,⟨(R u113 Z2530 113),(R Z7643 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩,⟨⟨Z685,(R (R (R Z5690 u42 42) u106 106) u120 120),Z685,Z685⟩,⟨Z1818,(R Z6884 u82 82),Z1818,Z1818⟩,⟨(R u40 Z2865 40),Z7774,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3884⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5847 u42 42) u106 106) u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2040 40),(R Z7043 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3096,(R Z4877 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5114,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1339 u82 82),(R Z6227 u82 82),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u38 Z2350 38),(R Z7286 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3318⟩,⟨⟨(R u15 Z517 15),Z5547,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u86 Z1544 86),Z6550,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2550 49),(R Z7666 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3703⟩,⟨⟨Z716,(R (R (R Z5732 u42 42) u96 96) u106 106),Z716,Z716⟩,⟨Z1871,(R (R Z6914 u82 82) u116 116),Z1871,Z1871⟩,⟨(R u113 Z2952 113),Z7842,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4738 u72 72)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z5870 u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2121,(R (R Z7115 u92 92) u116 116),Z2121,Z2121⟩,(R u127 Z3154 127),(R Z4899 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4984 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1260,Z6078,Z1260,Z1260⟩,⟨Z2240,Z7151,Z2240,Z2240⟩,Z3215⟩,⟨⟨(R u15 Z317 15),Z5156,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1404,Z6330,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7375 u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3460⟩,⟨⟨(R Z587 u4 4),(R (R Z5605 u96 96) u120 120),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6623,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2672 u20 20),Z7700,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3797⟩,⟨⟨(R u79 Z749 79),(R (R Z5770 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6990,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,(R Z3012 u106 106),(R (R (R Z4819 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5011 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1289,Z6126,Z1289,Z1289⟩,⟨Z2274,(R (R Z7232 u82 82) u92 92),Z2274,Z2274⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R Z6474 u92 92),Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z7604,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3553⟩,⟨⟨(R u79 Z645 79),(R Z5650 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1796,Z6686,Z1796,Z1796⟩,⟨Z2753,(R Z7745 u116 116),Z2753,Z2753⟩,Z3861⟩,⟨⟨(R u79 Z788 79),(R (R Z5822 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2027 u104 104),Z7027,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3062 127),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z5049,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1305,(R Z6190 u82 82),Z1305,Z1305⟩,⟨Z2319,(R Z7255 u82 82),Z2319,Z2319⟩,(R u63 Z3266 63)⟩,⟨⟨Z491,Z5528,Z491,Z491⟩,⟨Z1516,Z6519,Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R Z7648 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3619⟩,⟨⟨Z694,(R Z5706 u120 120),Z694,Z694⟩,⟨(R u40 Z1823 40),Z6890,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2881 u24 24),(R Z7795 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5851 u42 42) u106 106) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z7052 u82 82),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,(R (R Z3119 u92 92) u116 116),(R (R (R Z4883 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5125,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1345,(R (R Z6246 u83 83) u92 92),Z1345,Z1345⟩,⟨(R u38 Z2362 38),(R (R Z7291 u82 82) u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3325⟩,⟨⟨(R u15 Z529 15),(R (R Z5567 u42 42) u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1553,(R Z6558 u116 116),Z1553,Z1553⟩,⟨(R u113 Z2575 113),(R Z7678 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3722⟩,⟨⟨Z720,(R (R (R Z5736 u42 42) u96 96) u106 106),Z720,Z720⟩,⟨(R Z1918 u102 102),(R Z6924 u83 83),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2958 113),Z7848,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R (R Z4744 u42 42) u72 72) u106 106)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z5943 u116 116),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2131 u106 106),Z7119,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3165 127),Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4989,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,Z6086,Z1267,Z1267⟩,⟨Z2248,Z7169,Z2248,Z2248⟩,Z3222⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5174 u42 42) u106 106),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1413,Z6406,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7396 u83 83) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3489⟩,⟨⟨Z595,(R Z5614 u120 120),Z595,Z595⟩,⟨(R Z1736 u42 42),Z6659,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2707 49),Z7710,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3813⟩,⟨⟨(R u79 Z757 79),Z5774,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1941 38),Z6996,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R Z3016 u106 106),(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨Z88,Z5019,Z88,Z88⟩,⟨Z1293,Z6139,Z1293,Z1293⟩,⟨Z2278,(R (R Z7236 u82 82) u92 92),Z2278,Z2278⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z449 65),Z5509,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,(R (R Z6482 u92 92) u116 116),Z1496,Z1496⟩,⟨(R u49 Z2521 49),Z7628,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3575⟩,⟨⟨(R u79 Z656 79),(R Z5659 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1800,Z6695,Z1800,Z1800⟩,⟨(R u86 Z2797 86),Z7759,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5835 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z7031 u116 116),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,Z3080,(R (R Z4857 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z5056,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1314,(R Z6203 u82 82),Z1314,Z1314⟩,⟨Z2329,(R Z7263 u82 82),Z2329,Z2329⟩,(R u63 Z3272 63)⟩,⟨⟨Z502,(R (R (R Z5535 u42 42) u96 96) u106 106),Z502,Z502⟩,⟨(R Z1525 u22 22),Z6527,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2542 49),(R Z7652 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3637⟩,⟨⟨Z703,(R Z5713 u96 96),Z703,Z703⟩,⟨(R u40 Z1830 40),Z6900,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2920 49),Z7810,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4658 u42 42) u106 106)⟩,⟨⟨Z1038,Z5856,Z1038,Z1038⟩,⟨(R u40 Z2048 40),(R Z7095 u92 92),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R Z3123 u92 92) u116 116),(R (R (R Z4887 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨Z247,Z5134,Z247,Z247⟩,⟨Z1364,(R Z6258 u83 83),Z1364,Z1364⟩,⟨Z2377,(R (R Z7338 u83 83) u92 92),Z2377,Z2377⟩,Z3378⟩,⟨⟨(R u79 Z543 79),(R (R Z5571 u42 42) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6566,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7682 u92 92) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3730⟩,⟨⟨(R u15 Z730 15),(R Z5743 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6970,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,Z2987,(R Z4754 u72 72)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z6035 u82 82),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2191,Z7124,Z2191,Z2191⟩,Z3194,(R (R Z4955 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4975,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1235,Z6058,Z1235,Z1235⟩,⟨Z2223,Z7132,Z2223,Z2223⟩,Z3202⟩,⟨⟨(R u86 Z281 86),(R Z5144 u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1390 u92 92),(R Z6286 u83 83),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7354 u83 83),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3420⟩,⟨⟨(R u79 Z555 79),Z5596,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1630 u24 24),(R Z6591 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R Z7687 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3760⟩,⟨⟨(R u15 Z741 15),(R Z5749 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1930 38),(R Z6978 u92 92),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z2992,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5002 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1280,Z6095,Z1280,Z1280⟩,⟨Z2259,(R (R Z7178 u82 82) u83 83),Z2259,Z2259⟩,Z3227⟩,⟨⟨(R u1 Z414 1),(R Z5180 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z6438 u116 116),Z1447,Z1447⟩,⟨(R Z2501 u104 104),(R Z7574 u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3498⟩,⟨⟨(R u68 Z609 68),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6671,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2732 113),(R Z7731 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3832⟩,⟨⟨(R u15 Z763 15),Z5784,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1978 40),(R Z7006 u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3045 127),(R (R Z4835 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5037 u42 42) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1298,(R Z6159 u116 116),Z1298,Z1298⟩,⟨(R Z2289 u106 106),(R Z7244 u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3256 127)⟩,⟨⟨Z471,Z5517,Z471,Z471⟩,⟨Z1503,Z6494,Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R (R Z7640 u92 92) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3591⟩,⟨⟨Z669,(R Z5669 u120 120),Z669,Z669⟩,⟨Z1814,(R Z6707 u116 116),Z1814,Z1814⟩,⟨(R u127 Z2846 127),(R Z7766 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R Z5843 u42 42) u106 106),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u40 Z2037 40),(R Z7040 u82 82),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3091,(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5108 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z6223 u82 82) u116 116),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2345,(R Z7283 u82 82),Z2345,Z2345⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z510 u106 106),Z5543,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u86 Z1535 86),Z6539,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2547 49),(R Z7663 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3649⟩,⟨⟨Z710,(R Z5728 u96 96),Z710,Z710⟩,⟨(R u68 Z1853 68),(R Z6909 u82 82),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2943 113),(R Z7834 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R (R Z4664 u42 42) u106 106) u120 120)⟩,⟨⟨(R u86 Z1058 86),(R Z5866 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2107 u42 42),(R Z7108 u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3151 127),(R Z4894 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4980 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1256,Z6067,Z1256,Z1256⟩,⟨Z2236,Z7143,Z2236,Z2236⟩,Z3210⟩,⟨⟨(R u15 Z308 15),(R (R Z5150 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1398,Z6310,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7360 u83 83),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3451⟩,⟨⟨Z565,(R Z5602 u96 96),Z565,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6615,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2669 u20 20),(R Z7694 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3774⟩,⟨⟨(R u79 Z745 79),(R (R Z5761 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1934 38),Z6982,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3004,(R (R Z4815 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5008 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1286,(R Z6106 u83 83),Z1286,Z1286⟩,⟨(R Z2263 u42 42),(R Z7226 u82 82),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5424 u42 42) u87 87) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,(R Z6454 u92 92),Z1464,Z1464⟩,⟨(R Z2505 u104 104),Z7586,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3536⟩,⟨⟨(R u15 Z622 15),Z5643,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1787,(R Z6679 u116 116),Z1787,Z1787⟩,⟨(R u113 Z2743 113),Z7740,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3849⟩,⟨⟨(R u15 Z767 15),(R (R Z5818 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2022,(R Z7013 u116 116),Z2022,Z2022⟩,(R u127 Z3056 127),(R (R Z4846 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z5041 u42 42) u106 106),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1302,Z6167,Z1302,Z1302⟩,⟨(R Z2294 u106 106),(R Z7249 u82 82),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z484 u42 42),(R Z5521 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1510,Z6510,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z7644 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩,⟨⟨Z688,(R (R Z5692 u42 42) u106 106),Z688,Z688⟩,⟨(R u40 Z1819 40),(R Z6885 u83 83),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2870,(R Z7788 u116 116),Z2870,Z2870⟩,Z3885⟩,⟨⟨Z934,(R (R Z5848 u42 42) u106 106),Z934,Z934⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z7048 u82 82),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,Z3100,(R Z4879 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5115,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z6231 u82 82),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2351,(R Z7288 u82 82),Z2351,Z2351⟩,Z3320⟩,⟨⟨(R u15 Z518 15),(R Z5548 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1545,Z6551,Z1545,Z1545⟩,⟨(R u49 Z2551 49),(R Z7673 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3704⟩,⟨⟨Z717,(R (R (R Z5733 u42 42) u96 96) u106 106),Z717,Z717⟩,⟨Z1911,(R Z6915 u82 82),Z1911,Z1911⟩,⟨(R u113 Z2953 113),Z7844,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5879,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2122,(R Z7116 u92 92),Z2122,Z2122⟩,(R u127 Z3162 127),(R Z4900 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4986,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1262,Z6079,Z1262,Z1262⟩,⟨Z2241,(R Z7164 u116 116),Z2241,Z2241⟩,Z3217⟩,⟨⟨(R u15 Z320 15),(R (R Z5165 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1406,(R Z6338 u116 116),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7389 u83 83) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3465⟩,⟨⟨Z588,(R Z5606 u96 96),Z588,Z588⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6626,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2673 u20 20),(R Z7702 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3799⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5771 u42 42) u106 106) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6991,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,Z3013,(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5014 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1290,Z6130,Z1290,Z1290⟩,⟨Z2275,(R (R Z7233 u82 82) u92 92),Z2275,Z2275⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R Z6475 u92 92),Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R Z7609 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3557⟩,⟨⟨(R u79 Z646 79),Z5652,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1797,Z6687,Z1797,Z1797⟩,⟨(R u38 Z2767 38),Z7746,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3862⟩,⟨⟨(R u79 Z791 79),(R Z5825 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2028 u104 104),(R Z7028 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3063 127),(R (R Z4854 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z5050,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1306,(R Z6191 u82 82),Z1306,Z1306⟩,⟨Z2326,(R Z7256 u82 82),Z2326,Z2326⟩,(R u63 Z3267 63)⟩,⟨⟨Z496,(R Z5529 u120 120),Z496,Z496⟩,⟨Z1519,(R Z6522 u116 116),Z1519,Z1519⟩,⟨(R u113 Z2538 113),(R (R Z7649 u92 92) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3620⟩,⟨⟨Z695,(R Z5709 u96 96),Z695,Z695⟩,⟨(R u40 Z1824 40),Z6891,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2912,Z7796,Z2912,Z2912⟩,Z4419⟩,⟨⟨(R Z941 u20 20),Z5853,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z7058 u83 83),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,(R Z3120 u92 92),(R (R (R Z4884 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5127 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1349,(R Z6250 u83 83),Z1349,Z1349⟩,⟨(R u38 Z2363 38),(R Z7292 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3326⟩,⟨⟨(R u15 Z530 15),(R (R Z5568 u42 42) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7679 u92 92) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3725⟩,⟨⟨Z721,(R (R (R Z5737 u42 42) u96 96) u106 106),Z721,Z721⟩,⟨(R Z1919 u102 102),(R Z6930 u83 83),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2961,(R Z7849 u116 116),Z2961,Z2961⟩,(R Z4747 u72 72)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z6030,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2133 u106 106),Z7120,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3166 127),(R Z4910 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4990,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1268,Z6087,Z1268,Z1268⟩,⟨Z2249,(R Z7170 u116 116),Z2249,Z2249⟩,Z3223⟩,⟨⟨(R u40 Z357 40),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1415 u20 20),Z6410,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2454,(R Z7397 u83 83),Z2454,Z2454⟩,Z3491⟩,⟨⟨(R u68 Z600 68),Z5615,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6662 u116 116),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2718 49),(R Z7724 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3814⟩,⟨⟨(R u15 Z759 15),Z5775,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1942 38),Z6997,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R Z3017 u106 106),(R Z4828 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5029 u42 42) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1294,Z6146,Z1294,Z1294⟩,⟨Z2285,(R (R Z7237 u82 82) u92 92),Z2285,Z2285⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z450 65),(R Z5510 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1497,(R (R Z6483 u92 92) u116 116),Z1497,Z1497⟩,⟨(R u49 Z2522 49),(R Z7631 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3578⟩,⟨⟨(R u79 Z657 79),(R (R Z5660 u96 96) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z6699,Z1808,Z1808⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7760 u116 116),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5838 u42 42) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z7032,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,Z3085,(R (R Z4858 u72 72) u96 96)⟩⟩,⟨⟨⟨Z194,Z5102,Z194,Z194⟩,⟨Z1320,(R Z6211 u82 82),Z1320,Z1320⟩,⟨Z2330,(R (R Z7269 u82 82) u116 116),Z2330,Z2330⟩,(R u63 Z3273 63)⟩,⟨⟨Z506,(R Z5538 u96 96),Z506,Z506⟩,⟨(R u86 Z1531 86),Z6530,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2543 49),(R Z7655 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3639⟩,⟨⟨Z704,(R (R Z5714 u96 96) u120 120),Z704,Z704⟩,⟨Z1832,(R (R Z6901 u82 82) u83 83),Z1832,Z1832⟩,⟨(R u49 Z2921 49),(R Z7812 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4660 u42 42) u106 106)⟩,⟨⟨(R Z1044 u22 22),(R Z5857 u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2049 40),Z7096,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3124,(R (R (R Z4888 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨Z249,(R Z5135 u120 120),Z249,Z249⟩,⟨Z1366,(R Z6262 u83 83),Z1366,Z1366⟩,⟨Z2378,(R (R Z7339 u83 83) u92 92),Z2378,Z2378⟩,Z3397⟩,⟨⟨(R u79 Z544 79),(R Z5581 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6567,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7683 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3732⟩,⟨⟨(R u15 Z731 15),(R Z5745 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z6972 u92 92),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,(R Z2988 u42 42),(R Z4756 u72 72)⟩,⟨⟨Z1141,(R Z6038 u83 83),Z1141,Z1141⟩,⟨Z2214,(R Z7125 u116 116),Z2214,Z2214⟩,Z3195,Z4966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22254 ok22254)

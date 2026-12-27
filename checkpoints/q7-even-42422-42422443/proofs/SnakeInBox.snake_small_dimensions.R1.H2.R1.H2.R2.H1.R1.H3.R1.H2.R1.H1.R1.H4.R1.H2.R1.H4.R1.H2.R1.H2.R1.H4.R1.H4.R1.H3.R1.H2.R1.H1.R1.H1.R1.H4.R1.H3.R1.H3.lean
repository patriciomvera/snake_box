import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s12412 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5906137136) (lf 90117) (lf 90117)) (lf 12101532535098593321030) (lf 3359035) (lf 119859653066816)) (node (node (lf 1499287) (lf 936857581929496646) (lf 1499287) (lf 1499287)) (lf 66526963769431) (lf 16643981347) (lf 9298239993616737894484)) (node (lf 10994736874783047434250) (lf 66527500509225) (lf 954865381221548072) (lf 860290894866645042)) (node (lf 7010609527555859234970) (lf 141304224522429) (lf 1008908577555300404) (lf 12818677848))) (node (node (node (lf 9597722763) (lf 828760193877082162) (lf 9597722763) (lf 9597722763)) (lf 8781650092566125265038) (lf 3244363) (lf 14227767368)) (node (lf 14698111115) (lf 68725718605909) (lf 837755296490618908) (lf 122604942622732)) (node (lf 62126769446959) (lf 62129722695761) (lf 138546787188776) (lf 1004418177973239864)) (node (lf 12685107357) (lf 2023663) (lf 16643981364) (lf 81368424251412))) (node (node (node (lf 1286285) (lf 909828285704781880) (lf 1286285) (lf 1286285)) (lf 117661972979858) (lf 3260771) (lf 1117015860944044104)) (node (lf 270359) (lf 9298167940976811344028) (lf 1080949679992668188) (lf 860285396503117862)) (node (lf 64324987412501) (lf 13724918087124272185396) (lf 1117024657037197352) (lf 122608163913788)) (node (lf 96718788228421268288176160) (lf 17249050865) (lf 1008906378532159542) (lf 8117513229723985657876))) (node (node (node (lf 14161191059) (lf 103361878491196) (lf 14161191059) (lf 14161191059)) (lf 51132995510293) (lf 3375481) (lf 136353804124246)) (node (lf 352291) (lf 106390194929471083827036192) (lf 963865983540641832) (lf 105014769680426)) (node (lf 66524816023607) (lf 140754200477880) (lf 954858784151896110) (lf 111063492919370)) (node (lf 47834058006599) (lf 3260685) (lf 1135009369000837178) (lf 936842187961401386)))) (node (node (node (node (lf 155659) (lf 108858631045168) (lf 155659) (lf 155659)) (lf 14631420107) (lf 3375425) (lf 138551351017536)) (node (node (lf 1237141) (lf 114356189331536) (lf 1237141) (lf 1237141)) (lf 66526426865737) (lf 783712100156768284) (lf 1004384090159480844)) (node (lf 102816082649227) (lf 7181262891) (lf 105557948629032) (lf 1004411580500721714)) (node (lf 1548349) (lf 139104999932092) (lf 589876) (lf 122610311299164))) (node (node (node (lf 11476787339) (lf 846777889579302968) (lf 11476787339) (lf 11476787339)) (lf 62127843434569) (lf 3277139) (lf 16107044936)) (node (lf 85837127663781805736280084) (lf 53332555767837) (lf 1008892084880834588) (lf 1004400583371014164)) (node (lf 92487031301390908245950482) (lf 111225898279995991730552880) (lf 963886874261880872) (lf 122607895412792)) (node (lf 16980091037) (lf 1958079) (lf 1080980466318344244) (lf 81371645476884))) (node (node (node (lf 13892706443) (lf 101162049798200) (lf 13892706443) (lf 13892706443)) (lf 48933972369477) (lf 3178861) (lf 119860592590926)) (node (lf 1269903) (lf 794719) (lf 117658213859356) (lf 122606687125542)) (node (lf 1499191) (lf 7986667575) (lf 954858784151732270) (lf 122609640030276)) (node (lf 140750441922748) (lf 17249018081) (lf 123157516910646) (lf 81371645804564))) (node (node (node (lf 14161240211) (lf 108859436351556) (lf 14161240211) (lf 14161240211)) (lf 120960574963860) (lf 3219847) (lf 136354072559706)) (node (lf 56628540203047) (lf 140752589668560) (lf 105557411659816) (lf 122607492284464)) (node (lf 12953526455) (lf 8389615707) (lf 123156980039726) (lf 122609103437898)) (node (lf 1753287) (lf 3326229) (lf 131953878499386) (lf 97863514603568)))) (node (node (node (node (lf 1409392645) (lf 114356994572336) (lf 1409392645) (lf 1409392645)) (lf 119860593516682) (lf 3178821) (lf 8265105220901695832128)) (node (node (lf 1269787) (lf 115456506265682) (lf 1269787) (lf 1269787)) (lf 67626072694859) (lf 864776894657396764) (lf 105012756250636)) (node (lf 1548429) (lf 200119438647402) (lf 1080969471201902632) (lf 122607492825138)) (node (lf 33539064504349) (lf 2105591) (lf 131948912115764) (lf 12818743400))) (node (node (node (lf 7453250302387237781643) (lf 846777892800528440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16174948559) (lf 3408225) (lf 963883575726948424)) (node (lf 121506572181645) (lf 139103053766869) (lf 837755297430192156) (lf 1004411578487455764)) (node (lf 12483739827) (lf 140753663541456) (lf 1117009263874179112) (lf 122608163520572)) (node (lf 516151) (lf 8658067521) (lf 1080987063388209204) (lf 828743701202665492))) (node (node (node (lf 1712269) (lf 891816085010546748) (lf 1712269) (lf 1712269)) (lf 64327135158341) (lf 3441009) (lf 119860995244116)) (node (lf 1564823) (lf 1843423) (lf 136349911810076) (lf 105014501376038)) (node (lf 7010591510958326464662) (lf 66528440393833) (lf 8264961095818015064110) (lf 14966128708)) (node (lf 614467) (lf 17248821441) (lf 9150539923744552026166) (lf 828753596807315494))) (node (node (node (lf 10182981059645083369476) (lf 115454627168324) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 118211661586583) (lf 3383707) (lf 138553498501216)) (node (lf 1425575) (lf 942147) (lf 123151745187880) (lf 14965833776)) (node (lf 1531963) (lf 16980598971) (lf 8265096203806836424750) (lf 1004423677276291154)) (node (lf 57729259987013) (lf 3162411) (lf 9298167921729048674362) (lf 945857082320945200)))) (node (node (node (node (lf 1138699) (lf 7785349168) (lf 1138699) (lf 1138699)) (lf 114912858300615) (lf 3342661) (lf 9150593972437638709312)) (node (lf 10537361547) (lf 1810525) (lf 1008892084880736284) (lf 105012756414476)) (node (lf 1071961176664260750) (lf 7449731119) (lf 117653516124200) (lf 891817741928415288)) (node (lf 68723839311925) (lf 2056439) (lf 14362001460) (lf 76970377740300))) (node (node (node (lf 1206980094170578948) (lf 101162049634360) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 102158438020455122562727954) (lf 3514795) (lf 1117009263874179144)) (node (lf 990878240020267148) (lf 139103322218653) (lf 105563585773596) (lf 1004423673115541524)) (node (lf 31339638579221) (lf 68727597867093) (lf 1117012562409111592) (lf 105015977639996)) (node (lf 1564855) (lf 8657969249) (lf 105565330604086) (lf 945837291111743508))) (node (node (node (lf 5570207763) (lf 891816087292264508) (lf 5570207763) (lf 5570207763)) (lf 64327403610181) (lf 3178869) (lf 138552693194836)) (node (lf 4362346525) (lf 1843297) (lf 837765192095219752) (lf 122606955397162)) (node (lf 1515577) (lf 113643749955258445950812216) (lf 105564793733166) (lf 108864469663814)) (node (lf 1459205866317692932) (lf 3219847) (lf 8265006138411358617658) (lf 91266713714726))) (node (node (node (lf 14295474325) (lf 7785349188) (lf 14295474325) (lf 14295474325)) (lf 53332287348821) (lf 13825064995) (lf 8265105231896812109908)) (node (lf 57727649128487) (lf 7047274535) (lf 954863182198259752) (lf 122610311200816)) (node (lf 103916399648939) (lf 68727329235005) (lf 9298167915131978907694) (lf 120959097602136)) (node (lf 48933703852101) (lf 3375413) (lf 963875879145504832) (lf 936852081955274800))))) (node (node (node (node (node (lf 155653) (lf 6979878960) (lf 155653) (lf 155653)) (lf 12175328513094792527882) (lf 3391803) (lf 123158187999296)) (node (node (lf 1761431) (lf 990900775847395398) (lf 1761431) (lf 1761431)) (lf 66526426882121) (lf 16912449571) (lf 9298239996915272777818)) (node (lf 10994736881380117200906) (lf 13282196226605860044872) (lf 1008908577555300392) (lf 1004406082942500914)) (node (lf 9224227824150620029082) (lf 140754468946140) (lf 1135009369000722484) (lf 14966161496))) (node (node (node (lf 10403029131) (lf 828760194950823986) (lf 10403029131) (lf 10403029131)) (lf 8781650092016033906830) (lf 3490127) (lf 14362001480)) (node (lf 14698373275) (lf 51133398294557) (lf 864776894657495068) (lf 122604942688268)) (node (lf 62126769446953) (lf 62129722695729) (lf 16107044904) (lf 105015709204536)) (node (lf 16980091067) (lf 2023647) (lf 16912449588) (lf 936830091722620948))) (node (node (node (lf 1171595) (lf 936849883469054008) (lf 1171595) (lf 1171595)) (lf 119860996235410) (lf 3309923) (lf 1135039055815114824)) (node (lf 221207) (lf 1135030266232520860) (lf 1134992876326420508) (lf 1004400584578973734)) (node (lf 64325255864341) (lf 13724936101522781667380) (lf 1135039055815114792) (lf 122608834625604)) (node (lf 96718788228421268019740704) (lf 17249050849) (lf 1080963973643829302) (lf 945837293393559572))) (node (node (node (lf 12013723795) (lf 936857579513495620) (lf 12013723795) (lf 12013723795)) (lf 64327135043605) (lf 3424633) (lf 138552827412566)) (node (lf 417827) (lf 123709958095056) (lf 1008901980485435432) (lf 122606955724842)) (node (lf 66524279136297) (lf 16712122552) (lf 1008901980485648430) (lf 1004423676739420234)) (node (lf 98531217821732469624815622) (lf 3326221) (lf 116560715481146) (lf 93465736970282)))) (node (node (node (node (lf 77978150488493595035746308) (lf 111056580591664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 119860593516682) (lf 3440961) (lf 7896161332227578953792)) (node (node (lf 1515671) (lf 114356457766992) (lf 1515671) (lf 1515671)) (lf 66526963769417) (lf 85765396955164) (lf 122604942131212)) (node (lf 102266259726474) (lf 1639378441600868458) (lf 12885426216) (lf 105015306551346)) (node (lf 35738222026805) (lf 140754468700348) (lf 116553870278708) (lf 122610311331932))) (node (node (node (lf 11476885643) (lf 846777890921480248) (lf 11476885643) (lf 11476885643)) (lf 62128917192783) (lf 3424599) (lf 16643981384)) (node (lf 85837127663781805736280076) (lf 68725987057693) (lf 1134992876326256668) (lf 860290892853379092)) (node (lf 92487031319405306755432466) (lf 140753663541456) (lf 981901273039798312) (lf 105015709433912)) (node (lf 1135012671898730652) (lf 9445859000902036996286) (lf 1135023662652096564) (lf 801722103438393364))) (node (node (node (lf 13892968591) (lf 101162318233656) (lf 13892968591) (lf 13892968591)) (lf 64327403610195) (lf 3244397) (lf 123159127523406)) (node (lf 1564827) (lf 778331) (lf 119857237147676) (lf 1004411579695415334)) (node (lf 93696104730989123407855638) (lf 16712130775) (lf 1008901980485484590) (lf 14965997636)) (node (lf 140750441922744) (lf 17249018049) (lf 131953610063926) (lf 828753594659766310))) (node (node (node (lf 14161436819) (lf 114355115524164) (lf 14161436819) (lf 14161436819)) (lf 14765695124) (lf 3391869) (lf 138553095848026)) (node (lf 56628540137479) (lf 876647) (lf 4832264232) (lf 105015708942384)) (node (lf 16711622839) (lf 8389615675) (lf 131953073193006) (lf 114362027933776)) (node (lf 14362984647) (lf 3391773) (lf 136351925076026) (lf 846777889042399280)))) (node (node (node (node (lf 4630618117) (lf 115455700910128) (lf 4630618117) (lf 4630618117)) (lf 1695823) (lf 3227973) (lf 9150548936441364922432)) (node (node (lf 3959660571) (lf 120953259130968) (lf 3959660571) (lf 3959660571)) (lf 121510733439179) (lf 85766739132444) (lf 122604942295052)) (node (lf 12617859212) (lf 200119438671981) (lf 1116998268757737512) (lf 860290895269298232)) (node (lf 68723570860085) (lf 2105583) (lf 138546787188788) (lf 14966227048))) (node (node (node (lf 1155085) (lf 891813885987291192) (lf 1155085) (lf 1155085)) (lf 16175079633) (lf 3440993) (lf 963886874261880904)) (node (lf 121508719730837) (lf 121510733455517) (lf 8264979100320919928860) (lf 1004413777510744084)) (node (lf 12215279762) (lf 17181843664) (lf 1008923970718318632) (lf 1004411581171810364)) (node (lf 516143) (lf 8658034801) (lf 1135030259721961524) (lf 828743702276407316))) (node (node (node (lf 13959807116) (lf 103359999148092) (lf 13959807116) (lf 13959807116)) (lf 46734814781461) (lf 3457393) (lf 123159530176596)) (node (lf 1826967) (lf 1827035) (lf 138548935098396) (lf 122606687420454)) (node (lf 9076653869361651925142) (lf 66528306077785) (lf 102266258800686) (lf 12818677828)) (node (lf 680003) (lf 3162371) (lf 8855446061760190873654) (lf 936839988938145830))) (node (node (node (lf 83418980840616371454885892) (lf 115456506216516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 999917328870719638) (lf 3408255) (lf 136355548954736)) (node (lf 1491111) (lf 942115) (lf 131948911951912) (lf 122609103093808)) (node (lf 33539064487979) (lf 2072701) (lf 8855392014166615818286) (lf 122609640210514)) (node (lf 48933703852103) (lf 3162419) (lf 9298239979323086733370) (lf 101160975794224)))) (node (node (node (node (lf 2885787659) (lf 120953259130928) (lf 2885787659) (lf 2885787659)) (lf 131405666967751) (lf 3162439) (lf 9298167925027583557696)) (node (lf 12550627475) (lf 53332555817045) (lf 1116978477548240924) (lf 122604942458892)) (node (lf 1071961176664227982) (lf 16175194319) (lf 123151745351720) (lf 1004411580903374904)) (node (lf 68723839311901) (lf 2056431) (lf 14630469684) (lf 936825693676109836))) (node (node (node (lf 147336437276676) (lf 101162854940728) (lf 147336437276676) (lf 147336437276676)) (lf 118211795902611) (lf 3162467) (lf 1135023662652096584)) (node (lf 990895282651873428) (lf 139103053717661) (lf 8265006121918684200988) (lf 122605479460884)) (node (lf 64325255864371) (lf 68727597867061) (lf 1080987063388209192) (lf 1004423675799896124)) (node (lf 1564847) (lf 8657969217) (lf 7822284278442500816950) (lf 81369766592532))) (node (node (node (lf 10134659219) (lf 990895278289256508) (lf 10134659219) (lf 10134659219)) (lf 48933972254741) (lf 3277173) (lf 119861129461846)) (node (lf 6509830173) (lf 106390194929471084095537232) (lf 95662343831592) (lf 1004400584847409194)) (node (lf 35737953558581) (lf 113643749955258445145505848) (lf 7822284274044454305838) (lf 122608834773062)) (node (lf 11953868501719538221060) (lf 3252619) (lf 9298023806540972556346) (lf 91267250585638))) (node (node (node (lf 116558702747794) (lf 7785480260) (lf 116558702747794) (lf 116558702747794)) (lf 48934106603593) (lf 14227767331) (lf 9150548947436481200212)) (node (lf 57728186064937) (lf 66528037642313) (lf 1008906378532012072) (lf 14966161456)) (node (lf 103916399648923) (lf 68726792364093) (lf 1135007169977434164) (lf 122610311200856)) (node (lf 57729796874309) (lf 3359031) (lf 1080969471201968192) (lf 990895278289027120))))) (node (node (node (node (node (lf 286725) (lf 7785185328) (lf 286725) (lf 286725)) (lf 12175328519691862294538) (lf 3440955) (lf 131954281152576)) (node (node (lf 14429642899) (lf 108858631192646) (lf 14429642899) (lf 14429642899)) (lf 53332287332425) (lf 1080980466318344227) (lf 9298240000213807661152)) (node (lf 11745452171) (lf 7315742795) (lf 1080966172666970152) (lf 105015306387506)) (node (lf 9224227824150619963546) (lf 140754468946108) (lf 105557948629044) (lf 12818743384))) (node (node (node (lf 11476770955) (lf 846774592386596914) (lf 11476770955) (lf 11476770955)) (lf 1712209) (lf 3162451) (lf 14630469704)) (node (lf 1286173) (lf 68725718605853) (lf 85766739230748) (lf 860278798225293332)) (node (lf 1466419) (lf 62129722499121) (lf 16643981352) (lf 122607895248952)) (node (lf 12953559197) (lf 2023615) (lf 981901273039798324) (lf 81369766428692))) (node (node (node (lf 1433743) (lf 945857082723811384) (lf 1433743) (lf 1433743)) (lf 119861130453138) (lf 3178857) (lf 1135043453861691464)) (node (lf 188431) (lf 1135030266232471708) (lf 113260167282716) (lf 860288695038050342)) (node (lf 64325524299797) (lf 8121147479) (lf 1135043453861691432) (lf 111063492804676)) (node (lf 106115624304824) (lf 17249050817) (lf 1116992771199664182) (lf 990873288056700948))) (node (node (node (lf 14161207443) (lf 108857557303364) (lf 14161207443) (lf 14161207443)) (lf 121510330785941) (lf 3449251) (lf 123159932829786)) (node (lf 1368103) (lf 140752589668572) (lf 1080959575597105192) (lf 1004423674591936554)) (node (lf 66524816023605) (lf 140754200477880) (lf 1080959575597318190) (lf 122609103339594)) (node (lf 14362984647) (lf 3277077) (lf 119859250413626) (lf 93466273841194)))) (node (node (node (node (lf 1204363) (lf 114355115524144) (lf 1204363) (lf 1204363)) (lf 13826089098) (lf 3473729) (lf 8855392024062220468288)) (node (node (lf 1515669) (lf 114356994768976) (lf 1515669) (lf 1515669)) (lf 1794139) (lf 819740897712603164) (lf 1004403881369075724)) (node (lf 1548459) (lf 1639378441600868458) (lf 954868679756480552) (lf 1004423675128807474)) (node (lf 35738222026781) (lf 115457138689183988937637950) (lf 117653516124212) (lf 122610311397468))) (node (node (node (lf 13624369291) (lf 846777891995222072) (lf 13624369291) (lf 13624369291)) (lf 62128917192777) (lf 3318163) (lf 16912449608)) (node (lf 103914386186389) (lf 123709890978005) (lf 8855256896282189807644) (lf 105013293121556)) (node (lf 102816619585683) (lf 17181843694) (lf 1008922871206674472) (lf 122607895478328)) (node (lf 532543) (lf 8658067577) (lf 1008926169741606964) (lf 828743699860488212))) (node (node (node (lf 1171597) (lf 101162855104568) (lf 1171597) (lf 1171597)) (lf 48933972369429) (lf 3342701) (lf 131955220676686)) (node (lf 1826971) (lf 778327) (lf 123155772080156) (lf 1004418176765280294)) (node (lf 93696104730989123407757334) (lf 16712130743) (lf 1135002771930906670) (lf 122610311200836)) (node (lf 565315) (lf 17248952545) (lf 136351656640566) (lf 91266444820518))) (node (node (node (lf 1220629) (lf 114356189265988) (lf 1220629) (lf 1220629)) (lf 48934106587207) (lf 3416479) (lf 131956428636256)) (node (lf 88859811084653856798556166) (lf 942183) (lf 426024) (lf 122608163455024)) (node (lf 16711688377) (lf 8255135803) (lf 136351119769646) (lf 122609505992784)) (node (lf 44535120453701) (lf 3211559) (lf 138550948364346) (lf 101159633616944)))) (node (node (node (node (lf 4630683653) (lf 6980042800) (lf 4630683653) (lf 4630683653)) (lf 44535523139655) (lf 3260741) (lf 9298140903429819285568)) (node (node (lf 6107389979) (lf 7248609368) (lf 6107389979) (lf 6107389979)) (lf 121510733439131) (lf 954848888546983964) (lf 1004411577950584844)) (node (lf 26941189349415) (lf 7584211023) (lf 589864) (lf 1004406083345154104)) (node (lf 68723570860061) (lf 2105567) (lf 13825065012) (lf 14966227052))) (node (node (node (lf 147335430619140) (lf 945857082321043512) (lf 147335430619140) (lf 147335430619140)) (lf 131956429430990) (lf 3473761) (lf 1008922871206674504)) (node (lf 121508719730829) (lf 139103322218709) (lf 9297996768450533867548) (lf 1004418175557320724)) (node (lf 12483715218) (lf 7852679251) (lf 1117010363385823272) (lf 1004413780195098684)) (node (lf 1581247) (lf 8658034785) (lf 1135039055815114804) (lf 828743703081713684))) (node (node (node (lf 1204243) (lf 990895278289092668) (lf 1204243) (lf 1204243)) (lf 64327135158293) (lf 3482023) (lf 131955623329876)) (node (lf 1826959) (lf 1827031) (lf 95661001654312) (lf 105014501474342)) (node (lf 9076653869361651826838) (lf 66528306077753) (lf 8264979110216524578862) (lf 12818743364)) (node (lf 1459212463588810818) (lf 3187075) (lf 9150593966940080570422) (lf 91266445148198))) (node (node (node (lf 10537312403) (lf 120952453791812) (lf 10537312403) (lf 10537312403)) (lf 1108007568553951382) (lf 3506559) (lf 138554572243056)) (node (lf 12215238823) (lf 13060808272824844697634) (lf 100060390408232) (lf 122609640030256)) (node (lf 94905178124558541550665754) (lf 68727329366109) (lf 9298140893534214635566) (lf 122609640243282)) (node (lf 57729796874311) (lf 3277107) (lf 12885491776) (lf 101162049536048)))) (node (node (node (node (lf 5033271307) (lf 7785480240) (lf 5033271307) (lf 5033271307)) (lf 8191291231262545068174) (lf 3457353) (lf 9298239982621621616704)) (node (lf 14698111123) (lf 68725987057755) (lf 1134992876326158364) (lf 1004423672578670604)) (node (lf 35737416622121) (lf 16175194287) (lf 131948912115752) (lf 1004413779926663224)) (node (lf 68723570810909) (lf 2056415) (lf 15033172020) (lf 6936804511016068513804))) (node (node (node (lf 10537246859) (lf 891813887195267128) (lf 10537246859) (lf 10537246859)) (lf 120410819158163) (lf 3195235) (lf 1008923970718318664)) (node (lf 990895282651873420) (lf 1135030266232520916) (lf 9298023790048298139676) (lf 122605479493652)) (node (lf 33538661834773) (lf 66528305913909) (lf 1117015860944044072) (lf 122608163848252)) (node (lf 1581121) (lf 8657838145) (lf 12214403126) (lf 81371645640724))) (node (node (node (lf 10403094675) (lf 103361878360124) (lf 10403094675) (lf 10403094675)) (lf 64327403610133) (lf 3309941) (lf 123159664394326)) (node (lf 6510092321) (lf 106390194929471084095537184) (lf 11677319208) (lf 1004406082405629994)) (node (lf 66524279136309) (lf 17181909238) (lf 8265006131814288850990) (lf 122608834904134)) (node (lf 1459212463387459588) (lf 3285391) (lf 12482838586) (lf 6936804527508742930474))) (node (node (node (lf 5838921751) (lf 936857580050448454) (lf 5838921751) (lf 5838921751)) (lf 66526426882133) (lf 15033172003) (lf 9150593983432754987092)) (node (lf 10920940896786848227366) (lf 66528037642281) (lf 1080963973643681832) (lf 14966226992)) (node (lf 103916399583387) (lf 114852675792889672658288700) (lf 864793387331960884) (lf 12818645080)) (node (lf 57730333745221) (lf 3408183) (lf 1116998268757803072) (lf 108856349327408))))) (node (node (node (node (node (lf 155655) (lf 108857557303344) (lf 155655) (lf 155655)) (lf 120410416439435) (lf 3350935) (lf 136352327729216)) (node (node (lf 14429905047) (lf 108859436630086) (lf 14429905047) (lf 14429905047)) (lf 66526963769429) (lf 1117010363385823267) (lf 122607895044152)) (node (lf 12550758539) (lf 7315742763) (lf 1116994970222805032) (lf 122607492431922)) (node (lf 9224227823600260169882) (lf 1153060609606779068) (lf 1135012667535654964) (lf 14966227032))) (node (node (node (lf 13624254603) (lf 97863514914866) (lf 13624254603) (lf 13624254603)) (lf 53331750412361) (lf 3227987) (lf 15033172040)) (node (lf 33537050976269) (lf 68725987057749) (lf 10469408796) (lf 122605479002132)) (node (lf 32439284441139) (lf 62129454063665) (lf 16912449576) (lf 105015709335608)) (node (lf 16980123837) (lf 1958111) (lf 1008922871206674484) (lf 81370840170516))) (node (node (node (lf 1695887) (lf 945857084602859576) (lf 1695887) (lf 1695887)) (lf 1744981) (lf 3211625) (lf 116562057658446)) (node (lf 1269911) (lf 1826911) (lf 116558702215196) (lf 105014501081126)) (node (lf 11363716799950966136882) (lf 8121147447) (lf 11677368366) (lf 115461539381316)) (node (lf 1153027620231151800) (lf 17249018097) (lf 119858981978166) (lf 81370840498196))) (node (node (node (lf 12013756563) (lf 108858631045188) (lf 12013756563) (lf 12013756563)) (lf 14295908500) (lf 3187075) (lf 131956025983066)) (node (lf 30239724216359) (lf 1153045214564942032) (lf 1116988373152940072) (lf 122606955954218)) (node (lf 66524816023593) (lf 17181909176) (lf 1116988373153153070) (lf 122609103372362)) (node (lf 1687751) (lf 3293461) (lf 123157785346106) (lf 936846584397054000)))) (node (node (node (node (lf 1196170) (lf 114356189265968) (lf 1196170) (lf 1196170)) (lf 14631395466) (lf 3506497) (lf 9150539929242110165056)) (node (node (lf 12349259924) (lf 990907372917162066) (lf 12349259924) (lf 12349259924)) (lf 51133398278219) (lf 837755296490520604) (lf 1004406080392364044)) (node (lf 1400973) (lf 200118633341034) (lf 1008911876090232872) (lf 122607492726834)) (node (lf 68723839311931) (lf 2105595) (lf 123151745351732) (lf 14966161512))) (node (node (node (lf 13624500363) (lf 846777892263657528) (lf 13624500363) (lf 13624500363)) (lf 15101206735) (lf 3375457) (lf 954876376337989704)) (node (lf 121506572230805) (lf 123709890977949) (lf 7084387479601361141788) (lf 122605479165972)) (node (lf 102266796662930) (lf 16175186128) (lf 1080980466318344232) (lf 105015977476156)) (node (lf 516155) (lf 8658067553) (lf 1135026961187029044) (lf 7748461254658811691028))) (node (node (node (lf 1712271) (lf 101162855235640) (lf 1712271) (lf 1712271)) (lf 51132995625029) (lf 3285391) (lf 117661971955796)) (node (lf 1237135) (lf 778319) (lf 131951865233436) (lf 122606687289382)) (node (lf 101717107957927) (lf 16577650871) (lf 100067235512366) (lf 12818645060)) (node (lf 581699) (lf 17248952513) (lf 138550679928886) (lf 6936804525309719674918))) (node (node (node (lf 10182981046450943836164) (lf 114356994572356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 103367511432038939215052822) (lf 3359103) (lf 136354475212896)) (node (lf 12215238823) (lf 942187) (lf 116553870114856) (lf 12818350128)) (node (lf 136352328261814) (lf 16980599003) (lf 138550143057966) (lf 115461539430482)) (node (lf 48933166964805) (lf 3424553) (lf 8855446063959214129210) (lf 891813885987192880)))) (node (node (node (node (lf 4765048839) (lf 7248478256) (lf 4765048839) (lf 4765048839)) (lf 100949364644900102929432590) (lf 3293509) (lf 8855446067257749012544)) (node (node (lf 10537361555) (lf 7785480280) (lf 10537361555) (lf 10537361555)) (lf 9224371956933029675162) (lf 963856087935942684) (lf 1004418175020449804)) (node (lf 855780147877691534) (lf 7584210991) (lf 116553870278696) (lf 122607895085112)) (node (lf 35738221977629) (lf 2105535) (lf 14227767348) (lf 666609713886167052))) (node (node (node (lf 147336437276682) (lf 101160975892536) (lf 147336437276682) (lf 147336437276682)) (lf 102158438002440724053245970) (lf 3490145) (lf 1080980466318344264)) (node (lf 846763051944411276) (lf 123709890928797) (lf 864776895194464284) (lf 105013293285396)) (node (lf 102266796662930) (lf 7852679219) (lf 1008926169741606952) (lf 1004418178241675324)) (node (lf 1564859) (lf 8658034753) (lf 864791188845625398) (lf 846758099712180244))) (node (node (node (lf 3422724115) (lf 103361072889916) (lf 3422724115) (lf 3422724115)) (lf 51133264076869) (lf 3506545) (lf 136353669906516)) (node (lf 999903581216882830) (lf 1827023) (lf 819750793317302312) (lf 122606687518758)) (node (lf 9076653868811560468630) (lf 113643749955258445950943320) (lf 864786790799114286) (lf 14966227012)) (node (lf 11953868501719538221060) (lf 3195139) (lf 864793387868880954) (lf 91267250454566))) (node (node (node (lf 14295408787) (lf 6980042820) (lf 14295408787) (lf 14295408787)) (lf 1108007568553853078) (lf 10469269532) (lf 138555109113976)) (node (lf 31339370061863) (lf 7047274567) (lf 12214255656) (lf 14965997616)) (node (lf 94905178124558541550600218) (lf 68727329366077) (lf 8855446057362144362542) (lf 122609640308818)) (node (lf 57730333745223) (lf 3309875) (lf 954868679756546112) (lf 101162854842416)))) (node (node (node (node (lf 5033517067) (lf 6936804531906789441586) (lf 5033517067) (lf 5033517067)) (lf 8781650092566125297806) (lf 3162443) (lf 13825065032)) (node (lf 12550627467) (lf 53332555816989) (lf 95667980976156) (lf 122604942589964)) (node (lf 62125695688745) (lf 16040714415) (lf 136347495497768) (lf 936853738202202168)) (node (lf 12953559227) (lf 2056383) (lf 16107044916) (lf 828739303156154380))) (node (node (node (lf 1155211) (lf 891813888269008952) (lf 1155211) (lf 1155211)) (lf 981902380739747986) (lf 3228003) (lf 1117010363385823304)) (node (lf 270363) (lf 1008927827197329564) (lf 10469572636) (lf 122605479559188)) (node (lf 64325524299827) (lf 68727329169461) (lf 1135030259721961512) (lf 105015977869372)) (node (lf 96718788228421268288241696) (lf 17249050873) (lf 954863182198407222) (lf 945837291514511380))) (node (node (node (lf 12013707411) (lf 990895279899902012) (lf 12013707411) (lf 12013707411)) (lf 64327672045637) (lf 3252619) (lf 131955757547606)) (node (lf 319523) (lf 106390194929471084095471648) (lf 954858784151683112) (lf 105014769516586)) (node (lf 35737953558569) (lf 140754200477880) (lf 11677532206) (lf 122608835002438)) (node (lf 1630279) (lf 3244301) (lf 1080966172667084858) (lf 828755795830571050))) (node (node (node (lf 1237139) (lf 936857581124190278) (lf 1237139) (lf 1237139)) (lf 53332287348809) (lf 16107044899) (lf 9150666041026793046100)) (node (lf 1400875) (lf 62129453998121) (lf 102259413696552) (lf 1004403883919212594)) (node (lf 138001394393243) (lf 114852675792889672121417788) (lf 102259413696564) (lf 14966128728)) (node (lf 57730333810761) (lf 3424567) (lf 116561118134336) (lf 114354578554928))))))
set_option maxRecDepth 524288 in
private def p12412 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22661f18418838303740e048798086014a438c3c305d10ae61e182b89097035c04bc0970132003a23ac09b01ad11ce041827688e301e4047444d80720c441f1844c88df0f3c0e4440f881e09c4170442985aa10a2236c41d086911ae03a800e88cf00fc00743cd8102054a1bfc04507a10b9e1bf81ce846708cc1e682e885730ae4173446580f202e222fc04508a907061de81c1051b0a340e7445b8102023a229c4530651115618e8118889f0c7c08c437f86fe10e62278430839706d40e543b1882e0f5a184c06b02690bb60dc884a849b1ee412642df835a0bb215ac2d105690b26169887883c706b41d8410186120402039c01500e5070e0d681c2839f0b2416f41b1839e078a0a6c1b1029903b606f80ec884706b444c41bf835a06fa0ecc1cd03b107560e681d483bb07340ee423783a608da203c43908450f8e20383e288a71154229441d88aa1072215c4650855113e236846a880711b4201443f88e210fa200c47108010fee23883fa8887113c22d442188be10821f5c46707d50f4e23383d2884b119c212438d88e60e32220c475071910fe237838c85eb110417a443d887e0bd221dc43d05e90fae21d82f487af110c17a400b87ae002a1e9c3d300150b3e06d82c905be10c423683eb012602a4235836b06fa10bc2388401028205d60d7817482ef06bc0bb426f859a09ba10bc2cf042d08160e882048473074c11c42dd85920b7216dc2c905b5095e12d8256838f06d40e3484185aa2102109c3bd0425208618488208f7f07344514203835e080a10ec2d70439088616b822082ab06e40aa41578372055a0c3c1b7030d06060db818084ef0b5413b427585aa09d20a8c1b902a1054e0dc815284e70b54139429785a60a5a171c2d105c50b9e16882e685cb05ac17243e585aa0f92216c01503ad0f9e21683e700e10fbe23283ee87ff11941ff434d863a0cb20edc05703b50b960dc834d0102054a15ac2b505c91eee04f889a8f731eec125825d04b21ee23ddc7bf04aa09443dd47bf8f7e098c43843338376011419948798142010c06b42e185920b82439c28704fa14ca426c1b9010205423dec43308c71194231424d8f7a21e4126887283b7073400a80710f3e076a3bbc6bf0eee094c3ab45eb80d609020c1c1b7030504a60718128878b181c268818d0bd5071e1e281c6909702040aa4185836e06121b8c1b706e206121e8c04100a5046e0dd811a838b06d40e241d7839a075a081c0e10036040a0e5c3d1039521163338675053a19b2420c08304e920ae00981dc9043038400f81028e470c1c0e680e10036004c081872303b9105e21684168fbf10b41f3479f88320fa620383e8843f0b441178047043d112e1e881c8886f0114029441f878a07221d8c3b1037d0fce16b82d503d50fc61e882e88203007c08043df88ce0fca1edc06b0489052e0d8814a842706b410943d5829e03ca1b3c02704150d8e218830d88da0faa106c02704190bce0da81ca85e3009c10742ed8592037410982df051b103c138c439086d084e06e81c284070db404a817482e30bd4422831080e70504131805700e5006600c884880930d9c1c88362804b0dd41884019906e0c34138879f004a1f7c4268049042610441ea83f1109a080c19b882105e60bbc1868019001a05c2138c84d04060cdc41082f305e20bbc176830d00320034024821308220f541f882710fbe05c60818171026909c600988a68407212c1868019109a20dc02482130822104c1ea83db04060f7c42080270f3e004c01a4213839a0764009879f004622a2101c305061a20dc0e68019001a213420f843b0406084c0f3883d05ee07c417a828d04e220ac1bb831084e3038407187df04e22082146c1cd00320034224844b07aa0f6c20f8413040a0754146824704a222ba422c44908ce10ea3d8c323061d0c4e182830e861b2134425800f115620dc42583130f3e0444087882b0fbe0ddc183830d0892112c1ea83db07e6104c0e688a3108a1ec4002805f10410c4e009884508260f6c2258313061e0ddc183882b021a1f7a422c1cd114607743d8825100c22112458c307061d229e0ec841107aa10ec42582f5114e0cdc1bb882104e220aa453c1d90622210e209872588be112a1a1c37706851c8e45883f084e305e409a40498092210c4204049909209c4024841107aa107c0e6801903e220f40f3821304060c1442542718e461c9400980150f3e229c3d84049909a07340ee824704a2211445a800d0486028412087230e4a079c138804901ad210e42188b5907a07c4424484383ce086442181fb109122ce20f88b188ce1042457c2431089229e01188a6915b016403848ab86461fca454c1cd11461ec4391872503b2004c3cf88a78042229604480d69147005413181dc9143095402c807287cb0d3c04382748717113c1f24333863a046a174c2d105d10cbe197839306650176182831080b7017402d80d6823306ec08c422385ae0c7c111438987120e3c1c5489f85ae087a234c46907e1106e233841e82570f5420d4005800a000c09f812a888f119c1f844298106035a1eec3dd08510f661ec8446825705cc19b812a87eb0f741fa446988ce11221f6c46907d9045e0dd8116913b01fc00741c9836a07220e0c1ad0381226e1cb838f020e06123e0c22d0452192a12bc24904ae1f0244cc0dd037d) (ReplayFast.packedGroup 6 0x1054221826d029e1b320f5c015000d053e16a82d307b61b0c00384ab0dad05260a4875704ba1d2a0a4c26304b61e1a0a1c395074605240f5814f040a001c15e835f02860d520bcc25303b905261f986cb01a60e8c092814902a603ca0a4c3f30d9603cc00382bd02820af4365833702920f7c22c834107b902c61f980b1000d053e1f982ee81630be417b80b1057a050c0a28141040a07ac1d380d50d961ccc0a7813102f2046407a41eb85aa0b5c0f541498292053c384805702510bbe1ea86ca81630bdc05882bc83d707ac38440b185ee0e541d180b0840b0b5416b81eb0e3502c61ae836107b9001e00f86bd003e000c3578631003e0b5c00382d30d7e0d9c359830503a202c400182ef0606114c213847f04090c0e00f80070d7e02c400183a7072a0cb416b82d306ce1acc18281d105de109c23f83d90605081621e83d70e4a105c185833903a902c616a82d3066a0cdc35a83db0d51007e00f800701620e741ca82d105a60b0c0888384830f07dc0f8874a800f007c2688003072a0e8c34486a107e61a5435183ed030e0d7434d8353000e0c8c34541878d46000c1f9869507c21a5c1ca82d507460d7434d835304da092c33d412b860a0faa003c2f707c21a5c0e982d5048e1a4c34d838b04da0c0c24384450256109400383ea830b0384274401f873a0e541c184d1003e08140888185030d081634e86a106ea1a8a0c3c7950f1a0dec3a04185830a0dd41bc86a102221cf20c2c69d0f160ddc088873a80bb04cc0c3401f889a134400183a7073a0e54066832d003e081402e869d0f160444087832303921cec0c2861d0be6062c2da4205874e03541ca82d30d060c8c3508111021e072408c85750c29017600f805d06461a84038840d0cc5017616882d31089007e16982d70d161bec37c8111021e1bb436c801f06ce1bca00fc30700ba007c2248447083620841028173051e1ba42a686f48cc71d9c1478774889b1344001839d072a0b5416982d70d120bbc35e86b90d7e0e0c1ba83670d66074418284830cd60a3c35a83db0d520cdc21e8725089900960e6825f004a210c415465f867a1a02318c3f303e21ac2268c3a7072a0cb416882d7046a13422bdc3230df90f8613283e089a300cc06a8052889b0c2c213c3230d4d0bbe16a82d705ee07ac35842eb89a20a7c337400785de0bac003442183d61d0a1eec2d505ae07ac3ad42bd85aa0b5c0f5875e849f07f43bd4039807222640ee407185a60b5c1b340098f7a0d6a001c57b0eca1e3c1828751057a1e240388773051e093c1ee8793066a08e40048003040a22cc0ee43dd860a109c1ee8421082a081400081dc80e30af43c4875105aa0b4c1ed870f081a1aec00a826100ae077420c83e900e205043c9440d85aa0b4c1f0807704890af631886bb081a1d4400a844d08320fa415e824705aa0b4c1ed870f0cbe1e4a318c6310579113615e82470ea2198c0ea42bd873a0e5416882d3057a0afc226869f016a0e12226c2d305a20afc15e878f0ea215ec3b28305003a004c22646638efe0fcc0f7875c894f1674253829f0b35197e02b814100e118c6132840d881a1dca2bdc2d305ae08222bac1210ae911361b9878f014a1132108c2d305ae00bc108440d881a1dfc13683f30eb9153616a82d307b5117616a82d30cb60a74331440d881a114e1d383950659103616882d50cba117416a82d708a60b4416b840c88bb0b5432f440d846a1db20e1c40d0385114e115822d0c611036229840c87db0b5416983350d2e018412243e185aa0b4c030823e87170b5416b81f103ca1a52187c305061d0d960b682f286870f1c1b24237880605d20d8c38b07c1001e11b8007036109ce0a28343014e11743ef88a080170fb40054181810609ca0b8c107013e0602074c12f01be0e7c1cb81b903760ddc1c2854d02e203a42bd46c582820054362841903b91b1602b83e900e10c3e0ee8843061d0d0e12a833506851b060db81b9114d078e456876e804b0c1c012412f83c604ba2e8c15f0ba1076e13181da86ab0d542d04035803600d2352c1b70376160e017810a89d30c1c1f544ab82820cdc1a0c35304ba0d02251c1b7037204de0358136894306342c14039803600e2081c173060e040a1fbc0b100f50f9e25184a1031e12aa1b0c3530b4104ee1cb83a506c104be45e86c10d8e13a436a813b0d4a04bc00a82630d8a0cdc09483e707ed1b1645e81410d8104ee36a81b7037206d445386d10d8204ec36288bf918205ba097c1b70372015402b812f0d8113a646088bf037206d42d0816f0d8a05840b184e88da31b540dc81b50da223042d0816f06aa1b12460c397074a0d7245fc39703720e940da88bd0d821b5409d86c506ba05ba45ec1b7037204c20f1c1b9037603ba0d7c1af06d610fa03ec18f00fa0d24093815b0296078c1fd8408917712942c981950afd0d5e1a2828306ad22e61c883a1065922de1df836086fb0ebc1be48b58086003a457c09306d605d21b8c1a306e122ae0d281c881570aac055440587fe10121b4c29d0cd10b9e1b482e686b30d141ac406580d2019406b489b80fa226a451c077001d0c7e18f88a2817701e405d48a9824e080a453c05f025d10e6043827686fb0b7421c837c85cf0ebc17348a38096046a44dc349029510ee04e80d6859f0aac16743d987b210ea227c04b089d)) (q (ReplayFast.packedGroup 6 0x2ce1bf82e3056e0fc411982af07920ae422680530226079402180b3041608540e88325042e19cc20a859e829b113443c820a826f04dc311862b04fa188209bc14d026d07462fa8621088a096a0a6c27b0512198209bc64f0cae1954323828304520d8a076c097016d002e00580ec818307643778137018206dc0dd84d9026e22f438286ef018206e40dd84d7024e135209bc753036e06ec2c1874503a20c140878691021a1cbc09b814d0e090766377812f01f21d3a09bc1b7037204dc36087470eaa09cc356414d8eaa04fc19b80e8818304bc08a86de806f0dd405788a480130a2c1da830102c6039c01b800908c203040a6417582be039c3e54071860e0c4201ac74d0006093c01a874d04721e3201ac74d0006001c00a81d9082210641f180350ec602c400f81cd0f1a05d43c5830507d609ac23d40358e9a001c00a821100e21b9401a869c847309643bd4175866e0cd4386854d0ee1057619a8238828f0574093836b067605d41fc814687f705bc04743cf879e0cb205fc15d024e02fa0bac3fb080205d2215c0f10096079a1bec2ab01b60df2050c04101790276050809c881706942374407889222c204ec09d001d08860238220867f011c1e842af855e0b8a013c027001d083e1a5884080db0374036402f805e083a19cc42d0672162c19d863886730ce419f43ff869e106a194c34b06b908de11b8516818b0a0c18a83b305f60ca422884570856101c062425b84b612f425d42378a620bec297414b9026200c12987a6817f030405f82368187102c20483ff0802030c0a5439b87360e3c196441b810e0f94078841a887702040ab43c987920ba2181c303087512ae25984aa8243139c090851284e70044139432787660c9a211c34f084512a63fa87ed03e21fba13cc5650952190413c863e89bf137c2ba84e90c0d15d60af81670b9913a60b185b8861f0054187443d89d215d40b181670b6d0bc6178843c8aeb17140af85fc8437086c0f340fb8246048426e40f781ee03ec3ea42eb85d619a22b9c051065d12a62b282870951159631a8639050218ca12dc4bb04b2096c3d443ef87de102a29ac53510c607dc436453583fa07bc43f42278a6a1f04113864c8a7707bc0fe81f910fd092612687b904b609243e14487890e14ec2b2811d0bf514ee08f81230aad14d63e0866c8a3b04742b544f9823a048c2b9416182c213e228cc15f02ce1752287c6110506186227bc84901f21f42259c4b3023a048c2bb44e98a12147c0b084f4895712ac28744df8a4a142c0b084f68923037406d849085ff0c0417f867e87870f0c31444db89be1434090852e89a31eb43da82510f5d1326264826304a6211a264c83b04aa20d225ec81904c61e9225dc805100209743d044b58c6e18bc11586348967185c08f855c895714ec09084e2895309f431e448789b61424090851c887b147c28d82810a310bc621e8283051614ca10ec2f1043911fe28f8517050e146a190c30105fe19ca10ac817100e2054406880b0642085223ac47508fe20240f7880288ff07dc0fe87fc88eb201c40081f11029100e14f865087fb0ea41d3823f80ca08fa1e1c22b0c3d0eb6035826686c30ce410b4031818e033c018889c846f08dc1b0417586c2030e061817485630ac41c1438d86d60eb41a38127071a100c1e14237846e0ff2166c191032612f20d7c2cd035d11b60c984b088b320f442481f1106d0d5e0c885d6835f0d1419d81af08c20d5a229c10700611136023822f00a5042e015810a85c30b84100443b897617640ca861a881f0a7c300418f831e12c210ec04704390c9e1da83b70c2d0c962078327064a22520ccc18b032e066425a4303860617c4259819d0b010d561aa843b050609f42fb44458c5204842af426f8226060c08540238046008406b40c5868a0784062826e88870c04288443d8a7a09fc29a427783ce09da21dc5fd04f6183a1aac6130bf20a24305428d853a166a055c2ab051a02aa06cc0d9032e06fa10bc355042d10e60678052885b191431d833d0b250d8e444886b03e221f219fc33f0b410d561aa887b03ea21a216ec08702ad0a361b182dc842f0d54437406d877a0a3403640c5818a085a213c22f05d10e2e1c583250fb204543f140a38146026c1214423810e05520a6c3fb029905ee033817a883f003c44e8474875f227442542cf875e0b3a20dc30902ad105619d865e82f705ec09a440f91120c8c445440d845e0fc213bc08b04ed0f8606e83e085c311b417043ed912e1f1c0a0882687c30ef4207806c86b70194122403b87260e841ae4009851600241704037868e0d6a000c03b000200da1eec3930391045e022811683b705040ed4179802a05e2173c29d05cd02ae06d80aa859f064c167434181b60d021ecc3cf05e50f0e0ca88ae856b0f0c15a43cb839a20aa080c0e1020101b61de8422803f01b400f414382861b4a1c5c7e1022a1f4a1bdc0c900a50de6059807a86eb016c03d4365869e10e21b0c34702950d561aa81f103da22321aac88703f622021a9c2d7008e035a1a0c29f05b90c0e0c5818d09510bbe0d3841e85bf0ef416f42bd8592003c169843a84db0f2c1b24215842a1932094c337025108160f8842c83d70b54169829f0cb5053e16a84c8829314a4140852c82871b3c3648007028607dc16a862303d6050c0fb814903ae) (q (ReplayFast.packedGroup 6 0x81632c829d0ca1080616882d303db07ac3388665054a13320f5c1eb09a60a7426541eb853e0aac33541af85a20b4c0d785a283bf0b4416984a6839f08ac267829f0ccd070e0e182a90805070e265829b098d06f616882d305ae1924325829f098906ce3a4854d0e0d053e0f5814e831f063c25b41af851a16720bfc17f035506661d0839306bd03a60b380e8806706f4019417386de0ac20aac18b05990526007846710f103a609182fd01d104e615b80b881d30374115831501d10406439814881331ee41268249013103ee0ca858681d30eec0e140df840a0bdc1d8409383220a7c04940db83fe219a055c3b904560c54220827101d102a60808447080d021e1b181ed03f62212019c087006502663e482531121012e02582228127024c06d83b505020d04219842f0862118c200830d040602a409c814106b102460b5845a810f066c00e4033803a0664250402188fe008429e82890a59008614582850a61002601981e901e6021c010800903ce113c21583f304ea06ec06b80650056003a019c009063e079a013c231065d00861a781e8801303c41f980fb03ce06bc00480210066009c2ae4033808e103417785790a96037c2aa814700661542010c009043e15ac004855f04be079c0da81af0012011c0ef822d02e607a42148097093d002610f81d90042047c0d781e7008e087c07883f3081a002417780df0d0a16c42f781470ba600ce0408169039e0552004c021023e06bc0f38047043e0fcc06f800905de0ed41f981df007e026402982250066093c06d84ce8067190c2ef8591059e1302004c2ef036a008408f81af03ce011c10f80f107e60ebc007889d01ae019c00486430bbe16440a385c302d22132004c1b507e6079c02380d701220bbc0d783b50042047c10f828b001200cc26786750bd206540554009876a03c40ef8053044a07a4127807101b612b41a38008835f087c10a8673042a0084090c11f0ad9037e0da819f03921eec20f4085914a02e2010c1e7004208641178051044a011c10f80fb042a037c10d81d901e20fcc0ef82ef0132145404281b30932126c244848b091e12741dc812105f60c5c0d781690846125a0d9c1b3040214f20d9c3b305f605cc271853f0a0613c418b8147035e13ec2998169084505ce06d81b2810b0bbc042827b02e60e44176421b813e114a0d9c3b905f60a2c1704099836a069404c88a501d9037e0f38021045e0894023821f042a03c40ef81e901be06d41778429013a025c007809b00ce01c40b981b3024214842758493059e13fa0d9c53d09c613ec29f84990a6e140c27881b3062e0b2c1c641218242126c100c5070b420b3c2a2412187720bec14582e101b6122c247849d028e123206fc1e7004208bc0288225043e03ec10a81df090e048406f84ab064e0a2c17082010922107404b846b017210d414c82da804307a40f3804700a6087c07d821501e2020c10d839107420e941a7889f004210a41368047067e09cc13ec09b001d09ce174858304f609cc29e851309ce126c15e822d03920bbc1c580db0a7206242a2832305cd09ee288808505e509ce17d832507160a2c271426d890e147c27a81c9033e0bbc27584ff028e148210dc08303ce011c02983f304be06d4011821a8157036c055425f843e0762128c28b0c0d009e2268467045e011c2138397004e07a2090c1210a81093e145830105c103ee10f80fa8473011c1188052843f0cbc11881e68437003c0328840842f011c0294215842e085410d83c70659085610a821784da076210ac3c70662078e18d81e68043003401041cf87220bca042c16902e60bbc0b74027810a0b5403281cf05d100860078027004107560d281c4839f0e4413a4193833a176a0b9c4f30a8614142a0814709f904a627c855b023e1832010c021113d040e022811a81d70d2c13a40e981b60a7c0e740df85f6110a038c34f05b900960c981271152101444d4005800a030200ec3e703320b3425740058f021e1400282510ede098c35b806104be1de4123801d07ee1a6200ec00504c61adc12f877904a21dbc030824706f21ce41bb84a30e1600743b086a50dc201c42348102803b001413186b704be1de4128876f00c2091c1bc873909461c2c00e8337039a0c14074401d827e0852002c1cd036e06e40dd80050dc2160c3b08305021e1a6400983cb003a104420c83e9004a1adc06f814102621c2a06fc305025e037c38584a303c5037e1ef80df066e015c1f583d301d604a2012c12f01be1b04385833707d60be43be4005804a00140ea40258d6e22f4362870a800b128c3858337060e073409780df004a1a643be82f9030a0bd420883f503ba00140888738804b0184251870b004a1c8c3bc817304ca08561bc873883ab1dbc19a825101a20e9413a877d039a04bc17c8185082207540f881e90eb1071e0d381c6822f03cc08b41478326051a105c4c909a105d608e817483b303ec2858559023e181207dc0fb0a3a148a0a6c053019e023a059c2e9072202cc1f883c906fe05340ec80410871076604b8041016e068420d83fa829b010417182e9072202cc1cb82d1015e10e409bc27501ae018445a40b380820ba41c982e3056e0abc1e480b3029a08cc10f81e5026d02ce17182b705d20e4c11982af07920ae4059802f043e079410a83250cea19cc32a83610c51) (ReplayFast.packedGroup 6 0x223c0f882530c41059e16c827900170a14145800a82cb0f1c08d415f809e005a0aec0350485056e055817b1099054e055802d001d053e0a780c080e303c4038409b8136003a05ec0970179036e2f58098816b070c332865305461332043c0b501b6021c43281f510ed036e29d81f301b5049e28a81270abd04f6311813d0c55053e0fc81fd0ed5050e18e80f0827b0a0431341378abe14540ba85bc825706dc00b4025804a00d4133412781ce16f2092c89d001e0094047411b80760cb208cc627038217d2084c3c10709040640a81fb100103fe45c834281af07fc401409b913a026a01ec04d012e00f406b40fd867613b2072c0350481038e0dd810902fa035a070c03504d1037e1cb83a90659037606e885703ee214206ec1ef03fa216206cc25710b609843db40d7913a005a04dc09b002d0356045801681a7017c00740cd813a0a5a04ac15f01ce025205fc1b7035502ee04f827c816b14d41b140b1812e005c021804d08d602e2055c1b90102005a054c045002d025607e83ef04250216041808e80e7098c039879f03ad007e0dd81b9003e04ba032c36b032a0df2001c0030109016e0018136806f000c01b4059800608fa011c0030045015e00183748073000c452403580060192012c00300b5006e00183aa802f000c06b400786b6000e16b82d503ca000c3ad800703c1000e00b801b0005005e00382d105aa005c2c782810b19007e2e080e70ac5005e003839507460d742d0400b84fe19ea003c007002e0e9c06a810d028604640784007802e007c003800b074e0e5416a82d3004a1bf437b86e904ba0f6c37a81d3066a043400186d904ce0cb437d83070069009601280e501aa0e9c08d8017072a0b4416a83a3021a000c1ae8039065a03e408a84e509ce138c270832305021e0a01cc01f00160e5416a83a305a61b8c36d83db04ce000c1ae80f9012900d601a80b10072061424283230db100e605883eb006b104422480bf0f621bc2012c01f00160b5416980250e220f6c3bb4025800e002c12a82630365006e0fe80cc802f002c00d80170a9a1c4200bc01b00161c4401a80250036001c00b8011014e007c37387570eee00e200bc003006a006c00b82d70d460f543ca8143041a02a201ac01b0006001c108801f0eee1e542bd80ba804b1d0400dc007028a0094347810f0dba03840038145006a0b4c16a801f00360f6c00381450e6e095419a81d300061cc406f83f30e65009616982d5003e006c1ed8007028a1cdc12a833503a6000c05880250dba038401a83eb08220f2c3984035860e1cf2012c007028a1cc416982d5003e006c1ed8007028a084439a8737000605e420987250e7a0c4c19186ec8037002c38181450d51005e069872d002e1c540a28006802f0e8c1ca835f01a61cb400586ff002e1ca41b9800301620b4c16a83db0e420cd40e9800704aa1c5c00d825500b202c419a81d30d0e0b4416382d305ae082438e83050f7e1044209842507d61c940ae847908ee120423e830b05220d44055401b804a00d439482d305ae0aec05a868d04120f2c38e847b0256104200bc0d30e5a0b4c16a800b0dfe0f6c3908025006a001c12a8017016a034c34687170e521cb400180b107460e541af82d305aa002c37f83db0e420cd40e982d704121c741e58305082e0f5c241833b0901005e1698025006a0b44161400b801604fc09e801f0d7d002e00381410e82001c00180b10282015c07183a701aa043408881190dce1d5c35186fd01e2006c0e6801507e61b5c3af811501f2005c00540d382b2034c00f808e819b061c16a82d7084102a637e87690dce0c8c08a80a88187063c26140bf802a077205dc7570f2a0c3c3b440a182ce174204ac2d105aa0404298407d850619e2012c39d00fa0e5414c838700fa009414c80cd05a607ac05d820480fb0094169809501b206840d281a9042a081422e81af01ba028433585e500fa171c069807902d6023a050c0d90352081406980a102b211c2050c025053a03640d4818905a6069410a845d035e03741de81a10bda0db405085cf012a06fc20484010406049417240a18692056c09380c3037d02560c4802505a20b4c04a8201034e087c175802503be053c0de83a7072a0b4c140816507c2089419581ce812b062401280d505a606940d4821508ba06bc10c828102ca0f8411283d0804b0a6406c802503520814066804108c9009606c82d1012a180c2ce80a10bce062c01282d30cca0a6406682d7017a1cdc1b380be81b30a641ce839507060802050c2d1012a180c012859d05a6199406680a1040213340d18371032e084439b80bf851e1cd2050c299019a0684050402585a200943018095872a072445581a70401009616882d30cca15340c185e706da167416a865d0532034c06683a3035a088c0c580250cde0d141db8095081203640df84cd017e17240208153011a02e204ac2d105a6199404a836d05ae192c06a82c7080210fc0bb8315063203fc33684550ad10096168859d0a9a060c2f38223004a19c414c839d072a0e0a012c2d105a6199416a865d004a0b942e44183873a03340c181a303420802111c0d305a20e8c0ac81530b92056c2ce421f881e12e210cc3690ced0856300829d0c11078616a82d70b3216540f08588840b0b4416982050cca19c41508652840b0814153829b0cd5)))) (q (q (ReplayFast.packedGroup 6 0x10a2018c007089a016403481cb056a079400180ab0356137c01880f901de121c02540318156038c08b401581e20542003c05900d2006c0558069003601640018007036a0bbc00b803900a6227400a810d0061006e0678140800f01a4001800703760e941cb83a901a2001400d88b7013e137c004807d090d001e001805300b201a401c8429024a001c00a8156800f000c0298235000e03cc18f806a800f0efc1338173000d027e26f86ea80b301a402c82b5039605e202cc0c70196032415e80bb00d2000c086837b046a113c078815b009201ac0e381ed0586035c02c881a80d7137c0ec80d70fe901a60468267013e01a4035808b015203c4225811480e704bc0db80c3025501ae04580690152027c046826704d601ac0da82ef02cd01ae133800301fa005c0af8353116a079c070806b010e121c0394069811a099c034800f0056044c04fc08d04ce022c04f82b501fe02a40788115036a057c1f84115811603f400b815f116a0ba41e4806b072204b207fc44d03ce043400180bb035605a40b680f3022e059402cc0d700b2047c08a80fe823f04843394115822a047c2b7854f028e154a08ac6750b96051c2f4405980b213743f281150fb5027e0c4808d04ce09ac045809f02d605dc0d581b502cf059c1614177811602a4046826b0532000c17780fd02be0d4c0f380e1010e076408c416b811a099c135808b034605ac161409f811a09ac13380c9019602740348245013e05dc17782c282ef05dc0b7416588ea05920bbc08d04ce09ac04580fd002e0a540bb838102f302ec0d5417784ce03f4194800682d706dc0b3415387220e641c24015846a081c00a4135913a04d20a0c043026b228c047402d826a086c0698153005a229c0db8038813f08ec1b288b5001e10a404f802b02820ffa0b3c23d0592003a095c73f0e02076c35540fb837203ec26f8712805300a445140a1825602842d982a10b5904ae09585a6827f04fc42e40fd837222fa009c01301f9058e40187a7103a076c3f4401b835606dc00d41458c6e0bf431c40fd901a03f43ff401b802e05fc00d4141889e079a09fc13f028a0504412413f8f5604fc3db4127897e188415186248097049c06b87cc805f113c017804a82c315fc2c2818d0949025604a87f882af086c0d541559176055423684c282ab06740c885e081f706d40db801c80670994420401d81f60074019815481f700cc07d801c8287062c25841378bea065c25f412d887605ba057c0af002d04ae2d5829d0b49028614d82a70b5d019e10783e502dd002e005827880bb019c099400b8016017204dc0a1013504a612382410415048e26385ff031a178a08ec021087a028414282890a321862073c7b31072213c0ed882280c7018c09a40c38186039a08dc0d910a5042631a86370bee18bc11582de812b1e8c0a2881080c7018c04a41078a92047c2d441018c52145408f855e81b71e9c40e81410fd1019e0338063025604c206bc0db0642148c17d8524802b0b0c135401381ae0402008c011002a004c3cb40ff8a8e047c2cf40e1844e038206bc0ff01ae1ffa07fc1f901fb07f4407405f80be0eb207cc45901f220e40f7883e81f307dc0fe883280cb148427f851b00ca124a07bc12909b503d631b8517024617da070c3c30c4d01ce03987f881bf03dc0bc40a7912e03e43eb40118f3200443d040738f361e8c053807281b7145431582fd0c5101ce3ff87e7102201cc3d140c584d6099c1568244816f091c06d4073802a01ca05ac229018902a60dd80a8814302842dd81630c1d00a6014802b0071028e133826b05660912001c2330005016629280fd0a4d000e00180a305ca15cc11c80030102028c0dc832f11720e6c027815f079a055c15e8097011a050c00d83c1058603c4135845f016a016407040a3800606e4040832f014604b40af809f001d028e04081b902be019c09a406d81460c22001c11b07b201b400184de813714c40b0850c8007000c1e0811b03320cb2036c0031172046c45b83c1065a0cbc1cd834d07b2078c084818900da11cc178801880db22dc07a822502f211cc1c18299026e12a40368569023a143a036c06d04a10256033801680fb03040f7871880bb01f433e4027823a0252001c573000606dc08d832f00ba009c089405d80060cbc027839b036e043404d800d013e0172013c107009e0492001c57302360f6407f84df065e013c45c80df004e079c00c80f3066611cc1788003035605da001c3d9012e000c00b8039016e0434018820905260acc04c816702d609e20bbc0ff02360f64199813702ee05e4181828b078904de09b85f482d70d540b584a882f313dc3f941778f9e1fac07c882c81ff046c07f41658b1218ac2ee862d028e16f208dc11b02c905ae296811d0ae105962b9816481c3022c046804f002e00ac00780e102f105960b288b9065e037c0bd8239046605ac045808d009e09dc15e82c304d60ff40bb417b879e0cb41e3816e82f300d40bb4165881605940b7401f803e146a0bbc0990ca503ee07d857c82ab05540c940c38186066c0c685e081c3027400782c301c105ae0b5811b85de046c0b740e78a12155c07385b682370f0408d41758ace039c2e2416b865e013c118808d0116059416c88b901be0af400b8097058607ac1358059811a09dc0f2816700b2220c44987c510ea) (ReplayFast.packedGroup 5 0x15840118635004e16fa008c0110a2d005e0058437011a0004018801702d205b417783f1042e0724077837b00a6004c1c8838f00860ce413b826f04f202dc40c80a70a2d005e0058013001610dc0018001090e00941e4804b019202ec00d803f001600ec110801703d100fe001803e8097009400583c9086e000c243803101160234000835304b6162c25a80948083023419c809900462182012c003006200040124031801610dc001808d000200c40b4816d033e004c0988101003100fe04e80e1024e0462018c00b086e000c046800100260742012c02501ae18ac3108589067a2182005c00b000a06e40dd81b50002000c018813b005200ce0608259037206d4395879103fa10f2018c00b003b06d407e401781060074075400b809e005c000800b0106015c047402f824a041408b400b809e005c092800100a2000c02b8049011e020407280990016071408981050051002e027800100ae026400b8125001a023c04081330092000c086811700520bbc0e582f3033e002c162838f019900660b1825b0045005e0018051009e022c00b80bb057a0234000801d00c60264017816902da0bbc07980310216044c07f800b80460b0400580188063045c081810d07b9006640d80db0141002e01180090302002c00c83ed020d00be0468099000602ec000806703d200c407a802f021a165c09180dd027d00c623a8620805f000400180f701ea045c04880230b2e193c32b828307d9006e0b0801b032e050a016c3e500da01c2015c1b9036a008c04d8726800f035c0ec814b000d00a6011809b01ee1fd2012c1370b11008e11b82ff0289007600082bd02b9006627785290a0214c42968495012614aa008c5f70c6a18e431b80e90c5d001e31086470caa193c05a86568003001c03c8001010a023c03f80a2801f07a40174001800e01e405282470006022c02080ed034a025c09c80a9001e0cfc0a480e100aa0764008879b0f4600040d8806e801f03f40af4007800e00640dc808100460134012800e8033001c00c803f02690066003810f000e0144009808d009a006408b8467004a017c0da8397073e03041c2807280370d5c25b40138026002404340198222001e034801b000e01a400c81b9015604940158112803301a400381c500d2001c00c8083011e01dc451802d114605c402480f309be091c01880fb003a20bc3e788290f3a207c4168831079600a43ee82f9039a0cdc0c284108063054c0198388803301a400380030092137c00c81e901f2012c08980310052121c375404b811e01fc062813c806306ec0148116800f01a400d8069000e072c02c804b009200c2025c2b5017e)) (q (ReplayFast.packedGroup 4 0x2f2004c007009e0034000800303aa023c040802f0092137c014825b001203e4243400d800e00f4003808d001a0dec05c829900a6011c02280b30026001c04680ed02b2000400181a5090e096c084400d8116001c04b815e801722d405740078016001c1cb82e9000a06e40da80010006003409d811d001e1c9c0ff871e801b001c460800c801f008409781b9037606d400f8175050e0092006c08d000e00140dd81b500160004001814f117a121c00c40078016003c0228007024a00342338436801f003c0058012801f003c0038048801f001c007800b0022071408880528023001c000800f00ae023c040808300fe000c21e805d0252008c073400f800e012400380cf011e010c069801501de000403d80610192000c00782ef039607141798339033e0e4402d827900ca037c40c400f890e10f401487f30fe2092c3fb40078016005c009804d01aa02340008003004e119c04e80bb006a049c00383c902da0afc00d885501b203d43fd40078002002c00b8013009a0354013809d024e02ec00382ef07e20ce40aa82c510bd001e00b804d004e119c01a80d501760274005801300060234000816f0036019c0038041001e21c400882bf04f2046a013c111002d001e0058001005a07a404e821d009a00040018467006a001a012c5170bee) (q (ReplayFast.packedGroup 1 0xc0468005027600cc0154009800e034400e808e800f001c01e80070012022403a800b01610026004800d029900260038001009e002401c8037015a) (ReplayFast.packedGroup 0 0x380090002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12412 : (runProg 6 (evenMask 217) (s12412,get4 s12412 0) p12412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h38 h68 h72 h76 h82 h88 h90 h102 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u86 := (R (R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84) u90 90)
  have u114 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u90 90)
  have u22 := (R u86 Z1076 86)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have good : Claims4 f s12412 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z7526 u88 88) u98 98) u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1843 u4 4),Z3589,(R (R Z5720 u38 38) u102 102)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7781 u122 122),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z2248,(R (R Z4613 u38 38) u102 102),Z5851⟩,⟨(R Z1046 u22 22),Z2667,(R Z5251 u84 84),Z6406⟩,⟨Z1494,Z3219,(R Z5528 u90 90),(R (R Z6682 u108 108) u118 118)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7573 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,Z2028,Z3665,(R (R (R Z5754 u38 38) u100 100) u102 102)⟩,⟨(R u79 Z659 79),Z2354,(R Z5103 u90 90),(R Z6096 u118 118)⟩,⟨Z1191,Z2871,(R (R Z5276 u84 84) u100 100),Z6472⟩,⟨(R u86 Z1534 86),(R u127 Z3257 127),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z7085 u88 88) u98 98)⟩⟩,⟨⟨⟨(R u86 (R u72 Z287 72) 86),(R Z7662 u108 108),(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,(R (R Z2133 u97 97) u121 121),Z3771,(R Z5784 u100 100)⟩,⟨(R u15 Z727 15),Z2397,(R Z5154 u100 100),Z6242⟩,⟨Z1298,(R Z2989 u50 50),(R Z5310 u84 84),(R Z6532 u122 122)⟩,⟨Z1630,(R u127 Z3292 127),(R Z5613 u100 100),Z7159⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z7731 u116 116) u122 122),(R u65 Z441 65),(R u65 Z441 65)⟩,Z2154,Z3858,(R (R Z5805 u38 38) u102 102)⟩,⟨(R u49 (R u1 Z830 1) 49),Z2479,(R Z5216 u84 84),(R Z6330 u108 108)⟩,⟨Z1401,(R (R Z3120 u108 108) u122 122),(R Z5466 u100 100),(R Z6610 u108 108)⟩,⟨Z1770,Z3376,(R Z5671 u100 100),(R Z7471 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7536 u88 88) u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R Z1918 u97 97) u102 102) u117 117),Z3614,(R (R Z5724 u38 38) u102 102)⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z7824 u108 108) u116 116),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,Z2256,(R Z5058 u84 84),Z6032⟩,⟨Z1063,(R u49 Z2719 49),(R (R Z5258 u84 84) u100 100),Z6416⟩,⟨Z1500,(R (R Z3228 u118 118) u122 122),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),(R Z6692 u116 116)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7633 u98 98),(R u65 Z232 65),(R u65 Z232 65)⟩,Z2036,Z3703,(R (R (R Z5758 u38 38) u100 100) u102 102)⟩,⟨Z694,Z2361,(R Z5111 u90 90),Z6120⟩,⟨Z1259,Z2884,(R Z5292 u84 84),(R Z6488 u118 118)⟩,⟨(R u86 Z1546 86),(R u127 Z3261 127),(R Z5569 u90 90),(R (R Z7094 u88 88) u122 122)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z7679 u108 108) u116 116),(R u79 Z341 79),(R u79 Z341 79)⟩,Z2138,Z3810,(R (R Z5791 u38 38) u102 102)⟩,⟨(R u79 Z748 79),(R u63 (R u15 Z2411 15) 63),(R (R Z5159 u38 38) u102 102),(R Z6256 u98 98)⟩,⟨Z1341,(R u63 Z3037 63),(R Z5424 u90 90),(R Z6548 u98 98)⟩,⟨(R (R Z1656 u80 80) u88 88),(R u127 Z3296 127),(R (R Z5621 u38 38) u102 102),(R (R Z7166 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z7740 u98 98) u122 122),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z2187 u98 98) u122 122),Z3868,(R (R Z5809 u38 38) u102 102)⟩,⟨Z935,(R (R Z2505 u80 80) u108 108),(R (R Z5224 u84 84) u90 90),(R Z6352 u88 88)⟩,⟨(R u76 Z1426 76),(R u63 Z3127 63),(R (R Z5477 u38 38) u102 102),(R Z6628 u122 122)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z3420,(R (R Z5677 u38 38) u102 102),(R (R Z7498 u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7551 u88 88) u122 122),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1923 u97 97) u117 117),Z3632,Z5739⟩,⟨⟨Z618,(R (R Z7836 u108 108) u122 122),Z618,Z618⟩,Z2312,(R Z5062 u84 84),(R Z6062 u98 98)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z2778 u22 22) u38 38) u50 50),(R Z5265 u84 84),(R Z6448 u122 122)⟩,⟨Z1506,(R u127 Z3249 127),(R (R Z5548 u90 90) u100 100),(R (R Z6706 u116 116) u122 122)⟩⟩,⟨⟨⟨Z244,(R Z7642 u122 122),Z244,Z244⟩,(R u72 Z2066 72),Z3759,(R Z5762 u100 100)⟩,⟨Z715,Z2380,(R Z5128 u100 100),Z6136⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z2910 u88 88) u116 116),(R Z5296 u84 84),(R Z6496 u98 98)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u63 Z3268 63),(R Z5581 u90 90),(R Z7113 u108 108)⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R Z7688 u98 98),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,Z2144,Z3828,(R (R Z5797 u38 38) u102 102)⟩,⟨(R u79 Z752 79),(R u127 (R u79 Z2437 79) 127),(R (R Z5163 u38 38) u102 102),(R Z6282 u116 116)⟩,⟨Z1388,Z3073,Z5439,(R (R Z6560 u98 98) u116 116)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u127 Z3300 127),Z5636,(R Z7338 u108 108)⟩⟩,⟨⟨⟨(R Z483 u12 12),(R (R Z7754 u98 98) u108 108),(R Z483 u12 12),(R Z483 u12 12)⟩,Z2230,Z3881,(R (R Z5813 u38 38) u102 102)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R u49 Z2521 49),(R (R Z5231 u84 84) u90 90),(R (R Z6364 u88 88) u98 98)⟩,⟨Z1447,(R u127 Z3154 127),Z5490,Z6660⟩,⟨Z1821,Z3517,Z5704,(R Z7506 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z194,(R (R (R Z7560 u88 88) u108 108) u122 122),Z194,Z194⟩,Z2004,Z3641,Z5748⟩,⟨(R u79 Z646 79),Z2348,(R Z5069 u84 84),(R Z6082 u108 108)⟩,⟨(R Z1179 u88 88),(R u63 Z2826 63),(R (R Z5271 u84 84) u100 100),Z6458⟩,⟨Z1513,(R u127 Z3253 127),(R (R (R Z5553 u38 38) u90 90) u102 102),(R (R Z6949 u88 88) u98 98)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z7649 u98 98) u116 116),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,Z2108,Z3763,(R Z5772 u100 100)⟩,⟨(R Z719 u80 80),Z2390,(R (R Z5139 u38 38) u102 102),Z6156⟩,⟨Z1291,Z2977,(R Z5305 u84 84),(R Z6514 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u63 Z3272 63),(R (R Z5599 u38 38) u102 102),(R Z7131 u98 98)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z7702 u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2150,Z3842,(R (R Z5801 u38 38) u102 102)⟩,⟨(R u15 Z761 15),Z2454,(R Z5210 u84 84),(R Z6296 u88 88)⟩,⟨Z1394,Z3094,(R (R Z5455 u38 38) u102 102),(R Z6582 u108 108)⟩,⟨(R (R Z1735 u38 38) u50 50),Z3320,Z5659,(R (R Z7395 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u76 Z498 76),(R (R (R Z7762 u98 98) u108 108) u122 122),(R u76 Z498 76),(R u76 Z498 76)⟩,Z2243,(R (R Z4589 u38 38) u102 102),Z5839⟩,⟨Z977,(R u49 Z2598 49),(R Z5240 u84 84),(R Z6388 u88 88)⟩,⟨Z1478,Z3196,Z5505,(R Z6674 u108 108)⟩,⟨Z1829,Z3563,(R Z5711 u100 100),(R Z7515 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1894 u38 38),Z3591,(R (R Z5721 u38 38) u102 102)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z7787 u108 108),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z2250,(R (R Z4617 u38 38) u102 102),Z5867⟩,⟨(R Z1048 u22 22),(R Z2668 u50 50),(R Z5254 u84 84),Z6408⟩,⟨Z1496,(R (R Z3224 u118 118) u122 122),(R Z5531 u90 90),(R (R Z6684 u108 108) u118 118)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7575 u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,Z2029,Z3686,(R (R (R Z5755 u38 38) u100 100) u102 102)⟩,⟨(R u79 Z660 79),Z2355,(R Z5104 u90 90),(R Z6100 u122 122)⟩,⟨Z1200,Z2872,(R (R (R Z5282 u38 38) u84 84) u102 102),(R Z6474 u108 108)⟩,⟨(R u86 Z1535 86),(R u127 Z3258 127),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z7088 u88 88)⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),(R Z7668 u108 108),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,(R (R Z2134 u97 97) u121 121),Z3773,(R Z5787 u100 100)⟩,⟨(R u15 Z731 15),(R Z2398 u102 102),(R Z5156 u100 100),Z6244⟩,⟨Z1304,(R Z2990 u50 50),(R Z5311 u84 84),(R Z6536 u98 98)⟩,⟨Z1631,(R u127 Z3293 127),(R Z5614 u100 100),(R Z7162 u122 122)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z7734 u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2156,Z3860,(R (R Z5806 u38 38) u102 102)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z2502 u80 80) u108 108),(R Z5218 u84 84),(R Z6332 u108 108)⟩,⟨Z1403,(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z5469 u100 100),Z6616⟩,⟨Z1789,Z3380,(R (R Z5673 u38 38) u102 102),(R (R Z7486 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7541 u88 88) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1919 u97 97) u102 102),Z3616,Z5732⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z7825 u108 108) u118 118),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,Z2259,(R (R Z5059 u84 84) u90 90),(R Z6048 u88 88)⟩,⟨(R (R Z1075 u81 81) u117 117),(R (R Z2774 u38 38) u50 50),(R (R (R Z5259 u38 38) u84 84) u102 102),(R Z6430 u108 108)⟩,⟨Z1501,(R (R Z3229 u118 118) u122 122),(R (R Z5544 u90 90) u100 100),(R Z6696 u118 118)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7638 u108 108),(R u65 Z237 65),(R u65 Z237 65)⟩,Z2038,Z3719,(R (R (R Z5759 u38 38) u100 100) u102 102)⟩,⟨Z695,Z2364,(R Z5114 u90 90),Z6126⟩,⟨Z1260,(R (R Z2906 u116 116) u118 118),(R Z5293 u84 84),(R Z6490 u122 122)⟩,⟨(R Z1549 u90 90),(R u127 Z3263 127),(R Z5571 u90 90),(R Z7102 u108 108)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z7680 u108 108) u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,Z2139,Z3813,(R (R Z5792 u38 38) u102 102)⟩,⟨(R u79 Z749 79),(R u63 (R u15 Z2417 15) 63),(R (R Z5160 u38 38) u102 102),Z6260⟩,⟨Z1364,(R u127 Z3050 127),(R Z5427 u90 90),(R (R Z6552 u98 98) u108 108)⟩,⟨(R (R Z1657 u80 80) u88 88),(R u127 Z3297 127),(R (R Z5622 u38 38) u102 102),(R Z7308 u88 88)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z7749 u98 98) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z2188 u98 98) u108 108) u122 122),Z3874,(R (R Z5810 u38 38) u102 102)⟩,⟨Z937,(R u49 Z2514 49),(R (R (R Z5225 u84 84) u90 90) u100 100),(R Z6354 u88 88)⟩,⟨(R u76 Z1430 76),(R u63 Z3128 63),(R (R Z5478 u38 38) u102 102),(R Z6642 u116 116)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3452,(R (R Z5678 u38 38) u102 102),(R Z7501 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7554 u88 88) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1977,Z3635,Z5741⟩,⟨⟨(R u15 Z621 15),(R (R Z7843 u108 108) u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2326,(R (R Z5063 u84 84) u100 100),(R Z6064 u98 98)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z5266 u84 84),Z6450⟩,⟨Z1507,(R u127 Z3250 127),(R (R Z5550 u90 90) u100 100),(R (R Z6708 u116 116) u122 122)⟩⟩,⟨⟨⟨Z247,(R Z7643 u98 98),Z247,Z247⟩,(R u72 Z2076 72),Z3760,(R Z5768 u100 100)⟩,⟨Z716,Z2381,Z5134,Z6140⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z5299 u84 84),Z6500⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u63 Z3269 63),(R Z5583 u90 90),(R Z7115 u116 116)⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z7692 u98 98) u108 108),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,Z2145,Z3829,(R (R Z5798 u38 38) u102 102)⟩,⟨(R u79 Z753 79),(R u127 (R u79 Z2443 79) 127),(R (R Z5164 u38 38) u102 102),(R Z6284 u116 116)⟩,⟨Z1390,Z3085,(R (R Z5445 u38 38) u102 102),(R (R Z6562 u98 98) u118 118)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3317,Z5647,(R Z7380 u116 116)⟩⟩,⟨⟨⟨Z484,(R (R Z7758 u98 98) u122 122),Z484,Z484⟩,(R Z2237 u108 108),Z3882,(R (R Z5814 u38 38) u102 102)⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R u49 Z2522 49),(R (R Z5232 u84 84) u90 90),(R Z6372 u88 88)⟩,⟨Z1452,Z3177,Z5491,(R Z6664 u116 116)⟩,⟨Z1823,Z3553,Z5706,(R (R Z7507 u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z7561 u88 88) u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2009,Z3642,Z5749⟩,⟨(R u79 Z656 79),Z2349,(R Z5071 u84 84),(R Z6084 u108 108)⟩,⟨(R Z1180 u88 88),(R u127 Z2840 127),(R (R Z5273 u84 84) u100 100),Z6460⟩,⟨Z1516,(R u127 Z3254 127),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z6952 u88 88)⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R (R Z7651 u98 98) u122 122),(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,Z2113,Z3765,(R Z5773 u100 100)⟩,⟨(R Z720 u80 80),Z2393,Z5144,(R Z6160 u116 116)⟩,⟨Z1292,Z2978,(R Z5307 u84 84),Z6520⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u63 Z3273 63),Z5601,(R (R Z7132 u98 98) u108 108)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z7723 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,Z2151,Z3847,(R (R Z5802 u38 38) u102 102)⟩,⟨(R u15 Z762 15),Z2475,(R (R Z5212 u84 84) u100 100),Z6300⟩,⟨Z1395,Z3096,Z5457,(R Z6584 u108 108)⟩,⟨(R Z1736 u50 50),Z3322,Z5662,(R (R Z7396 u116 116) u122 122)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u90 90),(R (R (R Z7767 u98 98) u116 116) u122 122),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z2244,(R (R Z4593 u38 38) u102 102),Z5841⟩,⟨Z988,Z2664,(R Z5243 u84 84),(R (R Z6396 u88 88) u118 118)⟩,⟨Z1479,Z3197,(R Z5520 u90 90),(R Z6676 u108 108)⟩,⟨Z1830,Z3572,(R Z5714 u100 100),(R Z7518 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z7530 u88 88) u98 98) u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1896 u38 38),Z3593,(R (R Z5722 u38 38) u102 102)⟩,⟨⟨(R u79 Z551 79),(R (R Z7788 u108 108) u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2253,Z4661,Z5870⟩,⟨(R u86 Z1052 86),(R u49 Z2706 49),(R Z5255 u84 84),(R Z6410 u98 98)⟩,⟨Z1497,(R (R Z3225 u118 118) u122 122),(R (R Z5532 u90 90) u100 100),(R (R Z6686 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7583 u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,Z2030,Z3697,(R (R (R Z5756 u38 38) u100 100) u102 102)⟩,⟨Z671,Z2358,(R (R Z5105 u90 90) u100 100),Z6106⟩,⟨Z1235,Z2875,(R (R (R Z5283 u38 38) u84 84) u102 102),(R Z6476 u108 108)⟩,⟨(R u86 Z1540 86),(R u127 Z3259 127),(R Z5567 u90 90),(R (R Z7090 u88 88) u108 108)⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z7673 u108 108),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,(R (R Z2135 u97 97) u121 121),Z3793,(R Z5788 u100 100)⟩,⟨(R u15 Z735 15),(R Z2400 u102 102),(R (R Z5157 u38 38) u102 102),Z6246⟩,⟨Z1307,(R u63 Z3024 63),(R Z5312 u84 84),(R Z6538 u98 98)⟩,⟨(R (R Z1653 u80 80) u88 88),(R u127 Z3294 127),(R Z5615 u100 100),(R Z7163 u108 108)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z7736 u98 98) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2169,Z3861,(R (R Z5807 u38 38) u102 102)⟩,⟨Z917,(R (R Z2503 u80 80) u108 108),(R Z5219 u84 84),Z6336⟩,⟨Z1407,(R (R Z3122 u108 108) u116 116),(R Z5470 u100 100),(R Z6620 u116 116)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3417,(R (R Z5675 u38 38) u102 102),(R (R Z7487 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7547 u88 88) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1920 u97 97) u102 102) u117 117),Z3617,Z5735⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z7831 u116 116) u122 122),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,Z2295,(R Z5060 u84 84),Z6056⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2775 u22 22) u50 50),(R Z5261 u84 84),Z6436⟩,⟨Z1503,(R u63 Z3247 63),(R (R Z5545 u90 90) u100 100),(R Z6700 u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7640 u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,Z2047,Z3756,(R (R (R Z5760 u38 38) u100 100) u102 102)⟩,⟨Z703,Z2375,Z5124,(R Z6130 u98 98)⟩,⟨Z1273,(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z5294 u84 84),(R Z6492 u122 122)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u63 Z3265 63),(R Z5577 u90 90),(R Z7108 u98 98)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R (R Z7681 u108 108) u122 122),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,Z2140,Z3817,(R (R Z5793 u38 38) u102 102)⟩,⟨(R u79 Z750 79),(R u63 (R u15 Z2420 15) 63),(R (R Z5161 u38 38) u102 102),Z6272⟩,⟨Z1366,(R u127 Z3051 127),(R Z5430 u90 90),(R Z6556 u98 98)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u127 Z3298 127),(R (R Z5623 u38 38) u102 102),(R (R Z7317 u88 88) u116 116)⟩⟩,⟨⟨⟨Z459,(R (R Z7751 u98 98) u116 116),Z459,Z459⟩,Z2191,Z3875,(R (R Z5811 u38 38) u102 102)⟩,⟨Z940,(R u49 Z2515 49),(R (R (R (R Z5226 u38 38) u84 84) u90 90) u102 102),(R Z6360 u88 88)⟩,⟨(R u76 Z1439 76),(R u63 Z3140 63),(R (R Z5479 u38 38) u102 102),(R Z6644 u116 116)⟩,⟨Z1819,Z3500,(R (R Z5679 u38 38) u102 102),(R (R Z7502 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z7558 u88 88) u108 108) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1978,Z3637,Z5746⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7846 u108 108) u116 116) u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2328,(R Z5066 u84 84),Z6068⟩,⟨Z1130,(R u63 Z2814 63),(R (R (R (R Z5268 u38 38) u84 84) u100 100) u102 102),Z6452⟩,⟨Z1510,(R u127 Z3251 127),(R (R (R Z5551 u38 38) u90 90) u102 102),(R (R Z6712 u118 118) u122 122)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z7646 u98 98),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,(R (R Z2077 u100 100) u102 102),Z3761,(R Z5770 u100 100)⟩,⟨Z717,Z2386,Z5137,Z6148⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R u49 Z2920 49),(R Z5301 u84 84),Z6504⟩,⟨(R u127 (R u79 Z1589 79) 127),(R u63 Z3270 63),(R Z5585 u90 90),(R Z7117 u122 122)⟩⟩,⟨⟨⟨Z406,(R Z7693 u98 98),Z406,Z406⟩,Z2146,Z3830,(R (R Z5799 u38 38) u102 102)⟩,⟨(R u79 Z755 79),(R u127 (R u79 Z2446 79) 127),(R (R Z5208 u84 84) u90 90),(R Z6290 u122 122)⟩,⟨Z1392,Z3086,Z5450,(R (R Z6566 u98 98) u122 122)⟩,⟨(R (R Z1733 u38 38) u50 50),Z3318,Z5648,(R (R Z7389 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u76 Z486 76),(R (R Z7759 u98 98) u108 108),(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z2238 u108 108),Z3885,(R (R Z5815 u38 38) u102 102)⟩,⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R (R u49 Z2524 49) u50 50),(R (R Z5237 u84 84) u100 100),(R Z6380 u88 88)⟩,⟨Z1470,Z3194,Z5502,(R Z6668 u118 118)⟩,⟨Z1824,Z3559,(R (R (R Z5708 u38 38) u100 100) u102 102),(R (R Z7509 u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R (R Z7565 u88 88) u116 116) u122 122),(R u1 Z201 1),(R u1 Z201 1)⟩,Z2025,Z3656,Z5751⟩,⟨(R u79 Z657 79),Z2351,(R Z5072 u84 84),Z6088⟩,⟨Z1187,(R u127 Z2841 127),(R (R Z5274 u84 84) u100 100),Z6464⟩,⟨Z1519,(R u127 Z3255 127),(R (R (R Z5555 u38 38) u90 90) u102 102),Z6971⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z7655 u108 108),(R u72 Z275 72),(R u72 Z275 72)⟩,Z2116,Z3767,(R Z5775 u100 100)⟩,⟨(R Z721 u80 80),(R Z2395 u102 102),Z5147,(R Z6164 u118 118)⟩,⟨Z1294,Z2981,(R Z5308 u84 84),(R Z6528 u118 118)⟩,⟨Z1606,(R u63 Z3274 63),(R (R (R Z5608 u38 38) u100 100) u102 102),(R (R Z7136 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z7726 u108 108) u122 122),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2152,Z3848,(R (R Z5803 u38 38) u102 102)⟩,⟨(R u15 Z768 15),Z2477,(R (R (R Z5213 u38 38) u84 84) u102 102),Z6308⟩,⟨Z1398,(R (R (R Z3118 u108 108) u116 116) u122 122),Z5460,(R Z6592 u116 116)⟩,⟨(R (R Z1737 u38 38) u50 50),Z3324,(R (R (R Z5663 u38 38) u100 100) u102 102),Z7423⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z7777 u108 108),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2245,(R (R Z4605 u38 38) u102 102),Z5848⟩,⟨(R Z995 u4 4),Z2665,(R Z5244 u84 84),(R (R Z6400 u88 88) u122 122)⟩,⟨Z1481,Z3200,(R Z5521 u90 90),(R (R Z6678 u108 108) u116 116)⟩,⟨Z1832,Z3574,(R Z5715 u100 100),(R (R Z7522 u88 88) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7534 u88 88) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1912,Z3613,(R (R Z5723 u38 38) u102 102)⟩,⟨⟨(R u79 Z557 79),(R (R Z7795 u116 116) u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2254,Z4685,Z5906⟩,⟨(R u86 Z1057 86),(R u49 Z2707 49),(R Z5256 u84 84),(R Z6412 u98 98)⟩,⟨Z1499,(R Z3227 u118 118),(R Z5541 u90 90),(R (R Z6688 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7624 u108 108) u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,Z2035,Z3701,(R (R (R Z5757 u38 38) u100 100) u102 102)⟩,⟨Z688,Z2360,(R (R (R Z5106 u38 38) u90 90) u102 102),(R Z6116 u88 88)⟩,⟨Z1236,Z2878,(R (R (R Z5284 u38 38) u84 84) u102 102),(R Z6482 u116 116)⟩,⟨(R u86 Z1541 86),(R u127 Z3260 127),(R Z5568 u90 90),(R (R Z7092 u88 88) u116 116)⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z7677 u122 122),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,Z2136,Z3794,(R (R Z5789 u38 38) u102 102)⟩,⟨(R u79 Z747 79),Z2401,(R (R Z5158 u38 38) u102 102),(R Z6254 u98 98)⟩,⟨(R Z1310 u18 18),(R u63 Z3025 63),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z6546 u98 98)⟩,⟨(R Z1655 u80 80),(R u127 Z3295 127),(R (R Z5620 u38 38) u102 102),(R (R Z7164 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R (R Z7738 u98 98) u116 116),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z2186 u98 98) u108 108) u122 122),Z3866,(R (R Z5808 u38 38) u102 102)⟩,⟨Z922,(R Z2504 u80 80),(R Z5220 u84 84),(R Z6348 u122 122)⟩,⟨Z1412,(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z5471 u100 100),(R Z6624 u118 118)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3418,(R (R Z5676 u38 38) u102 102),(R Z7494 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R Z7549 u88 88) u116 116),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,(R (R (R Z1922 u97 97) u102 102) u117 117),Z3618,Z5736⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z7833 u108 108),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,Z2300,(R Z5061 u84 84),Z6060⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z2776 u22 22) u38 38) u50 50),(R Z5264 u84 84),(R Z6440 u116 116)⟩,⟨Z1504,(R u127 Z3248 127),(R (R Z5547 u90 90) u100 100),(R (R Z6704 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7641 u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u72 Z2065 72),Z3758,(R Z5761 u100 100)⟩,⟨Z704,Z2378,Z5127,(R Z6132 u98 98)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z5295 u84 84),(R Z6494 u98 98)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u63 Z3267 63),(R Z5580 u90 90),Z7112⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z7686 u116 116) u122 122),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,Z2141,Z3823,(R (R Z5796 u38 38) u102 102)⟩,⟨(R u79 Z751 79),(R u63 (R u15 Z2421 15) 63),(R (R Z5162 u38 38) u102 102),(R Z6276 u108 108)⟩,⟨Z1369,(R u127 Z3063 127),(R (R Z5434 u38 38) u102 102),(R (R Z6558 u98 98) u116 116)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u127 Z3299 127),(R (R Z5624 u38 38) u102 102),Z7332⟩⟩,⟨⟨⟨(R Z481 u12 12),(R (R Z7753 u98 98) u122 122),(R Z481 u12 12),(R Z481 u12 12)⟩,Z2214,Z3880,(R (R Z5812 u38 38) u102 102)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R u49 Z2518 49),(R (R Z5228 u84 84) u90 90),(R (R Z6362 u88 88) u98 98)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u127 Z3153 127),(R (R Z5480 u38 38) u102 102),(R Z6654 u108 108)⟩,⟨Z1820,Z3510,Z5702,(R Z7503 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R (R Z7559 u88 88) u108 108) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,Z2002,Z3639,Z5747⟩,⟨⟨(R u79 Z645 79),(R (R (R Z7847 u108 108) u116 116) u122 122),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2344,(R Z5067 u84 84),Z6080⟩,⟨(R Z1176 u88 88),(R u63 Z2815 63),(R (R Z5270 u84 84) u100 100),(R Z6456 u98 98)⟩,⟨Z1512,(R u127 Z3252 127),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z6887 u88 88)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z7647 u98 98) u108 108),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,Z2107,Z3762,(R Z5771 u100 100)⟩,⟨(R Z718 u80 80),Z2387,(R Z5138 u100 100),(R Z6150 u108 108)⟩,⟨(R (R Z1287 u81 81) u121 121),(R u49 Z2921 49),(R Z5303 u84 84),Z6512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u63 Z3271 63),(R Z5598 u100 100),(R Z7123 u108 108)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7694 u98 98) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2147,Z3831,(R (R Z5800 u38 38) u102 102)⟩,⟨(R (R u79 Z757 79) u80 80),(R u127 (R u79 Z2447 79) 127),(R Z5209 u84 84),(R Z6292 u122 122)⟩,⟨Z1393,Z3092,(R Z5454 u100 100),(R (R Z6568 u98 98) u122 122)⟩,⟨(R Z1734 u38 38),Z3319,(R Z5653 u100 100),(R (R Z7391 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u76 Z489 76),(R (R (R Z7760 u98 98) u108 108) u116 116),(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z2240 u108 108),(R (R Z4153 u38 38) u102 102),(R (R Z5816 u38 38) u102 102)⟩,⟨Z975,(R u49 Z2597 49),(R (R (R Z5238 u38 38) u84 84) u102 102),(R (R Z6384 u88 88) u108 108)⟩,⟨Z1471,Z3195,Z5503,(R Z6672 u122 122)⟩,⟨Z1826,Z3560,(R Z5710 u100 100),(R (R Z7511 u88 88) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),Z7567,(R u1 Z213 1),(R u1 Z213 1)⟩,Z2027,Z3661,(R (R (R Z5753 u38 38) u100 100) u102 102)⟩,⟨(R u79 Z658 79),Z2352,(R (R Z5093 u38 38) u102 102),(R Z6092 u116 116)⟩,⟨Z1189,(R u127 Z2852 127),(R (R Z5275 u84 84) u100 100),Z6466⟩,⟨(R u86 Z1528 86),(R u127 Z3256 127),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z6977 u108 108)⟩⟩,⟨⟨⟨(R u86 (R u72 Z276 72) 86),(R Z7657 u116 116),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,(R Z2131 u97 97),Z3769,(R Z5777 u100 100)⟩,⟨(R u15 Z726 15),(R Z2396 u102 102),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z6168 u122 122)⟩,⟨Z1295,Z2984,(R Z5309 u84 84),(R Z6530 u122 122)⟩,⟨Z1629,(R u127 Z3291 127),(R Z5610 u100 100),(R Z7158 u108 108)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z7729 u122 122),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2153,Z3854,(R (R Z5804 u38 38) u102 102)⟩,⟨(R u49 (R u1 Z827 1) 49),Z2478,(R Z5215 u84 84),(R Z6310 u98 98)⟩,⟨Z1399,(R (R Z3119 u116 116) u122 122),(R (R (R Z5464 u38 38) u100 100) u102 102),(R Z6600 u122 122)⟩,⟨Z1765,Z3375,(R Z5669 u100 100),(R Z7429 u108 108)⟩⟩,⟨⟨⟨(R u79 (R u76 Z539 76) 79),(R Z7779 u116 116),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z2247,(R (R Z4609 u38 38) u102 102),Z5850⟩,⟨Z1023,Z2666,(R (R Z5248 u84 84) u100 100),Z6404⟩,⟨Z1483,Z3201,(R (R Z5522 u90 90) u100 100),(R (R Z6680 u108 108) u116 116)⟩,⟨Z1835,Z3575,(R (R Z5718 u38 38) u102 102),(R (R Z7524 u88 88) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12412 ok12412)

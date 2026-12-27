import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s24638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497658934) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 85221278416904) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 936845490522816548) (lf 16309215443) (lf 16309215443)) (lf 1024123)) (node (node (lf 7305658333200028598407) (lf 98962489376784) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7717969971) (lf 127555161251944) (lf 7717969971) (lf 7717969971)) (node (lf 16980353237) (lf 107763951239224) (lf 16980353237) (lf 16980353237)) (lf 3440927)) (node (node (lf 5704425491) (lf 1080980466318344222) (lf 5704425491) (lf 5704425491)) (node (lf 1466523) (lf 1044909887320686600) (lf 1466523) (lf 1466523)) (node (lf 16040911015) (lf 8560226107782356140102) (lf 16040911015) (lf 16040911015)) (lf 3440993)) (node (node (lf 99517145063557) (lf 7822230230848925761582) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 140747018272782) (lf 57729259986953) (lf 57729259986953)) (lf 141303419363561) (lf 138551552344080))) (node (node (node (lf 1204363) (lf 1135023662652096579) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 96767426281486) (lf 130303739125925) (lf 130303739125925)) (node (lf 990909030104334484) (lf 7305793448880598712356) (lf 990909030104334484) (lf 990909030104334484)) (lf 2097390)) (node (node (lf 13490266249) (lf 1135023662652096528) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337364) (lf 1044942876092203076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1892581) (lf 108863463030854) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 47832447049751) (lf 8855220874082240544808) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 936845488912203788) (lf 4228309023) (lf 4228309023)) (lf 1049465172316979368) (lf 3408241)) (node (node (lf 88859811120682653817520134) (lf 8855392014166615818286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 738671706507608084) (lf 128107132035271) (lf 128107132035271)) (lf 16443662515) (lf 13087014942))) (node (node (node (lf 9463472261) (lf 117653515780112) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 738675561106538518) (lf 61026049777679) (lf 61026049777679)) (node (lf 135254360342678) (lf 1071946878650351652) (lf 135254360342678) (lf 135254360342678)) (lf 3482023)) (node (node (lf 94567463469188) (lf 783720896249823262) (lf 94567463469188) (lf 94567463469188)) (node (lf 30239992635415) (lf 1099008061853302892) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047258149) (lf 1108019660563857524) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 10067542152) (lf 6641611587432091074604) (lf 10067542152) (lf 10067542152)) (node (lf 11953940559313576148996) (lf 7674521152677973508110) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980517101) (lf 3441021)) (node (node (lf 31338833174565) (lf 1135006070466150452) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906513037) (lf 7674584207470803320854) (lf 15906513037) (lf 15906513037)) (lf 139104664461525) (lf 783720904101576748))) (node (node (node (lf 1543626759) (lf 900814488306286608) (lf 1543626759) (lf 1543626759)) (node (lf 1071953480082866318) (lf 1062939682415673380) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1007709) (lf 1098969576328593446) (lf 1007709) (lf 1007709)) (lf 3178773)) (node (node (lf 44531361898505) (lf 954862082686615582) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655849) (lf 1044931879700856840) (lf 3825655849) (lf 3825655849)) (node (lf 15369543845) (lf 140753863868472) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 352291) (lf 819749696624312364) (lf 352291) (lf 352291)) (node (lf 14430052551) (lf 747675607227482126) (lf 14430052551) (lf 14430052551)) (lf 1958123) (lf 109962102112272)) (node (node (lf 97318121808009) (lf 963886874932985940) (lf 97318121808009) (lf 97318121808009)) (node (lf 15973613710) (lf 882787996242837526) (lf 15973613710) (lf 15973613710)) (lf 16577781975) (lf 900815593925050414)))) (node (node (node (node (lf 286727) (lf 954873085252239432) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 1062934733338279944) (lf 1417261) (lf 1417261)) (node (lf 64327403610181) (lf 1107982276363206692) (lf 64327403610181) (lf 64327403610181)) (lf 14020088513050675216444)) (node (node (lf 40133315338245) (lf 954863182198259728) (lf 40133315338245) (lf 40133315338245)) (node (lf 12282388627) (lf 135251742646390) (lf 12282388627) (lf 12282388627)) (node (lf 6376054815) (lf 127555160834104) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 12147925139) (lf 1135024762163740702) (lf 12147925139) (lf 12147925139)) (node (lf 499765) (lf 792711609138135052) (lf 499765) (lf 499765)) (node (lf 9076870068535266164902) (lf 1062958370959065158) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297)) (node (node (lf 125906229502117) (lf 9297969756748374245422) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 891790797451083790) (lf 57730333745221) (lf 57730333745221)) (lf 141303419347177) (lf 98959536447518))) (node (node (node (lf 7158066364012550996100) (lf 138546787385379) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 1044920335231418382) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653250196) (lf 7674737337554715590692) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249050865)) (node (node (lf 9597722763) (lf 131948912312336) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 1044943975603830854) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925351) (lf 114361021169744) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 12282159251) (lf 7379517376979811090472) (lf 12282159251) (lf 12282159251)) (node (lf 2105533) (lf 140749300662284) (lf 2105533) (lf 2105533)) (lf 16040960235) (lf 3506547)) (node (node (lf 127005338443943) (lf 9298122879135705120814) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455598217) (lf 8560027921910960783380) (lf 114912455598217) (lf 114912455598217)) (lf 1108019665060905138) (lf 138551552344094))) (node (node (node (lf 10000375941) (lf 783718697226534928) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 882790749182656534) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106603593) (lf 1153049058962374692) (lf 48934106603593) (lf 48934106603593)) (lf 3178761)) (node (node (lf 17043571204103) (lf 954857684640038942) (lf 17043571204103) (lf 17043571204103)) (node (lf 93696104703966975552176150) (lf 1152999579059339272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852564549) (lf 108857557303352) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 156134677839884) (lf 783720899605282860) (lf 156134677839884) (lf 156134677839884)) (node (lf 15369576645) (lf 6125057700878335901710) (lf 15369576645) (lf 15369576645)) (lf 15906676909) (lf 3383707)) (node (node (lf 57728185999399) (lf 963870382258569270) (lf 57728185999399) (lf 57728185999399)) (node (lf 129757137731780) (lf 1153011674626949142) (lf 129757137731780) (lf 129757137731780)) (lf 1135041812513980628) (lf 900827139401121836))) (node (node (node (lf 4764917767) (lf 1135001672419213328) (lf 4764917767) (lf 4764917767)) (node (lf 11879702701) (lf 882796796832153638) (lf 11879702701) (lf 11879702701)) (node (lf 1810643) (lf 7674737338654227218470) (lf 1810643) (lf 1810643)) (lf 3326229)) (node (node (lf 1225023080250851336) (lf 1135006070465789982) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 499763) (lf 7305793433487435923464) (lf 499763) (lf 499763)) (node (lf 7047274535) (lf 8707755023276515573828) (lf 7047274535) (lf 7047274535)) (lf 3391829)) (node (node (lf 1400995) (lf 9298059827641410191404) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 1153012773601722382) (lf 14430036103) (lf 14430036103)) (lf 16040911023) (lf 116559171977232)) (node (node (lf 792726454291169416) (lf 1135023662652194900) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750363153) (lf 8560226081394077073430) (lf 53331750363153) (lf 53331750363153)) (lf 7986913337) (lf 95668451147822)))) (node (node (node (node (lf 1138821) (lf 1135017065582231619) (lf 1138821) (lf 1138821)) (node (lf 11068316684945203691532) (lf 738675560435449868) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102762089264516544363790356) (lf 936838887815708708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1153060609204256956)) (node (node (lf 79791760605864921497911300) (lf 1135007169977434128) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 114359611818040) (lf 1482805) (lf 1482805)) (node (lf 1585320401457348696) (lf 135251742343224) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162407)) (node (node (lf 14295670933) (lf 774711501327269928) (lf 14295670933) (lf 14295670933)) (node (lf 1024061) (lf 792723703766220812) (lf 1024061) (lf 1024061)) (node (lf 62129453998121) (lf 1044949469739286608) (lf 62129453998121) (lf 62129453998121)) (lf 3178857)) (node (node (lf 8412526037914533249156) (lf 819750796135940142) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852041) (lf 936826793724870670) (lf 48933703852041) (lf 48933703852041)) (lf 132507057660081) (lf 109955995164702))) (node (node (node (lf 2483101701) (lf 1135039060579942512) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 738675560972320788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 65426915254295) (lf 936838888352776228) (lf 65426915254295) (lf 65426915254295)) (lf 3227907)) (node (node (lf 1140957195) (lf 783718697226534942) (lf 1140957195) (lf 1140957195)) (node (lf 1098977826827436180) (lf 140751448268880) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990891) (lf 127555160834136) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 14429905047) (lf 8855337967672552390696) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 1044912086343942156) (lf 581699) (lf 581699)) (lf 68727060930667) (lf 3424633)) (node (node (lf 100617059360903) (lf 819754094670823476) (lf 100617059360903) (lf 100617059360903)) (node (lf 936859236700815496) (lf 936845489449074708) (lf 936859236700815496) (lf 936859236700815496)) (lf 8389566565) (lf 900812295390167080))) (node (node (node (lf 13221666949) (lf 954855485616750608) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221927) (lf 747687708499165220) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973401673) (lf 936845490657034278) (lf 5973401673) (lf 5973401673)) (lf 3391755)) (node (node (lf 25840603750407) (lf 1135001672419213342) (lf 25840603750407) (lf 25840603750407)) (node (lf 135801968418983) (lf 7674584199774221926408) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443580645) (lf 114355115524152) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 1279072875734794252) (lf 7379508371979579588652) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 14295801989) (lf 7305649321597894688782) (lf 14295801989) (lf 14295801989)) (lf 62129856929839) (lf 94560953065488)) (node (node (lf 57727112224777) (lf 7896161336625625464904) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137633420) (lf 96767090032662) (lf 129757137633420) (lf 129757137633420)) (lf 9298262528114529304756) (lf 94568939520044))) (node (node (node (lf 11208302727) (lf 954858784151683088) (lf 11208302727) (lf 11208302727)) (node (lf 16174686383) (lf 1062940781927301158) (lf 16174686383) (lf 16174686383)) (node (lf 1810525) (lf 8560226090190170095654) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 5570207763) (lf 1135007169977434142) (lf 5570207763) (lf 5570207763)) (node (lf 516139) (lf 8707745983091911983112) (lf 516139) (lf 516139)) (node (lf 7986798631) (lf 9002947964452679057476) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 9298113870836938735660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964805) (lf 96766553423886) (lf 48933166964805) (lf 48933166964805)) (lf 62129856946257) (lf 6442737680)) (node (node (lf 1044931881915957384) (lf 9298239994716249522262) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1974481) (lf 7231871364596804927524) (lf 1974481) (lf 1974481)) (lf 7852597337) (lf 98962489376803)))) (node (node (node (node (lf 1138823) (lf 116554675683395) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856010252) (lf 936833944040112140) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 134704470319301) (lf 1071946878650089508) (lf 134704470319301) (lf 134704470319301)) (lf 17249001711)) (node (node (lf 11342520455) (lf 1135017065582231568) (lf 11342520455) (lf 11342520455)) (node (lf 64325255864357) (lf 130852286480440) (lf 64325255864357) (lf 64325255864357)) (node (lf 843877) (lf 107763951403076) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 47830836371475) (lf 7379481348182792060968) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685058221) (lf 8560027917512914272268) (lf 12685058221) (lf 12685058221)) (node (lf 128108474212521) (lf 1071984262045827160) (lf 128108474212521) (lf 128108474212521)) (lf 3244399)) (node (node (lf 30239724199943) (lf 900815589428756526) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527527676485861384) (lf 1153049057485979662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9445818464107210014928) (lf 117653516083230))) (node (node (node (lf 4630618117) (lf 98959536406544) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 891797948303196180) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 9002947946860493013028) (lf 135804116164807) (lf 135804116164807)) (lf 3326211)) (node (node (lf 3020005381) (lf 963862685005709342) (lf 3020005381) (lf 3020005381)) (node (lf 31339772796967) (lf 1062977065811017832) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 1099005864239333480) (lf 1990819) (lf 1990819)) (lf 3178809)) (node (node (lf 1237141) (lf 963862685677174824) (lf 1237141) (lf 1237141)) (node (lf 1630403) (lf 6124994650483552600078) (lf 1630403) (lf 1630403)) (lf 68727060930605) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 8855392017465150701620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906513093) (lf 1153055654958497812) (lf 15906513093) (lf 15906513093)) (lf 68727329169461) (lf 1080956280485314600))) (node (node (node (lf 1006706695) (lf 1134999473395925008) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 891802896575283236) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288969) (lf 1107982276497424422) (lf 6510288969) (lf 6510288969)) (lf 3375377)) (node (node (lf 11745222791) (lf 95663954444318) (lf 11745222791) (lf 11745222791)) (node (lf 135252212596886) (lf 96766150508552) (lf 135252212596886) (lf 135252212596886)) (node (lf 15906676933) (lf 127550328864824) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 1288081174635470862) (lf 8855247897879028072492) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12027664485213765386246) (lf 9002749776382260445198) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1648378493627318318) (lf 100059182293008)) (node (node (lf 128104447402149) (lf 9298122893429356281928) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040648847) (lf 1071953478404653078) (lf 16040648847) (lf 16040648847)) (lf 7986667575) (lf 1135001672419401772))) (node (node (node (lf 13355835527) (lf 1135002771930857488) (lf 13355835527) (lf 13355835527)) (node (lf 16174686377) (lf 107763951951940) (lf 16174686377) (lf 16174686377)) (node (lf 8389369941) (lf 1044926379995103270) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 14161436819) (lf 1080973869248479262) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 8560181037701221892104) (lf 1548467) (lf 1548467)) (node (lf 15638257863) (lf 1071964470836396100) (lf 15638257863) (lf 15638257863)) (lf 3539291)) (node (node (lf 88255274414894044026257412) (lf 1080958476085887020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874311) (lf 1107982274886811662) (lf 57729796874311) (lf 57729796874311)) (lf 1657386792662138960) (lf 131954482479120)) (node (node (lf 3154468875) (lf 698136016694919176) (lf 3154468875) (lf 3154468875)) (node (lf 5839151123) (lf 9076545771971115532324) (lf 5839151123) (lf 5839151123)) (lf 1693418338862825560) (lf 1135006070465912884))))) (node (node (node (node (node (lf 90117) (lf 100062001127478) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 936833943771676680) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 96768029818916) (lf 14430134419) (lf 14430134419)) (lf 1007731)) (node (node (lf 1122313) (lf 1080962874132037648) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 129754184507500) (lf 12282405043) (lf 12282405043)) (node (lf 2072797) (lf 108863462883384) (lf 2072797) (lf 2072797)) (lf 3473695)) (node (node (lf 3556941829) (lf 1135023662652096542) (lf 3556941829) (lf 3556941829)) (node (lf 1400987) (lf 1062924286098604040) (lf 1400987) (lf 1400987)) (node (lf 16577781959) (lf 8781587036667273412678) (lf 16577781959) (lf 16577781959)) (lf 3473761)) (node (node (lf 125906229469349) (lf 7896017207143898185774) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852101) (lf 882783598196326414) (lf 48933703852101) (lf 48933703852101)) (lf 132507192074449) (lf 92369915805726))) (node (node (node (lf 1335435) (lf 117654187327555) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 85221681070094) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364884) (lf 7674728330355460833316) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2015470)) (node (node (lf 900812293645844612) (lf 117654187327504) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 1062957274601717828) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990885) (lf 1044943977013116998) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 47832446984199) (lf 9297942731852075089960) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228243487) (lf 96766419206156) (lf 4228243487) (lf 4228243487)) (lf 1080992019110232232) (lf 3457393)) (node (node (lf 88859811120685952352403462) (lf 9298113871936450363438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 7305649324896429572116) (lf 114912455614601) (lf 114912455614601)) (lf 16577880275) (lf 131948912074782))) (node (node (node (lf 10000343173) (lf 6442696720) (lf 10000343173) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 747682760361295894) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135254360244374) (lf 1107975676206186532) (lf 135254360244374) (lf 135254360244374)) (lf 3514795)) (node (node (lf 1171471) (lf 810742494416699422) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 1108015261108060268) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852630117) (lf 140753864360052) (lf 7852630117) (lf 7852630117)) (lf 3473723)) (node (node (lf 1269907) (lf 6715398563727063498796) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 675618015336906766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175177901) (lf 3473789)) (node (node (lf 22542605918217) (lf 7896107283534492270646) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611397) (lf 738672808166719510) (lf 15906611397) (lf 15906611397)) (lf 139104664461493) (lf 878297596391964716))) (node (node (node (lf 2617368583) (lf 954857684640038928) (lf 2617368583) (lf 2617368583)) (node (lf 1071953480082833550) (lf 140748495478820) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 778323) (lf 140748628885542) (lf 778323) (lf 778323)) (lf 3195157)) (node (node (lf 44531361882121) (lf 963869282075574302) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 1071953477465128968) (lf 3825639465) (lf 3825639465)) (node (lf 1892455) (lf 7674737355146901635140) (lf 1892455) (lf 1892455)) (lf 3424585)) (node (node (lf 417827) (lf 9297978762848117375020) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 747675609374965774) (lf 15503794375) (lf 15503794375)) (lf 16040943791) (lf 109955995164688)) (node (node (lf 128104984289445) (lf 8855401042256591503444) (lf 128104984289445) (lf 128104984289445)) (node (lf 15973531790) (lf 891795195497594902) (lf 15973531790) (lf 15973531790)) (lf 16577781943) (lf 900827139535339566)))) (node (node (node (node (lf 548871) (lf 963880284506996808) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 140747891343368) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 140749300858916) (lf 48933972254741) (lf 48933972254741)) (lf 14020088513050138345532)) (node (node (lf 40134926016521) (lf 963870381587218448) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308953267) (lf 17181311131) (lf 16308953267) (lf 16308953267)) (node (lf 53332690018385) (lf 129754184122424) (lf 53332690018385) (lf 53332690018385)) (lf 3195173)) (node (node (lf 14295408787) (lf 131948912312350) (lf 14295408787) (lf 14295408787)) (node (lf 8389107765) (lf 6051198665889813790732) (lf 8389107765) (lf 8389107765)) (node (lf 7584161895) (lf 1107994367903858758) (lf 7584161895) (lf 7584161895)) (lf 3195235)) (node (node (lf 6641602578041397330052) (lf 7379517380278345973806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166948361) (lf 8560181040999756775438) (lf 48933166948361) (lf 48933166948361)) (lf 132507057856721) (lf 98966985670686))) (node (node (node (lf 1089541) (lf 138549404860512) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1062934733740933134) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 891802892078989348) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 11476787339) (lf 138546787385360) (lf 11476787339) (lf 11476787339)) (node (lf 846776247694688404) (lf 1062958374113345606) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990887) (lf 1044949474571255888) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 14429642899) (lf 819747497601056808) (lf 14429642899) (lf 14429642899)) (node (lf 2105521) (lf 7305793435686459179020) (lf 2105521) (lf 2105521)) (lf 16040943787) (lf 3252619)) (node (node (lf 100616656707719) (lf 1080959575597514798) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 7674593213570546450452) (lf 128106595131529) (lf 128106595131529)) (lf 2007157) (lf 774711505823563816))) (node (node (node (lf 11074117765) (lf 810740295393411088) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 85222218203158) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973401685) (lf 1153055656032239652) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 25839664226311) (lf 963864884028997662) (lf 25839664226311) (lf 25839664226311)) (node (lf 93696104730989123407757334) (lf 792714907404632072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564517) (lf 1044943972181000248) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 156136825323532) (lf 8855220876281263800364) (lf 156136825323532) (lf 156136825323532)) (node (lf 13490495621) (lf 792723703900438542) (lf 13490495621) (lf 13490495621)) (lf 16980484269) (lf 10938990608)) (node (node (lf 57727112241161) (lf 1080963973644025910) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960239304844) (lf 792724803948953622) (lf 120960239304844) (lf 120960239304844)) (lf 1135041812513980596) (lf 954870334929666092))) (node (node (node (lf 4765048839) (lf 810743593928343568) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849709) (lf 891803996086911014) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810587) (lf 891803991590617126) (lf 1810587) (lf 1810587)) (lf 3162391)) (node (node (lf 1225023080250834952) (lf 963870381587218462) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 499755) (lf 7674728314962298044424) (lf 499755) (lf 499755)) (node (lf 7449927751) (lf 1153030369411907652) (lf 7449927751) (lf 7449927751)) (lf 3424597)) (node (node (lf 1466531) (lf 7896161321232462676012) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 96766553161742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958063) (lf 116553870237712)) (node (node (lf 1044931881915957412) (lf 9298239993616737894484) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843385361) (lf 1044917583902081046) (lf 62127843385361) (lf 62127843385361)) (lf 7986815065) (lf 107214061436974)))) (node (node (node (node (lf 1204357) (lf 1135017070347386952) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059428) (lf 96767426265100) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 102762974726248130400632852) (lf 90165859516452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153060609204125884)) (node (node (lf 9740205152082650513412) (lf 954873077803057168) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579237) (lf 10402594872) (lf 31339638579237) (lf 31339638579237)) (node (lf 1585320401457348688) (lf 17181311032) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227943)) (node (node (lf 954862087049461892) (lf 9297933724652820332584) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548469) (lf 738667308461096972) (lf 1548469) (lf 1548469)) (node (lf 7047028777) (lf 1107999865461997648) (lf 7047028777) (lf 7047028777)) (lf 3211625)) (node (node (lf 8412526040113556504708) (lf 8855256906177794457646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 8560226076996030562318) (lf 57729796874249) (lf 57729796874249)) (lf 141303419314385) (lf 109964249595934))) (node (node (node (lf 4630585349) (lf 92361661333520) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 747682760227078164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426780905495) (lf 8560226089090658467876) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 3020005387) (lf 810740295393411102) (lf 3020005387) (lf 3020005387)) (node (lf 9002857884217955877012) (lf 127553751547992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925315) (lf 129754184122456) (lf 1925315) (lf 1925315)) (lf 3408183)) (node (node (lf 118209782145171) (lf 954855486422417448) (lf 118209782145171) (lf 118209782145171)) (node (lf 614467) (lf 6051198666989325418510) (lf 614467) (lf 614467)) (lf 62129722712109) (lf 3449251)) (node (node (lf 127005875364007) (lf 7822320306140008218676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 1098975076034707476) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8389566549) (lf 954870334661230632))) (node (node (node (lf 13221798021) (lf 963862685005709328) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221903) (lf 96768030367780) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287332425) (lf 96768164036646) (lf 53332287332425) (lf 53332287332425)) (lf 3178765)) (node (node (lf 81604190059559036492267526) (lf 810743593928343582) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135801968320663) (lf 1153011673687425032) (lf 135801968320663) (lf 135801968320663)) (node (lf 15638241477) (lf 1044949469739221048) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 1288063580368977934) (lf 7822230229749414133804) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670170696942895236) (lf 7674584203072756809742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856897071) (lf 94568939094032)) (node (node (lf 57728185999369) (lf 9298113886230101524552) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040730823) (lf 891809493309505558) (lf 16040730823) (lf 16040730823)) (lf 1135041811574325428) (lf 94564442988588))) (node (node (node (lf 13355786375) (lf 963865983540641808) (lf 13355786375) (lf 13355786375)) (node (lf 11879686313) (lf 140748629696550) (lf 11879686313) (lf 11879686313)) (node (lf 6510321749) (lf 9002947947960004640806) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 10134659219) (lf 954873077803057182) (lf 10134659219) (lf 10134659219)) (node (lf 1007679) (lf 1153029265873731592) (lf 1007679) (lf 1007679)) (node (lf 6912794663) (lf 1153035866970128452) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 88255274414894044227608610) (lf 963864884700430380) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259987013) (lf 1044931880103510030) (lf 57729259987013) (lf 57729259987013)) (lf 62129856913489) (lf 10939531280)) (node (node (lf 1044931881915941000) (lf 1135039055815114848) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1728595) (lf 7674593222366639472676) (lf 1728595) (lf 1728595)) (lf 7852597305) (lf 98966986031156)))) (node (node (node (node (lf 1204359) (lf 116561319559252) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 1044920335097200652) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 1098968476816965668) (lf 117112149942421) (lf 117112149942421)) (lf 17181884654)) (node (node (lf 13490004103) (lf 963886874261880848) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864341) (lf 17181139000) (lf 64325255864341) (lf 64325255864341)) (node (lf 827427) (lf 1044942877501489220) (lf 827427) (lf 827427)) (lf 3424553)) (node (node (lf 47832446984211) (lf 7822203205952626606120) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091061) (lf 9076536751577721241612) (lf 16980091061) (lf 16980091061)) (node (lf 1080992019110461640) (lf 1108013059601662040) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3285391)) (node (node (lf 56628540203047) (lf 8855337970971087274030) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614661) (lf 1153055654555844622) (lf 114912455614661) (lf 114912455614661)) (lf 111830139851395719213236274) (lf 117660831105054))) (node (node (node (lf 2483200005) (lf 100059182252048) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 1044920335634071572) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 9076734923155465437220) (lf 135804116066455) (lf 135804116066455)) (lf 3350935)) (node (node (lf 9887652990688889487364) (lf 92365419511838) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772698647) (lf 1071984265065775208) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929278100447367282850) (lf 1108013063494090856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211577)) (node (node (lf 10134659209) (lf 8855401018067335692328) (lf 10134659209) (lf 10134659209)) (node (lf 1728707) (lf 792716007318929422) (lf 1728707) (lf 1728707)) (lf 132507057873069) (lf 3375485)) (node (node (lf 8486322021408760414342) (lf 963869282746941492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027366541) (lf 6125057705276382412822) (lf 14027366541) (lf 14027366541)) (lf 139104664576213) (lf 1134999476013858856))) (node (node (node (lf 1543577607) (lf 783720896249823248) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 936838892849070116) (lf 131403384938639) (lf 131403384938639)) (node (lf 778333) (lf 882796790993584166) (lf 778333) (lf 778333)) (lf 3408145)) (node (node (lf 95667109314694) (lf 1080959575597105182) (lf 95667109314694) (lf 95667109314694)) (node (lf 135252212498582) (lf 882802293115224072) (lf 135252212498582) (lf 135252212498582)) (node (lf 15906676901) (lf 17180590136) (lf 15906676901) (lf 15906676901)) (lf 3227975)) (node (node (lf 10551960982613777367054) (lf 9297969755648862617644) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12027736542807803314182) (lf 9076536752677232869390) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1974511) (lf 100066497314832)) (node (node (lf 97318121824393) (lf 1080973869248675912) (lf 97318121824393) (lf 97318121824393)) (node (lf 15973613766) (lf 1107982275423682582) (lf 15973613766) (lf 15973613766)) (lf 16577880279) (lf 1135014320024813612))) (node (node (node (lf 11208417415) (lf 900818886352863248) (lf 11208417415) (lf 11208417415)) (node (lf 1080961229026328744) (lf 108863463579718) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 761941) (lf 140748629147686) (lf 761941) (lf 761941)) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 1135017065582231582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 8707754990291166740488) (lf 1548459) (lf 1548459)) (node (lf 15638257831) (lf 1107993268392230980) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 99517413531813) (lf 1135001672419639340) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 882783596854050830) (lf 44535120453641) (lf 44535120453641)) (lf 1657386792527921232) (lf 138546786885648)) (node (node (lf 7181033515) (lf 738675560167014408) (lf 7181033515) (lf 7181033515)) (node (lf 14430150867) (lf 1153012775078117412) (lf 14430150867) (lf 14430150867)) (lf 1693418338862825528) (lf 963870386754863158))))) (node (node (node (node (node (lf 155653) (lf 107214598307894) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 85221278679048) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 1044931881579905060) (lf 16309182611) (lf 16309182611)) (lf 2072701)) (node (node (lf 22541129293831) (lf 1135006070465789968) (lf 22541129293831) (lf 22541129293831)) (node (lf 12148170899) (lf 130853696135278) (lf 12148170899) (lf 12148170899)) (node (lf 6510338135) (lf 114361021104184) (lf 6510338135) (lf 6510338135)) (lf 3490079)) (node (node (lf 5704687637) (lf 117654187327518) (lf 5704687637) (lf 5704687637)) (node (lf 103366039781530) (lf 140746615881736) (lf 103366039781530) (lf 103366039781530)) (node (lf 16577781927) (lf 9076734941847163109446) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 125905424130181) (lf 810743596881182766) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874309) (lf 8560172033800502018062) (lf 57729796874309) (lf 57729796874309)) (lf 132507192074417) (lf 94560953065502))) (node (node (node (lf 1597579) (lf 117660831187030) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 882790748645785614) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098995421161226388) (lf 882795692824231972) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105597)) (node (node (lf 1006739467) (lf 1080981565829988368) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 936857584546742342) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876163) (lf 1098987172541661254) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 10256777031044682629126) (lf 7822230227550390878248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548465) (lf 1044931879969292300) (lf 1548465) (lf 1548465)) (lf 1080992018976014504) (lf 3482023)) (node (node (lf 100617059377319) (lf 963865984212058158) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 7674584206371291693076) (lf 128106595147913) (lf 128106595147913)) (lf 16577880243) (lf 138546786885662))) (node (node (node (lf 11074084997) (lf 131948911771664) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 96767426347030) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108003719927611542) (lf 140748494929956) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3547567)) (node (node (lf 17043571204107) (lf 819749693805658142) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855654) (lf 792710509358055432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315693637) (lf 936856480001851448) (lf 7315693637) (lf 7315693637)) (lf 3506491)) (node (node (lf 1269899) (lf 7822203208151649861676) (lf 1269899) (lf 1269899)) (node (lf 11953940565910645915652) (lf 8559964868217642598414) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980484325) (lf 3506557)) (node (node (lf 57727112241189) (lf 900819987475267638) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832672909) (lf 8560027923010472411158) (lf 14832672909) (lf 14832672909)) (lf 139104664330421) (lf 810742501865848876))) (node (node (node (lf 4764852231) (lf 963864884028997648) (lf 4764852231) (lf 4764852231)) (node (lf 1071952929991475342) (lf 96768164585510) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1007711) (lf 7674728331454972461094) (lf 1007711) (lf 1007711)) (lf 3277077)) (node (node (lf 1224988445433233416) (lf 98962489376798) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1405154423445291048) (lf 1098975075229401096) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 7449944167) (lf 891820484265033796) (lf 7449944167) (lf 7449944167)) (lf 3457353)) (node (node (lf 1351843) (lf 7822320301741961707564) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 8560036925811680657422) (lf 13490512007) (lf 13490512007)) (lf 16040943791) (lf 109964249595920)) (node (node (lf 128104447385737) (lf 9298122900026426048596) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 8560181045397803286550) (lf 1712209) (lf 1712209)) (lf 16577650871) (lf 963865983540641827)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964249792584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 698136016963354636) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610133) (lf 882795691481956388) (lf 64327403610133) (lf 64327403610133)) (lf 114852565098911132447113276)) (node (node (lf 9740061023700435124228) (lf 100062001020944) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308920467) (lf 107762541953080) (lf 16308920467) (lf 16308920467)) (node (lf 12986944728738600517712) (lf 130853695766584) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309861)) (node (node (lf 12147925125) (lf 138546787385374) (lf 12147925125) (lf 12147925125)) (node (lf 499757) (lf 6051207673089068548108) (lf 499757) (lf 499757)) (node (lf 7584161865) (lf 140750776631366) (lf 7584161865) (lf 7584161865)) (lf 3309923)) (node (node (lf 8412526040113757855906) (lf 7822239238048180518958) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 9002902898769591320590) (lf 57729259970569) (lf 57729259970569)) (lf 132507057856689) (lf 100059182293022))) (node (node (node (lf 872488965) (lf 138546787385411) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 140747891392526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65426915254343) (lf 8560181053094384680996) (lf 65426915254343) (lf 65426915254343)) (lf 3195139)) (node (node (lf 765696608578928779) (lf 1135039055815114768) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1098981675319574692) (lf 114359611883600) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1892547) (lf 1098992670099800144) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 12282159239) (lf 7896107275837910876200) (lf 12282159239) (lf 12282159239)) (node (lf 17181409456) (lf 882782498684698636) (lf 17181409456) (lf 17181409456)) (lf 130857723322538) (lf 3375481)) (node (node (lf 127005875314855) (lf 1135002771931267118) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035209) (lf 96766955814932) (lf 128107132035209) (lf 128107132035209)) (lf 8389566579) (lf 783718705078321192))) (node (node (node (lf 13221601413) (lf 819747494782369808) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510375) (lf 1044920335768289302) (lf 97318524510375) (lf 97318524510375)) (node (lf 53332287348809) (lf 96768163774502) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 25840603766799) (lf 94564442800158) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730988573316399126) (lf 792716006916276232) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6778560549) (lf 1107994367903711288) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 156136825651220) (lf 9297942734051098345516) (lf 156136825651220) (lf 156136825651220)) (node (lf 125908377215173) (lf 738668407972724750) (lf 125908377215173) (lf 125908377215173)) (lf 9298240007368016167084) (lf 4496539664)) (node (node (lf 31338833158153) (lf 1135007169977778230) (lf 31338833158153) (lf 31338833158153)) (node (lf 129756332327052) (lf 7305658333195195957270) (lf 129756332327052) (lf 129756332327052)) (lf 1135041812513849524) (lf 963864884028997667))) (node (node (node (lf 9597689991) (lf 819750793317302288) (lf 9597689991) (lf 9597689991)) (node (lf 11879702697) (lf 91269867700262) (lf 11879702697) (lf 11879702697)) (node (lf 1728667) (lf 1153030367398641702) (lf 1728667) (lf 1728667)) (lf 3211543)) (node (node (lf 1543675923) (lf 100062001020958) (lf 1543675923) (lf 1543675923)) (node (lf 1007677) (lf 882780299661443080) (lf 1007677) (lf 1007677)) (node (lf 7449927719) (lf 936856480538820676) (lf 7449927719) (lf 7449927719)) (lf 3539285)) (node (node (lf 1351717) (lf 954857685445673004) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 891809492772634638) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 116561319460880)) (node (node (lf 8560081976655523119240) (lf 1080981565830070358) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192721) (lf 792724804888477732) (lf 62128917192721) (lf 62128917192721)) (lf 7986815033) (lf 1135002771931029550)))) (node (node (node (node (lf 1335429) (lf 963886879429279828) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 96766419492876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726246480931749908) (lf 1044925280483213348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153060608667254972)) (node (node (lf 9740205152083120300038) (lf 963880277192015888) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 29140480991253) (lf 127553751547960) (lf 29140480991253) (lf 29140480991253)) (node (lf 1585320401457315920) (lf 891820490170613828) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260711)) (node (node (lf 1237015) (lf 6641611585233067819048) (lf 1237015) (lf 1237015)) (node (lf 1548461) (lf 7674584201973245181964) (lf 1548461) (lf 1548461)) (node (lf 108807456308923179341512744) (lf 9076843033735778336848) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162479)) (node (node (lf 1368103) (lf 9297978763947629002798) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 9076734911060837531662) (lf 57730333745161) (lf 57730333745161)) (lf 141303419314353) (lf 116553870237726))) (node (node (node (lf 1409392645) (lf 94560953024528) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 96767426330644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 8707800041680603316260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293443)) (node (node (lf 1140957189) (lf 900812289282998302) (lf 1140957189) (lf 1140957189)) (node (lf 1098981675319459988) (lf 129752774836312) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1925283) (lf 134152230699096) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 118209782145159) (lf 8855392010868080934952) (lf 118209782145159) (lf 118209782145159)) (node (lf 680003) (lf 792714907807285262) (lf 680003) (lf 680003)) (lf 68727060930661) (lf 3506553)) (node (node (lf 6715398561535624495238) (lf 900818887963639860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044949476249747592) (lf 882786896731209748) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8389566517) (lf 92369916264488))) (node (node (node (lf 7231862348606289805445) (lf 92365419511824) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 90170355810340) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510288981) (lf 1044931881714122790) (lf 6510288981) (lf 6510288981)) (lf 3162383)) (node (node (lf 9961448974183116652550) (lf 819750793317302302) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 100617260679318) (lf 792724803009429512) (lf 100617260679318) (lf 100617260679318)) (node (lf 15638241445) (lf 1107999865461932088) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 1288081172555022350) (lf 7896017206044386557996) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630279) (lf 738668410120208398) (lf 1630279) (lf 1630279)) (lf 13503521126143666995246) (lf 95668450738192)) (node (node (lf 10920940896786378440740) (lf 963880277863219272) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14027382927) (lf 936845489583292438) (lf 14027382927) (lf 14027382927)) (lf 2023543) (lf 107213927219244))) (node (node (node (lf 10134610055) (lf 95663954444304) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833321) (lf 11812429880) (lf 132503030833321) (lf 132503030833321)) (node (lf 8389402717) (lf 9076734924254977064998) (lf 8389402717) (lf 8389402717)) (lf 3440925)) (node (node (lf 14161191059) (lf 963880277192015902) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 7674737322161552801800) (lf 417835) (lf 417835)) (node (lf 16040927463) (lf 1044942872669519940) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 8855401020266358947884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1071953477867782158) (lf 40136939708425) (lf 40136939708425)) (lf 62129722695761) (lf 6442999824)) (node (node (lf 1400875) (lf 129752774959212) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 747687704002871332) (lf 5839167571) (lf 5839167571)) (lf 7852466233) (lf 98962489499700)))) (node (node (node (node (lf 1335431) (lf 1080980466318344259) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 1062934733606715404) (lf 97318390292621) (lf 97318390292621)) (node (lf 134704470204565) (lf 1107975676205924388) (lf 134704470204565) (lf 134704470204565)) (lf 17181884654)) (node (node (lf 11342520453) (lf 116554675683344) (lf 11342520453) (lf 11342520453)) (node (lf 64324987297813) (lf 891820488761327684) (lf 64324987297813) (lf 64324987297813)) (node (lf 843843) (lf 1098986073030033476) (lf 843843) (lf 843843)) (lf 3457321)) (node (node (lf 30238650327047) (lf 7895990182247599030312) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091053) (lf 792724803277864972) (lf 16980091053) (lf 16980091053)) (node (lf 1080992019110461608) (lf 140753863868504) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309935)) (node (node (lf 88858040197222780681601030) (lf 9298059828740921819182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 6125057704176870785044) (lf 128106595147973) (lf 128106595147973)) (lf 16577896691) (lf 10939531294))) (node (node (node (lf 4630683653) (lf 109955994861584) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 1062934734143586324) (lf 61026049810471) (lf 61026049810471)) (node (lf 135254360342726) (lf 1153035864822644772) (lf 135254360342726) (lf 135254360342726)) (lf 3416479)) (node (node (lf 11610988683) (lf 1080956277062172702) (lf 11610988683) (lf 11610988683)) (node (lf 65424767508519) (lf 140753058881640) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876069) (lf 1099008063262589036) (lf 1876069) (lf 1876069)) (lf 3309881)) (node (node (lf 1237129) (lf 1080956277062631464) (lf 1237129) (lf 1237129)) (node (lf 1613893) (lf 675618013189423118) (lf 1613893) (lf 1613893)) (lf 16980484331) (lf 3391869)) (node (node (lf 8486322024707295297670) (lf 9298122882434240004148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611409) (lf 792723704437309462) (lf 15906611409) (lf 15906611409)) (lf 139104664576181) (lf 1135014319756378152))) (node (node (node (lf 2617319431) (lf 810742494416699408) (lf 2617319431) (lf 2617319431)) (node (lf 792729753094504590) (lf 90170356072484) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 761939) (lf 936839987327336486) (lf 761939) (lf 761939)) (lf 3457297)) (node (node (lf 9346855575561) (lf 1135002771930857502) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813353) (lf 936845488643768328) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443547845) (lf 140753058463800) (lf 16443547845) (lf 16443547845)) (lf 3260743)) (node (node (lf 303139) (lf 7822239236948668891180) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1153011674090078222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194287) (lf 100060054863888)) (node (node (lf 128104984289447) (lf 1135017065582428232) (lf 128104984289447) (lf 128104984289447)) (node (lf 13960265870) (lf 891795194289520662) (lf 13960265870) (lf 13960265870)) (lf 16577880247) (lf 810743593928343587))) (node (node (node (lf 13355901063) (lf 954862082686615568) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 114361021718608) (lf 1466419) (lf 1466419)) (node (lf 1024093) (lf 1153049059096592422) (lf 1024093) (lf 1024093)) (lf 3359007)) (node (node (lf 1220629) (lf 963886874261880862) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 1153030365385375752) (lf 1548443) (lf 1548443)) (node (lf 16577847527) (lf 140750642413636) (lf 16577847527) (lf 16577847527)) (lf 3375457)) (node (node (lf 95119098552453) (lf 9298239971626505338924) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745223) (lf 891790796243009550) (lf 57730333745223) (lf 57730333745223)) (lf 132507192107241) (lf 138549404860432)) (node (node (lf 11745468587) (lf 747682759421771784) (lf 11745468587) (lf 11745468587)) (node (lf 16309199059) (lf 96768029556772) (lf 16309199059) (lf 16309199059)) (lf 1693418338057388088) (lf 963877534855512118))))) (node (node (node (node (node (lf 155655) (lf 1135007169977540662) (lf 155655) (lf 155655)) (node (lf 8633859947400709554314) (lf 1044920334828765192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 1098975077108449316) (lf 1744981) (lf 1744981)) (lf 14020088513050675347516)) (node (node (lf 40133315338247) (lf 900819985864507408) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308936883) (lf 134152231018612) (lf 16308936883) (lf 16308936883)) (node (lf 6510338079) (lf 11811881016) (lf 6510338079) (lf 6510338079)) (lf 3522847)) (node (node (lf 10182981059645083369476) (lf 1080981565829988382) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074925) (lf 1153049057083326472) (lf 4094074925) (lf 4094074925)) (node (lf 15503777959) (lf 1044943972181147718) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 99517413499013) (lf 8855247898978539700270) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 7674737325460087685134) (lf 44535120437257) (lf 44535120437257)) (lf 141303419363537) (lf 94568939094046))) (node (node (node (lf 1597587) (lf 1135024762163740739) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 936833944174329870) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002017000365523092) (lf 8560172045895129923620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105585)) (node (node (lf 9814001136676590682123) (lf 1135024762163740688) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 134702859460773) (lf 108862053744710) (lf 134702859460773) (lf 134702859460773)) (node (lf 1876131) (lf 140750777352262) (lf 1876131) (lf 1876131)) (lf 3408175)) (node (node (lf 10256777044238822162438) (lf 810740298346299432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17248526513) (lf 1098975075497836556) (lf 17248526513) (lf 17248526513)) (lf 7449976939) (lf 3424627)) (node (node (lf 96218610196615) (lf 8855401021365870575662) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035269) (lf 738671708655091732) (lf 128107132035269) (lf 128107132035269)) (lf 16309182643) (lf 138546787147806))) (node (node (node (lf 13221568645) (lf 138546786844688) (lf 13221568645) (lf 13221568645)) (node (lf 11142328842320922066958) (lf 85222217941014) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53332287348821) (lf 9076843009546522525732) (lf 53332287348821) (lf 53332287348821)) (lf 3383707)) (node (node (lf 25839664226315) (lf 900814488306286622) (lf 25839664226315) (lf 25839664226315)) (node (lf 93696104730989123407855638) (lf 792711608869699592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693605) (lf 936857579513495608) (lf 7315693605) (lf 7315693605)) (lf 3522875)) (node (node (lf 4093812749) (lf 7895990184446622285868) (lf 4093812749) (lf 4093812749)) (node (lf 14295834821) (lf 1153003977508569102) (lf 14295834821) (lf 14295834821)) (lf 139104127590573) (lf 3539325)) (node (node (lf 31338833174537) (lf 954863183003811894) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906414733) (lf 9076536757075279380502) (lf 15906414733) (lf 15906414733)) (lf 134705544077493) (lf 900814494413422636))) (node (node (node (lf 2617434119) (lf 94564442800144) (lf 2617434119) (lf 2617434119)) (node (lf 97318524526761) (lf 91269867438118) (lf 97318524526761) (lf 97318524526761)) (node (lf 12765696389844770111562) (lf 882796792335859750) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3293461)) (node (node (lf 1225023080250851340) (lf 1080962874132037662) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516157) (lf 140746615619592) (lf 516157) (lf 516157)) (node (lf 7047274567) (lf 8560181070686570725444) (lf 7047274567) (lf 7047274567)) (lf 3293515)) (node (node (lf 1368227) (lf 900814489917128748) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 9076545759876487626766) (lf 15503909063) (lf 15503909063)) (lf 1958119) (lf 116553869975568)) (node (node (lf 128104984289417) (lf 1080980466318442580) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192777) (lf 936831191771381782) (lf 62128917192777) (lf 62128917192777)) (lf 1112522164304265398) (lf 95663954444323)))) (node (node (node (node (lf 1106053) (lf 1080973874818842696) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 698139315498287116) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 891802890870915108) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719085)) (node (node (lf 9740205138888510980100) (lf 1080963973643681808) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 108862053597240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12986944728738600517712) (lf 134152230699064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326245)) (node (node (lf 14295408773) (lf 1135039055815114782) (lf 14295408773) (lf 14295408773)) (node (lf 8389107757) (lf 6125057699778824273932) (lf 8389107757) (lf 8389107757)) (node (lf 7584161833) (lf 9076843028238220197958) (lf 7584161833) (lf 7584161833)) (lf 3342691)) (node (node (lf 8412490009117514285188) (lf 7896026214343152943150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333810761) (lf 9076689875064563744782) (lf 57730333810761) (lf 57730333810761)) (lf 141303419347153) (lf 109962102112286))) (node (node (node (lf 1409359877) (lf 138551552344160) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 698140415546802196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106488855) (lf 9002902910864219226148) (lf 48934106488855) (lf 48934106488855)) (lf 3219847)) (node (node (lf 1155085) (lf 774711497837576222) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574676) (lf 1062963871671484496) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1892515) (lf 1107999869354557520) (lf 1892515) (lf 1892515)) (lf 3522869)) (node (node (lf 14429642887) (lf 900812290893873192) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 891789697939456012) (lf 565315) (lf 565315)) (lf 1941613) (lf 3408249)) (node (node (lf 127004935774343) (lf 9298239972726016966702) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044949476249747652) (lf 891809493175287828) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7852679253) (lf 810740302842593320))) (node (node (node (lf 11074183301) (lf 900812289282998288) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 1062934734277804054) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510288983) (lf 891809494383247398) (lf 6510288983) (lf 6510288983)) (lf 3326217)) (node (node (lf 25840603750411) (lf 1080958476085461022) (lf 25840603750411) (lf 25840603750411)) (node (lf 100617327796375) (lf 792723703497785352) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906709733) (lf 140750776483896) (lf 15906709733) (lf 15906709733)) (lf 3195205)) (node (node (lf 156136825651212) (lf 6715425585324827770924) (lf 156136825651212) (lf 156136825651212)) (node (lf 15369674949) (lf 7231862345302922264590) (lf 15369674949) (lf 15369674949)) (lf 1957999) (lf 92369915805712)) (node (node (lf 57728185999397) (lf 9298239977124063477814) (lf 57728185999397) (lf 57728185999397)) (node (lf 129757137731724) (lf 7674593214670058078230) (lf 129757137731724) (lf 129757137731724)) (lf 1103514964915290292) (lf 94564442800163))) (node (node (node (lf 10134560903) (lf 900815587817930768) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849705) (lf 1044926383417786406) (lf 132503030849705) (lf 132503030849705)) (node (lf 14765670554) (lf 936839987864404006) (lf 14765670554) (lf 14765670554)) (lf 3277079)) (node (node (lf 3422724115) (lf 1080963973643681822) (lf 3422724115) (lf 3422724115)) (node (lf 516147) (lf 8560172030501967134728) (lf 516147) (lf 516147)) (node (lf 7986798663) (lf 8560226106682844512324) (lf 7986798663) (lf 7986798663)) (lf 3359063)) (node (node (lf 29140078370853) (lf 8855392013067104190508) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 936845489046421518) (lf 44535120453701) (lf 44535120453701)) (lf 62129856946281) (lf 117653515821072)) (node (node (lf 1044928033423917192) (lf 1135024762163822678) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712329) (lf 747687701855387684) (lf 1712329) (lf 1712329)) (lf 7986683961) (lf 954870335466537012)))) (node (node (node (node (lf 1597573) (lf 963886881576763476) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856059404) (lf 85221546852364) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400518164) (lf 1062939679261130788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1139544861982818492)) (node (node (lf 9740205152083120300036) (lf 109957605818384) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339638464533) (lf 129752774836280) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585320401323098192) (lf 936856486444400708) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3309863)) (node (node (lf 30238650327059) (lf 6715398561528040243240) (lf 30238650327059) (lf 30238650327059)) (node (lf 2072765) (lf 738667310608580620) (lf 2072765) (lf 2072765)) (node (lf 132506789388457) (lf 1062977062656868440) (lf 132506789388457) (lf 132506789388457)) (lf 3211631)) (node (node (lf 30239724216359) (lf 7896107279136445759534) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 140747018534926) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789224625) (lf 116561319460894))) (node (node (node (lf 2483134469) (lf 95660598870032) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 85222083723284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 8781587017975575740452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 3020038157) (lf 954855485616750622) (lf 3020038157) (lf 3020038157)) (node (lf 1499191) (lf 17181139032) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 135251742343256) (lf 1990851) (lf 1990851)) (lf 3473719)) (node (node (lf 963870385950048390) (lf 9298113868637915480104) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 6051207674188580175886) (lf 1614019) (lf 1614019)) (lf 62129722662957) (lf 3187075)) (node (node (lf 8486322024707362447522) (lf 954862083492184116) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1486246156182241290) (lf 891794095985967124) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 7852433461) (lf 107213658783784))) (node (node (node (lf 1105927) (lf 1080956277062172688) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 882795697320525860) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973385289) (lf 1098975077242667046) (lf 5973385289) (lf 5973385289)) (lf 3244303)) (node (node (lf 11745222795) (lf 963865983540641822) (lf 11745222795) (lf 11745222795)) (node (lf 135252212596902) (lf 1153012773199069192) (lf 135252212596902) (lf 135252212596902)) (node (lf 16443613413) (lf 140751447654456) (lf 16443613413) (lf 16443613413)) (lf 3162439)) (node (node (lf 1288081174635470870) (lf 810742497369554988) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 56630687899719) (lf 8560027918612425900046) (lf 56630687899719) (lf 56630687899719)) (lf 1648379043718676526) (lf 98966985670672)) (node (node (lf 97318121824421) (lf 8855401035659521736776) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040730767) (lf 96767090294806) (lf 16040730767) (lf 16040730767)) (lf 7986896951) (lf 1135001675037114412))) (node (node (node (lf 11208351879) (lf 1080959575597105168) (lf 11208351879) (lf 11208351879)) (node (lf 16174686381) (lf 11812167736) (lf 16174686381) (lf 16174686381)) (node (lf 794717) (lf 1153035864956862502) (lf 794717) (lf 794717)) (lf 3473693)) (node (node (lf 12013723795) (lf 109957605818398) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751533025017898) (lf 891787498916200456) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16577798375) (lf 1062957271447437380) (lf 16577798375) (lf 16577798375)) (lf 3490139)) (node (node (lf 88255274414891845003001860) (lf 9298122878036193493036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852103) (lf 1098975075632054286) (lf 48933703852103) (lf 48933703852103)) (lf 13577312605488510992464) (lf 13087014928)) (node (node (lf 3154485291) (lf 698134917183275016) (lf 3154485291) (lf 3154485291)) (node (lf 7718215763) (lf 8560036937906308562980) (lf 7718215763) (lf 7718215763)) (lf 7047159865) (lf 107214464090164)))) (node (node (node (node (lf 1597575) (lf 1080980471888609364) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 140747891376140) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098999269653364932) (lf 140748494667812) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2097398)) (node (node (lf 13490004101) (lf 1080980466318344208) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337380) (lf 107762542116932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 106994141370981130044981282) (lf 936857585956028486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 47830836371463) (lf 783718700582027304) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309039) (lf 96766418944012) (lf 4228309039) (lf 4228309039)) (lf 8855486620552901755048) (lf 3342703)) (node (node (lf 88859811084653856798556166) (lf 954858784957300782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 792723704303091732) (lf 110514274869385) (lf 110514274869385)) (lf 16443662547) (lf 6442999838))) (node (node (node (lf 4630814725) (lf 116553869934608) (lf 4630814725) (lf 4630814725)) (node (lf 34637770711055) (lf 140747891441684) (lf 34637770711055) (lf 34637770711055)) (node (lf 118211594469526) (lf 1044925280483475492) (lf 118211594469526) (lf 118211594469526)) (lf 3449251)) (node (node (lf 11610988677) (lf 1134999473395925022) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 1071986464089030764) (lf 65424767508503) (lf 65424767508503)) (node (lf 7047258181) (lf 140753327489132) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 1220745) (lf 1134999473396383784) (lf 1220745) (lf 1220745)) (node (lf 11953868501719538221060) (lf 7305586271203111387150) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15906726061) (lf 3416479)) (node (node (lf 1384489) (lf 1080962874132398132) (lf 1384489) (lf 1384489)) (node (lf 14832771213) (lf 738672806019235862) (lf 14832771213) (lf 14832771213)) (lf 134706483601589) (lf 783720896249823267))) (node (node (node (lf 4764803079) (lf 819749693805658128) (lf 4764803079) (lf 4764803079)) (node (lf 1071953480082866342) (lf 1044925283906158628) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 761931) (lf 1044926379994841126) (lf 761931) (lf 761931)) (lf 3522833)) (node (node (lf 44531361898509) (lf 900818886352863262) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655861) (lf 96766150770696) (lf 3825655861) (lf 3825655861)) (node (lf 16443547813) (lf 140753326932024) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 319523) (lf 7896026213243641315372) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 792724803412082702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194287) (lf 109955994902544)) (node (node (lf 128104447402121) (lf 9298239987019668127816) (lf 128104447402121) (lf 128104447402121)) (node (lf 130855843971214) (lf 936831191234314262) (lf 130855843971214) (lf 130855843971214)) (lf 135805995245751) (lf 810743601377476654))) (node (node (node (lf 13356032135) (lf 963869282075574288) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 11812429912) (lf 3691421747) (lf 3691421747)) (node (lf 1810645) (lf 1153055656166457382) (lf 1810645) (lf 1810645)) (lf 3408159)) (node (node (lf 3556941843) (lf 116554675683358) (lf 3556941843) (lf 3556941843)) (node (lf 1466539) (lf 936823495189987336) (lf 1466539) (lf 1466539)) (node (lf 16040911047) (lf 936857580050448454) (lf 16040911047) (lf 16040911047)) (lf 3408225)) (node (node (lf 125905692598437) (lf 7379508373079091216430) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 936826793187803150) (lf 48933166964745) (lf 48933166964745)) (lf 141303419363565) (lf 138546787147792)) (node (node (lf 11611234443) (lf 96767426232328) (lf 11611234443) (lf 11611234443)) (node (lf 14295916691) (lf 891809494249029668) (lf 14295916691) (lf 14295916691)) (lf 1693417238545760312) (lf 100062001020963))))))
set_option maxRecDepth 524288 in
private def p24638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1baa5c7c56b01b60f725c6c04706a51cf627a851c8e6305746af81788c7b1cf431e86ff092118fe31f873097170cbc1a04b878e6e1b5a5c2c46b07952dfe0ae81748c0f18043034b7d8c020c2c3034b67865e12fc1c283408b3f167c2374b61852e130401d8176968707f405580da968317143094b3f88fe0d1c1e54b3d8bca187a2e0c5c10b7612ea59cc1fd04d20982512c4370da31bc4340440d892210340a6468f89061852333c6130c2a167426b84ba8c5f192c316c00d0c5e18b231bccb1191217bc65d42cf859e321c2f68cb6859f17dc2f58c9081ef13540ec851e801313040ba4007800e016c004805f00ae01745e68bd300b22cfc127808717ca2f742fb8be28013001c071805b00ba016402b800917aa2f3c5a0808717d22f7c2fb8be6810b18dc3334009800e016c02e80591672001c02d805900ae0024042808707aa1a3a042c009000e016c02c8057049e2cf40d2868f0b2e0e842914009800e016c02f80591b05001e071805d00be016402b800700122e1c64f8c69049e059c0438d01010a340c28081bd05a6331c2f68d04810b153c1ed4009800e017402f800918da313a005c64702a90026003805f00b200245b6808505a62df45c785ed0bd22e2c5c6859709f607740054085800e017c02c800916da059c5a14009800e017c02b8009010a093c06d8021026e0b4c02b8ccb010f059c27d81dd0371021602f800714f6002402b81d7010a0b3c6c7408594f6015c0eb80f68013001c02f86d102ce001c042808700be015c09c8131175e320c65085f70bea328c6538ca509f6164c26881bb0a3607641d38bff192a0a5c00446d1849e059c0988ccc83af02ac12a80da8017134428e400783ae0ce4071808700ba015c0058007000204e45128b611756317463785ef0bee17d463a8c7118ee31cc21d85030b2a13441b5851d073a078c6328bf308161b425b2c28b06092d8e23f83ce96c3075c02e805900ae0f545b08b630bde17dc5b38b6508760ce41d084f906d52dee14182d6944b075c071805d00b22d7c1ea8c5083af2dec1698a2503ae038c02c8b8516fe2e542f78b90970b141c0b38057049e06e40ee8b8519a2334c2f58cd4970b2e1468885ef1a292e162fb85ed1a252dee51281d70a0e059c071805900ae35bc0dd824f172528960eb80e3144a325c283833900ae32146548d0f195232142fb8caa944b038c0eb8a2505a6321465785ef195128960eb80e3010e04e45d841d78a0e059c02c80571ac60f540eb8a251ade06e40ee833900ae04c41b5839b16f62e142fb8b82944b075c6b1805900ae342c16783d50a0e0ce4098836b073628941928d889a17342c6b141d78a0e0ce402b81d707de0daa0ebcd63015e015c0eb81311add075e1b0813103ad358e02c85070672015c6c38d6306d5361e1b08d8697130cdc0b2805300512d161fd846e854f0a9415383049687017c02c805716fa2e245a18b4503752d0e02f805903ba2d0a07bc13701ee363e1828329194d363619283049b1711fc2374b9397222e4c5bf4d0f873a0dac21d85ef195d198e39c86628e2b1cdc38a4d0b80ae059c283826d03751b4e37d86d296730f5459c4c6d865631b2666c057037a141427d8ccb999a341c66585ef1a1d1a2e39c868a999b342c66485eb1999342e2fb85ed1a152d1627d8b438bee2e2a59ec1670a0e06ec0ee868f968a2cf42fb8b428c7718ec34746698c7619a25c9c1dd0bee2e4a0ebc139067a017402c808300ae0ce41ea81d716c22d8c2fb8b6509f20dac21d85ef16cd075e19c8167049a141c0dd836b03ae04ac02a8029015b05140564d89849a0c125d8c05d00be015c00580070002327c6288bb1190a32a40b38507081606ec2fb8cab03b23004368c4cd052e1b441a14d8780ba016402b833907aa2d7c5b58b710a0e0dac21d85ef16f1358e1ea83a116d62dc42fb8b728cfb358c33e4b419682093c5e74d8187aa36026c2c3291ae135e66bc867c8c8f19f432386fd0925360e5e983d5167536061e982609aff06f428085050c4535f628281ba9af7059c0de4d798e921bf2085c10b021e00a26bbc4b10b9535d623f84209ae735942494d718ad618826b7c1670a0e06f26b6c4bf098a15ea368c1070da2199638d86648d5f16742e446458c8a1aba6b5c7390d9d35a628381ba8ddf1d243774d678ce61bfa350c73f0d41359669186fe9ac71d2439d46f18c7e1bc26b0c26d065900260058009000213341a081771abf1b4c37d868c9abb0c546a34d5b8d5a1ccc33a4d598b6a0c2c3044d578d5a1ccc3a04d5583fa097a6a9c4f70a3535460fe854902fe08ba292c4d10b9612ac28d45238a4612842924d4f845a0c140b6827d053d353632187448e4702bc2978d468c8319043914d33861a34ca6a5cd231a830c246a04d4982d205ac1824d4783fa08ca6a2c2fb04bd350e28785789a5718046954d418c0211f42da86089a7f190432e80e68ce71cfc3394d3d82f60c641164d3b867611ba3b0c7650ec200a269cc44b07ea104a69bc0fd0b56108a69ac539042d34ce23e85390c1534c61418d2f83fa0c641824d2d88fa0532695c47d0c1134a626e83529a4f1a24692c7370d211aa639286a88d4b1d2435240f381e600a2691c73f0e7934863a4867c8d0b1c1c3424d1f863208ba321c6430cf1125e339873f0cb5125624b845b0929) (q (ReplayFast.packedGroup 6 0xd661418313055506ee19881bf03be2fcc0af84f3057606ec0d042d1827a2f020ddc6990d921b841ae842f1861016e01e840b01da0d0c09386cd000b1cdc33540039866000c60880050376016c0e3835a80b70d640dd800500b62f0421d8c3b05a2024c32686fb0d2e02541ad443b85a213e419c849b093210ec1b5839d1846132461c859d0bce0adc1698bf300ba1b3a02dc1bb000a0b4402d80930c9a1bec34b865706b72fcc60084f9097a07746e48dc706b5195e24d849908370aec0d0435b883630d2002c00506b6195a20dc4c518450d6e61480051802017c20d400598523004608871d037612f439c8005005e2e94618835b17e631a46ce435b89f60d6a39cc05f01261ce43278bf30d921b846e7471d83ba360a1e2cda70dbe02560af809485a30f1468541bb85a206ec32b44ef89a61472126c0ed024d06ee1688c01186206ec61d85ef182106ee27d8167037e06e412681bb14b60c946e2441b9b4a30dc27d8167037e06e411c8083185236c46e784eb0e3a30d2168c2d106b3017402c8d9517e50b461688c3b08362fcc2778d0b06b113be20d8bf309de30a41688c3b078a0d6665b84f102be0d62367ccb70341106e2778c291b2e2c5436783c58672296c0158033005e308c5d284d3073a0d4c1e2841a8d9f13bc3678c289b83021c6004d9987fe11ba6cbc0dd1b2b30040438b528d9f300404981dd1b8e308c1a0c32f0682192a043c24f010d13be27786cf0066365c6854d89895a12bc01444ef80be0b4461d8c3509de2fcc6818bc11b2a30d402f84ef0dae2fca681c3310586340c32886df9b321b7a367c2d11876017c3678d8889df0b4461d84ef00be0d5404184fb1802021c0ee8da50472373c61b871d8dbe149c37d871d0aaa15b46dcc51d0a46134c1d84d8989de2f92168c2d117e636246148db9067213dc52d80331a16308c1ce836b08720f142374db9982230c402e8db9012536a62698dc09b4310e42374d8985a2360e5f9805d186236a4608805d012600146348d95178131a602e82bb085e049c337871b1b051ce602e86d797ce1b3e6d086d685a313dc52d81671ba230a46188d91037206ec6e382d105a6308c5e0832f0066016c049864b0e721b3c6348d93068630e42038c0109a216742e4831b1b1137460b384f700be36440dd82b705a62f046e98093000a30c421781270cde1c6c36e8dd09ba7017c32786c90dc237466008dcf9b4a30dc6e6c4eb17c9372e02f8da69b9307742c6851c9b8b0b44182435983420af460840039866000c1ac4db3873a147a385c7390e16127a6d8c4cf037e36ca62ec1670375000e00184f9037e30c46e38c23006636c45f9805d18ba14742688dc5187136c60018c3109f236c26e3c4f9073a134c2904db182ce06fc0dc8c01049e2d4c02c8db109a613446118c39006637166c98dc3975e023a6d8cdb11879317604b8c008caf2fcc0e38c108007000c608435b8a3a025e2ca8c3c800730a402f8331037e071c5f98c0102ce13ec0dc8da5049e08e461b8b5309d60d6c36b86db0e6e1cac324865701aa000c047409589e23172000c0950002025a6e0c39d0a3536ce28e858918790d6661983591b662fcc6088c3100ba02546dcc64b0e721b3c32686fb0d2e01742f78c3d187636fc15b82bb1b7210ec5e04dbf82be06842768619186d36ce6d98c109b7b19cc33f4dbb840a0c126dcc4f906720dac2f3839d0b3a308c6da8c38975f2ebc3674db78522044a6dac0331b2531a601983431b26101c61c84d118d136ce61885f5187a30e42688db118010d661ac8c329b6313ec0ee85950a3919460af84f30341029e32880a69b5f13bc5d54bd582be0aec5ea80949b5b0cc40af84f303420d7415b8dab8856179a1accc2906b22fcc02f80951b53193c36486e117cd0d66614805f1862025432786c90dc2369c61d84fb02ce0d645e082d31b2206ea6d3c33109de10b41ae4359866210bc1ac4da584a2021a6d1cd8f0125368639b86490125367e61885f71821367609c8bc0844f089c10e83049b3735ac36c4d998df61a5a1a0c7390d9e0d026cbc3c7184536560178139174912c62a684b10b91364e19784c908120d0a6c8c1dd1801363e32786c90dc22f926c3c33106b1360e19886dd06b12e3619c839f171935a61fd84409ac7167426e84ba9a5304fc5d24d1588160d0a689c3371a51343e02d8127000a024a665c2c31995342e018802d16290496198835d024a341615a86dc9a0713bc219835c99ab1bec3264cd18a0601cc1b54b6182ba2d82666c5c9050e1732665c15f195d1a4e3498cc78e56195a65bcbd3012532be274806703411a5634a82b58e3619ba158c2b505f20ac2653c3610879186e03f8d688ba7156c30d418b82ca012c0c545cd8ba6128c2e64ca58e861a8e39286a298ef07dc1244c7589c2064a20dc41b08dd31ce05480c098e316742e54c6f897200a20bac15d006e083c0ba4c6d8152036a634c59d0b9d1b1e0b381bd8a0a06f235ac2f70d961b1a31bc7330d690b3e167863698cb05a40ff80289757017c5d54c5d857a06825f4c01d09752f9e2798be586620d6a5efc28306092f760b3850109752f560d08bd39a4a19225e7c2fd08dd2f360368b4297632ec444285b310f92ec62da85b711412ebe39c864a97570cc41ad8b9581222e4e36b87370c912e463a086eb8e66) (ReplayFast.packedGroup 6 0xc1ef8c231616065403880650662028c614875f112a2f242178c3f162e2e9c27380a501da00d438c8be4961704fc58580df17752c2e5868b19161e2c2c5898b170d2b072415d842f0d292eee44a8c33177610bc5fa4c3380ca296c3708699179210bc609841b187d2f265e1842d179218645e34c23985a30ac2fb8c0e982302943164c0189b20f3a5eacc13187e07245fa441d883a344a27fc07309fe0f822f5cbd5183a17ac60a4a5980e61c92271ca5900e6026402384e309a60d4c23f83df09ea147c2be83ce97e72ffc1bb8c0294b3138c39283dc89c7000c27180730e51138e02384e301451d7652c846e8d2f0ad400644e380062fcc00187291822000c3ae813d06d62c5427186968ebb037c611469783b606fc09f875d0d2e03b45e1838f17891a5e16d8c010eba308c05280350d2d1d765d4838f174d1a5e031875d0d2e2efc1618c1c8ebb018c34b82bb057a2f1a34bc15f0eba068431a86969863037c5884c2981be2c440ed8b0e984f0e3c1c18c2698472c641c78b168a2b12fc28a44ff89fe0daa608cb55071e2d5a600cbf5071e2fda5f9cc03071e301236fca5b0dbe19425f3c40b053626ca5eac5ef0bee311a5e0cd230ded1a4e06a8693033d1ca63948c2b06f230fa5d2c6e116c31a640cf4749980a07245f6425184a21cfe28081b88e6f1cdc615836f18491cde1c1837718411cce332800c8e530e3c1bb8c2c8e4f141c1b5472589f20daa387c06b1b59103623b840c824b01a409241bb80d606ea386c1671afd1c1e1878d34812f13d404b4705866e358a37dc06b1a0500260ae80088c1b1804306417382ba05ca0bcc15d02f105c60ae817082ef05740bb433f865e0cfa1a2c32f068906760af819c86bb0cc41ae419f82be067a37cc2671aa11bde3008d328d9718046ac46098c0218221afc33106bd182e300860a8d8b0e2436246878d961a1a33dc6cb0cf5197e365865e8d871c1c36146c98e0e1c1231cc6c90c71193e364864e876f1bec1db46358df618d2372c7250dc91a76392869c8cbb1c9432e46f58e661bd2371c7330dc51ab639986ac8d371ccc34d46c18e7e1b02319c73f0c65029e39f80a68dcf1d2437346b18e921ac2315c7370c55166e394859a8deb1c9c2cd449f8e1e127a379c70d093d119e37c84668dcf1bcc23346c38dee119a360c6f508cd0ede37383b685ef1b0c17b46338d820bda006c633001918c6318800c8c5718ac00646358c6a003231cc639001912c630784d709612d4e0328dcc8ca301ac3284b1586723342568c37f1b95131e0b28c7482eb131c0ba4a5b80d62f9a39cc1cf16c103de27d80f683af01dc0eb40fb828603ea103c169040d06e60b381b8836f059c0db419382ca064a0c8c165032106360b2818c831f05940c741b582ce06d21b5c33906d50a3e0b5828e8e570c4469542d380f60b4a043c077010d1c7e03f8d6e8e3b0bfc16b42378cc6041a118c23105f608da34ac06702be093434a8cae8d7f0e2435f46c5807a1afa33cc67905ee1c1c36246998d921a6220dc1c908351c6e27e852909750b4e0b382d31af91c6631686d88dd308e406a46d78dfe1b3e39f86e88d7f0cbc25f8d1488530cc421440f581ea11ba1a1c32f068506860af81a08837057c274841a8cdf037404841bd80f6059c16981bc8007367c0014555805e024a24cc0d7005110a6217835c884715ac31141a388fe108a04bc1e70aa9000e6088c310932068c61984f900060db404b84d10852148204bc66f15a230cc0d1800318620e2c6118dc70d22025c0f4466f834630cc03f866f1b4a3002337c3e11866068c03f8dc08347068c60845558b0a147a0d1cc290aaa19bc568807117e613cc0af806d16a601bc5e08057066230cc15d86bf09ea13dc61b8c3b048210cc0d146bf8aaa19bc568807117e601bc5e082bb185213cc0af806d16a6015c198800306da30cc6188371085e308c60084d303ce147c2c28c370482068a337cc2900060dfc61845559852000c1b68c3318620dfc1b88ad11846011c60081e70145068e2aa81a28cab1cdc32a464d8e561c622aac6990d921b841af44f18aaa1a64364871e85a31d2435f82f6800730cc00182d100fe01e45a9807315a201f402b800f00322fcc60881c717820aec600866f09e213b461d8c370b0a1a4461180330126193437d86971b7e30f2348c4f91b5119be0e382bb1802057c27c8bd5034203743488b150e6e192404980331846134c6e3839d0a3609d406042d180060b44619466b81da1656205803d020d126e24d8dcc85a330a4168807117e613cc608806f17820aec19880570b2906ee21781ba85a32b44614805705a201ec5f981391822071c5d2802f0dad0b465688c111852015c5e082d1186210bc0dd866b17e506ee19881ba8cd713ec03b8db9180216141ef44c986360aaa0ddc1c703750b465e08c110662015c0df8c31085e36445f981bb89e6132415d8650800730cc0018ad1037613e41d28c3108521484268866a8377000c5688c33185206ec168466b982212662fa8c38837730440dd8c31093230020ddc0690375186e0b3861a8853079c6004425884a11a421443c580d60f1232bc31504591656618842f06ba1b7438d866f024e03b46944353866e0d4a264c6df06b9126e06a8cc70db512662fa85ef187a30e461d843b8b2a13441adc4f70a39))) (q (ReplayFast.packedGroup 6 0x84a0c6c4db0319342e34286aa82a335340a84d0582de084c17a829e9a070bec17c81a504be186416b4cd184fe0b7c14f4cc783ee085a65bc5b9181d32be0d3802898eb0fd422584368dd71bac2094c69822a10da623c1b105a918d631a86f298871d1c5fc4c41861616e430446ed82f60aaa26cc283055d0d4e26c83528c8b0a8432286ec987b09fc607c30b181e18220adc321091204842ec815b058e30ee31b8680987314040db4c3787fe03ea61ac67b0dd930ce26d8190985f143c2bd4c2d862211f4297860a985305ec1564c2787f610fa611c5ab055d30860cb82c4983b01dc0144c1b84961aa435b4c198e8a1b242464c1784fe065c17b86a90489304e057816d0459303e6ab82a0981b0bfc1174bff88f216cc3044bf98b661caa5fbc27f05a12fd627d81b697e71b2c4ac4bf189be06325f3c59f0b952f560d2825c97a719743414b9380ba0dfc279809317260d725e4c045031d2f1e2698db2856b134415a40f380ea03ca2f5c0770bd5001e00380928c9b1a9c12442b589ea160428e42a7805e15545d786be847f004405582a7032108ee03b82b48343130401884e900b2192c324868b1a4a00240bb864d034209fc183823b047e0b4434f8216978b0f4c1e74bc3805e0e2c52c4ba789c22e9a5dfc5a1051d2ef666a808c8553013c26f82a903212eee0168baa8a5714ac1034ba9849e09ea337c02d00b219ba003c00700012e9e02983529747133452c441d80a21072265c29909952e86268851a96a313b401680dd16a1132e2658176973f0dd45f24b9d8c9e024a5aec4cd17152d5e2758b5696b7165c5acc3a70a3d2d5e01680e317552d5608882ae8aeb15d43244b5389da01740708b51848202445e9819e8a0f141c0dc4b4d969a2f925a7c05916a62d365c9808e969318ac59bc65301752cce5f28d9b171500f601e829702ed2c6e03382bb03412c6626f8190962f0a0c16c4b158632351a589c12b01f52c3e26a818e961b00fc2668a59052e1b5431d817694b3102c1a149c38aea1a224cbc4f513851cfe27081908e6f165c28f472989c2063a34bc0ed0d2e049a38cc0ed014a00d4198871900d119ae01e832f01da1ccc335471580e61c461d280a28dbb011c1d580a28db7088c060464d89d2072c0cf45eb84b610a62808d7a856b096c39f406980d210a202dc05b0bd60ad22f8c4910d821bfa15ac2b506aa0f7227fc2830555138e28281b8856b138c5ff84e318060ad42f8850700b60e7c27184ff1809155e10284ba89ff0ad4038813f037208e4001856b0bee30646068ba109ca15cc2ab86c489c70ad403881db07bf09441f042b5856a2d2c02d813d056a000c09f85eb06da18c42718bbd07be2fb2271cbed06da018c27184ff180910ee27a84cf0afa147215ac5f1056a2d345aa85f70bea17bc5ab8b5916b610ec5ae42b5856a016c2f5c3a507b90496279833100c6057c076803d0c5a031409242b580b6000c1b6813d027e1ca438a8a5b0db61b7432682b50bd62f546098a59178517ae03185eb0e6e2f143888c148e6f13cc2fb8c1f0c32306412087368e532fdc3948bf48e2b04f41b68063132e138e5ea8c13187e2f0c2718714932f04fc27f832b189113fe2f580630bee13a46078ba1183e0e7c30c8c0d09fe3064362850f0482155a271c2bb09c51c56615839f1849155e36687150aad1cde2b985568e5317dc5f7433f9ad600f4205833e8e232ea421789968837019c20d46df8dce19c22f8c0a100b517b608c862c8aeb2e1c52d44ff982a13a46098c0d17421cdc36285030d9a17c46928c1b0342167415b85e689c717b462184e90342349462287110a2a18642b98c4087bf29645fe40d589c6035202dc4ff0e52016c020813d0aea0f7c59b8b5516a210bc034813f16661d245a68b49057613cc1268d0506b90f7e2ba84ff0e52016c020813d027e1d2436f83df177a300c032842f1b0e1b7415a8bfd17da2e7c4cbc2bb04990f7e27f857503ce0f7c2c285228dbf2ffc36f809707bd1b7e6078ba31856134c2688c21084a0ac45f38c2e8aeb15d4038805b0082028c0ed8695980630142fb8bfc8aeb13fc394805b027a04fc2ba8b3716662d345ab8b4916aa1a545a8457580060f7c36f8bbf181e2e8460a8c1317de296c279842f01da1b6444a81251ad603343628997181a157c1e389d70aea305a36fcb0d0dbe2fdc2fb8bf48dbf018415d86df17aa07246168ba914b610bc36e82b504991b7e15d86df185a17dc6154b0d978617dc5e24a5985761b7a39bc5eb18251ca600187290e6d270e2c0851a8e5313fc394474983be01c4051472980061ca426983df012e2fca318c74917f9138e663863080b7138c09e80030e6e016c5a78b3716aa270c5a8842f027e2ccc20589d108fe0f2a02dca5900b60f72218c1db00e2094202dc00309c61cdc09e8073162a1c9c09f82db161e016c61f8c430bda304a02dc0610862016c06f8b130bda2c6a218cc4717ee0b0c586405b886230345d08c1d17de0cbc25f82c300b510c658b8bf1173a2fe419784bf057e016e218805a962f0aec4434b0f978a2efc2f68bc68e6f1cdc0398725184e30941c28c3e89c7138c5aa8b0f14b22d5a587c5f71699270e59b8073162a1c9c5ad8b49058610c416d89c289c7138c52cca5907b92c3621889c29617077c28f44e3827e13fc2718047027a) (q (ReplayFast.packedGroup 6 0x29841f2825300da282403b8a7103862aac1f28a8304a601b450486db14c200c403a8a4f17272e4c55a4253828a036c12983da84d71a4c50e804d066e0f945418ddd0db629840a1814500f2036c014833f04a6093c1358267157e29c45e38ab9038a15cc3dc4ddd88d60514060804d07911b6e3498a1d0096051436d8a829bb7074c0004a9f849e01dc1288a9e893b12745044b95828605145ca469387ca11ac05783ce893b0e4455a419d848213b434940d382be1954692819f033a034c24e81170c55376653881cb1571375e0278dc6953f27e41ed4a2788fa2866188860a94070e341ca8a9e93f301fc28349f793f227dc06e80df140527de4fb80e1143127e64fc8a0d01c6289a6eac07307b91cce39981069ba7133c28f4b93885e2e4a0ddc007060611b450981bb144203744ff806f00e201cc522825d14f629fc21f842f1b9f2994522830114ea0b5415d88eb019a263a0ddc06d00f201dc03a89ff14f629945228a7f06fe06ec53a4c6f9b9e31bc1b98389154d373e54e8aa106fa2a7a637cc6f1551369e25284a70051362619c846b08da04fc09e8421146e10fc5238a8d151e2a4c2058d77885e205a637c37115652ef60a18145066e011c014455f8abe097a5cac165008a00a25acc303028a036c1ec825e955b076428e480b9aee15323e4cd27033d1ec602f8b9515a11c46325808c8997176c30f4007800e2a0453f85f714e91306217880a893729e41dc8a7c885b0d44210439d897e130453c805314a50d2e0a18145096e31ba003c14308d60514003834b00520cdc1e58a13028a050c003834b00520cdc53c8039067229ec19f8583099e0c0c17e858b14fe0dc41ce822d14a613345c586d50c9e10b44ff83c514e910b60a18145075a1f2405b8760878b017c0e68092873b0ce453d833714f229fc1b88039096e146c1d689ff00be14740df81d914ea29941ae83c50c922a246928b870e1d0d760e38092869729fc509816514a600dc0b38007067e160c1a581bf085a0db424d8a7d170a0e741d58a7b13fe017c1ae80e30c92024224dc36d02ca294c1d383a114f229ec266835d0d9a2e2a216c4cf155a146a1a5c007069627fc216871114f510b6003833f0b06133c216836d06ee147c2c58a7c885b0d2c4ff816514a6059c532842d038229d2216c46b0f620eac1d683ca86bb059c532806b09e6059452981431a4a2e1c034835d148a10ac09b82b714ea0704328434b94260594529816714ca0bf4181822d03861eac05b874e867f050c0a28d88800f160c509834b000e06fc19f8b5913fe29e453f838b0b16133c21683ef0a3d10b618184f509f613e45428a6504be29ec02e84cb0f862884052824109350cfe2c1834b000e06fc53f8a79008628d4235846d081610845c284cf08da162c1d6851f09f213dc53d8a89087a0dc421689d0800f0d2c53c802b14fe001c4ff80450086294c51a84cd08160d1436a863b007a29d2003c33f09ea160c2678015002e14a425d8a7f069629e40158a1307162e141e98a7b000e2c2e02f838b0c9619246b58b871b6a369c543859d15110cfe1a58a7914fe2c2c4ff838b0056284c19f804f14a613341a08006867f0d2c53c8a7f161627fc1c5802b142628d4003833f0c952c2e53f834b14f2160c2678a1306060bf4235846d008a010c1168a350842102c5ac858b075a2ef427d8b0a977b2a141818a6504be1f0c5108241128a02dc4384b59970a0d2e2c18a1300a6011c52989ff1ba20d2a265c14501ba2d621a5c04713fe00ac53f834b099613ec27c84f714ca29ec544842d1725132e02389ff00a6294c1dc8a7f005629f407183910002192c3458a8b0b122e8454384cb14e92ab62c48a8a8b07160c5418a131b9e29e402389ff00a6294c015830314fe2ab41bf8391072a29ec53e8a8107aa13e46c08a2100b203745de81bf038606e45324aad808e27fc0298a530056374455681749ba3073453a4dcf88d60cf41e84dcd871629fa6e5c371156937261ea8a2a977b05d45de868c955b1a3466a8006954b2ab45528391154d2ab61bd837f155936462438d9089e313c40cf45839b92160a5e2c33907c51f0e0a280da8b07160c17e83030466050c23581451506284c5428a53041e0f4419b802902ce097c53287c304822d6606d8a208b070bf41818233028611ac0a28a8314263724529820f079e0f4419b802902ce29942c181bf178a05d453d868909e601ac692819f0f0e0f5c51080cd0ea5160e0b38a65095e129c3d581c51502160c5ac4dc9828611ac0a28b8907a1371e0a18145031e05942528028978b11ac5e2439d873e0e740f647c3828605143e187c100512d06240831b168137060d281f09b7f027c04e884e9b73115444f4db386760ce421f4db182d2059c12e4dad868e0f226d4c20304c1367e2de85c30975367623b8d869b3711dc6c38d670921365e23b8d871b2b359c249465f8cbe1c226c8c159043335e4248421584320bac10a4d87861a02dc0a74d83999a0aaa0c9c4df032535fe2b582629afb04ac2204d6f834a0b6a695c5e51a55358e0d2871d04bd35666918bf89a0b16d418785390c0e1d043a186ad0d4634120dbc505036d355e23a86ca9aa3100c07d4c1582de0b8c2878c149a6b0c5c30a4d3380ee06d2375c6eb0e8134ae09882d89a53136c0c74c2381fa308a68ac2d10d3e) (ReplayFast.packedGroup 6 0x10bc15d869684d700f455181a1155e09ac06e835187762872135c1dd022a00dc0618083010200f455181a1155e2a0c1358dd909f2165c5e3426b83ba045401b80c30106020453881a1155e0c0c135884907a60992135c1a1155e078e120826a83bb049401e8aa3006e0684557807f00e22aac50483811572134c27d81dd16b62a0a0eec1dd1505049601b835100fe2aac198807b149e01dc51581e31412049401e8aa300ae068455783bb143a00b406e866f014a20f43af884f0c9606ac3168117110d0d460f18a09024a00f4551803703422abc5388351145601e403a83bb1556293c50e802d17250d4653881e31412049401e8aa3006e06845578351149e01f455584f30776287401680dd17550d460618a7103c600dc08a808103c62824092803d154600dc02b81a1155e0eec50e8b5104d70f4c55f41e3824a00dc02b846d00da01c4039806f145629c45558a4f156a10fc279842f00d223d444a86e1019a2d82092c03d154600dc02b81a1155e0494504806d00e201cc0378a2b14e22aac52783bb156a04fc0af84f3143a1c6451e412582ee049455c417783a62a5a092c1bf007a2a8c0d08aaf09a62a0c5ad84fb0db629c201eca83007a00dc2368177141201b4038807300de28ac5388aab149e2ad421f84f3085e01a444a86d9024a067609f8a3c82ef2a5c0bb8a7103422abc0ce81d3039a2ae4530859701ed067601b817714e200cc01e8057012619245c38ab5006e01ec527807f155611b42178069087e139c49681dd157105de019803d006e015c55a8a9702ee071c1ae8a4f0c96192403e8d6b1a4a2e1c5558db5012a17dc5608ac3157213dc2ce870e82ef045401e8ab502ee06541808a9705aa071c15d89290bee078c55c4177807a00dc53081c3099a00cc02b800f02862ad4049864b1ad61a2c1a18a5902ee101c6db8a3c807b00f43498a08807b00dc0398dcb155500de01e803700c711ac1e84037807a28740ce8ab903422abc181814305fa051419b8b89046a00dc0148063156a09ac1e98aab06fa1d8405b87c684d728ac0b38a7106062afc13282410eaa057605b87c080c700f42c18037033a2ae40a281431712298419b802902ce29c40e284e903422abc1ea8aab00d609ac1be8ab4806f00f450e814502862e24530819d15720684557804700a2282451e81d106a2103c55583d51456018c02c80dd014a00dc0ae866f0ec60d52207c19d1572074401e8a1d006e05742c1833109ce0e0402f826b1456029406e866f06ab224c32581010c5909ae0a280db0472093c5f28ba514e1018e1ca8ab4807b067455c81a1155e0eec55180630056010402580491412298451e81d1007a1afc55a403d83422abc1dd8aa30daa18ec01e8a9680c7067455c81a1155e09ac55583d3157e139419c83bb154612fc0a181450182378c01483d5041229c40b28a2b14c2018c120803f038a1f22135c19d1572068455783bb154612fc0a2826b06aa103c06082090446298401f8b5d0daa18ec5bf81bf03a20f7c504440f86aa068455783bb154612fc015804100962e2c5048a610daa017c0e88b9c86ab0684557837307762a8a135c19d1572068455783bb15460dcc0d08aaf07762a8c1aa819d15720c0c17e846d028a09ac504804101822ad409e822f149e10fc2608b9484d712fc27380331716017c3668b87173d06760ce840f141209ac1ef440f83422abc0ce83bb154600cc24e840f14e2017428f864f15560dd42798a5b116a2eac3708699033e08e40668c6d1455193e538851f03422abc1dd8aa306060f541e98a2b157e099412086931231147e0e18a8314c2012c1118dc6881f12740d08aaf033a0eec551830305fa11ac180846d09f606e432783391b02378c2cb804b0092147c5308a3d09a22b041598427053a103c4d9887d01162492327c585150512760ce8a83037e068455783bb154600cc0f18a61152e00f434686d304e6068455783bb154613340a28bc3018100f6266814516fe00f41048a3d009203020cec1a1155e28742c1864f15560f541e98a2b157e029424e8a0901ba01643c781bf03ba0674538478f83422abc27c85830b2e11ac5e383d08d270e2c55a449d8b0609ac24e464f8b0628740a283550b0a29c403584f30d26296c36c86e11ad61a64327878f033e08e406d8a2b0cde282413580a31b7e033445a478f837e1b6c50480a30dba04fc015804515462ad451e8ba314c11b6e0e38a968d271a44504826b0dba372c551469186fe2ad22c2c0871b4a0f8a24ec5970606050c17e846b028a0f445c484d316b608d427a84fb04ca09ea1efc041014509ae18182fd028a07940f38007045e010406041a187ca09ac1ee8693143a1b6c1f2830305fa06841178ddc83430f7c6ef8693143a01340d0839f028a050c19b80730052129c1f2826b07c2025c55c838f15690f7e0a281430d2628746ef804d066e06840398029073e09ac51586db07ca0c0c17e878f1bba1d84051822f019a099c3f041a18d2628746ef804d066e09ac51586db14c227d4504803101c201645418de107be378c538849d01222d4c0d08abf157216143484de3828605140b3807f0051378613583e507b9377e1f2846b07912f0e0248a3d17862ad21efc1bf04d61b6c53083e503862a0c538807f07bd09ae1f2846b1bbe09ac1e447c98f922dfa6efca830db6)))) (q (q (ReplayFast.packedGroup 6 0x16e30c8a8a807b35cc305402b806e00ac01e805b13fd00f601e80679502074c53a403d80b606fc01e8067000e27fc04384f7024a01fc03b80f70afa374c0d0c3ef07b903de542805b037e00f403389ff000e049403f8a7b03420db407b858b15490686275805b037e00f403389ff142600b4003805703762d32043c08700b606fc01e806713fe001c03d8124810f021c02d89ff09f6049653281c714e9021e180846d007a06fc0338007001e2c3c267801f00b6059428e853b097616a4154814080cf012c033403d80b627fc6e88a52805700dc0158125007a016c0ce403d837e00f4043804b0b1a2e140bcc3ef0a4504960df84cf0b1a023e27d851c810f014c01e402b806e016c0158069810e01a40bc40879402021c503402b80b6025c0df803d044a013c025800f0056014c12881250b222ea40478a01140e17dc502408f80b6025c0df81a103b201640ee8ab314362a841c580a501ba023c5a786491552195437489f883bb016450181d3146e285c5468a930d8a03746e14125812e06fc00782510249025e04b8a0713fa072450041d99532074c55d41a19452074c511419d833a27ec4fe81c11401049654f83e0812f025c092419d833a07340e38a50833b299c0e18a5482f32a540e88a5480d3074c0344125952a072c533409783a6071c5374087839e074c4fd4069940e073452f406789b608ac0c7405b827a04fc0348179037e050c236814500ce025c1d683ab074a10fc0ce816700e200a4092808708da11ac21081bf145e292c524840b148a0bf4180805a824b11b42358421037e0bf41808a39154e2a742058a7b00b7049402d82ab052e1fba043c46d08d610840438a7f00e21612043c145028601c40b38029085e205c2c28a35081629e202dc125010e016a0cec46d087e06fc18082d50342067415d81c103ba078c217809b03b1078e235846d14f604943ae41dd94fe049452e41d9828605143fd87fd00510676236846b0842050c0a28a3314da29ac0ce8a68812f06fc0bc8067099e1d24051806d00e6076404b8a6483b30684236843f06020b5418182bb03b2097453f8a7b144210bc6e7888a83b3133c04bc09707c506860df8a43038229140928a4080cf06843a4806714cd06865498a37148e050c235846d028a0eac1d28421151a10fc547819d881610bc40b8815013600a2033ca4700ce057c5498a3708da028c0368073144610fc547842f09e606741dc83c71522285c1bb8718833b2a4c51b846b08da1084546840b06e227420bcc1bf001e0104003858d013e148a034c19d008a01a40428177952a297c0e08a6e810b02140e781c914a1021652a81c514cd01a60208045008e00ac0df808502f2291c51b8a93001e01040038431153213940238a8d00561afc1c486cd170e00140348a8f0a0e186c0bb824f056e10ac5118061049905e602281cf0bee2972042c2fd06020aac5268a3b152a297c50d80ed052e2a842668a3b08d611b42108ab30b2a102c042887d0d1a02dc0bc419d837e050c17e846b060211b40a2819d14762a5454081250556297c0e0829714de059c0388bbd00522a842108ab308161fba0cec1bf033a068453281c914e906860a1814502ce01c45de8029000e0ce41e083af014506760df8143028a04940ce81cf038a299c0b38071177a3624014419d828611ac2368145148228c452a81c914a2059c0388bbd0052108452b83391b6629742058d770eb905de21885070e4e093c1d183e0824b011401e40d3828605146d3408d8a860302044c06d1ba900f61128d28806f00dc0d08aaf011228241d6803d1571022655a80d315560224551808d14c200fc01b836d024a293c0bb83c5152d05de01b808301a602241d98aab1546023453084cd007e0db417e846b0c9619246b58b871b6a0d0c56880691582101c56184eb09a2167455f85c90c321852092c125011a29840e68a96824b034c555805f01122a8c0468a61099a00fc01b836d027228f452c8baf0aa9034e0448aa3011a298401f803706da068455783a1157207440698093011a298401b80891546133401f836d0681034e0d08aaf00b23722046c089154600dc1b681a1155e00f455c83ad07422824555803300be023406982a9037e0764092809281a706845578037007a2ae41d68a0907422aac02f836d147a034c0df81d90aaa04962ba8a7081a700f455c81a1155e2ad4046808908da11ac21084d505fa2a5c2f78ac309ee167428e85c90b261852046cab5158217d454b403d807a2ad2044c1a1155e0d440d08aaf006e0ea450483a7157205dc0d08aaf006e0ea4504802d07362aac02f83a71572139c1b68da2807b17dc54b4037806e049401e8a2b00f201b4044403d824a00dc01e8a4f00de01f4044ca090d222aaa01ec03d15460684557808d011228240168350811302341aa8125007a2a8c0d08aaf01120eec5048a1d006a0672046c125007a2a8c01b81a1155e09ac04683bb143a06ec06e8a0900e6079c5558ab506fa2ae2046c26b006e02640d08aaf007a2a8c1dd8a1d014a09ac0df811501860774538803700ae2824040808d0c92078c069408d806e015c0464355806e01cc0ee8aab022a29c4180846d156a10fc54b82d5085e0aec445426b806e09ac504807315560cc40ee8a7102be00f4551805703422abc1dd8a1d014a04fc55a8a97147a) (q (ReplayFast.packedGroup 6 0x1a9434682d09367242c38388cc842714e40fb82128dd31ba44d5492d86320c14155818718c924a669f8682924b212439488878a2a25ca424c5151199205628a89488ffb14544b047fb82f607aa3f0c8bb0e5224e23e4c27d05a11f1e19181588933036424c47c182860a1469747b185561e3e2d580fd0ec711f4188872702991d86355868502a51d7e12182f505991d762f282d88e932dac6998c4c8e6705b41554729819a0c8c2c147279a9a1caa38dc6a30ced1c666468c4d047a0b420f1c1e3167d1c4e1d3867e8e1f01ec0dc470d8b920aba37dc2ff04bd1bd615883c308490a8e18c82ff054608b2374c0cd12151b6e23f8d3a8db313b44a445858b0a0bfc1d345858b0a08ca36ac283074d1b4e0fa83048b4725844b985a311991b1617f82fb0606155a35fc2ff05f60ab2027c4a7094a0bfc17d8203055e0ab4027810900511a6615682af009e063a34bc7d10faa12ea349c28500511a4618c8d2f1a920a1c25d468d84860b040a942a7861e11f415385148b2b178c2ca468b87e610da327c25f0c9e0982337c5030bcd168e09081568873188c23785030b4610e42f346558bc617742abcd490aae0c12162c27d05fe0b140ca82648c9f01dc62e464b968631b469e4649850e0c1231dc12102a5128e25184a10bcd0ace26382b28c0701ec38645ed80e206d22cdc2f50489165e2b484ba8b2b177425d459188fe36b22c6c3ef0799162e05f80288b0b02bc1654583891205622bac3ef167d15ce1f783ce8aab0804296454b824214ee24481568a3f0d1c08884248a2b11f46c34507868e1092276c6f709d311f46a68d8689cb11f430544c785fe08d2260c17b03e508fe0a2823e8767120c1d944bf880635f224ec2e31a09126e18c8c28881f180c2cd43d58c061bd21dbc333076d0ea613383a885970c44165408780e6021a1e3c47918810f1619c8de28787014c39443c180a6131a1ddc6210e36187a1d9c3b9179e18521d4c569035235521d3c31108fa19cc691814d18461caa1d2c1a505a90e8e23d8d86874330041e5439d850a0d0a1cdc48508ee12421c9ca2502ad0d960ac8bd301d10d7605280350e650d561388d4506590d4617f82f902f608ba1a1c25f04c202a460e43418632303415642cb88fa053a164c54304650aa60a782a78cf61d1c305426b80ee1b1a0f1c1e307c109462a5868e849f158425d424d8c8e05620f1cc6d00f20f6a0eec55d0c39076615c8242824b01c40ed80a281ef0f0c237409185960bbc164408787460f7a037c2b705760afc5af8b790a0a317202ecb8d00b711fc5a24037828605140ec402d8ad61f8a000c00113fe03dc01b802d06da016c0ee800680b7026c016c03708da016c00381bb00e601bc21f802d150229ec5228a7f00ba10bc44a405d98de0ee453e8379071e2a9a016c05b000e00dc016807300b9016e07b8037078e016c19f807300da021c637808989ea0f8a043c125006d016e01b80f7078e024402d80890146021c19c8de303d5021e01b809118de021a044c0370782022202dc03701ee016c0a280c10a92146a0eec3c7024b024404340f7801e01040034091828a08ac060408794a629e401f8086811b00fc2668b7e80bb01b41f1405b828a023202cc07916b1013603b80da8067007c5f4402d899e15f427a851a800300ac01b800114f601740198a7d005a0244542804d000e016c02c404d806e00b4026800114f601741e38a79010f00ac01b8145018208241158a53099a021a048c037005a00cc53e804d000229ec02e805f005605142758b5717ca284c36c83c7018235ac53c822b16ba294a016c02d024a284a043cb8b1abe2dfa02cca8900b20384510807700ea299437d8a4480b336bc5444033806e000453d805d00b2133c015858b077229e41e08a7f006629ec02f846d000e06ec04887b10c922c2c5448d25170e13dc387851d14ca06ac03d807f887e179a02ec37506f6126a000c037000229fc1c8838b0935000653f807f00f2288419c804d1bc601f45228a6500ba057c01580870376284c000802d014a192c1b48365112a20f43b185ec810f01fc19c804d1bc601e4532805d00b213e401b802b024a0f1c0498a790c9619246b58d251b26021c5438a850afa0d945d0407f867201346f18a6500ba00ac01b8143028a001c0148125078e059453c8a531b9a024c3258d6b16b901360078007009a29e46e6800f000e012451a804b14a6013453c802b14ea2c3453f4059806e01fc02c83c701ed016602c8a8083b30594025802880b3016403f8a7d078200da02cc07f03b2093c0ee804d009200ac53c8a3503c6288402c82a714fd078e015803707b22a1427285730a2a093438941dd80fe093c01b8145018207746af81e2849f01fc092803683b301fc0ec8a7a849b35ac0f1c3c1078e29f45b38a7883bb00ac01b82090456002452941d980be00dc092802b006e05140ec83c101820f1c53e8209045629e45b38a530daa18ec00441d9809a29e41ce84e71665049601983c714f101fe03f8a7b000e015c0dd802b15020e042738bbb09ce0e046c78ddb142d03de540838d14f1021e276819f0482288203fc00700f201fc02b802b006e021c1e983b9150a29e45328a211502284c1c68b50810f001c03c807f00fa00ac5328a211502284c5228a7d005a0e4c5a9866f150a19246928ccb1512) (ReplayFast.packedGroup 6 0x164c64242378cde2dac59d8b5f16e22cd45b682bb01da10bc4e28127092e115c3368035046d031609f813d00d20c64196824f063200c446c89910642286448f87e7052228bc06480c50c4e26ac28782e119122eb46438bd10dba19ac6404a5f86c20682517cb6b00de2cea50cc47d062223640618bcd01b631b40088233014614bc305873b1a42056424483ef134a18741b0835b8c32110a127c13d00d20c64196824f0cde2dac59d8b5f16e201bc313892b038207242f78b4b16e62de40c4835a8cdf287406688ed0cb7065c1708c4c849f00c403480db0022028c18c8bcd18da08b40c482330a5e030c09f8083065a196c06d8145004a008c010892d050e19bc3118567049d19be30c83db0c3a19ba32dc3e501d211f432d8d23143118761b083da836f0aac17f822c808705ec18c8043008229b204bca5f15ad01a61398277012e06dc141861d065628bc16c8505037201dc0388283063201a428e817383121344156406985060c640348173060a1ba410d850f14172c1c66e81cd189101a6034822302e6282c06e8a1e945f09cc04b81b7050601ec0dc831902720aac0c3821b100b0cfc18248018a0a01dc0dc461d832a247c50e88bb06460cac59e8a390d061aa454741b784e6025c61c81b7065618720b9cac91732074c5c0409784ee09cc0b9880106560a0c16a8319027a04e4155818904362a8404b8304900305cc14182d5022a09cc0188319123e287445d83230e26054a0b9c17304ee09cc018832b145e272c287880118fa148c55084d118fe147c2d989c69003143c4c888ed019a0c8c400880506322a4455187291392188430f84fd0ac2176c25d81890a920ac426384d1015e312466e81cd092d2a8e18886010cfe1a0c69183a70c822fe4395827d138e16ac3198507047a27141f58578945f2a7c4d582e10a1e318c66e852315421344670851f0b6628ba550c51d0e7a13dc30e4a9f832e0b846314a9181fa04445178a73862234b433d8c42949f01b4051801101b5270e2a78a4e82e700c41398277117624f4495891f063e28743da87b706320824148832b153e1f840a986210c3e153c2b385610bb612ec25e818902e629cc125805b0d4e35644994173822a0aec5488c1f07ae0f640b98cd71386333a54fc93d0622180433f86830ce6348c1d386411a5a1cac5fc827d01fa16ac49986330a0e148c49783eb0a1a31f411e8578953b0fac54cc50d0af1125e165849701c92a5e4d2805b133d270e1f589c2952b16741dd4a9197020aec5a34a5781fa0502355cc6315ae07345fd4685819a0c84170861f0c4217542a78c1b184100c6417882b0632295c141803115221a140d8858b9a621f040a2858b03751a1648689ad019a01341918195060a07d41218d2b0d5627bc3428728809b05140268a20952729d45b581d706092a4652b828305aa00c44178319027204a409682ab151600dc0dd4a8994ea2a245b54031865600c2545c319060a24b40868c648063243413489ad064609dc0668a5700622cf44f787290d061aa45458195151f092c546c54f0c412a2e49f89f30a1e0a0c417831905ae0b542f18139025204b4155892d0312147455e4a89860a2a1603a8b4294af295c018890d14fa273449f82e106320cb40fe882f0c4e27cc2878a7519122a1432784fb04bd2a1634882b508762a0e0c4834094fb273449f89ad144603343a4c2e10e91295e0188269065624344d680cd1446273449f82e114911d8661c81b70c39192e130825d0a020b360388c5c806309cc018817b059a07a40d280310506126c0bd8273105e0c6416681f309a207a40d58195121a20ac4d68323019a192c51089d1060a16540fa82d9048604543b042cd82f60c64141813f055500c648689cd064229f40bd8273037e20bc415831904120a4431389f3150607a40f9819509f600c40fe87c1045e34f429784cf00021a446978343167209f408680c3084617540a0811502a630ec1664031939a26b438f8d7b14ae033402b807700f62d2c5b68b3b158e0afc090803116f205c430c868916ea2e1c2a9835e94af26b46bd80cd14ad2a0e0bd882f10560c6409f809d01320aac17f82851a7a29fe05e802894fb09cc18c832c94f72c8c56f80dd16e11b1e03886c6885301c42144a798ad60d0a538c52f0af529b669e8a6b85fe0aaa534c27d0555299e0db871f036a298603d844294bf2b4c0e28b069447288c4e64a5d8bca188a52dc6730299296608882b08e671ccc10844c78632131c155427582f609d411846918ad2158c3484a5780ee2daa52ac4830c25294e07e8111029a11ec4f4436386c60ec22d1c9730912168a102c2050a59294628685fe949f17543114a4d8ac214b20d7c567035e188c27b81ee94970d841d84a49970234cc6314a479a420334522c68d08ca0562521c217148314bc3474a3d8cfe1ca251dc5d518d128e63f0891e946f06041554a3583020ac2519c0fd022205340a4847b016e25b2518c5d5084528be4cf8197138d28ae0fd8551049128a62ad8620944b043415545418a821a3a511c93f032e26b250ec91f019a22ea50dc8cd142713b44854a0989da272a503c13d1b81281624c8260873b0bfc1ce4a0388d20f42500c67f02a527fe108816d05611a4e0b5869293fb06cc6aa413b827607a24fdc0af055127d636c89aa93a30804182468d9a42))) (q (q (ReplayFast.packedGroup 6 0x12f61878601064603340fb80b70a2a19c433b868d0d461c1c4e543d580620c4c4bd88cd07aa0a0c6958a0887ab00c44668323019a0c4430089790f9e1f4c2d589610e561cec3a087451a421a94346864302a6056451582f503f234b4165811d01da118c05a863906561f3c3e985ab0c42187c2a785610ace17542ce824b0d2e0f540cd84bd093d024e3178092818b00c440a85ab039a03141898a1b0d8e0a0c6958a0903ee1b6411f89ef061a1ca433f86730d42294c3994a09806225ec4b983a714791b1e01885ab039a286c19180cd0d8e07dc36c89cd13e608fc1868a470cb219c434f80e501ce0e8c108808307ca0fac4f4816d03d227741a3871f07611b1e19180cd037e16ac018829112f61f4c3e789610c020c44395873b0e8a348434686430b46054c0fa81f91a5a0b2c08e80ed015e02d431581bb0d120c1402d8171054a33345fe84d1057e07cc0f586c7181120560628727862609e40ec46d98e4e14520ecc627065906e638d8210836b19fc34186330d520762062c0310b562a5c0e6827b036a031406186d914360c8c53e88010e9206e2400ca0912c11d260cb87488db30c4c14186d902720aaa2f6c1cf18a907364d689491356205423e83110a7201a633d8068818b00c454b827b036a0c4c2d588011436033419185ed05060aac09f8139039a031416c45ed8bda06e449545ed96962dac0e681c10bda2d7a50dca1b121929fe05b8496900326b439388148db30a0c161880105b107365638b6b039a2d2a335c1970d55166626b84d10b3108fe05b897a840f02dc46641b9927e244445d8601061e07dc5458514836b00c426f818f0022003c022804b054a05b418980db036a2a5c13d81bb060a081c25481b905ae08fc33580c4847f1ba453f86d913590316062893e836b137c018818f0022003c06d8045009606d411f8aa384f62a5e3138a28952326b44a48815151f02dc10ac6770d460852545c68d0ce129fe066890d109223341888677016e07dc3518210847f08fc53f891f129202dc58f81c7158929fe11f8a7f032e244450e80b7161129fe49588ed019a19aa337c4f50cdd29b62ec83f5072712241c9492d8ac224b230dc61b07c529961b0843e94af04b46234a2f81ba2b6250cc625065927ee2878a80806300c418c89c58c4a0942497c6210c3e15842ca492d8ace367a2a3c3190b86151c30845418c521502402c7470c111c4e07e82c9862234b211ec2cb015e0b22033c13d0885010e2b582648063010c018806704d208f22c5c13f03e5019e021831904d20cb43138713008620140d981b104d2059c018856b1a62162c59c81bb094a1edc06180af0a3a019c24b48058e26010c13481fd0fff15ac21187198a0a193a389c04304d20f662b58d5486a30f6422142c385060b52160cb4306090aa6188847d055101ee39382ca80d31d1c306404380d200c411e804300d201ea15ecac71612038c5b7407b86320cb4127828300f60b6428281b900ee27e415e4173863205ca15ec61907c5031614185e5018901ee141831900f604e409481b9055612b40c38c651009093e4fc8c391a660f8a037cac7158a037c56e4043863201a4196806f02f607a402181ea847b05ec18c8311047a126c15585ab01fa1cac6a68d2c847b11f418882ff06a234f429789fa8087010c0bd83190132028409f82ab056205ac17f828506a2134469e85890a3612b453f406f80de0a0c16a823d0fd61fa41418319025a04e409482ab030e00a40a2892c847b01bc034823d006108fe56a8b5f01ba2c7211ec28305aa04f416b8319065a04b409c813102520aac1578619018a08f46268c8d04822a2211ec189047a08fc5328b5f151603343d0423f838e2b1c1208ae2847b08fc06d40c58e2628e2037c069006203140378991123e0c6419682e115b2313404581cb038626646448bfd0312093c5b5823d00ea2f4416182bd1921093e07083ef190908f648f82e114ea23640618b4301b60c1411f827d191e056c2d98a9680df0c64196806f047a24ac47680cd049e19ac476892b00ae01d41608c4d15220502160c92b06320cb41608ad503a6073462a8bed0312189c36ec73d0a3a19be27b86228583033440187ff0632071c5488497159a2b2c05780b5016203b4119862d05fe19b41d38a3d024d08f6337823d032e2b546268b5f03a6073403a8c5517da2f2c0c482bf18b20af627b86270a3908f618f88bb047a2dac5af82bb02a62dc433f85f51a461caa11ec31111760c7c300807500f208f453a8c4d17a20b041618121192224e430c87190e76016c5ff8932847b0c44300823d15aa2f2c62782bf18b2186431383db07de24bc291838118a908f618f82bb05720af40a98bdb0cfe1864319823d17b101be18c806f125623b4066824f085e19ae5af8ac7038e2daa217cb4318da08ca127c47d06220c8c066852f0c161cec3a28d210c86054c6968237822a295a037c65b0cde0c6445d806f14ea2dac5a18c6d060a08b413e82a502b6323c49c85b300b624ca037c47d062222ec18f823700de054c33f8b711a4617d4304423788fa0c4445d831f06322d0c06d8c6d028a08b411981890a5e182c39d8d210fc2054c15d805b047e24cc2d98c56818b00c4034808306320cb4148813d027e031402b806d00e6026c11b89991322247c1708513190e320c64483770a46) (ReplayFast.packedGroup 6 0x3342de8732843b087410f820102d207d4113861f0c42159c1eb87050799089e18f8601044e0c2c5468c16844f065c01888e5019a2da203fc6010b5600c44c2899111b20c2c13f847d06421ad44024063865a018c03f823509ae089c3da87b7152a187a113c4d70a5e00c4015830501f316842e5407f8b5600c4057807f124e089c49f407f80c61d84057803100fe282407c834b806227044e68a23121a09fc34240f98ec202bc2d5803101f219ac11389b081f300c409f804101460d2c1828bbf01f2095c2e6434b88da034c1a582570ba128262d58031130a26b4113c30b08fa0b2c33d880480ff006c5df822708da067430f8621027a01cc2ce84fd00fd018e01882231632014c1128013177e018c1824a05815e01a623e831100d20b2a500c233045e02fc58c47cf86760cdc20f46c78096012415540c5963e28bc5b54031818a00c434cc6251ae11a5e0128017018106060c08a248c9f04fc2c5459788fe0f422c5c18f008a0aaa132c61b04c9158e276897289bf072456b42b989aa134415840318062031415ac32b1ae10a961fd8257868e35d2027c619009d06e60b4816704bd06c624c8a3c831f0aac345818e8277126412e80ad195d013e12b82d6806306e414180c506260cb4018861905b20b5c09c81a5059e0ad41574031818a0c4c09d81b9009e00c411f882f10560a0c52181b103ea0c0c10182b9054a1b1a15cc283034a0e9416b81390d161952152c9f3105e0a0c49f850f054a195416b808f059d0a9634584d1021a030459241b18506097c13081b10b15013e0dc82830276031418980310c5e0abc1568139188e0e9416a82d90d32375c0278dc484ab15942cb41b9818a15ac5218697006208fc417882b018a0c4c09d8563037e095431a864f03762c9c0dc87cf1465095601880c514861a5c11f856302760c341898a1b139a0c84417882b09be030c15281f504aa282458e8a15163e0ae415d863314010a9612f81a900ee108c2ce85e70b160c0414282a5093202740f984d100b617222c5c313060a050c0dd8499006e289226fc82f0626098413182ff060606a4211859d0aae137c2c5456393e62734189893f05c2143c58f8c89057a158c268808f021a012c535825e8d2f03142b586968f9f0a1424c458b8d1613442c544a98952153234bc03114860314189880102760c3c30085150db213b433885ab0b66279c51b811103ea0abc211825f06020a1c282805b0bcd193e1898c73141209822b1ca13057904ee01880c50ac604ec189897b05061f543e782ab0d16063c02581bb0caa108a2b1ca43006225844bd80c50626286c3e7864f05620abc1438a35030628142b185690d2d281601880c50626290c50d864f12f625843e78a350c6a0abc14282ff0fa21f545024a3592f2244428782e11912323c29185b30a0e25b2327c03112f6031418987cf12c20c842d5807b0e5602bc39d81bb1a42168c02d856b084616742f085c90d160bfc51a864e94870c4c0ec413b8506069416b83a506260cb43ea86190bba178c12f86c5030604ec3454a3d84c636a40d88028946f0c4c018811114360abc3e4c3210f9128d64b0832112f60c4c3e787d51a9216ac395873b1a42168c311805b0b3a17240c184d10d1607cc17f8285013a2812519c3131b6209841318da905fe0abc07e810d02120444519882f195e24fa519ca33034e00a4539881a946716cc4994a138092012c1584a0985fe080c0608049146d01ee03d897a8a571b6449f40e181c2098215ecc73018200641018da901c309742808c5c815702ac295406f80de0af406e80e1164127fe3398d8693673484352815304860454443c19505a9212626d82ac8ebb0c8c066872902a625cc08a875c902b16cc5bb47338e761822345c2ab09be0aba10bc30f042e3294306407183d607cc0388d7a818b1a2c31280c483731b4c0dc46178906185a062c68b0636031452a471b8e36085a383c19505ad18d60868a348333066c0cc863483730c3415682af02da03f40dc46f1816e07dc10841b983720522345c031152e1ccc18980c514360c8c345830d03ee1b1c3838283148e21244e6468b80622a5c399881514360c8c066832b062603144bd87cf055e09f4180828312c227fc33f86810ce6348c3788bf90e5626cc4b6888708fe12240ad85d9024211bc2fa868a93ff25842d1815300b625b42d98c8f16ee0afc15d8cc113eb09ac62b49b397f224b602d896c902b00c454b873306260314196881503ee1b1c38382831092243406685bc909312f45094815806209ec4bd87cf05620abc0c182870fa718842b085670d2d1f3e07e811114e625b2399c9f513591c1e05b830d006219c434f8a3313fd1b1e05b830d00620ab4157816d037228ca330c31b0a8110de636800f18e50f5623f83c8877714342bd40c5818a0eec21b86610f3a1e841ea46618c4a07dc18980cd0b7a1a7c18680b7148516f619186a5151a092221bc7e90fd60f56312892d0c410eee2e185bd062600c43ea87d10c4a0eec34742078bb20fd42258121086d07363308106818b16ac0188815039a03141ea81f70d8e243410388490e3626ca363c0310b5607340fb80cd064618bc4f9823f061a0e8c6908a470e5227344f78471850634aa1d1c30d0cb219c434f80e70746361c66383e507d627a4238852f1b5a2772317c5ab0db1)) (q (ReplayFast.packedGroup 6 0x61404e80548dd314ac4a488cd0062255c6a58d410cfe1d143ae87290c860c044b987fd125914ae54b85150cf61d1c2954679940e0e92303c289074909661ff83fd051d02ae12c80aa8bd3323c1788c8a8a57350433c4193808a064a1b2c19504890d5635a87470c0d0bc626b880a80c7023c03180c5927e031410ac52b122103160188927018a09a4195891f167a08543f040c5862a1edc3da8031124e03140fe8d410e8a190c16580af0376351c18285490a7e0a2c12a89fd0975031601889271a821cec3a28d210c8628e43fe81310bca35a4499408f818a00c4178835506520cac1b289c1011e0b8c39f408f93e600c44e082e30a1e32242f484cf0876023c6aa45e983fa351c2d0c22f0ae7012c26a8190879f02fc05e802902160a240948c3686cb0d5419582f100620d9433c82e30b6a323c5f88bfd02de25e4287871919110d961aa832b06520bc4062806303fa0d9401883cf0ae60c4423e81fd0056182c6a483050e8a0a2c32182cb015e351c11684db0322005c12a825f1b8a108a2b9c47d0a5e351c0578704879f1fdc3f9850f079e14fc2a4859508450f3e0fe8a011a8e08bc05f819109aa32245408cb9060a17a41448cbb0c320d0a1b2c031137e0c2c1718d410b6a1d043a286ad0c860b2c05781bb1a9d0d566b880c485ef0c0402d42f1818a07763138d70818b2a5c062827b0656018c01881dd138220ac41789ad13e624340668b3d13de1ca433f86830ce619743fe89e908fe092c04589dd068e24bc1f785490791092e23f80e501d202bc1f283eb07960d1c4ee41dd80c62a5c062832b03ba0bdc171824b06560774018861f0bba16d428782bd99c2089c66e424b86562cf423e830b12161ba44f683230e5212242da867f0ce6348c16587fd0579091e12582f1048d0bde0ee89ab05ee16d42878ce119ba134455042f785c6077215ec0af13ce183423f852f079e15cc1f2836513b50776018898511ca11f41888b3d13761ca433f8673059602bc0188b3d13761ca433f8d230fe61fdc5ff860b136e14bc1aa892e818b2a5c0318031018a0af44e089ad12f6243418481dd03ee0334191869f0d4626cc690827d02b2119417b42bd80620af433c82e30b6a29d464785cd1a821cec3a2805b1a42190c49242bd9292168429c89aa818b2a5c0318031062a03144e089ad13e6243406682e30a1e2dac644866f0a3a1354267822f05fe2a140eb82d4818b018c18a8a97018a0af2399c2e30b6a3224647871989a2147425585ca818b00c41718a750e3202bc2da8c8f0b9a031426b847f17cd087633d821c8e3311f4382c2cb0de319ec2aec7470d950af61888031130a26fc472850f057a29d464484bd0cde0b2c28e80af0a92135411842bd819a0c8c15e80af037600c4188850f08fa12f469680fd0aba19fc3418d230dca182c3958bff0a5e16ac2fa89b70a0e165c4da833d01160fac1cc455d80620c8c066872902a626ec08a85e500b60b6c31185cd136e08ec40a44bd806219c433d8d210e8e1ca45ff89bb00b626da15ec31108fa0b2c24b86710cee19ec0e386a50cba1d1c12580e70ae2182a11ac52f079908763a38d40842b352c33f41dd82de1bc2062c233046207fc58c800f008a036c0624063843a24fc018892700c60bec18a8329064a244411a80b703ba24f429c8069042a0a7414c8bad163e012415e4355869e165a10ec0631b0a08720eec1dd0aba1c641aa421d80c600c418a8325043a27044e682dd0e7d08760318315064a0ca4649803114521c1416e898512ae12f4472406380c60874399832b0a560f64488452b927e00c449385b50a551cce10e806306561ccc4958031124e09fc49f866b126622ec50e8a7500b6056c49c47fd861211ec082814c8cd711f40828cb6847b0c4423e86731a4619aa10ec21d00c600c4195823d1382273416e83d90e7f27044bd823f02de2c7c0c58bfc847b018c195821d0e7e08f41ec8800847b00c44d885b51a821b643a289610c8607f411e473f80c60cac10e873f0c4e0b7401883d9143629d419085b51a821b64647873b0b9a348402d85a28a970c842a5473f865600c431389bf09da255c1ecc1fd0ffe0f62391c31108fa19c439d866b85961c8c305421d80c60cac10e8a7d12190876031832b043a19ac53a847d006226c44c888ed0b6a1b2c647873b0b9a3484342c72900b62722335c063043a0cac313866b0d0a065c1278c4c8d0b26ac2da850f191e322426886dc8cd700c44c288e5019a1d2210ec03105c219aa031c73f043a24fc018892700c61a1239fc21d0e6700c449382df125508766b8821c842b02dc10a85148cf300c433c4705806226c44e589610ffa14e40b78a8e8cf3255c27689be8b4300c433c898480a7014c39f421d8b42087233cc94902de2a422d0c0630b4200c44d886790d0b16d46704679806219ae17189b086cb022c1b245a18b420b842da866a858f048424482c71876055a335c031130a065c47280cd1491168603182e119c10d2e138832c80c735c403142358062249c488891f127e24ac13f81f7061e145418f86010cf1018e031832d145209ea113c4d10b95018e031821f84d20cb203fcd5b0541018e19685ab0062018c0fa807f124e247c49f88bb143a0c2c2de847d0e6501fe3b0807f043b0d2c4d6407f83ea16ac018807f043a26c4476830b08fa) (ReplayFast.packedGroup 6 0x109c4ee851b077214341f58cd280af20bc41581fd017e015c0a18a78829320bc41581fd029206ec6a383050a7e12ec2d284228293273413f882f10560c240fe8031015e02fc0a486750d5a0a842db856b13d2015c0a1834281cb07f42da8d410e8a190c16580af03760392031c56b0639001602a8315138a0012026c31504e60cb2002c06300aa001402640e58616353c11986ad0a5e1d045be404d862a09cc01880e5138226b448689cd0612033413f82df02b627bc02680af037607fc3fe82f883ff06ec01889c105be033413f815b13de0c8c33886751a421ab40ac846500b6092c0dac5b713d1013601889c1139a0b7c4d6890d019a09fc0ad89ef061201343fe814913d203f41fd81d90346095c4f989dd0a4a1434644404d806227044e682df135a2434066827f02b627bc19186711a42054c08a804d0b9a27a42db8c8e81cb09cc0188601062207fc472898513620334191828d04b602bc072824703ea291c0da873b0439091e0dd8031130a0c8c06689b106220c5411983050a5e152427280f90e763484352854b02a626ec15d805b048e26dc2a785b30c4627d45bb428d806226144728323019a0c44338867b1a421d1c10ec54b02a626ec08a8bff009a26da0ffc3110c020c5413981ff11b226442da8d4104fe0c8416f873b0e821d1416886ad0c8607d41d141ff852a0c443008315043a0b2c05781bb0b6a350439d87411a421ab40ff824b863e09fc16f82d103ea353a0ffc8ed0d0a271a077c52f0461029e18f8bf680af11fc182825908dd001602a831504e60cb431382b70062015c4e087f70fe623944c289bf0c020c44066832301ca0b9435d86b90d7a198c0028cd503fe02bc05a80a703ea0bfc69589b3137619c439d87291a5a2fe433f810701de18ca053c27303760c5418282330516152405341ff8646033401889c104b6125c33886771a421974394815301ce0fac68740e5806227044c2831111ca29d425e825b1a5a02bc07e8419191e16cc4db805b0a0e26ec4da8451190d015e02a831504e60cb431383cf03fe20ac41789ad121a27cc066832300ae06ec07281f505fe08044d98d2b0cb219c44f787fd0e5227a4341847f04961aa4041846f04860ff40ca843902fe07a2072c27303760c54417882b046608b4182817f0516029e29f843880af0c8c066882f105a20ac414830900aa02bc23086590ce203943fe814f13d2117c22d805702b207e4053867e83ff0c2418a827300620a5410e82cb1a5a02bc14d829703763524295820103fe0bfc0dd8419180e05fc0be84cb096e17741468029025a0b62295c31504e602bc0dd8d49046608b4182817f051614fc265c4390db6206a21cc4bb0b2a159c31143cf80aa09cc18a83cf05fe10e44d6890d019a2a2454982d488730c0c139847d0de20c240a780af006216d464784198b9a11fc237859f0832172c26b83d0879f0c2402a831504e60cb43138439105220ac416882f135a24344f980cd064629d453b8b6b060a09f423086590ce21ff44f4824b00b627bc394867f0c6607e402b8b1f0466038c29f8549190a16541eb862280af0c2405783cf0292015c07344618646033469086a50e52054c4f781150bca0b6c31181950a9e091a21cc273062a00c453a83050516087416580af045a05fc2e585b5191d10162f28d6887ff02fc11643a58b4e100c14743a38596304c14f431d84ce06946aa428d880a16a212dc2cb138104ee02c813a812707f40d4825b097614fc2964059851a0c12013c4b7004e0a3a026c3fb00b628840268059087d015e02b810301fe0fac04942f980b627a214ac7fd1a9a0f1a128c31d04a101fe0b2816703d501ee082807e80ab015434c807a849302840a0419383d6064c0f8423f8a5e34d203dc0550c4a015403d8949119a0c5c018895709061a3c3098545047e19fc33987fd12da16ec3e9423f8e5225cc26587d280f702dc1868055062e00c403d88e5130a03340fb86250b7a290434f8cc680f701ec02a83170c4a1fac3f486210c3e159c2b0821480f7015418b86250c42187c2a785670ac2092403d8323047d0926066823f8f3a1e8410ac4830ccd01ee0fb864d016e19cc03d84611b0d084627b82da80f70c3433986a100f618ca02aca9700a901ee0a482950421015602a897b13e600c4486823f042a01ec4d68249139a27046b882df0ad6108c1368a75163e0ca417c80c307c60f841df843885f327344e082df04fe24345b5815b18e627bc009804b0082176c1478a9303d1092611f897b121a01ec4d6826d105e20ac0d282f91a0609242b5825e8493069417f83030e3a0e9433c8655027a0922027c1a517aa098c17f804e85f30694136832d05f20bec1d2867905ae097c09e85dd04aa092626a81e880f70c340fb80cd06460e8c69086a5148e1ca412489cd13de153c52e40558a56233402a896107fe00c44ab827f064208541368d4b0b6a0b7c33f807b0cd6168c057896d0376016a1ffc52b00aa252446680cd0062255c4b0827f06421f4423e85b505be352c0ad866b181e19fc4b9896d01fa054c1fd8115087e35d402d814106d22ef202ac52b042a1ba413687d10faa00c44ab83110b6a350403d8745015e190c0dd8d2d0ffa03f402a896c830b055408a8d6f074a186437d405588fe0694211856b08de178c2ee825f04c60ffc3628499069e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2419b85970eda14543e587030c82197411a836d095a129400f801701d209d405187b30116148422c8513160109d6513852f08fa09d42e440e98eda289c297872b0b5603f41f2823508fa207c07487b30b76172636587ee81d31444045857901d2153c0618bc48b1b08d422c84948aff05840b1863288130f9411a840908a612546ac86fe8aef0c8c32c4235846a1ada204c2950d1d0f2e19b833b1aea1e3c2bf42358aee08d4342847d0b1a12542498409090e1e5c1f783ca8b1b1a1419b86ff0ce6348c1658a27015e14bc2c6457f88fe1f3a2bbc235062211f419b86b70d7215dc16586730cf61bfc3a38493144e121c29783d517fe1e5a2bbc0af046a1ae4342833719e618142528339096e2cfc1e683db0b9214bc2a7857f19e2289c2d98743103e190466285f30aed1aee2d985a68d730fbc34246b788fa181425284b7066e1ddc3478031052a1b2c2e5881b0e8a10943218712846b08d434246b38142147211ac3e5046a1a3c14a83cb10351a3e3bb80310fed08d61f283370d661a3c11a86fe8d670f9419b833907621acc09e8db28d671214243879a8d1f1a3c23e849107ca11541e5844f102d1a3e1f2833706720ebc1d884ad094a028428e855b0c391a1619c880d0eca1a141f283ed0d1e203a342c80d08fa1a1418883370dfe19cc69182c90e5603f42d5842517fe2022355c337046b19cc69182cb144e02bc11a46a19a9a289a347c55b07b51a1624984870f25102e05782a888131024205876287970cdc19d847f083e0f541e585ab0a5e281233cc339066e0e441bf8ce28ceb0c3c29c84750c1519ae289850d1179198e331837306fa2cb2331cb2b07122cba32cc3ed019a181a326c30f0a7200f2303c48708ea09322e0c4870079133626685c08bcf179c3038afc80a3014402381408c771aac0e381c115a5183614b82991771181e675838b1a19179e2f38b0506ea33f22f3c37106fe2bca1d6c3ad03ce1cda1efc01907bd170639883448b7b359c24745bb863205ec15945a788fa12346b2872a8b4b0b246de81568b47143c17085fe8b3f0a0c5aa439d850e09541ce459b8c821c0a2a0c3170a811596242844f0921154e1e385b90dd514ae184814c840f12241034525864218ea102c56504090bf618180010a5e0bf4119434383720d0a01ec475007901660a180588a170c3c30444e5861a053a271c44d08a6205a142c1090509132e56e81c318a10a4e0668292897b03343e34497890e366a232c0af0295006600c800f01810be617c8492871b2bb41c68b0088c30c340a6443582ca10d222fcba704460f321c0c38119ea0dd4683443582d208ba213c38115da0e361b98af687030e041c68ce4883314bc000428588060a121ffcc8515ba071c62843cf889e115447e41bd837a10f20f7c16502ce07ba1d1c1650745002e243800a8783136c5e44285850a2c4a1dcc5c705590d5603b83548753004400780da8747059c0f4435589c6188a1a0c073008a028a17ccd7902ad0866243821902ad0bd62ca862285cb0624268834085bb0b746268c5503a62b5216ec2dd15c2072456c42dd8396071c64442c78212043424c407580ea01dc16142bd88aa116444942bb88aa240a150c17b03d10a4e1918d90851f314c15d8bd6847f0c7c6104217855e167410ac68b0e1906d636484948277121421a40e5896e12b42f3408f9ae2039431085610ace001442a88751102187c2ea86210a9e023c44682dd04fe0c7c0cb8c210d661adc3398d230d5209140fb8867062a1ddc3b987fd113a06d46a088aa811f001442a88a91102187c2ee850f05c6023c1288881115616d415e408f800a22a442a850f110209ec433816f093a22ac18b813b011e3012015c46b047e00aa0dac4810b82184a077c3110ce6348c16584e5015e03ba072c6210ace15846b88005115221d40da888d1102187c3bb8773009a219c0728215115503960fb8309063e09fc300847d0a720b4468a86710e76039414e8d2c80c716dc03141b58eee1dcc440861f0b2a0134421830910ce0c8c0fb828f115618042da847d0dee14e40da8743042e1a8c0a48212851f1ddc3b98215862e08520dac5b50a72338426b8cde82b7056c0da89c082b716d40ad428d83ae371212dcb97170217d45cd424b972e2e642fb8b808067015c01984ba80431354550401b8042006c06d40338066009406d418d851e0c12002c18d0009091e14c82971765023e18b8aa109a2133c3084005811e0c5c1968005037e35c413d42438b4a0a3a10ec321058d07fe0cb82e10b363082094c1290c0d0636128808e831706340c583c10b2d056e2d989b682930c1c105829905260d5209dcbf1031a1842047c005011e06fc002408186d20202072c30b0c1901c625084db00e1031633f86830c661aa413e87070485024e0be83fe80f7348c3654063861201ec3fe40578046007406d40558aa6142c2bc402785ea09f44438242800b001434c8055000a09a401383d900aa0014062802780c60c541348031004e27043fb87f311ca26c43918d210a961be44dd84230ad6176c59c80931aa9009e031831504d207641d486f900ae009c16f89cc804f1be41d481fd006235043a28643059602bc0dd8d47045a3524182853f02fa009c09d84ba80af07f401880e513e6052407e810513d211fc02b81bb1a8e0c1407c82590a0e) (q (ReplayFast.packedGroup 6 0x1126117861e887317842ed821c8837121c25e4413816e1c6c6ce4409888e0fd424786d708250eb63398d23059234dc3044125824a05320bac47b020a05d2114c5670ac20872110c22104520c12054c1e709ea129c1d680150e2a05a400e816b01523632129c0050ee502a612983dc801302a4024800887830f0c1e083cc873f0ac41e18596845f13f430a8529045d0e76239849086bb0b241ae82ca81e715841f04009801203ca1cac00907390bd600482f4871f002434942c780120b1a1c6c009087106c600481b084ab002412a4385801224ba1c0c00909310dee004869086f300242ab437780121b121b5c0090b290d0e0048654867300241a1410b8012042a19bc00918c90c760048bdc845f0024333421d801212ea014c00900510176039839f00ba0daa01dc0450075067e1fa80e588f2154a04ac8fb11be0a5447940378b121532012c00b045d007e17f82fb0555002e0048037000d002625984ad094a12dc1bb8379004a002459c80c3003e0c740268423012a0394312821d08ee067c00581151b65007e01281fd04d22a5c18a84ad094a007c28e8c5d065a108c3128dc5067227ec19b4379895a12cc25b84a5001200941af8377806600245e2435f84d235520e8c0970386074463e41f3865607ca0efc9ff0dfd03a6318835f038217b2012c02500120dba012c02507ca02540cf848708ee03a46ca81de86df1894310436d8996000a1afcc4d038a322219dc3130659002654b8008867303a4418433781d21ef217cc273098109063128250805b03f42324009805a0024074824107de204a120c02d0012120c31283d70ad60fbc69d87e30eca1e4c0668a2c83c30c5c50c402d86720cdc120809500121e4c24381e10dfa0be4191802c83c3025423b81e109250be669080950672121c0ac80c307b90a3e494815884830ec425684a506720cdc35983ae843b0f9401241e5888e16f43fe40258672007c0128b8f07b507860f0877907d2203a0f0c3ed07ce1d920efc7811b3a1f6a0edcd79091d067e07487a88323348425e41758ffa049661a8412812b1adc4178095024a189404741258d6e1504417409585221a3a046c31309b101ae13f82df0bb20872032cd67092900fe0618154807707940c8401784d23572004c009002e0e3c17c8337067604fc6ba401786720cec1c6843e80130be419b837906f600241bb81e706dd00261bc82f90012077c0f3837b037e321c62980170d123494328813d051d005e19b837905f200240f38c9903ca300c1c08cb3037e02340ba82090d2e2c8a004c37b06f20be419b801706e600240928c24801300241c0833706f6005c1b98cf7067231bc19d820f012a198a004c37b066e01ac00b83731706019427382f906f206fc0cf8c25007600243448b8706be0dec19b837306f20be401f8cfb086604f45f0403b866e00ec1c2419f86f60dcc17c8379066e04960f08c98807f06fc19b803f03b6319a01fc6891a4a01942738337033e090467c861919f9005e19b833918de0e041bd8379037e0be41b6801719ea345c2628cb103c2049466c8c3f18f200fc279839516fe1a246928b1b027a2faa1cac33b041e2cc404ac3bf08dd01ae1ca806b07ae3462035c337072a0e0468b82f9067231bc1bd8379037e0db42568017096e13ac65881e1024a336461f8c7900d634ec1df8b3102ea1a246928b870ca202541af82b71b56346a1cac01f004a036c1bd8373066e0e541eb8cf8872b08e41c0833706f60dcc67b84e705f20de40df856f0a4e0e54633806b09e10e5619b81db83b632621c0c3bd06f214bc1c08d3a871b04f417c4385827e2ed21c0c2f906720cdc63781e700010dee17c837906720dec63581db19410dee19c837b18560de417c8cc91942079c683813d027e2f8c5db841b1a4e1ce21bdc33906f20be40f08ca086f3005c00f836d01460be21b7cca906de32621bbc37719da0dcc688437786f20dbc67a42f985f20cdc19c837706f60e0419b833906ee10241bd41b5836a1d121c0c5930bcd0dee1c0837f072a0e2c673437785f20dec1c2859306ee0e321c2c3370672179a1bbc339066e0ddc1b8837d15dd0be61c282f8884f00fc266438d86720cdc1c6437b86f60cdc19c84271602102625284ad06da146a1bdc4a5095a0db419c837b06e20e2428d8af8871f138c412844910350dee19b836d094a12b4576833915d20df428d8aee86ef2ba41c48af885f30ce419b82f915da2bdc1b78afe85f30ce419b851506720cdc676837519fd08d6243832105f103a619b833901d210241bd8377046a144c1c18385071e339c0f38c948a270e1419c833719c60e2468081e7193d0dde11a8385066e0ddc1b8837d19de079c64b43858a260ce419b858c86f70dec11a8521070a0dbc1c3840906722bdc68381e7194114861bd840901d208d419c8cff06ea0dcc57f8d1103ce32a21bdc33701d233b419c833719ca102411a837906f60cdc5768cf503ce3262204c23506da007c00b80a301d208d419c8337081214842c6c58d15d20ddc575458d87060dc457a452195fe0ce4290836f15ed148619b8aec881303a411a8339066e102435586ff0a26125428ac38706f63392289c38b0cf1102611a87b701161dda1e5c6a1059109d614183190dd903a620480e90796206a074c3e50812163437f8673059602bc6918a270a5e) (ReplayFast.packedGroup 6 0x1b0c3a2822f015216ac3958325071b10ac1d1432580060ccc19a817708ee121c3618745045e02a42d5872b104e0fec22c8257102108be0bb848708ee0ccc19a84670cf6000c07e838d0a5604443fc40a982ee11dc2438333066a119c3438003084a1064173830906220c943fc8115011a201c2a5882707f635a40a08a59087e01cc05484e1045d10662128333066a05dc23b84870d861d1400184190a5e289c1a381a310220fec2268826883305dc23b848706660cd4233867b029e02bc10e86ff09260f945b1441587ca2cfa0e2c56103890e7654b881c871b0cd4199838c82ef105440c81771046112c20a8819073a0cd41c0441588320744416436f8bba188a0bbc419105a189430f85e510061064416809710320dbc20a87f50636120c0bb441588f60c2413f85b705be0414322841480c709fc16f806286df10641b7882c88331064411847d0c020cd4199879f09121b9c39d877500621b2c3fa4415865e0cd408284148833106440c809788fe025a20cc295073b0e743fa440b86c20fbc1ed4129813a04a404c8006880b0fbc2c8400987f6297c12b8009167d05de30c817687a711543ca43b386d210fa1d1c44f104d0e760188774872b0cd419984870be10e4e24a86e30e01038e23a80e30d95074624081d08123065c048438d859211f436f4097968a0fec0a28143012e04bc1b48c26812f025c2168006870b166435743818b6e05d21b5c5910a5e102c59f4325866a0ccc233868702ad0bd62978590858f045453242558bca110a129c5d9064204841c9422f8a060172114c0311155071e66e8b07038e31f210ec333066a1b0201ec311007907be29e802880070c5c241800283cf0fb46cb41c18382311202bc52907c5000e001805683a3000c0f341c5800607ba004c0030011070e0018228833b000c21c4177800608ba0b5c00305e9059e00182c682cb000c1c6415d800609520a4c0030709042e00183808183000c1b540a980062ef204bc003021500a6001821c800f00a4001c0070005021631d8c63183e070c573402b838231f2011ccdd18c6071460f401583a2025c5fd81cb1891001e15a8015000e00ac0b3816506560c941398d4904a61884011819d010a02a40bb40238e9e1eec3d687b90aee1e0a00ac277000f00ac195832502ba1df43a58755064635243008753002a05940118a631536030450f800702921d5a0aec32506560054011816b1a9203040ae8a1e82d712e425384b5095e00cc195832502d603346a48787002a008c06080b7143d05ae5168d4882730fb432640df88ea30641e3402b864a00ac6a4832b153500ae015816702d6059419583171a9211ac30983950eae0b7c3ad82d50272037a1cac02b0b8a1da43b98455156d069e0d380d904c5022e288808b07310dee0f8804503d50db607680610c55035603080a501a90ce61448d5085df0ff46c540db8642036a172c1310809087e18a821e841f1344638403b89aa00ea0ccc53f0aa90526107814882bf057c0cc427b837e1d2212ec31f0d1907fe18f81fe804f0bbc01341b9863e1d7a0d8c1b903610896112845e80e3133c0384213861e084a125c4cf05c907be21c861e83cf0c5c02b4187851616a20b4c3e907da24c202bc62508920dba001c3d3000500ae12080150046030418b816906563524015805704da061c50f405782d20cac18b8d490906184c2a0827b03de04fc0f3825d00ae0ce206fca3f14c60a5c54d405784ba015c23684a70972173c6ba83b30496037c558433980ae059450b8a0d06f60ce20f7c1690a8209ec02b89f703de0fbc25784a70a350a8e1fd8a6484bb05ac0b284c882d305a40b28317045a000a12dc44d073508ae08882aa81c735942b240db8242123a034c45507390076187853907ce00f2003c16b02ca1ec4156400382d205ac0018317000d000e00e80030fae0c4c25384b90546172c18987c502ca0ca43b18ce1189603f43064003803a0ca40018069165205941078c0a80ff2c9c1078c0680d3005401180c0803b05a40b58007800e0c12001c0011a92000c00e4037980e315c0e18ae4803b0c4c25384b90652172c1ca8cc2800700046a484b5094e10642a683f10832005401180c10626059c0b28003074600745888b1d163e07043d787bb053201a200ec3a302ce05940c3836d01c62b6456781c115a9000e25a84a70a9a00dc00a801d0146008c0608313094e059c0b484b9065204fc59f85d10006096c2af80568007059c0b481650186000c12e8338806f12d4253854d002a008c0608313003a12e40b2807f045600dc2e5813f01b6096c19c8003886a000c1238c84886b30c406f8247163d10661948cbe800f005400e80230182001a1e9c16902d60c5421a841906090e563be85b50ead0e3e1e9844286f7283c14b8a1086731e2c06687de85471f142da87d684df1794211422b82ce05a4137807f0afa097a0c3c0b70f55012e02582fd0f8207f418983010d8e1262070c4550d75035e236843c8097035c69783131a9207f40708d1f0312012c1ca40e181ae07f415187c104560ac426b80bf06f60ce206bcd311a5e07f41898d3d045a061c252838f01ae0382252c31303fa08b458a84db0c92352412a8b3900ee0d7a151c1fd0626129415182fd060912960fe80490f8212662b58338891f112c536447989a21aba232c56b1671))) (q (q (ReplayFast.packedGroup 6 0x121c0ed841a898b248420a88bc897708cc26d822c89732d9421c44b7874a0c1225ac401074a274401441358bf20afc2ff4133826a04cc21642a582220a92259c851094e2162256c619095912be2318068895b06640ce44a797f211540da44a58bca0b6a251c4d50a35127e1f883da89330af412885cd17623472233c46708820f44200843887430f6c1d081c2885b10b405e8006845f0d8430e8a4b045e0ed2126c4870499123e48d88b7126e15dc49a4481825610fa235c4551111119e234844088bf14b4014444988aa20fa21cc5490a7e00a2216c42d000d10d60fe82670459074e0e981c68863125432f80ea885b0cdc056412f880216a2095c12f02550eee170823e825704ac00340e588c603921b6c33104a2009a198c625004d0cbe19180cd08aa36420c2c17b1a7a08c430786be81f311544b54027952e009c4f7803501f2061448442218612053a07cca97004e27bc01a89f107da0c5423b832f03fa09a402589bd0612242424384930dfe1c0c3398641029e14ac3fe80af01fa279400b822d037614bc2a482210af603e4286850713b10cbe01389ef006a11dc4f883ed1352105448442f589ba360a11ec52f1405009e01381dd006a0bd44f68563006226ec2da831503fa09a411e8d41052a1d8c390874513c203f432182cb015e005c11681bb0a5e152411080f90a0e2754192c3eb07750bd601a8325065e0fb417a8974865f00d4197848706da241a197c475065e124c37f83111b2e19cc6918609024e1b2c3e682c90b56255407e808d12be0c8411a8117023a0d743034325806a0c54134832507ca0fb41f4890713ae121c188812706d6278a192c475047a1bfc2498495090e10c212ec3b70745009e54b802684b319cc2c241d9862a07620bcc3e91b2d009e01a8179000a27b42768973006a00c44dd830b134a180414a8d4113c21cec3a28643059602bc4828035019a0c8c6908153022a1a9418a8031065606ec6c582ef04b2009c16881f50466152429f816484b3272412c86d304b905e601a832502f20cc41b6c4ed11950c9623a89a7120e0c8c0668d9108aa11644f1821d13ad05e601a83ed062a05e4192836d117209cc216432587da11d4243857709261bfc69186d506490db61f6836d0e861d1432086430d92350c61784950a9e14bc1e7862303320b2c22c847f018202bc47a834907a10db63958bf91a8216ac47e859f11c505e601a843911ae23ac0bc804d0c3e1d841b684a30a1e065c5508c7c82f300d41f6832b086a05e41b6443986220fb423a84870aee049c24987e5131e1bfc19082350ce6348c303811d022e35041ae417991d6143c1708c8902f2321221ac3ed08ea10b4243857709261bfc69180ef02f60c92216c42d0dfe1254218c3cf08b2087447a442d9a4603bc6a0817b11c50db61b6893a884f12f46de8d9c83a7074c26f42f58db216cc17a4419861e049a20ac4870c8e106a1b6c939123a15dc45c40a981520db206ac0a901a90d76054835c82bf02a40af400d81520032206c0a90c710f4e054862a874702a4379439d81521c2a1cac0a9093d0e4e054862c871b14342fe41d984ee07621a6c5cd19690bd61f283ed07d225d44f189d705ea0a9a19ac34f07a10cce1f2836a830b121c4f881e712ed013e0d2804f01860612198c4870aee04e44a3432f919604e448343258d96260a0bbcc5f0cde147426884d309aa318462d8bef0b6a16cc2134035806a21020b9c3e71531049e5ff8d6500d100d61928241065e228c453803510e6049c23a8325062a09a4313823d02ee229201ac323024e11d419282090ede189c45280350a5e05cc690815902ae034406782c702ef1bfc0bb8492858f19cc163412786620c94026876f04122a5c45280350a5e0c8c0b98d21024e05620b9c31108ea19c437e873b0596124c39580af07ca10345b1889a824f187c2ea86210a9e214c1918d210d4a1ac40ab812703fe222a093c1150c420c9418a876f056e0524196850f024e21fc14182c3031205cc2188a0a806b02a419182a9144e1cec3a28d210c8605640ab82c900c2033c01a43319ae221ca192c00310ca229c192832f890e228a192ca97114a228c37b87450d9211f4326849107ca0f9c44a836b08aa226a179c16d14d105de03483e507ce05da163c0a9062211f4164814f006b03b401a8b4882ef22541b5889a809709a40254127815216d40308d410ec61d1407681030c86049c1658c110cd902a6054817700061e9a0bbc17708ee0cd41998601058e17c424280a906621e6454b87a305e61e441b0874d07da0fbc67f42f382ee0cbc198850d07ce0e4c1cb42c7815205dc16383d307f611643c88ca70bb60bcc310832f06620d840e1834d19d50bce16380a902ee0f4c1fd84590f22329c30c840a858f0b1c0548798858f113c0bb421d87de0daa054c17708ee02a41ca860100061dfc001817708ee02a41ca860105e63644061848709221bf46908d9b08361f6423287ec815305dc2438477066a0ccc05482c70c020c4423386c3043a19ec3a286ff0e56124c206839d02ee0fb43b542c78152000c0bb8455104108be26981c28153000c0bb84870152180417982ed045e209c1fd845910220c941638156864b05dc24384770cfe348433986fd029e124c0578414845f02a43008003071a05da054c00302ee121c23b83350666) (ReplayFast.packedGroup 6 0x147200ac01508ca09a418a856b012500ce38f803b087d008e691805c80430c440934015952e025c019803700da00dc31081c5167a00cc00a831500ce01bc010809b027a04fc04f80d314ca073c0c482b9004501be4288075109a018c2a3884a80cf0af424c82510312070403a40378066075c1958033002a18940378075006e0d8400a8477062a026c09e809f14ca110c23684030baa18642f283370c3a0f8c18283e5018609f403984950dfa1ac403b8067049901de41d83bb106d01ce2358073089100de16e866f0a3a092c26884d5176200da03ac85910a220cc038c311090e049a037c625065600cc00a852300de0b740748a4f027a0d0409583dc80df215c42783e7096501b659e876080cf0c84191886c80bb30b412c403b8e3e06f2019c04d007601740508273062a025c019405d807609cc18a805d00ce01b4037406784e60c5407d405d807601740368273062a04f400d8b4318da0bf469e807880bb00ec139831503e6017403b8339067e063202ec273044500ee52f803b013a09cc18a8288807700ec38f83a508520f8a01dc273007602740f481f102fe05f46a9813305b500ee139831500e200ec1b383e309fa019a01dc31504e601c403a817b007605fc25686230ac204f402e407584e607ac03a8ba104e60c540e9851b017e1524606809880e307c4038807586ce0222038c1f103d205fc6a9817b02fa02b4220843d00fa01c202ec1eb0ff605fc056819d0881005602e821f002900ae23f834f0841005602e8015062a0cb2010cb3d049e071c0108084802b084400a840b14be0d841f7827700ba028c01583af06920712015c43b0391005602e8251012e11dc310854f167a084412782770a4601d40158a4f07ae089400a402b80ba09441088277012e18842a7847700ea187c2ed856708722cf41278523038e00ac011407582d2035c24784c500ea114c2bc859b0929026609e813f0132076a108c05d0099076e6a8842c80bb01742328269062a076c049c35f033207f402c8a5d0ffd01660fe86f9012606a402c810a83b715ac02e41d793f2299c0ddc13104a906de10b8b1680e70c84126405d80ba0fbc03940a3876a0ec4269873c810310041d0405d80e601741b0813d06b60f6a02ec07300ba189c1b083b5149619bc27740738c4a01cc04083d707ca0174527832b0c4e2974311852314ce17542ed85e1095a0b7421c847701ae01d422c84950dfe1c04691863f0bf216ac04b8a8303b5020602e8073149e017403980810c4e148c19580a305ba05a2051c05d00e60204313852306560ffc23b80d700ea32aa040c23b06a901ce02e8081065601cc051858f0b0e0f8c04383410461028e039808100ba04f41958523014604ae1c78a6701d20d0409540a380ba0204039809707ca04fc09e832b062a189423b848f08aa125437f8d2303b6028c095c35b07c5028e0438341036d01ce02e808106560f744fc80730682028c02082310a86148c0748169195211dc22c80d68103189c02e8523065618940dd808105ba0eac5334081812e0f9423b848f08aa125437f8d2303b611c41428a6714f602fc05e842d025602020ddc05d0a460cac0dd816909960f720ddc32b190a01742918cab0bee32a206bc919082a22d203ac66b082a1434490405d84e60c5402e807500da04f400d8bcd18da06ec69e835100f312dc1604075812e017413983150066150c21780790992160424f403380360ea4019840b06c2035c098806f028201d408940d780360ea422285eb0c322a1415080d706d100ce01980fb82620844037cc6d076500ce037803301ae1f0c13583f1099100ce1de81d707ae01bc019818d00ee03ea0c6c01b067231b45a184ab1a7a0632019c1f1098209ac01944458282110c089826b0541084603b84c9042207b21d9ca5d1a56158417f828b097605920ebc06f076601dc0eb83da876701bc19c83db0a02075a160c4410766090c160435194ba17941a843f189ee07b20f9c273001e05f419c81f309f607a21dec603044707c407dc66f03d90276098809d0445017607d83ab00b90a26695828905fe024a1d5c131071f29742f2838e81f70eac02e8273062a027404c813d027e10b40a18403087e11bc1b383bd077e03ea1d5ca5f00ba0fc41d2c27300de0f8c0eb86190a02298419c41878802061a144ca5d1a56075c14481ab085901be38f806e80bb189c02e42238132088a1b4c4b7087903ee118823302f605fc17f8337096a03ea19ccd7b03d901be0f684f903e10176139831507ba0d841b3836907c201bc02e8131013a088e09f83390859017630c805d008201c625f842c80bb18640dd822300e2017409e846680df09cc03781ed017e1c7c21682891a55061e2ef8186844706ec118823302f605f40bf8337096a35f20f6c1f1094607a20ebc1f103d213544cb4033888a10041d284b713a2075c0f6850902fe00ca10dc6cb1205074e18a8231045a152417f84ad025e070c31141cf88060cdc25b41cb8b4208ca0e4c3ab00da31b41e640ad88da12d2022c3ef08721642015c21b04460d045d38045140602b42404023804600ac0e481cf17f5071e0e381d315ce072c63141c198f6070466d402b80563122265c9f905b9132603b806d03e1016602c8028883705ec35f8d3c83b7106c0ed88b711660f1c45f441b9236248c1e3891483b7)) (q (ReplayFast.packedGroup 6 0x11dc021818f0dfe12541f681dd119d070624886ff031f348c39585ab0381010e0c784871b36003c189864f031e121c11f800f08ee124437e8d21048a0bfc141804312c5091624380270a9608f46cd8962847b0c4c11e423f831e121c23b84910dfa3484007823f0a96009c11f83130c9e0bfc15b847700870c846c880c3033a0b34021423f8626121c23b84910dfe348c6cd8235047b0a0c055858a846b2fe44ae418f831e0774032418f801e0c4c0c782078506193a0c7c18f010b0774042418f915e231446484a705c20fb46438271119d059e2d586f482130c84090825308ba0862056c3c305ea0ac2055c28314ae02b4084400f846a003c6b8856b02ce0cac30d8262801f08d418981411ae215ac211832b05a6081c12f82ff06061a2c0c780ab001d08de313834a846b0a0c52b8313015a042434584ff1ae2108c195800b068505160708888815b0514056423185062c5c52b82d50366136427f868b0b3a0de4138800a831322440c48d9712c508be1f683e7113106762b485e10c4502ae18982031b760c140ce80ab0c4508ae52d86fe83930bfc0e48376844b169c44c4223861a11dc0a6421f8ce611dc0ff421185fe0982103c42305a635fa101c2ff050e057412f41ff8596139443441f3862635820f8c4750a1e113c24285d905c217f4396872f0e6a1a943588d230d9207fc11f848d0ae20ba430541eb962e03f410b4189939e0fb444840738c4a2d02034c675061e07aa033ca97012601a4033802700e611dc01a8331065e2d044f1407388ee074c01a4067862600d4013833100e6232c520806680d32a5c034408188aa2282038c45912c901a60c48015090e024c2388003012e11dc034807103e2020444f842712dd020604b8477002a0c8c24381d303d20af433a808114ca04f40eb406980d222840e989ea80d301a419788ac80d30054191848703a622443bd886900d2115437f87030d92364410c86730c8205a406180cf01a2045c2728a5f0172226420683e70a1a01542bd85330a6e0e520f8c32305261d9c0524189952e0054001818903e2025c22481df09da07ca0f8c09705750626001801503e2019404b8203106a233c0c488c884070214422883f107a0f9c2534085810a07ce36c85b312010196487884700ca23420f8c01507de02045328ca7027a176c117408187de11a4236808083d7049c48040a5862202920edc66103b507a622a886283bf115446441db8c4e156c2e983851a39075e39d87451a42190c0ab82370591074e1f6841482d316bc1fb85d70502103a05dc2130175029624382191b22124405286fe81af0cf4525408194be0d8423784370101029633980608127002446984870fba21ac049894100e6113c23b85650dfe1c0c3398d230dca19040ec8241130e26241f685a705960b245fc8a270b5616c42d680af01fa260429785310b2e141c19e897f0a1a0e5c1ab8579073a1c5c2ac40938012234c243800313120c3c09389811b36365c22c83e506d625fa036c321090e11d424882191b221bfc08e8673058e02941654023842e01e2004c06d01ae0c4c23a800900e6159437f809302d209dc011416980e611d42b286fd1a42152c38186e50dfe348c339844f06260c4401183a7029e289c3958273050602bc29785ab122e264c436851f0b2e262c19e8074812701cc23a85650dfa34842a586ff0626348c5fc83a705062632004ca9700da035c243831308ea05a4203800912961efc42d831107da124c37e86ff1a4219cc1d3828312860c8411a806102b10026302809308b2002409cc44f004d002600482a51335002609c864d001221ba049c4750922366c37f809310ed05a60b4894b128a216c0c4c3ed094d05a61878127134204e443840d7952e20dc189847511b613b44608073089e159437f87010c7e008c1d38273050622c446a850f0bb20b842fe406180c2035c0a6406d952e000c0e981d7000626bc243831310f20fb424a86fd0e061c0469086410c7e366c4a680730a962654141818900da05ec0b489a2831326bc18989230a1e30bc297828300f217542fc85ab055a058c0c480c083af000c46e41d3889e116422a89a9133a0a944d1400987ca00220e7c3d3166d07260c183b8838f0b2c51380af047901161778044838b11546cd41c19a4619cc18882cb0592182c05780fd0a5e0e7a032c3ed00ca36720dec3ef00130024151409988a602620dac565004d019e0fb8066826f0fe4083406d82f60c64155849b01fa16ac036401386ee097a007c013001e04da092c47b050613fc15680fd0b5604920cac4510719063635286ef048a06541618a3b16f506066858c7682fb081c368852482d30a0c115416384022932086c1f506ca1c7203ccb7b162e01e4311405f872e017c1c9871082130424086800682c3348452241338302001a095c3f508960e0207dc16102c60b42076c3110759007e0bd8d3d08361e3c00f40e98b6a0b8c64740d781da0d72069c26d009e3582056c20317bd028e17f82fb055d02761f985f0813706cc1af402d82f6106c01682b081330f9c24a40939a4619d2045c1df092902261028028807f045401f408587da01f60da867480f31404387407784d20f6203ac3eb011501b6242806c80e700541b6406f847209ea036c4730811019e186841280bb0c64011403b8636170c30840378572) (ReplayFast.packedGroup 6 0x211c422883908921274082883300d2037c06980a1006a0f9406b40df81ca037a04ac455001e000c07b80f5092e025207ac0f708e603d207bc003001e0c3407c848701ee049c44240f9810220e207bc473020a035207ac3e9011503ce4428883003a21ea075c473020a0a5403280d5890e08ac24840d38b720f1c5c88416805700ac63881a2815b1b2c47840a99aae116431e40a5889e11644eb40a38226050c07a409d853617e204cca031ae9021616f85d9032902063fe86730dfe1154257838080d3111c0cf406782863662007c291001e020404c847700ce159437f844f013a01a424280851b361c9c0c78846813b0a440078081013211dc03388d10aca1bfc6918a270e56130c2d585ad01320204148800f11a2019c2b286ff1a46289c29783110ce6053c05780090dfa1c0c37286b1089e18043c2806902221214189808d055e231413e8301063e17641dd8633115e07e40fd8727119e11fc2838597118e0cf41f3850d072e0d5c1d1846f076e027204cc291001e019c2278098813f19f4394409988ee0a440078067090a1244380863f0dfe348c33980090646086408a8d9101860a4c18980690102044420380990506167c58b82c30d1616ac2df85d50a0a00a404f850b0bf22a5c07984e5115a0f94057850d0aea089204fc8690ea2029204cc3230432048414988910eb20292040c07300d30a440078067090a10ac0018069079e02041868d9b107e049c42340818522003c033842b079e02a441a4069800611dc148800f00ce10ac004832301020a0c03481390736086437f81150ce6118407e8313036d01a623b842b00d20e6c14986ff10c63564434408186462a5c23b848501120624021c44f0279003e04c80810086009c0078071010b121423b844f0aca01946cd86ff17822112007c0990086009c23b809f0102003c46883110aca0c4c13686ff1a460e9c30480850c15018639d87451a42190c0ab8d210c02056407d8060810301c40404099812e003a044c44f02110206044809f0086121c00784770922113c040802681131bf4690809f090e026404486fd1a421bfc0218487001e028c2a582448147348c33981891b3a1bdc44740898dfa348404f84870112026618980d28113010c04f800f0dfe348c37e8d21062609b404080270a96258c39583a7144e02162d582870a5e29641028183005206a4101408184da04441fd80811aea14bc00080f681030444189819d0102021452c82af03060a1c0ae845e810b171c2df8088810307242df80a280db11d4239897080d3113c07c400f801e010e04f862503e5003e034800f106a003c03481e900860c44243800f00d211dc24886ff0ce6348c0a6860901fa16ac3a8806d011a217a021c00f00d221a2007ca97001e010c0408069108a20fc33a87450d920e6c04c856b006a102c41e4081808601a4423404380e202040078477090e124437f86730dfa3484034823909ca118405c88a10ef60404189804301a60352040c00f08ee01a4187848709221bfc3398d230c16118407e84e5041a142c2d586750dfa1804189808d074e1f24447400f801e01a4224400f952e003a038c313046d003e034813908e2121c15e846b001e0284190808103ae1bdc6dc4069810a01a42278071004e15ac2054069815a121c23b8d870ce61bfc0da8d9707da01a41428a9701d611544f540eb87ca1b642d586350ad6042c1f040ad813e021415d81df09da07cc22a86271201021604284871b36021423b848709221bf469086ff1a4603ac0138285013e07cc1368313015a0c846c880c30ad6069c1308da905fe04ca09ec48709221bfc3008311024e15fc05240eb813e07cc189854b015b121c31380d3046a0622042c0a9013e021439380648153232446884a70b660f941f681db119d027e34c800f801e027c08880a9004e0c4c17b858a8153113c021409f813e010c00782bd015a04e204fc0690222010c00783130b160c04227805b004d01a6021800f00d2113c22a8459004e02b44e94069801e010c03480a901d6121c09c8285013e0f7c36c82a71b2e16ac29783e5079a0f0402386bf0ad6042c13240eb889e009c03880ad850a027a038c45500e1027e04f836102160682054c313040e003a034c043001e020c15d81df0626367436c80b70cee19ec53f85ab0cba1d1c06180eb091601a4138813d027e08c4051864a8087010c007829108ee02b42038111028a121c24886ff0ce60c4c2c5828302ce1dec434889103fe088c19080b3017208646c88117015207320b3c29102220c4c2c5828308ee121c24886ff1a46101c0b3847710be1d4419080a4828b11dc423818f0dfe0e6c12240ad808611dc00782390626070424384910dfe1c2433981ff015a1dec43488a1044602e408080fd0b160a0c06ac8910642086406a8d90815b121c23b867303fe02bc691860106220e9c1648a2704fa0a0c07e852f015a077410686b5079a0c841f2814483bb2fe443141c18086003c4238833107e2fe42d98a970e8208f4422863f0b4620ea021c0430222003c189858b0506077424381c11b3608fa122c097004d08fe243891312c611dc17083210922364437e80c30d62108c2b585d50589059e0b3850a8383121c23a81c083bb003c02181110626162c14181dd00ca22fc478827105c2321a0eec0430222077431786f483bb)))) (q (q (ReplayFast.packedGroup 6 0x279a037c007139501b6003890c80cf001c4ee4065800e225a02ec0071331015e003896680ab001c4df40438b9a04ba01ec4d5155900e60f68522806315ac0858da8805f323c2f78cc0805b04c42524029800e08a2012c0070061008600380311086036c446401588a22942007c0150ad2026a003c0070012003a00ac1fd04d20c5400b82fd097100260fe8269062a1194211856b01b20d7c0cc80210ffe05ac14685490049001e003862500c9001e00780070012005401380e3012500260048007001e0054013848508ea0c443008a97005200b41f68493007a1bfc29885350ce6348c16582c90e5602d405880fd0b56038c01c848508ea124c38186410dfa180409380550b5a00ba01cc7890afe023418f878c805f09741ca86e70cd204da016c475062a038c2b288e70dfa1bfc02e86b1074e09cc13e8283117a23bc2ec83ba805311d403d4009800e003c00a802700520024037883908ea0c542b286ff074e01741418273107607c44194009801e00540048026805300540138a97108a002619180e308ea010a003c00f002a009c2428a97000e024c0048879135e23741f6847700ce124c4d186fd0dfe1c0c69086730c82152c1108995015e017c4ce850d08fe05cc2bd854f0051008e0cc836f00da0f42003c00f00720054013848500fa0fb423b84930e06197437f86730dfa1ac404081d311d21e9418a8209089e001c48183f50046053c0a580e708620bac17382e901fa040401780c70196020c1e9868900ae23c42ec83bb117e05c4139817b05f2302423c802c80af0a0c0c682150a9e0dba011c47703a6240c1fa848507da124c381864100aa113c380863f0dfa1bbc36487a5016a02c401188f10bb205a463a813b0246046c20686e117ca05cc28685510af604d4261839480470fd4242847709261c0c3208055089e1bfc36786730dfa008c17582e705da051c0c685f1082234e46b685af0aa20972011c283029a049407e817b0045001e00a802700fa0fb454b847703a60204474848509261bfc33987030dca19042278111010a0ba432e86fd0d620c5402c8075015e02fc05e80e70862001c061808300ae23c42ec83bb117e09cc0bd82a105f206bc016871f03422e8202bc283025a0b6402b82d4810b053c057807588fe15d447d850d0af614bc1e884c7067a05ec03a88be81030fb400a8027090a11dc0e984930dfe1c0c38086731a46190431f82210ffa02bc481847f0aea23ec0b980850a1a153c056857b0053188c0cc836f0a5e178c19a80288073211c23b800f01022214191877b002a009c18a82090aca022422786ff1122364410c86730d9e0a0c06180cf01a2045408c82d905aa015c07e8111029622841fa84110072073a02bc28305561a2c0bd80c113f2015c0b1408186120c8c3bd8015004e08242b2844f0dfe364410c80d50ce6033c06881190206073c110407d952e243c456847700f7113c149406f81c6211a034c4fb05b5019e24281e480770a0c18d803b0b862122032c251001d016623f8066807f024c4c2400985220022010c26700b1007615b806e801f00740018245007e01ec243800300ca11dc00e8021001e2a5c03e857507de02bc1b5895b12fa01a4110407d92a2038c4b4405f868e14ac11080fd015e017c28384d7013100fe03d84870006019423b801d08fe0084434886106d60d1c1f284930dfe19cc691803e80f7000c032801d0042234410e88c680cb007403280030489019623b8021001e096c37f8d230006019454b8bf312f9019612d86fd1a42003c010800300ca152c380863f0dfe348c339844d08ee007423f83e70a1a01f418885c105961b2c29780af01a601ec4a7407d90d2256c394852b129a108c2ea809d0bf901ee2b583d1040a0dbc036c34f02c9019646180e311a1017e283825707fa172a010c477003a008400181bd0aea009c05784e50ce61bfc2b2403f838e03b2010c021090e0074007803f00be079c6cd8a97012e029202fc87b03a2017c071824480bf121c44c81e7152e277a01fc021090e003c01f8a970c0a05e423b80a901e500fe54b8021090e05e41868477003a003c00188ad0ef62214117850d08b2124c06a847f0dfe1c0c08180ff043e1b9432080af0166017c0df803e80bf008424381790006003c44288ad003a148c42c818b182900fe01f833d14e20f4201fc05f0731008654b801d0042000c01f8845121e0a9c2978404807f00740018021007e1214122403f83ce211c199864c8043007400184770042211447c83e90116113412240218006008447d84ed107900861f3845900fa019200eca97003a00844648863090e003c4b783ed000601b424986ff12a601ec4b84021803a00fc04a800f01020082069c00f10ba0a4c04940958a820252010c4870042256a04ac081003a00fc2438473001e256442e83ed03a60384049869912b501a61f68d94807f007400780811185007654b800f00d2035c00e8487012a000c23b8d9d03ce19ec2ae89ea803b003c03480d708ee034c43e8487000622845d886cb01c6007424e87630e76009c449885101fa348452f80a1007e050206bc83f08ee23846ce867b0e8e000c10d40d3952e227a04ac1e7137101a654b8069090e0714001800f00d2121c0408419110901a60018095001e01a40698307052a0aec07540d391d213b4473406988e6) (q (ReplayFast.packedGroup 6 0x182c395814f145606e429a85ad016a02c40cd825d02be03c43604021802a01ac036401f81ae03d407b80f30037027c6a04017802e03d4079829501c9005e001801701aa02f401f80cd06420c4404b85cd02462a1c3958c8f16ee1cec00d8d2102c2054c0fa82bf060a090c660401785be005403180e114ea016a00ac5b50616180416f827f1a8211f439d87410e8a1ab4321829f044205b4057822d03ea0b4405383210211003604a80850116022403582950662025c041400b804a000a003c003152e0012001c00d003e044c00a800b0c3e000c18886050c02001c18980d1002e04641908021009a02b429c86f703ee0f2c39d82d101fa025c13e82168043044c08c8081049e2a7a00fc0070626002c15a832c8007000c03e40078016005400b8119017e018c07683fb000e187c05f807d0b6a11f403180ed05be30f407e802a802f00540058b3c800f15040034015806a002c0688037017e007c08c80210a96176409080ed0cfe1a045a086731a4618dc03e80170e4e02041708014802f1cac2d58a270a5e0b2c057800f024e012c00b8112803f0c4c00580d106760a0c0928323003e01f418883a70cfe00cc29d8029022a07aa01bc00b05222a5c003401f80e603b4010803b0291005604880710225003654b80fa8017003408c80150226049400580bf003e09bc01a400b802a0494089800d023200dc1418a57062615b4055812d0d16002c6dd8343026606cc01e82ce803f034424480d10c4e003c312807d0b6a350439d87411a4218fc02780811462050a00ac00d0232034408d8323003e02fc313800f0c4a01f414a85b51a8203b43b1873b0e821d0c3a282e5020603fc690863f0d46190c01a82cb0a76160c08f80cf07a6194c02a8065002a0a5c05d405580fa1d14321847d00be02fa00fc037001a046414183130472007c312807d006603b40148bff01fa1d0c1ac82170d4605b403c821304ea02b2019c0d100fa0c8c088840705060c4c23e8291011a1a2c2d585bf0e56070c52e80350912018200fc311003d0036006801f8c4a01f2006c0d1006e15b40068239056e1804188801f017e01ac03182df0b6a350401a80ed0e761d043a283fb014e1ab4321803303ea07dc66882cb015a05b4057831500aa08b200fc0d1003e19c433d8d210e8e152c5fc8035012e03b200fc0d1006e0c44006823906420adc16582c9015e03f403780ed17fe1d0c3a386a3003e020412782e1032e01d200fc3130622180400f406f859203f416580af062600dc18886010642012c3a087430e8e1a6c351806f003f007c05681f704260bcc35a401f84e6007a03ac32b189901be2b68239056e020412782e10a1e065c0ea816d0562317c2e386dc80970b2407e82cb015e0c4c188847d0ada1bdc3048a27015a16ac29785bb0b2e02041a382e10a1e065c291804b0d061a740ea816d0565012e040819704720adc2a58035049e29bc02d400d801a00de31380fa801b044c15b862500fa003404082e100de03f401b80bf093a01dc05640378102143c03e856d024a044c02580ad0a72322c64480eb006d01be03e806f02250036068862500fa044c006806f87961d8c29c85b5015a012c05f400d8c4a01f418886010ada044c190806f001a02fc13f82df0b6a350439d87410e8a0b443568643053e0b2c0b680af041610d4056400d81fa01f4092811306420a4402580ad0dee14e439d87410552348431f80b30172152c01a800d02a6030c211856b012e084410b400d81fa046c08a8117023a092400680650cca143408385b308ae04d2037c00f0c0a0c541898327015a02fc29c82df0b6a17a202ac00f041209cc04081970271010e09885df051635a4021400f81f60364007401382ba004a007c0fb03c203e423e83110c02003c037802500aa09fc6a085b50e821d143a386ad0c8633440b680d30642361c16586b5013602bc0fa8656801f03ec007800501a6051402a862501f2350414a873b00ea3484172872901b5003e002814500aa01ec31280f91a8216d43a286d90c86026c16580af001d051601280fa8287143c17185fa827b031c09dc0bd0a72015209cc50f02ed007e00f818500f904de2a281ee81cb025c072413381820b5a097c3531a26185a092c2b5024904b605584fe824f14bc05680fb0a7201f418b8616824b049c0928aa2824f0cac13b800502250496136827901b2044a075c4a10951037e19180cd03021ca206cc32b0009023e12081d901aa01b42da80d101a61cac23e82950e821d0c3a280eb0c7e190432182e500be037c06c850d08a22a744e185f8805300940148a7301d9001e003808e800b001c0024123800e056a08dc0070ee10466003888c8227001c43a410b800e2522084c00711b1041600389ac8203001c3f340fb800e22a207cc00713e503de003899081eb001c4d840f3800e2732076c007113903ae00388fe81cb001c4e340e3800e267a070c00713d1037e003890481b7001c4f640d9800e23da06bc00711d9035600388e481a7001c48540d1800e210a065c0070fe1031e0038956817f001c44040bd800e2702056c00710cd02a60038960814b001c4bd409d800e233204dc00712f10266003896c812b001c4934093800e2442045c00711750226003892a810b001c49f4083800e24ca040c00710a901f600388aa80f7001c4d54075800e) (ReplayFast.packedGroup 5 0x6e1c5801a807f0e2400d403d88ae006a01dc3eb003500de1c3801a806b0e4400d403388a2006a018c37f003500be1be801a805b0dd400d402b86e6006a014c3710035008e286801a8023004401840218706006a00fc0050005002601280010012031c05b8625003d002617180250012000404940098012189c00740098c4a13b4004401f861a002400f84e902de289c313813a803f11f404a829702a2350200ec30d016e361c663845b03221a7a00dc01b00ca2a5c002800f09da1894033401b8002015a00bc113152e001431281050c4e003c000810b0a720a9c0894015862e0cb2004c08505c602f2000c0090002002c0018007062a189c312832b002e006c00a82e3001e06fc2878c8917ea1c6432d80e901e50056082801501ed006e0df83d8802f06fc06a801707b200fa00bc0f5019a0072004c0010016001c31386250012005c52e83310656000c007801b0042007c28782e31911007e00181bf01aa00fc066850f0e522dcc33f83a90ce6348c0778c3305961cac02980af003d00860df871901d2035401f87290cfe348c0778a270e56014c2b9852f003f165c091401b801e06fc05e82e30256143c0708c890a460fbc0f140178012000400180070c4e003c31281bf00160c5430c800d002e01b405e8105019a0b8c2878b6b191208ec21d871d0395005e00781bf0a1e1ccc0df80d5007e0c8c167854f08761cf40e584d5021a03bc353400d8656001a000c009000e18940058003001a005c00d806d010a04141398001097a1ca42318331012e179400f85cd024600bc0ba40018036001c3128627001e005c001806d020a03340428273001a19fc34186730cba19043fe80e108fe000403383eb153a0c94073854f0a5e02bc0114001814210141f7834706c614bc000804480370034005808f000e005c14a8627001e000c312800b003e0cc400d8489052a11f408080e30b6a35043b1873b0e821d0c3a2810301fe3484371863f0c82190c110805f0162017428683eb08a217e40148155019203741e98021073100a61f5811f08660f4c1cb80218d9a35b41a2401f801a001c312800b00060c54172802d0086173404180e3024606ac0d68273019a10e42178b76802f003400386250016000c18a80d5012a02f401f80cd04e60c8c00b858306620b940168a5d008634ac2e681230356158418e82ff16ee31b425d401788fa0c44300867f0ce6348c077814f0c1605fc057852f046607d410080c1018900360038627001e18940058003062a003413980170662007c01080cb01aa02f401f80cd0a960c840be848902421804188847d0bb219fc341868100c2169433986a90c6e))) (q (q (ReplayFast.packedGroup 4 0x1e0218003001a002c0008007012e006c091803d0041001e0068483012e002c003813100020c5c00a8029065a00640158367005a185c1e483d1010e01040c983c51b420b3a016c4b10095008604c86d901c1001e00383ab02620b940a080030656002c1948021083a01440978123003632b401a8ae48033148c00c802d00d2146a016c5230032354a014c047025d007e05b800280370094091834c8033145c00f802f09a6133c268800300320f54312832b004a048c65640198002146400184d5099e134400c8483077e11fc1958025024632f465a807f007a026200cc5170a32135426984cf09a20f443128031083e10941fd832b0006009400c813f0e4a00b4014801b027900c61e880030062012401280a280631894158812306560ac40268cbd191e091c09e401b809a0a6465a8ae500363272014cc81190600a4643402f8a2e003c28c803b000500b60168afb160600a4578402d805a33dc0188ce8805b006c0168d088043008464c8ca9006e2b7a011c033004632c2015c045005e00ac01f8ca0802b18a400a4039834a370401c84f709ea358a010c04f006a008456d404f95ba006c64b404d98060134601869517fa17d40058c0703c2083a026cc090bde2ff2025c187026d011664d8ca3005232c2017cc99005e3252021c3610375) (ReplayFast.packedGroup 2 0x14312832b0002002c14881230b9a323c16f8015001a04ac0038026801b0034007401b89120004005800f06460334394867f0ce6348c6a080a5003e037c00e8571051d005600a800e8033003c04e84ed00d9005607984ed0151003607084ed0131002e00280250016189405e400b804a000406384ed001d)) (q (ReplayFast.packedGroup 1 0x164198806b0036005400b856b084600441b781b10bc6043c006818b009a00245d6829d191e0bc41138405004500360d2812900260dec28c8038800f) (ReplayFast.packedGroup 0 0xc54b8001000a002c148800f0656189400c8007012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24638 : (runProg 6 (evenMask 217) (s24638,get4 s24638 0) p24638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h80 h92 h96 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s24638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4494 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z5986 u92 92),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),(R Z7504 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z139,(R (R Z4833 u72 72) u112 112),Z139,Z139⟩,⟨(R u29 Z1267 29),(R Z6470 u24 24),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2361 109),(R (R Z7633 u24 24) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3463⟩,⟨⟨(R u14 Z466 14),(R Z5294 u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1494 93),(R Z6863 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2614 113),Z7770,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3760⟩,⟨⟨Z923,Z5514,Z923,Z923⟩,⟨Z1828,(R (R Z7127 u64 64) u92 92),Z1828,Z1828⟩,Z2871,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4667,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R Z6122 u24 24),Z1128,Z1128⟩,⟨(R Z2184 u108 108),Z7522,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u76 Z187 76),(R Z4887 u72 72),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1330,Z6546,Z1330,Z1330⟩,⟨(R u113 Z2506 113),(R (R Z7653 u24 24) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨Z531,Z5336,Z531,Z531⟩,⟨(R u29 Z1565 29),(R Z6974 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2678 u124 124),Z3827⟩,⟨⟨Z960,Z5568,Z960,Z960⟩,⟨Z1850,(R Z7204 u92 92),Z1850,Z1850⟩,(R u113 Z2928 113),(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4778 u72 72) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z6238,Z1167,Z1167⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7548 u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3335⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5208 u79 79),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1374,Z6678,Z1374,Z1374⟩,⟨(R u49 Z2526 49),(R Z7685 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5418,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1735 u38 38),Z7060,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u102 Z2774 102),Z3876⟩,⟨⟨Z991,(R Z5645 u112 112),Z991,Z991⟩,⟨(R u102 Z1966 102),Z7312,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2989,Z4314⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4803 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1198 u95 95),Z6382,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u45 Z2300 45),(R Z7585 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3412⟩,⟨⟨Z360,(R Z5240 u79 79),Z360,Z360⟩,⟨(R u60 Z1422 60),(R Z6823 u24 24),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2558 113),(R (R Z7731 u64 64) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5449 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1796 103),(R Z7096 u92 92),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u127 (R u103 Z2827 103) 127),(R Z4010 u72 72)⟩,⟨⟨Z1027,(R Z5838 u112 112),Z1027,Z1027⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),(R Z7355 u108 108),(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,(R u127 Z3042 127),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z6010,Z1095,Z1095⟩,⟨Z2150,(R Z7510 u24 24),Z2150,Z2150⟩,(R Z3181 u64 64)⟩,⟨⟨Z154,(R Z4842 u72 72),Z154,Z154⟩,⟨(R u93 Z1292 93),(R Z6486 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2395 45),(R (R Z7637 u24 24) u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3488⟩,⟨⟨(R u76 Z488 76),(R Z5301 u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6889 u24 24),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2626,(R Z7777 u108 108),Z2626,Z2626⟩,Z3764⟩,⟨⟨Z927,Z5519,Z927,Z927⟩,⟨Z1832,(R Z7138 u108 108),Z1832,Z1832⟩,Z2877,(R Z4201 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4701 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,Z6146,Z1139,Z1139⟩,⟨(R Z2188 u108 108),Z7531,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u65 Z221 65),(R (R Z4894 u72 72) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z6578,Z1353,Z1353⟩,⟨(R u113 Z2511 113),(R (R Z7660 u24 24) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3540⟩,⟨⟨(R u76 Z541 76),Z5353,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R (R Z6981 u24 24) u64 64),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,(R u113 Z2708 113),Z3840⟩,⟨⟨Z969,Z5575,Z969,Z969⟩,⟨Z1857,Z7209,Z1857,Z1857⟩,(R Z2942 u125 125),(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4785 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),Z6254,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2244,(R Z7556 u64 64),Z2244,Z2244⟩,Z3351⟩,⟨⟨Z305,(R Z5215 u79 79),Z305,Z305⟩,⟨Z1384,(R Z6747 u64 64),Z1384,Z1384⟩,⟨(R u49 Z2530 49),(R (R Z7698 u92 92) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3613⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5426 u112 112),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u102 Z1750 102),Z7082,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u102 Z2779 102),Z3881⟩,⟨⟨Z998,(R Z5693 u112 112),Z998,Z998⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z7319 u64 64),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,(R Z2993 u124 124),Z4332⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4811 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1229 96),Z6410,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 Z2314 109),Z7597,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3420⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5245 u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1469 29),Z6839,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2579 49),Z7736,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1809 103),(R Z7106 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u127 Z2831 127),(R Z4022 u72 72)⟩,⟨⟨(R Z1036 u92 92),(R Z5845 u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2048,Z7371,Z2048,Z2048⟩,(R u60 Z3056 60),(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4583,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1116 u24 24),Z6046,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2158,(R Z7514 u92 92),Z2158,Z2158⟩,(R Z3206 u125 125)⟩,⟨⟨Z164,(R Z4847 u72 72),Z164,Z164⟩,⟨Z1307,(R Z6502 u92 92),Z1307,Z1307⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7641 u24 24) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3498⟩,⟨⟨(R u76 Z501 76),(R Z5322 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6947 u24 24),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2647,(R Z7797 u108 108),Z2647,Z2647⟩,Z3793⟩,⟨⟨Z933,(R Z5527 u112 112),Z933,Z933⟩,⟨Z1836,(R Z7145 u108 108),Z1836,Z1836⟩,Z2882,(R Z4215 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,Z6178,Z1144,Z1144⟩,⟨Z2199,(R Z7539 u108 108),Z2199,Z2199⟩,Z3321⟩,⟨⟨(R u14 Z249 14),(R Z5194 u79 79),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1357 u92 92),(R Z6626 u64 64),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7667 u24 24) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R u76 Z548 76),Z5378,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7016 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2736,Z3860⟩,⟨⟨Z979,(R Z5593 u112 112),Z979,Z979⟩,⟨(R Z1866 u108 108),(R Z7230 u24 24),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u60 Z2957 60),Z4274⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4792 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,Z6350,Z1181,Z1181⟩,⟨(R u60 Z2250 60),(R Z7570 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3363⟩,⟨⟨Z317,(R Z5220 u79 79),Z317,Z317⟩,⟨Z1401,Z6798,Z1401,Z1401⟩,⟨(R u113 Z2550 113),(R (R Z7705 u92 92) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3637⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5433,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u102 Z1756 102),Z7086,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2791,(R Z3989 u72 72)⟩,⟨⟨Z1005,Z5768,Z1005,Z1005⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z7332 u24 24) u92 92),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,Z2997,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4819 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1236 96),Z6430,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2329,Z7606,Z2329,Z2329⟩,Z3451⟩,⟨⟨(R u1 Z415 1),(R Z5256 u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1474 29),Z6843,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2590 49),Z7745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3719⟩,⟨⟨Z904,Z5492,Z904,Z904⟩,⟨Z1820,(R (R Z7111 u24 24) u108 108),Z1820,Z1820⟩,Z2843,(R (R Z4029 u72 72) u112 112)⟩,⟨⟨(R Z1040 u92 92),Z5858,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z7491,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u60 Z3066 60),(R Z4449 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4655 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1121 u24 24),Z6070,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2170,(R Z7518 u92 92),Z2170,Z2170⟩,(R u127 Z3242 127)⟩,⟨⟨(R u76 Z175 76),(R Z4866 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1322,(R Z6518 u92 92),Z1322,Z1322⟩,⟨(R u49 Z2490 49),(R (R Z7645 u24 24) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩,⟨⟨Z525,Z5330,Z525,Z525⟩,⟨(R u93 Z1531 93),Z6953,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2670,(R Z7819 u108 108),Z2670,Z2670⟩,Z3821⟩,⟨⟨Z953,(R Z5546 u112 112),Z953,Z953⟩,⟨Z1844,(R Z7162 u64 64),Z1844,Z1844⟩,Z2887,(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4771 u72 72) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z6198,Z1148,Z1148⟩,⟨Z2229,Z7543,Z2229,Z2229⟩,Z3327⟩,⟨⟨(R u14 Z264 14),(R Z5202 u79 79),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1362,Z6654,Z1362,Z1362⟩,⟨(R u113 Z2519 113),(R Z7675 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3581⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5403 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7055,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2749,Z3868⟩,⟨⟨Z985,Z5634,Z985,Z985⟩,⟨(R u102 Z1962 102),(R Z7291 u64 64),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2965,Z4298⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4797 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,Z6366,Z1190,Z1190⟩,⟨(R u60 Z2259 60),(R Z7576 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3392⟩,⟨⟨(R u103 Z345 103),(R (R Z5230 u79 79) u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z6818 u24 24) u92 92),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u113 Z2554 113),(R (R Z7712 u92 92) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5439,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1787 u39 39),Z7092,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R Z2813 u39 39) u63 63),(R Z4001 u72 72)⟩,⟨⟨Z1019,Z5777,Z1019,Z1019⟩,⟨(R u103 Z2022 103),(R Z7339 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3009 60),Z4363⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4824 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1245 96),(R Z6454 u24 24),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u45 Z2335 45),(R Z7612 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3456⟩,⟨⟨(R u65 Z452 65),(R Z5273 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),Z6850,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2604 113),(R Z7750 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3741⟩,⟨⟨Z908,(R Z5499 u112 112),Z908,Z908⟩,⟨Z1824,(R Z7116 u24 24),Z1824,Z1824⟩,(R (R Z2865 u24 24) u64 64),(R Z4036 u72 72)⟩,⟨⟨(R u29 Z1056 29),Z5958,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z2096 45),Z7499,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R (R u60 Z3073 60) u64 64),Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4495 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),Z5998,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R (R Z7505 u24 24) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z141,(R Z4834 u72 72),Z141,Z141⟩,⟨(R u93 Z1281 93),(R Z6474 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7634 u24 24) u92 92),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3464⟩,⟨⟨(R u14 Z476 14),(R Z5296 u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1496 93),(R Z6864 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2615 113),Z7772,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3761⟩,⟨⟨Z924,Z5515,Z924,Z924⟩,⟨Z1829,(R Z7130 u108 108),Z1829,Z1829⟩,Z2872,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4675 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,(R Z6126 u92 92),Z1133,Z1133⟩,⟨(R Z2185 u108 108),Z7523,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R Z190 u72 72),(R (R Z4889 u72 72) u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1341,Z6550,Z1341,Z1341⟩,⟨(R u113 Z2508 113),(R Z7654 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3531⟩,⟨⟨Z532,Z5338,Z532,Z532⟩,⟨(R u29 Z1567 29),(R (R Z6975 u24 24) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2679 u124 124),Z3829⟩,⟨⟨Z962,Z5570,Z962,Z962⟩,⟨Z1851,Z7206,Z1851,Z1851⟩,(R u113 Z2933 113),(R Z4239 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4779 u72 72) u79 79) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1169 u24 24),Z6242,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7550 u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3337⟩,⟨⟨Z300,(R Z5209 u79 79),Z300,Z300⟩,⟨Z1380,Z6682,Z1380,Z1380⟩,⟨(R u49 Z2527 49),(R (R Z7686 u24 24) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3594⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5419,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,(R Z7061 u108 108),Z1736,Z1736⟩,(R u102 Z2776 102),Z3877⟩,⟨⟨Z992,Z5666,Z992,Z992⟩,⟨(R u102 Z1967 102),(R Z7313 u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2990,Z4316⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4806 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1199 u95 95),(R Z6398 u64 64),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 Z2302 45),(R (R Z7587 u64 64) u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3413⟩,⟨⟨Z366,(R Z5241 u79 79),Z366,Z366⟩,⟨(R u60 Z1428 60),(R Z6825 u24 24),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2575,Z7733,Z2575,Z2575⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5452,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1797 103),(R Z7100 u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u127 Z2828 127),(R Z4011 u72 72)⟩,⟨⟨Z1028,Z5839,Z1028,Z1028⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R Z7363 u108 108),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,(R u127 Z3043 127),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4568,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1101,(R Z6026 u64 64),Z1101,Z1101⟩,⟨Z2151,(R (R Z7511 u24 24) u64 64),Z2151,Z2151⟩,(R Z3182 u64 64)⟩,⟨⟨Z160,(R Z4843 u72 72),Z160,Z160⟩,⟨(R u93 Z1293 93),(R (R Z6490 u24 24) u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2440,(R (R Z7638 u24 24) u92 92),Z2440,Z2440⟩,Z3489⟩,⟨⟨(R u76 Z489 76),(R (R Z5303 u79 79) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1507 29),Z6903,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2633 60),(R Z7780 u108 108),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3767⟩,⟨⟨Z930,Z5522,Z930,Z930⟩,⟨Z1833,Z7139,Z1833,Z1833⟩,Z2878,(R Z4202 u79 79)⟩⟩,⟨⟨⟨Z35,(R Z4702 u112 112),Z35,Z35⟩,⟨Z1140,Z6150,Z1140,Z1140⟩,⟨Z2189,(R Z7532 u108 108),Z2189,Z2189⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R (R Z4896 u72 72) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u92 92),Z6582,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2512 113),(R Z7661 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3542⟩,⟨⟨(R u76 Z542 76),(R Z5358 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6992,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,(R u113 Z2720 113),Z3854⟩,⟨⟨Z970,(R Z5577 u112 112),Z970,Z970⟩,⟨Z1860,Z7219,Z1860,Z1860⟩,Z2946,Z4254⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4786 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1173 u24 24),(R Z6266 u108 108),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u60 Z2245 60),(R Z7565 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3352⟩,⟨⟨Z306,(R Z5216 u79 79),Z306,Z306⟩,⟨Z1385,(R Z6752 u24 24),Z1385,Z1385⟩,⟨(R u49 Z2531 49),(R Z7699 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5427,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u102 Z1751 102),(R Z7083 u24 24),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u102 Z2780 102),(R (R Z3982 u72 72) u79 79)⟩,⟨⟨Z999,(R Z5698 u112 112),Z999,Z999⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z7320 u24 24),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R Z2994 u124 124),Z4344⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4813 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1231,Z6414,Z1231,Z1231⟩,⟨(R u109 Z2317 109),(R Z7598 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3422⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5252 u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z6840,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2587 49),(R Z7740 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5488,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R (R Z7107 u24 24) u92 92),Z1815,Z1815⟩,(R u127 (R u103 Z2833 103) 127),(R Z4023 u72 72)⟩,⟨⟨(R Z1037 u92 92),Z5848,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2049,(R Z7377 u108 108),Z2049,Z2049⟩,(R u60 Z3060 60),(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4584,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1117 u24 24),(R Z6054 u24 24),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2159,(R (R Z7515 u92 92) u108 108),Z2159,Z2159⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z165 u12 12),(R Z4861 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1309,(R (R Z6506 u92 92) u108 108),Z1309,Z1309⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7642 u24 24) u64 64) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3501⟩,⟨⟨(R Z510 u78 78),Z5325,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6948 u92 92),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u60 Z2648 60),(R Z7801 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3794⟩,⟨⟨Z934,Z5528,Z934,Z934⟩,⟨Z1837,Z7146,Z1837,Z1837⟩,Z2883,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4768 u72 72) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,Z6182,Z1145,Z1145⟩,⟨Z2209,Z7540,Z2209,Z2209⟩,Z3323⟩,⟨⟨(R u14 Z255 14),(R Z5195 u79 79),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1358,(R Z6630 u108 108),Z1358,Z1358⟩,⟨(R u113 Z2516 113),(R (R Z7668 u24 24) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩,⟨⟨Z554,(R Z5398 u112 112),Z554,Z554⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7039,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2738,Z3861⟩,⟨⟨Z980,Z5610,Z980,Z980⟩,⟨(R Z1868 u108 108),(R Z7235 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u60 Z2958 60),Z4288⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4793 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,(R Z6354 u24 24),Z1184,Z1184⟩,⟨Z2253,(R (R Z7571 u24 24) u108 108),Z2253,Z2253⟩,Z3372⟩,⟨⟨Z321,(R Z5222 u79 79),Z321,Z321⟩,⟨Z1406,(R Z6805 u64 64),Z1406,Z1406⟩,⟨(R u113 Z2551 113),(R Z7706 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5436,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1762,Z7087,Z1762,Z1762⟩,Z2794,(R Z3990 u72 72)⟩,⟨⟨Z1009,Z5772,Z1009,Z1009⟩,⟨(R u103 Z2009 103),(R Z7334 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2998 u124 124),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4820 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1238 96),(R Z6446 u64 64),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u45 Z2330 45),Z7609,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3452⟩,⟨⟨(R u65 Z434 65),(R Z5270 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1476 29),(R Z6847 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2591 49),(R Z7747 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3733⟩,⟨⟨Z905,(R Z5494 u112 112),Z905,Z905⟩,⟨Z1821,(R Z7112 u24 24),Z1821,Z1821⟩,Z2846,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R Z1041 u92 92),(R Z5864 u112 112),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2083,Z7493,Z2083,Z2083⟩,(R u60 Z3067 60),(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4656 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,Z6078,Z1122,Z1122⟩,⟨Z2171,(R Z7519 u92 92),Z2171,Z2171⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u76 Z176 76),(R Z4883 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1323,(R (R Z6530 u64 64) u92 92),Z1323,Z1323⟩,⟨(R u49 Z2494 49),(R Z7646 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3510⟩,⟨⟨Z528,Z5333,Z528,Z528⟩,⟨(R u93 Z1533 93),Z6957,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2675 u124 124),(R Z7821 u108 108),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3823⟩,⟨⟨Z954,Z5547,Z954,Z954⟩,⟨Z1845,(R Z7171 u64 64),Z1845,Z1845⟩,Z2916,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4772 u72 72) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z6210,Z1160,Z1160⟩,⟨Z2235,Z7544,Z2235,Z2235⟩,Z3328⟩,⟨⟨(R Z270 u38 38),(R (R Z5203 u79 79) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1368,Z6658,Z1368,Z1368⟩,⟨(R u113 Z2521 113),(R Z7676 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3582⟩,⟨⟨(R u76 Z593 76),Z5404,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7056 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2764,Z3873⟩,⟨⟨Z986,(R Z5638 u112 112),Z986,Z986⟩,⟨(R u102 Z1963 102),Z7307,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2978,Z4306⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4799 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,Z6370,Z1193,Z1193⟩,⟨(R u45 Z2297 45),(R Z7578 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3393⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5231 u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z6819 u24 24),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u113 Z2555 113),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3645⟩,⟨⟨(R Z750 u13 13),Z5441,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1788 u39 39),Z7093,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u127 (R u103 Z2821 103) 127),(R Z4002 u72 72)⟩,⟨⟨Z1021,(R Z5779 u112 112),Z1021,Z1021⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R Z7341 u24 24),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,(R u127 Z3037 127),Z4364⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4828 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1250 u72 72),(R Z6458 u24 24),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7617 u64 64) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3458⟩,⟨⟨Z455,(R Z5275 u79 79),Z455,Z455⟩,⟨(R u93 Z1486 93),Z6851,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2605 113),(R Z7752 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩,⟨⟨Z920,(R Z5501 u112 112),Z920,Z920⟩,⟨Z1825,(R Z7118 u92 92),Z1825,Z1825⟩,(R (R Z2866 u24 24) u64 64),(R Z4041 u72 72)⟩,⟨⟨(R u29 Z1057 29),Z5974,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z2110 109),(R Z7500 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 Z3074 60) u64 64),Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4496 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R Z6002 u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),(R Z7506 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3158⟩,⟨⟨Z147,(R Z4836 u72 72),Z147,Z147⟩,⟨(R u93 Z1286 93),(R Z6478 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2383 45),(R (R Z7635 u24 24) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3465⟩,⟨⟨(R u14 Z478 14),(R (R Z5298 u79 79) u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z6868 u64 64) u108 108),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u113 Z2616 113),Z7774,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩,⟨⟨Z925,(R Z5516 u112 112),Z925,Z925⟩,⟨Z1830,Z7131,Z1830,Z1830⟩,Z2873,(R Z4193 u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4676 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,Z6130,Z1134,Z1134⟩,⟨(R Z2186 u108 108),(R Z7524 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u1 Z195 1),(R Z4890 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z6570,Z1342,Z1342⟩,⟨(R u113 Z2509 113),(R Z7657 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3536⟩,⟨⟨(R Z534 u12 12),Z5345,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z6976 u24 24),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R Z2680 u124 124),Z3830⟩,⟨⟨Z967,(R Z5572 u112 112),Z967,Z967⟩,⟨Z1854,Z7207,Z1854,Z1854⟩,(R u113 Z2934 113),(R Z4245 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4780 u72 72) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1170 u24 24),(R Z6246 u24 24),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2241 u111 111),(R (R Z7551 u64 64) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3339⟩,⟨⟨Z302,(R Z5210 u79 79),Z302,Z302⟩,⟨Z1382,(R Z6719 u24 24),Z1382,Z1382⟩,⟨(R u49 Z2528 49),(R Z7689 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3595⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5424,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1737 u38 38),Z7062,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u102 Z2777 102),Z3878⟩,⟨⟨Z993,(R Z5667 u112 112),Z993,Z993⟩,⟨(R u102 Z1968 102),Z7314,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2991,Z4318⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4807 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1200 u95 95),(R Z6402 u24 24),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 Z2304 45),Z7589,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3417⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5242 u79 79) u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z6826 u24 24),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u49 Z2576 49),(R Z7734 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1798 103),Z7101,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u103 Z2829 103),(R Z4012 u72 72)⟩,⟨⟨Z1031,Z5841,Z1031,Z1031⟩,⟨Z2030,Z7364,Z2030,Z2030⟩,(R u127 Z3044 127),Z4397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4572 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z6030,Z1105,Z1105⟩,⟨Z2152,(R Z7512 u92 92),Z2152,Z2152⟩,Z3183⟩,⟨⟨(R Z162 u12 12),(R (R Z4844 u72 72) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1299 93),(R Z6494 u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2456 u64 64),(R (R Z7639 u24 24) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3495⟩,⟨⟨(R u76 Z499 76),(R (R Z5305 u79 79) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6918,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u60 Z2645 60),(R (R Z7781 u64 64) u108 108),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3773⟩,⟨⟨Z931,Z5525,Z931,Z931⟩,⟨Z1834,Z7142,Z1834,Z1834⟩,Z2879,(R Z4205 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4703 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1142,(R Z6166 u64 64),Z1142,Z1142⟩,⟨Z2197,Z7533,Z2197,Z2197⟩,Z3319⟩,⟨⟨(R Z244 u101 101),(R Z4899 u72 72),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1355 u92 92),(R Z6602 u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2513 113),(R Z7664 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨(R u76 Z546 76),Z5376,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),(R Z6994 u108 108),(R u96 (R (R Z1654 u92 92) u95 95) 96),(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩,(R (R Z2731 u101 101) u125 125),Z3858⟩,⟨⟨Z971,(R Z5579 u112 112),Z971,Z971⟩,⟨Z1863,(R (R Z7227 u24 24) u92 92),Z1863,Z1863⟩,(R u60 Z2947 60),Z4258⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4787 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1175,Z6270,Z1175,Z1175⟩,⟨Z2247,(R (R Z7567 u24 24) u92 92),Z2247,Z2247⟩,Z3357⟩,⟨⟨Z308,(R (R Z5217 u79 79) u112 112),Z308,Z308⟩,⟨Z1386,(R Z6767 u24 24),Z1386,Z1386⟩,⟨(R u49 Z2532 49),(R Z7703 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5429,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1752,(R Z7084 u92 92),Z1752,Z1752⟩,Z2782,(R (R Z3983 u72 72) u79 79)⟩,⟨⟨Z1003,(R Z5700 u112 112),Z1003,Z1003⟩,⟨(R u102 (R Z1973 u101 101) 102),Z7323,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R Z2995 u124 124),Z4345⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4814 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1232 96),(R Z6422 u108 108),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u109 Z2324 109),(R Z7604 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3424⟩,⟨⟨(R u1 Z408 1),(R (R Z5253 u79 79) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1472 29),(R Z6841 u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2588 49),(R Z7741 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩,⟨⟨Z883,(R Z5489 u112 112),Z883,Z883⟩,⟨Z1818,(R Z7109 u24 24),Z1818,Z1818⟩,Z2840,(R Z4024 u72 72)⟩,⟨⟨Z1038,(R Z5853 u112 112),Z1038,Z1038⟩,⟨Z2050,(R Z7489 u24 24),Z2050,Z2050⟩,(R u60 Z3061 60),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4650,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1118 u24 24),(R Z6055 u24 24),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2161,(R Z7516 u92 92),Z2161,Z2161⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z166 u12 12),(R Z4862 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1315,(R Z6510 u92 92),Z1315,Z1315⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7643 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3503⟩,⟨⟨Z512,Z5327,Z512,Z512⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6951,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2651,Z7806,Z2651,Z2651⟩,Z3818⟩,⟨⟨Z936,Z5530,Z936,Z936⟩,⟨Z1838,Z7150,Z1838,Z1838⟩,Z2884,(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4769 u72 72) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,(R Z6186 u24 24),Z1146,Z1146⟩,⟨Z2210,Z7541,Z2210,Z2210⟩,Z3325⟩,⟨⟨(R u14 Z258 14),(R Z5198 u79 79),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1359 u92 92),(R Z6634 u108 108),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z7670 u24 24) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨Z558,Z5399,Z558,Z558⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7041 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2745,Z3863⟩,⟨⟨Z983,(R Z5612 u112 112),Z983,Z983⟩,⟨(R Z1869 u108 108),(R Z7250 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u60 Z2959 60),(R Z4294 u112 112)⟩⟩,⟨⟨⟨Z87,(R (R Z4794 u72 72) u112 112),Z87,Z87⟩,⟨Z1186,(R Z6358 u92 92),Z1186,Z1186⟩,⟨(R u60 Z2254 60),(R Z7572 u24 24),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3382⟩,⟨⟨(R Z323 u39 39),(R Z5223 u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z6806 u24 24),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u113 Z2552 113),(R Z7710 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5437,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1765,(R Z7088 u108 108),Z1765,Z1765⟩,(R Z2810 u39 39),(R Z3994 u72 72)⟩,⟨⟨(R Z1011 u24 24),(R Z5774 u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z2010 103),(R Z7335 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2999,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4821 u72 72) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1240,(R (R Z6450 u24 24) u92 92),Z1240,Z1240⟩,⟨(R u45 Z2332 45),Z7610,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3454⟩,⟨⟨(R u65 Z441 65),(R Z5271 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z6848,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2602 113),(R Z7748 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩,⟨⟨Z906,Z5495,Z906,Z906⟩,⟨Z1822,(R Z7114 u24 24),Z1822,Z1822⟩,Z2852,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z1042,Z5935,Z1042,Z1042⟩,⟨(R u45 Z2084 45),(R Z7494 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3068 60),(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4659,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,Z6082,Z1124,Z1124⟩,⟨Z2182,(R Z7520 u92 92),Z2182,Z2182⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R u76 Z181 76),(R (R Z4884 u72 72) u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1327,Z6534,Z1327,Z1327⟩,⟨(R u49 Z2497 49),(R Z7649 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3512⟩,⟨⟨Z529,Z5334,Z529,Z529⟩,⟨(R u93 Z1535 93),(R Z6959 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2676 u124 124),(R (R Z7831 u64 64) u108 108),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3824⟩,⟨⟨Z957,Z5549,Z957,Z957⟩,⟨Z1847,Z7202,Z1847,Z1847⟩,(R u113 Z2921 113),(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4774 u72 72) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,Z6214,Z1161,Z1161⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7545 u64 64),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3331⟩,⟨⟨(R u102 Z283 102),(R Z5204 u79 79),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1369,(R Z6670 u64 64),Z1369,Z1369⟩,⟨Z2522,(R Z7679 u24 24),Z2522,Z2522⟩,Z3586⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5408 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1712,(R Z7057 u92 92),Z1712,Z1712⟩,(R u102 Z2768 102),Z3874⟩,⟨⟨Z988,Z5641,Z988,Z988⟩,⟨(R u102 Z1964 102),(R Z7308 u24 24),(R u102 Z1964 102),(R u102 Z1964 102)⟩,Z2979,Z4308⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4800 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1195 u95 95),(R Z6374 u108 108),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u45 Z2298 45),(R Z7580 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3395⟩,⟨⟨Z354,(R Z5233 u79 79),Z354,Z354⟩,⟨Z1415,(R Z6821 u24 24),Z1415,Z1415⟩,⟨(R u113 Z2556 113),(R (R Z7722 u64 64) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5447,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R Z7094 u64 64),Z1789,Z1789⟩,(R u127 Z2822 127),(R Z4003 u72 72)⟩,⟨⟨Z1022,(R Z5781 u112 112),Z1022,Z1022⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R Z7344 u92 92),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,(R u127 Z3038 127),Z4369⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4831 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R Z6462 u24 24),Z1254,Z1254⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7622 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3460⟩,⟨⟨Z459,(R Z5292 u79 79),Z459,Z459⟩,⟨(R u93 Z1487 93),(R Z6855 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2612 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3758⟩,⟨⟨Z921,Z5504,Z921,Z921⟩,⟨Z1826,(R Z7119 u92 92),Z1826,Z1826⟩,Z2867,(R Z4042 u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5978,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2115 109),(R (R Z7501 u24 24) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u60 Z3077 60) u64 64),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4507,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1091,Z6006,Z1091,Z1091⟩,⟨Z2136,(R Z7509 u24 24),Z2136,Z2136⟩,(R Z3180 u64 64)⟩,⟨⟨Z148,(R Z4839 u72 72),Z148,Z148⟩,⟨(R u93 Z1287 93),(R Z6482 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z7636 u24 24) u92 92) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3467⟩,⟨⟨(R Z483 u12 12),(R Z5299 u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1505 29),(R Z6873 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2617 113),(R Z7776 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩,⟨⟨Z926,Z5517,Z926,Z926⟩,⟨Z1831,Z7137,Z1831,Z1831⟩,Z2874,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4687,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,Z6138,Z1135,Z1135⟩,⟨Z2187,Z7525,Z2187,Z2187⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R Z218 u13 13),(R Z4892 u72 72),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1351,(R Z6574 u108 108),Z1351,Z1351⟩,⟨(R u113 Z2510 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3538⟩,⟨⟨(R Z536 u12 12),(R Z5347 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u96 Z1647 96),(R Z6979 u24 24),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u49 Z2682 49),Z3837⟩,⟨⟨Z968,Z5573,Z968,Z968⟩,⟨Z1856,(R Z7208 u108 108),Z1856,Z1856⟩,(R u113 Z2939 113),(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4782 u72 72) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1171 u24 24),(R Z6250 u92 92),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2243,Z7555,Z2243,Z2243⟩,Z3341⟩,⟨⟨Z303,(R Z5212 u79 79),Z303,Z303⟩,⟨Z1383,(R Z6736 u24 24),Z1383,Z1383⟩,⟨(R u49 Z2529 49),(R Z7697 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3596⟩,⟨⟨(R u14 Z688 14),Z5425,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u102 Z1749 102),(R Z7067 u64 64),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2778,Z3879⟩,⟨⟨Z997,(R Z5688 u112 112),Z997,Z997⟩,⟨(R u102 Z1969 102),Z7318,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2992,Z4330⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4808 u72 72) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1228,(R Z6406 u92 92),Z1228,Z1228⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7590 u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3418⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5243 u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R (R Z6838 u64 64) u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2578 49),Z7735,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5468 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1808 103),Z7105,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u127 (R u103 Z2830 103) 127),(R Z4021 u72 72)⟩,⟨⟨Z1034,(R Z5843 u112 112),Z1034,Z1034⟩,⟨Z2047,(R Z7370 u108 108),Z2047,Z2047⟩,(R Z3049 u124 124),(R Z4401 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4576,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z6034,Z1114,Z1114⟩,⟨Z2156,(R Z7513 u92 92),Z2156,Z2156⟩,Z3195⟩,⟨⟨(R Z163 u12 12),(R Z4845 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1304,(R Z6498 u92 92),Z1304,Z1304⟩,⟨(R Z2457 u16 16),(R (R Z7640 u24 24) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3496⟩,⟨⟨(R u76 Z500 76),(R Z5308 u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1509 29),Z6946,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2646 60),Z7785,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3774⟩,⟨⟨Z932,Z5526,Z932,Z932⟩,⟨Z1835,Z7143,Z1835,Z1835⟩,Z2880,(R Z4214 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4704 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,Z6170,Z1143,Z1143⟩,⟨Z2198,Z7536,Z2198,Z2198⟩,Z3320⟩,⟨⟨Z247,(R Z5193 u79 79),Z247,Z247⟩,⟨(R Z1356 u92 92),Z6610,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2514 113),(R Z7665 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3570⟩,⟨⟨(R u76 Z547 76),(R Z5377 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7002 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2734,Z3859⟩,⟨⟨Z972,Z5582,Z972,Z972⟩,⟨(R Z1865 u108 108),(R Z7229 u24 24),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u60 Z2949 60),Z4262⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4789 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,Z6274,Z1180,Z1180⟩,⟨(R u60 Z2248 60),(R Z7569 u24 24),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3359⟩,⟨⟨Z314,(R Z5218 u79 79),Z314,Z314⟩,⟨Z1400,(R Z6794 u24 24),Z1400,Z1400⟩,⟨(R u113 Z2549 113),(R (R Z7704 u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5431,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u102 Z1755 102),Z7085,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2787,(R Z3986 u72 72)⟩,⟨⟨Z1004,Z5703,Z1004,Z1004⟩,⟨(R u102 (R Z1974 u101 101) 102),Z7324,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R Z2996 u124 124),(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4816 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1234,Z6426,Z1234,Z1234⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R Z7605 u108 108),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,Z3427⟩,⟨⟨(R u1 Z414 1),(R Z5254 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1473 29),Z6842,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2589 49),Z7742,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩,⟨⟨Z894,Z5490,Z894,Z894⟩,⟨Z1819,(R Z7110 u24 24),Z1819,Z1819⟩,Z2841,(R Z4025 u72 72)⟩,⟨⟨(R Z1039 u92 92),(R Z5855 u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z7490 u92 92),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u60 Z3062 60),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1119 u24 24),(R Z6058 u92 92),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2162,(R Z7517 u92 92),Z2162,Z2162⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z167 u12 12),(R (R Z4863 u72 72) u112 112),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1321,(R Z6514 u92 92),Z1321,Z1321⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7644 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3505⟩,⟨⟨Z524,Z5328,Z524,Z524⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z6952 u108 108),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2667,(R Z7818 u108 108),Z2667,Z2667⟩,Z3820⟩,⟨⟨Z941,Z5545,Z941,Z941⟩,⟨Z1839,(R (R Z7157 u64 64) u108 108),Z1839,Z1839⟩,Z2885,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4770 u72 72) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,(R Z6190 u92 92),Z1147,Z1147⟩,⟨Z2212,Z7542,Z2212,Z2212⟩,Z3326⟩,⟨⟨(R u14 Z261 14),(R Z5201 u79 79),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1360,(R (R Z6650 u64 64) u108 108),Z1360,Z1360⟩,⟨(R u113 Z2518 113),(R (R Z7671 u24 24) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3577⟩,⟨⟨(R Z564 u79 79),Z5401,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7054,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2747,Z3866⟩,⟨⟨Z984,(R Z5633 u112 112),Z984,Z984⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z7258 u108 108),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u60 Z2962 60),(R Z4296 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4795 u72 72),Z88,Z88⟩,⟨Z1187,Z6362,Z1187,Z1187⟩,⟨(R u60 Z2256 60),(R Z7575 u24 24),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3385⟩,⟨⟨(R u103 Z342 103),(R Z5229 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z6817 u64 64),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u113 Z2553 113),(R (R Z7711 u64 64) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3642⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5438 u112 112),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1773,Z7089,Z1773,Z1773⟩,(R (R Z2812 u39 39) u63 63),(R Z3998 u72 72)⟩,⟨⟨Z1016,Z5775,Z1016,Z1016⟩,⟨(R u103 Z2013 103),(R (R Z7336 u24 24) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u60 Z3003 60),Z4362⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4822 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1242 96),(R (R Z6451 u24 24) u92 92),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7611 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3455⟩,⟨⟨(R u65 Z446 65),(R (R Z5272 u79 79) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6849 u108 108),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2603 113),(R Z7749 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3739⟩,⟨⟨Z907,Z5497,Z907,Z907⟩,⟨Z1823,(R Z7115 u24 24),Z1823,Z1823⟩,(R Z2861 u64 64),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u29 Z1044 29),Z5954,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2089 45),Z7495,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3072 60),(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R Z6098 u64 64),Z1125,Z1125⟩,⟨(R Z2183 u108 108),(R (R Z7521 u64 64) u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u76 Z182 76),(R Z4885 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1329,(R Z6542 u108 108),Z1329,Z1329⟩,⟨(R u49 Z2505 49),(R Z7652 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨Z530,(R Z5335 u112 112),Z530,Z530⟩,⟨(R u29 Z1564 29),(R (R Z6971 u24 24) u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2677,Z3825⟩,⟨⟨Z959,(R Z5567 u112 112),Z959,Z959⟩,⟨Z1848,(R Z7203 u24 24),Z1848,Z1848⟩,(R u113 Z2927 113),(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4777 u72 72) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1165,(R Z6230 u64 64),Z1165,Z1165⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7546 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3333⟩,⟨⟨(R u102 Z292 102),(R Z5206 u79 79),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1370,Z6674,Z1370,Z1370⟩,⟨(R u49 Z2525 49),(R (R Z7681 u24 24) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5410 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1734 u38 38),Z7059,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u102 Z2770 102),Z3875⟩,⟨⟨Z989,(R Z5643 u112 112),Z989,Z989⟩,⟨(R u102 Z1965 102),(R Z7309 u92 92),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2982,Z4313⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4801 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u95 95),Z6378,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u45 Z2299 45),(R Z7582 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3399⟩,⟨⟨Z357,(R Z5237 u79 79),Z357,Z357⟩,⟨(R u60 Z1417 60),(R (R Z6822 u24 24) u108 108),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2557 113),(R (R Z7726 u64 64) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5448,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1791 u39 39),(R Z7095 u24 24),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u103 Z2823 103),(R Z4009 u72 72)⟩,⟨⟨Z1025,Z5784,Z1025,Z1025⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z7345 u92 92),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,Z3041,Z4370⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4832 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R Z6466 u24 24) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7631 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3462⟩,⟨⟨(R u14 Z465 14),(R (R Z5293 u79 79) u112 112),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1493 93),(R Z6856 u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2613 113),(R Z7769 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩,⟨⟨Z922,Z5511,Z922,Z922⟩,⟨Z1827,(R Z7120 u92 92),Z1827,Z1827⟩,Z2868,(R Z4043 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R Z5982 u24 24),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2116 109),(R Z7503 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u60 Z3078 60) u64 64),(R Z4493 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24638 ok24638)

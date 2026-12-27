import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s27055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 1026919682161262724) (lf 123157382692916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 1130504672546062372) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 135249997512726) (lf 7986798631) (lf 7986798631))) (node (node (lf 40133852209159) (lf 3359103) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384938639) (lf 105563585839132) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1130537662458789992) (lf 14430134419) (lf 14430134419)) (node (lf 1153052362330144976) (lf 140750776959046) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 46731190542357) (lf 105563585798172) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 864791196093300788) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 7969741112153366380552) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852630077) (lf 9445777892120896274470) (lf 7852630077) (lf 7852630077))) (node (node (lf 48932092846089) (lf 98966247473176) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309023) (lf 1130531059349127182) (lf 4228309023) (lf 4228309023)) (node (lf 1585337444088873040) (lf 8707836057283482812428) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3260709))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 117661435084876) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1130533259983028262) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 8560226081394077073430) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 11543273516) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 864791194616905758) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 8559919828922833928200) (lf 119311307530389) (lf 119311307530389)) (node (lf 134706483601589) (lf 140753327095916) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670533) (lf 918841536971112478) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 137997836312584) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272277) (lf 8707745983091911983112) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 9076689904751377694788) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667668) (lf 112160655638556) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 565315) (lf 1130531059751780372) (lf 565315) (lf 565315)) (node (lf 942183) (lf 7674728318260832927758) (lf 942183) (lf 942183)) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 918817891967893528) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1130517868833275972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 135250937036836) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 13691543628) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447589) (lf 105565196288040) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 7305586267904576503816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577650871) (lf 9445561718239270469668) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 123151745089571) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455200006170) (lf 1130522262853320712) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 9445669789237164769288) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 9002947965552190685254) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 11677319208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 1130534358420930582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 127553281785876) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 954846689523990552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262753647902734) (lf 1153059506604736582) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1958125) (lf 135252279214136) (lf 1958125) (lf 1958125))) (node (node (lf 95668115988618) (lf 105563317362712) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772698647) (lf 1008922871206674472) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 130851011411976) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580601) (lf 8707691956389057855526) (lf 16443580601) (lf 16443580601))) (node (node (lf 6715326495144419672198) (lf 112155286896707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 1130517865075179532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761885) (lf 7969660049559096819724) (lf 761885) (lf 761885)) (node (lf 3424537) (lf 9076843033735778336848) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 117659287601196) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 16846028880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 7674737328758622568468) (lf 15638241477) (lf 15638241477)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3359063) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553314) (lf 116560447045686) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745161) (lf 1130531060825522212) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 9076536757075279380502) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740061028098481635332) (lf 3473791) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1581231) (lf 6420241643651337650206) (lf 1581231) (lf 1581231)) (node (lf 64327135158293) (lf 1130537662727225452) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 130855843250256) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321931657363) (lf 918841536836894748) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 954862082686779444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 9002758780282980319240) (lf 53332287332377) (lf 53332287332377)) (node (lf 8658018415) (lf 8560172056890246201400) (lf 8658018415) (lf 8658018415))) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 516127) (lf 1130538755930636302) (lf 516127) (lf 516127)) (node (lf 123709890961617) (lf 7305586271203111387150) (lf 123709890961617) (lf 123709890961617)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 123159664394326) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 1153059504457252902) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908967) (lf 8707836062781040951318) (lf 1908967) (lf 1908967))) (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 105563720056862) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 6051198663690790535176) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 140753863966836) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822122132367603810436) (lf 107213926793256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526455) (lf 1130480481410842632) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905638552) (lf 7674737322161552801800) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260675) (lf 8707800059272789360708) (lf 3260675) (lf 3260675))) (node (node (lf 237595) (lf 10603528222) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 1130538756333289492) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 9445624756539425865742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 783709902878392344) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 1130534361507938372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 108862791794726) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828892453707914) (lf 14228676692) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915996881045) (lf 105565330522152) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 8707538817509052563464) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896665) (lf 8560181053094384680996) (lf 16577896665) (lf 16577896665))) (node (node (lf 118207768879251) (lf 98960878886964) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548443) (lf 1130537656016338952) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 9445705818034183798792) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 8707836089169320017990) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 589864) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 16845668388) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876069) (lf 7231862348601457147924) (lf 1876069) (lf 1876069)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 3277175) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 864778000342958108) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 1130534362313244752) (lf 6510223433) (lf 6510223433)) (node (lf 2105583) (lf 118760409858116) (lf 2105583) (lf 2105583))) (node (node (lf 1543675923) (lf 918817891968114712) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 8264961094718503436332) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 6125057697579801018376) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248755897) (lf 7969885243834116915238) (lf 17248755897) (lf 17248755897))) (node (node (lf 7896026205551489900678) (lf 117653516124227) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499765) (lf 1130533258238197772) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 108861046964236) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 9445831958406169002064) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 12886327342) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 16846225512) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 8707800032884510294036) (lf 15906676901) (lf 15906676901)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 13691781196) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 1153011673150554139) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 9445561710542689075222) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205152083657170950) (lf 10940022812) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3691421747) (lf 6715398556030482104350) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 1153059509289091182) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 129756868477016) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 963856087936163868) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 954868686333313078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 7674674271766769500168) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 210015311740990) (lf 9445669815625443835960) (lf 210015311740990) (lf 210015311740990))) (node (node (lf 119307280507017) (lf 86871887822876) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 16845537300) (lf 12819292335) (lf 12819292335)) (node (lf 9445746397716005191888) (lf 91268994875406) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 6715326495137909162008) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871749) (lf 1130522266074546232) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 91270471270436) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 810742494416699432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 7674512142180183867400) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798679) (lf 7969741127546529169444) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957885309060) (lf 4832165923) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 10402988040) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 9002902895471056437256) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 8707836088069808390212) (lf 3350935) (lf 3350935))) (node (node (lf 1302683) (lf 100066161770526) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 1130504671606538262) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 8707908115977032499214) (lf 1876163) (lf 1876163)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 810731500642664472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449747471) (lf 1130517868967493702) (lf 7449747471) (lf 7449747471)) (node (lf 7449960495) (lf 130853024677926) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239499) (lf 15033983072) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759972) (lf 12885491752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617969311018801217558) (lf 91268592222216) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 17249001657) (lf 8707836070477622345764) (lf 17249001657) (lf 17249001657))) (node (node (lf 100615582834823) (lf 105565330522147) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564827) (lf 1130484879725854732) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 9076842994153359736840) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 9003056051943247773766) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 15033172008) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 16845832248) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 9002758786880050085908) (lf 7047258149) (lf 7047258149)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 85766739132444) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 1130531064315183192) (lf 1728595) (lf 1728595)) (node (lf 1941737) (lf 140750642741316) (lf 1941737) (lf 1941737))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1008911881190768684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 8560027915313891016712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153056760913395896) (lf 8560226090190170095654) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 31337759301653) (lf 1008918473160097859) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 1130485979371716622) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 135249326424076) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 8781713147352444665944) (lf 3408159) (lf 3408159))) (node (node (lf 29140078370853) (lf 117659421818926) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 16846323828) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 9445705824631253565460) (lf 1892455) (lf 1892455)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 13690830920) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162635) (lf 1130512369261789222) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266164902) (lf 7674737329858134196246) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9195012228) (lf 13087522846) (lf 9195012228) (lf 9195012228)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 102762974708232082422267924) (lf 76974940848136) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852433461) (lf 130857453863016) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525703317) (lf 819741998096760862) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 954875284074168396) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441764505) (lf 7305793433487435923464) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105569) (lf 7674737355146901635140) (lf 2105569) (lf 2105569))) (node (node (lf 119309428007061) (lf 98966515908636) (lf 119309428007061) (lf 119309428007061)) (node (lf 17248559295) (lf 1130511268542185492) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564909264) (lf 127552879132686) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3506477))) (node (node (node (lf 4630618117) (lf 3260771) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 810731499300388888) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 1130537659237564472) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 114360215797796) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049483) (lf 1597632) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740197) (lf 963864884028997672) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 9002677715489687502856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880279) (lf 9445480653445977653284) (lf 16577880279) (lf 16577880279))) (node (node (lf 30238650343447) (lf 112155286634531) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 1130504670667014152) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 8560226073697495678984) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 9445777908613570691140) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606868) (lf 116558836432926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115943860034904130) (lf 1130517865746268182) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 107762072190996) (lf 1892547) (lf 1892547)) (lf 3522871))) (node (node (node (lf 1543577607) (lf 3178869) (lf 1543577607) (lf 1543577607)) (node (lf 11611185293) (lf 7822239225953552613400) (lf 11611185293) (lf 11611185293)) (node (lf 1504262754050588742) (lf 1130533262130511942) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16040911023) (lf 108863999754296) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911367) (lf 89620398538776) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 117653516124200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 114358336749576) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985321) (lf 9003056033251550101540) (lf 17248985321) (lf 17248985321))) (node (node (lf 118208171532435) (lf 1008906378532118582) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 1130494775330652172) (lf 2056371) (lf 2056371)) (node (lf 761941) (lf 9445795890026731372552) (lf 761941) (lf 761941)) (node (lf 3227925) (lf 9445831952908610863174) (lf 3227925) (lf 3227925))) (node (node (lf 999903581552459926) (lf 12886310956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126458200121538) (lf 13288128539) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564549) (lf 8560117993903508357140) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 12819226791) (lf 783712101901647900) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 1130538760896692312) (lf 14430150867) (lf 14430150867)) (node (lf 17248886993) (lf 129755660517446) (lf 17248886993) (lf 17248886993))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 810743595270570030) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 9445471630853560107016) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 8707836071577133973542) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846103) (lf 86871619387416) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058205) (lf 1130504671069667342) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976316444752) (lf 7969885229540465754124) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3522847) (lf 8781713156148537688168) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 12080185396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874309) (lf 17181139072) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 114359276273686) (lf 7047274535) (lf 7047274535)) (lf 3457359))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 12886392886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 891802896575283236) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 7305649325995941199894) (lf 6912794663) (lf 6912794663))) (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (node (lf 8781505959233624260750) (lf 954848888547246108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 1130538761970434152) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 118761215164496) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 85766739353628) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 7527091336166825705524) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 8560036922513145774088) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711438234930348092) (lf 9445795906519405789222) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 10330573011789929414664) (lf 100065759117336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516151) (lf 1130533258372415502) (lf 516151) (lf 516151)) (node (lf 123710025179345) (lf 8707908114877520871436) (lf 123710025179345) (lf 123710025179345)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 123158993305676) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468997) (lf 1130534359494672422) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282128667113555558440) (lf 8707800033984021921814) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 13087637548) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 819741998432305182) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 5534662808028219293704) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 135255903092846) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 954849988058832926) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974297) (lf 138002668584987) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493337) (lf 9002893888271801679880) (lf 123709622493337) (lf 123709622493337)) (node (lf 3187075) (lf 9445624786226239815748) (lf 3187075) (lf 3187075))) (node (node (lf 7969822186296669536392) (lf 116558702215196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 581699) (lf 1130533258775068692) (lf 581699) (lf 581699)) (node (lf 942187) (lf 7969876223440722624526) (lf 942187) (lf 942187)) (lf 3506479))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 954846689523728408) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 1130522266879852612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 140748495257636) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 774704907278172292) (lf 13690830915) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103916265447573) (lf 98960878764072) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7674521149379438624776) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 8707745998485074772004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546404981246148614) (lf 94562832375852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 1130531058946473992) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 8560262102494514708488) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 9076734941847163109446) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873428) (lf 12080021544) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377247941) (lf 1130537656955863062) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 129752305074196) (lf 1990851) (lf 1990851)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3162487) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 963853888912949272) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1130522267685158992) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 140749837434936) (lf 16040927441) (lf 16040927441))) (node (node (lf 95668115988614) (lf 89620398800920) (lf 95668115988614) (lf 95668115988614)) (node (lf 65424767508519) (lf 1008923970718318632) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 134149546344456) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443449529) (lf 9445561719338782097446) (lf 16443449529) (lf 16443449529))) (node (node (lf 7895918115861830975622) (lf 112163272884296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 972862741059141644) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 82472767504396) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 9445777915210640457808) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 123156845821996) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 14496235547) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 7969885233938512265236) (lf 15638241445) (lf 15638241445)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135164195684672269221896) (lf 1130534359360454692) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 6789149499130388987926) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205143286557491204) (lf 3506559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581229) (lf 6715389548831227346974) (lf 1581229) (lf 1581229)) (node (lf 64327403610181) (lf 1153059509154873452) (lf 64327403610181) (lf 64327403610181)) (node (lf 13651122103080490516530) (lf 135253889826896) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 99516071190675) (lf 954852741669879836) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 963869282075738164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 9445480638052814864392) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986864191) (lf 7674737348549831868472) (lf 7986864191) (lf 7986864191))) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575607) (lf 1153059502846640142) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 7969669057857863204878) (lf 141302345474265) (lf 141302345474265)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 702645109585575960) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 1130511270958104632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908965) (lf 9445705825730765193238) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 918839887703670814) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 6789068426640514777096) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 140753998184566) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957885309074) (lf 100060054863912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639129) (lf 1130481580922486792) (lf 12416639129) (lf 12416639129)) (node (lf 761939) (lf 7969885227341442498568) (lf 761939) (lf 761939)) (node (lf 3285391) (lf 9076734940747651481668) (lf 3285391) (lf 3285391))) (node (node (lf 253979) (lf 94568603549726) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 10403102742) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 8707800029585975410702) (lf 1892581) (lf 1892581)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 7895990173451506008088) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436432455) (lf 1130537660042870852) (lf 5436432455) (lf 5436432455)) (node (lf 1067481769849749676) (lf 114360350015526) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980775231620) (lf 14362001475) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702859460757) (lf 100060390408232) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003799) (lf 9076473698983914684424) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896633) (lf 9076689887159191650340) (lf 16577896633) (lf 16577896633))) (node (node (lf 87421443301511) (lf 954862087988478004) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056381) (lf 1130538755527983112) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 8707908112678497615880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 9002983994349209714758) (lf 3244301) (lf 3244301))) (node (node (lf 1288063580369010710) (lf 13690830888) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1026932878448541828) (lf 11141341222) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 7969732111551181389844) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 3342711) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 7526983236581629083676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395977) (lf 1130537660848177232) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958097) (lf 127556503011396) (lf 1958097) (lf 1958097))) (node (node (lf 3422724115) (lf 918841536568459288) (lf 3422724115) (lf 3422724115)) (node (lf 65425170161703) (lf 918839888643194924) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 6789140484234552836104) (lf 135804653068487) (lf 135804653068487)) (node (lf 15638143161) (lf 8560181054193896308774) (lf 15638143161) (lf 15638143161))) (node (node (lf 7896026205551422750854) (lf 954875276826345539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 1130534357749841932) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 114358605185036) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 8707908156658962727000) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 11677532206) (lf 1400995) (lf 1400995)) (node (lf 48933703852103) (lf 15838961772) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 8560262109091584475156) (lf 16443547845) (lf 16443547845)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 14228652116) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053954476615417994) (lf 1153059504323035172) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 7305793441184017317910) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205152083657170948) (lf 10469531676) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 92487031301390908245950482) (lf 783713201413275678) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 1130538762775740532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 135254426697816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283283) (lf 963877533110681628) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 963870381587365942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 8560117987306438590472) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 210014640652350) (lf 9445705844422462865464) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119309428007063) (lf 10469310492) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292319) (lf 1130493676355878932) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 101164599672846) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 864778000074522648) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 1130531062167699512) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 101166076067876) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 1572899) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 94562832187432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 7969660047360073564168) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 8560036937906308562980) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 10939334696) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 16845438984) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 9076689871766028861448) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 9445705851019532632132) (lf 3416479) (lf 3416479))) (node (node (lf 1269907) (lf 12886196254) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 1130511268676403222) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 82473304375316) (lf 1876131) (lf 1876131)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 7896017195049270280216) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7449698375) (lf 972886377069330459) (lf 7449698375) (lf 7449698375)) (node (lf 909415) (lf 135251071254566) (lf 909415) (lf 909415))) (node (node (lf 3154370575) (lf 734172511369134104) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759956) (lf 117660629778472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 101164197019656) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577798361) (lf 9076770951952484466724) (lf 16577798361) (lf 16577798361))) (node (node (lf 118207768879239) (lf 105565330628662) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056383) (lf 1130485979237498892) (lf 2056383) (lf 2056383)) (node (lf 794717) (lf 9445777875628221857800) (lf 794717) (lf 794717)) (node (lf 3244303) (lf 9076843028238220197958) (lf 3244303) (lf 3244303))) (node (node (lf 122606218043535) (lf 95669054717996) (lf 122606218043535) (lf 122606218043535)) (node (lf 5839069255) (lf 13153894427) (lf 5839069255) (lf 5839069255)) (node (lf 7852630117) (lf 7231952420594004721684) (lf 7852630117) (lf 7852630117)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943849737030778894) (lf 918820090991149084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 1130533263338471512) (lf 5839167571) (lf 5839167571)) (node (lf 17248919761) (lf 114362497499206) (lf 17248919761) (lf 17248919761))) (node (node (lf 14161191059) (lf 1008889885857701912) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 963864884029227052) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 8707601867903835865096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1108019664322756792) (lf 8707800042780114944038) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48929945346069) (lf 963886874261880899) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 16845488142) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 140746884644876) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 9003074076237361938520) (lf 3440927) (lf 3440927))) (node (node (lf 55528357437477) (lf 123156980039726) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 16509747227) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 8707908119275567382548) (lf 7449944167) (lf 7449944167)) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 14227767368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 1130517866820010022) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 7969885235038023893014) (lf 1908841) (lf 1908841))) (node (node (lf 83572078723204) (lf 1335336) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 7231754255613330292744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 135255500439656) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190661) (lf 105563720015902) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 963886881375436884) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272279) (lf 7674728314962298044424) (lf 15101272279) (lf 15101272279)) (node (lf 2105537) (lf 7969885260326791331908) (lf 2105537) (lf 2105537))) (node (node (lf 119309428007049) (lf 100066027552796) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559225) (lf 1130512368053829652) (lf 12953559225) (lf 12953559225)) (node (lf 1153045214430691536) (lf 130851414065166) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3522861))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 819738698689347608) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1130538758749208632) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 118758262374436) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093899) (lf 1335368) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740181) (lf 1008900880973791272) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 9445399573259522048008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 8560118002699601379364) (lf 16577880247) (lf 16577880247))) (node (node (lf 47830836387863) (lf 112163272884264) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 1130511267736879112) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 8707800026287440527368) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 7969930297422576746566) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606860) (lf 117658348077086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926090784102505085681668) (lf 1130522263792844822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 108861583835156) (lf 1892515) (lf 1892515)) (lf 3178809))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 105563317403672) (lf 15906218149) (lf 15906218149)) (node (lf 1504246260973486094) (lf 1130534361642156102) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 131407344877742) (lf 114361557975096) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 810737553325326360) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 123151745351720) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 118756383326216) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248985305) (lf 9445777891021384646692) (lf 17248985305) (lf 17248985305))) (node (node (lf 100615985488007) (lf 12885491779) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 1130504670935449612) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 9445804897225986129928) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 8707836094666878156880) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459918) (lf 11543314476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117661100425350) (lf 13288824902) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852564517) (lf 7305793440084505690132) (lf 7852564517) (lf 7852564517)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 6715425576528734748700) (lf 11745419407) (lf 11745419407)) (node (lf 16309199059) (lf 1153059507812696152) (lf 16309199059) (lf 16309199059)) (node (lf 2105577) (lf 130855172161606) (lf 2105577) (lf 2105577))) (node (node (lf 1220629) (lf 783712101566103580) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 864791195690647598) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 6789149491433807593480) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 9445705834526858215462) (lf 2056427) (lf 2056427))) (node (node (lf 31337759285257) (lf 10200875032) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 1130511268139532302) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 9445624755439914237964) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178789) (lf 9003074085033454960744) (lf 3178789) (lf 3178789))) (node (node (lf 810742502000967812) (lf 112162266251316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 17181925504) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 118757322850326) (lf 7986864231) (lf 7986864231)) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 12214403126) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1130512369127571492) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 7969732112650693017622) (lf 16040927463) (lf 16040927463))) (node (node (lf 40134925950981) (lf 3408255) (lf 40134925950981) (lf 40134925950981)) (node (lf 12953444525) (lf 86866250760222) (lf 12953444525) (lf 12953444525)) (node (lf 1744981) (lf 1153059508886437992) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 127557308317776) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801187861) (lf 107212853280796) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 105565196451892) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 8707610875103090622472) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711438234393477180) (lf 7305793459875714990136) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 10330573028832560988180) (lf 12886147096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228243487) (lf 1130534357884059662) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 9445795892225754628108) (lf 141302345490649) (lf 141302345490649)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 117661971955796) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 1130537658029604902) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059530792) (lf 9445669796933746163734) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 5033287691) (lf 11677319203) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412517) (lf 7527091324072197799966) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 7305550239107557474312) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 140753461313646) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136283269) (lf 1008893184392585246) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 138004682096667) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 9076680864566774104072) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850667656) (lf 117658213859356) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 614467) (lf 1130534358286712852) (lf 614467) (lf 614467)) (node (lf 876611) (lf 7969885230639977381902) (lf 876611) (lf 876611)) (lf 3522863))) (node (node (node (lf 11074084997) (lf 3260777) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 963853888912687128) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 1130531062973005892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 101166210285606) (lf 15906726093) (lf 15906726093))) (node (node (lf 918820095354028164) (lf 13691805772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973625493) (lf 918833285130780712) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 7969669054559328321544) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001717) (lf 9002893903664964468772) (lf 17249001717) (lf 17249001717))) (node (node (lf 87421443301523) (lf 107213927022636) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 1130533257969762312) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 8707836055084459556872) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 9445669823322025230406) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 12214255656) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747289221) (lf 1130538756467507222) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 135249863294996) (lf 1990819) (lf 1990819)) (lf 3440955))) (node (node (node (lf 2617434119) (lf 3211639) (lf 2617434119) (lf 2617434119)) (node (lf 34637770711055) (lf 6420178592157042720796) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448841) (lf 1130531063778312272) (lf 5436448841) (lf 5436448841)) (node (lf 1958121) (lf 108864805060676) (lf 1958121) (lf 1958121))) (node (node (lf 783713206178758790) (lf 83567716098072) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 864791195556429868) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 135249057988616) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248887001) (lf 8707745999584586399782) (lf 17248887001) (lf 17248887001))) (node (node (lf 7896026205551489900690) (lf 116559171977288) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 1130522263121756172) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 90169349013516) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 9003074071839315427408) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 98967723868206) (lf 417827) (lf 417827)) (node (lf 48933166964805) (lf 14496784472) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 8560181044298291658772) (lf 16443613413) (lf 16443613413)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 630859) (lf 1130537657895387172) (lf 630859) (lf 630859)) (node (lf 16577847527) (lf 8560036930209727168534) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205152082650513412) (lf 10939990040) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12886327468) (lf 7527046288075924013086) (lf 12886327468) (lf 12886327468)) (node (lf 48933972254741) (lf 1130537662861443182) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 140751448047696) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 954848888547205148) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 105565330669622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 7231952413996934955016) (lf 53332287234073) (lf 53332287234073)) (node (lf 210015311806574) (lf 8707755016679445807160) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 119307280507029) (lf 117657945423896) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575599) (lf 1130485979774369812) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 9076473702282449567758) (lf 141302345474257) (lf 141302345474257)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 6420178589958019465240) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082885) (lf 1130512370469748792) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 8707908120375079010326) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 12080930868) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 954849988058873886) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 7231790284410349322248) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896983) (lf 6789149506826970382372) (lf 7986896983) (lf 7986896983))) (node (node (lf 7822230218758660702340) (lf 107214597963816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 1130484879457419272) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558296054108602394) (lf 8560181037701221892104) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3293443) (lf 9445669822222513602628) (lf 3293443) (lf 3293443))) (node (node (lf 221203) (lf 95668115193886) (lf 221203) (lf 221203)) (node (lf 1663171) (lf 16845553686) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 8707836058382994440206) (lf 1925349) (lf 1925349)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059428) (lf 6715425574329711493144) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449747527) (lf 1130538759554515012) (lf 7449747527) (lf 7449747527)) (node (lf 1957999) (lf 118758396592166) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322458773) (lf 918834384642424872) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 9445408580458776805384) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 9445624768634053771300) (lf 17249001705) (lf 17249001705))) (node (node (lf 100615985504407) (lf 954862082686738484) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564851) (lf 1153059502443986952) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8781695088973470040072) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 9445705852119044259910) (lf 3260685) (lf 3260685))) (node (node (lf 1288063580369010702) (lf 14227767336) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1026937276495052932) (lf 16845684774) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 8560027921910960783380) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 11142328842320922066958) (lf 7822131141761518780444) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101206733) (lf 1130538760359821392) (lf 15101206733) (lf 15101206733)) (node (lf 17248919785) (lf 129755526299716) (lf 17248919785) (lf 17248919785))) (node (node (lf 5570207763) (lf 954852741401444376) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 954868685662224428) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 7305649318299359805448) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913527000) (lf 8707755006783841157158) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1253401) (lf 954875284275494988) (lf 1253401) (lf 1253401)) (node (lf 499757) (lf 1130537656284774412) (lf 499757) (lf 499757)) (node (lf 14832738461) (lf 127552744914956) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 9076843038133824847960) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 112161863598126) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 16846258284) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 8707836061681529323540) (lf 16443547813) (lf 16443547813)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 14362869846) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 1130504672680280102) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 7674728322658879438870) (lf 16577781927) (lf 16577781927))) (node (node (lf 83572078723204) (lf 13087506460) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282405043) (lf 7527055295275178770462) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 1153059509691744372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 140751984918616) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 1008892084880957468) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 116561118134344) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 8707691939896383438856) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105473) (lf 8707908139066776682552) (lf 2105473) (lf 2105473))) (node (node (lf 101715094446217) (lf 94568469331996) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 1130494775867523092) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 108861181181966) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 7181017131) (lf 711652308840333336) (lf 7181017131) (lf 7181017131)) (node (lf 121510062301381) (lf 1130533261190987832) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 107763145932836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797112474035109892) (lf 1573027) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93091568025198314593337364) (lf 918828887084204072) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 8559955857719852957704) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 8707610890496253411364) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044108140563) (lf 4832387112) (lf 17044108140563) (lf 17044108140563)) (node (lf 864792845495992472) (lf 1130493675550572552) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 9445624753240890982408) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 8707908145663846449220) (lf 3449251) (lf 3449251))) (node (node (lf 1269899) (lf 10603790366) (lf 1269899) (lf 1269899)) (node (lf 55531042086981) (lf 891795194289283094) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 90169885884436) (lf 1925351) (lf 1925351)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 11611234469) (lf 864791194214252568) (lf 11611234469) (lf 11611234469)) (node (lf 7449698319) (lf 1130522267014070342) (lf 7449698319) (lf 7449698319)) (node (lf 909359) (lf 140748629475366) (lf 909359) (lf 909359))) (node (node (lf 9961448981879698046982) (lf 702645109250031640) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 112155286896680) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 107761266884616) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577798329) (lf 9445705833427346587684) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782161559) (lf 100060390514742) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 10403020812) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 8781713103371979554824) (lf 6510321693) (lf 6510321693)) (node (lf 3522835) (lf 9445777909713082318918) (lf 3522835) (lf 3522835))) (node (node (lf 855771350710796430) (lf 98967589650476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821732469624815622) (lf 13154607172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 7305739396888977145876) (lf 7315693637) (lf 7315693637)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 954848888546983964) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 1130534362850115672) (lf 5704933395) (lf 5704933395)) (node (lf 2105581) (lf 118760544075846) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 711654507528044572) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1008900880974020652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 8781388844198808289288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153056760108089528) (lf 9445669805729839185958) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 31337759301641) (lf 1008922871206674499) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 1130493675953225742) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 8707601870102859120652) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 9445804941206451241048) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414894044227608610) (lf 100067638165556) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259986953) (lf 16510050422) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 101165136543766) (lf 7986815079) (lf 7986815079)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 14362001480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 1130522264866586662) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 8560181045397803286550) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10201669766) (lf 1597480) (lf 10201669766) (lf 10201669766)) (node (lf 16308953267) (lf 810734799177547806) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 7305541231908302716936) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662549) (lf 140753058660456) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136316053) (lf 86866250981406) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638497305) (lf 954875276826345544) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509721) (lf 7969876220142187741192) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248821441) (lf 8560181070686570725444) (lf 17248821441) (lf 17248821441))) (node (node (lf 828746454143238280) (lf 12886179868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17248559289) (lf 1130517865612050452) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 135249460641806) (lf 843877) (lf 843877)) (lf 3359023))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 105563317141528) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1153059505665212472) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930564993069) (lf 127554355527716) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 95118293049477) (lf 589891) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 95662343831592) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 82472499068936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 8781478931584518651940) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 116559171977256) (lf 47832447000599) (lf 47832447000599)) (node (lf 516123) (lf 1130512367248523272) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 8781587002582412951560) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 8560226107782356140102) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 123155906297886) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 1130531059885998102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 114359142055956) (lf 1990891) (lf 1990891)) (lf 3211577))) (node (node (node (lf 4764803079) (lf 3228021) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 954868684320047128) (lf 15906218125) (lf 15906218125)) (node (lf 1504262754050588686) (lf 1130537660177088582) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16040960233) (lf 118759604551736) (lf 16040960233) (lf 16040960233))) (node (node (lf 86871016292486) (lf 810731500307120152) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772796967) (lf 954875276826345512) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 127552476479496) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248985273) (lf 9445795905419894161444) (lf 17248985273) (lf 17248985273))) (node (node (lf 118208171532423) (lf 116561118134339) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 1130511268005314572) (lf 2056363) (lf 2056363)) (node (lf 761933) (lf 9445831918823750402056) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 9445705857616602398800) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140077751713934) (lf 112161729380396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126457193447558) (lf 16845946950) (lf 126457193447558) (lf 126457193447558)) (node (lf 6778560549) (lf 7674728321559367811092) (lf 6778560549) (lf 6778560549)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 810733699665920028) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1130533264412213352) (lf 14295916691) (lf 14295916691)) (node (lf 1908945) (lf 134153707094086) (lf 1908945) (lf 1908945))) (node (node (lf 46731190509587) (lf 810733699330375708) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 7305658325498614562824) (lf 48934106603593) (lf 48934106603593)) (node (lf 8658002029) (lf 8707908129171172032550) (lf 8658002029) (lf 8658002029))) (node (node (lf 48929945329673) (lf 94568200896536) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 1130512367651176462) (lf 1564735) (lf 1564735)) (node (lf 1585337444088905816) (lf 8707800028486463782924) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3195173) (lf 9445795942803289505896) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682631049378) (lf 116560312827956) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745221) (lf 1130494776941264932) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 127553416003606) (lf 7449927719) (lf 7449927719)) (lf 3539279))))) (node (node (node (node (node (lf 548871) (lf 3539285) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 112162400469046) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 1130522264732368932) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 8560027923010472411158) (lf 16577798375) (lf 16577798375))) (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433773) (lf 1008893184392364062) (lf 1433773) (lf 1433773)) (node (lf 64327135158341) (lf 1130534364192292972) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 129756331606096) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840614172431630340) (lf 918820090991370268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 918839889180065844) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 8781397851398063046664) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711431637323710524) (lf 7674728341350577111096) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10330573028832560971784) (lf 10201137176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516143) (lf 1130537656418992142) (lf 516143) (lf 516143)) (node (lf 141302345490641) (lf 82472901722126) (lf 141302345490641) (lf 141302345490641)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 123159530176596) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947140) (lf 1130538757541249062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353596925313064) (lf 8560262110191096102934) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 8264961087021922041886) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510599237829) (lf 81372987424776) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443416757) (lf 135256305746036) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 94560953106467) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719513) (lf 138005219033115) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272217) (lf 9445615746041636225032) (lf 15101272217) (lf 15101272217)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847))) (node (node (lf 972878684850651272) (lf 123155772080156) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 680003) (lf 1130537656821645332) (lf 680003) (lf 680003)) (node (lf 942147) (lf 9076689875064563744782) (lf 942147) (lf 942147)) (lf 3277107))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 1008889885857480728) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854107422429315212) (lf 1130533261996294212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 107763280150566) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 14227767363) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 954862082686615592) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 8559964864919107715080) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896681) (lf 7969885242734605287460) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615582834835) (lf 954858784151855150) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548459) (lf 1130534357481406472) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 9076770936559321677832) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 8560262136579375169606) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 1572904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276964839618) (lf 11007123492) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8929278100447367282850) (lf 140747421515796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 61027123585063) (lf 6715326497336932417564) (lf 61027123585063) (lf 61027123585063)) (node (lf 6510223437) (lf 1130533262801600592) (lf 6510223437) (lf 6510223437)) (node (lf 17248936145) (lf 114362363281476) (lf 17248936145) (lf 17248936145))) (node (node (lf 1204243) (lf 918823944382414872) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 7527091331768779194412) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 140746616209416) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 9002893904764476096550) (lf 17248886969) (lf 17248886969))) (node (node (lf 7896026202252887867526) (lf 116553870278723) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 1130531059214909452) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 101164465455116) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 9445795929609149972560) (lf 3440925) (lf 3440925))) (node (node (lf 1351843) (lf 100067235512366) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 16846094424) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 9445624759837960749076) (lf 15906676933) (lf 15906676933)) (lf 3375433)))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1572936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 1130538757407031332) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 8781478923887937257494) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869319544422404) (lf 10201096216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 1130538762373087342) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 127557845188696) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 954870333855924252) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 918839889314283574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565912) (lf 7305739390291907379208) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 210015311806526) (lf 8560226100085774745656) (lf 210015311806526) (lf 210015311806526))) (node (node (lf 101715094462601) (lf 123155503644696) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 10403086356) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 90169483231246) (lf 141302345441489) (lf 141302345441489)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 6641539518842936737816) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 1130517868027969592) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960523) (lf 9076843001849941131286) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 8265096195010743402526) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 7305577260705321746440) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896951) (lf 7305658340891777351716) (lf 7986896951) (lf 7986896951))) (node (node (lf 7822230220957683957892) (lf 12885229603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 1130485978969063432) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 8707754990291166740488) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163))) (node (node (lf 1286299) (lf 98966650126366) (lf 1286299) (lf 1286299)) (node (lf 1728707) (lf 1130493676490096662) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 9076770939857856561166) (lf 1990885) (lf 1990885)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3260781) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 864790094702608408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436399631) (lf 1153059506470518852) (lf 5436399631) (lf 5436399631)) (node (lf 909419) (lf 127554489745446) (lf 909419) (lf 909419))) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 954863182198259752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788998) (lf 90169080578056) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249001689) (lf 8560262117887677497380) (lf 17249001689) (lf 17249001689))) (node (node (lf 118208171548823) (lf 1008905279020490804) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564843) (lf 1130481581190922252) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 9003056017858387312648) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 8707908146763358076998) (lf 3293453) (lf 3293453))) (node (node (lf 10551816850382935736334) (lf 14362001448) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670172895966150788) (lf 12349300792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9002749779680795328532) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 810733698323644444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15034097868) (lf 1153059507275825232) (lf 15034097868) (lf 15034097868)) (node (lf 15906709713) (lf 135253084520516) (lf 15906709713) (lf 15906709713))) (node (node (lf 82814444134824463330082835) (lf 954846689523949592) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 963875884916981804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 7969732104954111623176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913526968) (lf 9445624769733565399078) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 13745439023113) (lf 963882483530252364) (lf 13745439023113) (lf 13745439023113)) (node (lf 499741) (lf 1130538755796418572) (lf 499741) (lf 499741)) (node (lf 15101321431) (lf 130851279847436) (lf 15101321431) (lf 15101321431)) (node (lf 3359007) (lf 9445777919608686968920) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 116559910174766) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 16846274670) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 9002983966861419020308) (lf 15369543845) (lf 15369543845)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652258) (lf 15033958496) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921925) (lf 1130511269750145062) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 8560172038198548529174) (lf 15503777959) (lf 15503777959))) (node (node (lf 83572078723204) (lf 10603749406) (lf 83572078723204) (lf 83572078723204)) (node (lf 12148170899) (lf 7822203200455068467230) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 5460866824533992112136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679253) (lf 129757942218856) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516339658901) (lf 810734798842003486) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813353) (lf 117660629778504) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384981) (lf 9445561702846107680776) (lf 14564384981) (lf 14564384981)) (node (lf 1056865) (lf 9445777902016500924472) (lf 1056865) (lf 1056865))) (node (node (lf 119307280490633) (lf 95667980976156) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575609) (lf 1130504671472320532) (lf 12953575609) (lf 12953575609)) (node (lf 1153045214564942032) (lf 114358739402766) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (node (lf 7181033515) (lf 7822131139562495524888) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323589) (lf 1130534360702631992) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 108862657576996) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270128132100) (lf 1572931) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593222676) (lf 954857684640038952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 8707529810309797806088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798700558169410289718) (lf 9002758795676143108132) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238247673875) (lf 13086818344) (lf 30238247673875) (lf 30238247673875)) (node (lf 499755) (lf 1130494775062216712) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 7969930263337716285448) (lf 1810587) (lf 1810587)) (node (lf 3482023) (lf 9076843027138708570180) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 112160789856286) (lf 1286173) (lf 1286173)) (node (lf 46734412128261) (lf 1130512368188047382) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 101165002326036) (lf 1990887) (lf 1990887)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3539315) (lf 1006706695) (lf 1006706695)) (node (lf 12684992677) (lf 819738699897421848) (lf 12684992677) (lf 12684992677)) (node (lf 7449665551) (lf 1130531063107223622) (lf 7449665551) (lf 7449665551)) (node (lf 16040943791) (lf 107764488110136) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911371) (lf 711652308504789016) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 116553870278696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 108860778528776) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577667257) (lf 8707908128071660404772) (lf 16577667257) (lf 16577667257))) (node (node (lf 100615985488019) (lf 954863182198366262) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 16845471756) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 9003074032256896827400) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 9445795924111591833670) (lf 3195157) (lf 3195157))) (node (node (lf 999886538786652302) (lf 100067101294636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 127008023044231) (lf 16845930564) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 7969822183543728963604) (lf 7315693605) (lf 7315693605)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 7527046286976412385308) (lf 11745452175) (lf 11745452175)) (node (lf 102158438002440724053245970) (lf 1130537661385048152) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1941713) (lf 127556637229126) (lf 1941713) (lf 1941713))) (node (node (lf 14161207443) (lf 774704902311346204) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8265105209906579554348) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 9002749773083725561864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153055660596461752) (lf 8560262118987189125158) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 48929945346057) (lf 85772107743256) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 1130494775464869902) (lf 12685058221) (lf 12685058221)) (node (lf 70925010280529) (lf 8707610877302113878028) (lf 70925010280529) (lf 70925010280529)) (node (lf 3490079) (lf 9445831962804215513176) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 12886376500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 16846340214) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 108861718052886) (lf 7047274567) (lf 7047274567)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 15033172040) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 1130531060959739942) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760168) (lf 9445624760937472376854) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10201669764) (lf 11544059948) (lf 10201669764) (lf 10201669764)) (node (lf 8929043885775664726162) (lf 7527082316872943042590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 7969624018563054534664) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662517) (lf 135255768875116) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 918821190502998046) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511025036863824265240) (lf 963886874261880904) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 8560172030501967134728) (lf 14564384921) (lf 14564384921)) (node (lf 17248821441) (lf 8707755023276515573828) (lf 17248821441) (lf 17248821441))) (node (node (lf 972861642219094152) (lf 10469572636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151800) (lf 1130522263658627092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827427) (lf 140747018862606) (lf 827427) (lf 827427)) (lf 3408175))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 83567715876888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 1130512371275055172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 130852890460196) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479093893) (lf 1597512) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 819754091852234792) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 7231799291609604079624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 9076626836764408348708) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836371475) (lf 117660831105064) (lf 47830836371475) (lf 47830836371475)) (node (lf 417835) (lf 1130517864806744072) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 9076734907762302648328) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 8707800060372300988486) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 11543085096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 1130533258909286422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 118757188632596) (lf 1925315) (lf 1925315)) (lf 3277113))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 963875883574804504) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504262754050555918) (lf 1130538759688732742) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16040960209) (lf 127555697705016) (lf 16040960209) (lf 16040960209))) (node (node (lf 95667109314694) (lf 819738699561877528) (lf 95667109314694) (lf 95667109314694)) (node (lf 34638441930791) (lf 963886874261880872) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 129751499767816) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443580633) (lf 8560118003799113007142) (lf 16443580633) (lf 16443580633))) (node (node (lf 118209782210711) (lf 123158187999299) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 1130512367516958732) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 6789068428839538032652) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 8707908152260916215888) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 116559775957036) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 13959913552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 7969876226739257507860) (lf 16443580645) (lf 16443580645)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 16040452239) (lf 864791194482688028) (lf 16040452239) (lf 16040452239)) (node (lf 16309215443) (lf 1130534363923857512) (lf 16309215443) (lf 16309215443)) (node (lf 2105553) (lf 135253218738246) (lf 2105553) (lf 2105553))) (node (node (lf 29139004497941) (lf 819740898585133084) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 963865983540854830) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 7674593206973476683784) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852630109) (lf 9003056034351061729318) (lf 7852630109) (lf 7852630109))) (node (node (lf 48932092846101) (lf 95667712540696) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309039) (lf 1130517865209397262) (lf 4228309039) (lf 4228309039)) (node (lf 1585337444088905808) (lf 9445669791436188024844) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3227941)) (node (node (lf 1026915284114751620) (lf 117659824472116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 828752495148040219) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 129752439291926) (lf 7986798663) (lf 7986798663)) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p27055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ee21d84330a951396272854aa19b017485c486b8f9a21aa41ac871106a16a2865c1e904351cbe39787d890c721bc431505583c2016c049c60120a9024604880010125432617f821aa18f0e8401983be9ff7062c7fd50bf875242fa862c7650ee1410611e83608fa741043e950c3806613da860c1e10c020bb410650bf80a20f3285ec1e10c06083285dc60b201942e61d185ff098a0f5285bc19b0139212642487908f170b8415690230f1542d6006801d0bd612ac1e645bd8bf20b843c5903f0b7942ce2568128a16320943c750af8fc642a6854861ca15b14ec21f50ab84ba10f406345bd8b96188a26ec60d0d8616f432d44d989ba13642a550a9904a211a853d033107d13de1d085d909160efa27ac4f50a7213da7ebc07d1fad429628c90a388f213ca850c68d0bd6171a84fc48d077d42762f584ab20693e3e1d48f8ea1370bb43c548498f9a212430f50998bfe13341ea5097a0ee017484ac847205b023c3a1c8250e850c460c8902c861f0c3c1a68310a04f010482e486783be409a3c5c1e121211d4e06a878b10ce1d4a849c00d02c542462fc806504190f661d583d8a11f0784074817105c208340a1908d8f1a1d7e429875e85b301dc1ee42d585b20d1416a508b8ac615bc2c94fc980fa3f22844c14f0ae613ca843c1190ad612ea842c4df07b1420e0208095002e031a0b4c1691b6e05f472e416982f606046df416582d200640b25081a102420c71e822b1cbd420e11782311c65420666e8cd3045a333a83fc1e7009607ea83ec31d062e295283dc0f1024d41e600f80bb1f2d1e5e42a87968f371f3c3cd50778bee188a83ac23304dd41ce2f78202a0e312942a5506f814e030a10ec393072a0872836c391061141ae0788162a0d31c642cc50678f9a21220fbc1df006e09240fb506581e204b2831c12305a5418605380dea0bf029c06d505d814e031a82dc53d06c1076e0d8852f03b5416630a821c8b371c742ccc59b0a5e16623e5c3410f9e1f2a82bc2f1110e1ed643687b483b7037c0ed41c5835e071242dc87110b54156171820ca0a7006c2e35051874601a41ea504f8f02217e429885ea09b0644393504b80a204a2824c1e90c22171a823c8330e79411607b84d90905410e046877d8efa4106438873ea07f20cc41f47dd8fba21bc39e503d880e0fb459e503b98720aa45d35039892640de43c880590da201281ac3a9008e0f3243ac5c70df21a442a5473390ea1ccc414857c877b0e841de503390de1f72818c2e3159540be0ef81f6a05b01b404b502b931a260c0a089788d1f1be434750298742173c1fc83bc8d1f1a3c2a550278552174401d81f8a04b173c1fe8622a0470c7c3c3c78710de1eea810c0f1025103360a7857303b90326064800f01993e461c98f90a03f06ac1c08139039540760d5838501a6073280dc36d0c821c120ecc1b103b140662a785070af1405e39a8772826306a42be848f037104ae09580110261027e0f380450bda0b1c100409d813e003404e472780da0272392c051079110be00587270e4902a6054842f018d0f8603d83e0a02b15fc809c71120231dac413476190da1d821f0c3ab09da184c1f0500f8bc20f1a806c1e905fa086a805c5d103ed40260f482189fdb0eac7f650078c1e3f7a258c1e90c2e0862251c4a30962152a802c1e90c160862801c5690889400635386f287bf0eac30483de9fff0a541854ffd80a204b240bcff30f791cae39588170a213fee07881668f7f214c3df4ff187563fc27fcc3a903ce014c014486188f2152a3d7cff70c45001600280010f5d1d5e43887568e5f1cbc4304ff79fe621027fac5ef00a60f2a3d7c1070f5e14427f9c8710ef93fc627083da9fdf18247ef4fed89c20f7a7f5c48d14c11e1602782cd02591cc63988784815f06d40574fe984f209d41b04fe790a6205a7f2c3ab07b53f7e1d583dc9faf0eac7ef476f9fae1dba7f1c45b1fc31cdc3ba4fdf8c2e0f727eec61504353f6e0f4821c9fb303c40b04fd79106209a088c121022200a20e1c56b03853f561d583e09fa70eac30b83e09f7f06bc7df4fd183d2185c10e4fcf88f212fa3a5c8670e953ef60d78fbc8feb220c3fa4fcd820e1f5c3adc8530eb52136433884c902b159422047af902a1d5a39dc73b0f5d3f2e43887d29f93185c10d4fc7909a219c3ea4fc5904e202644188088ff31d9441447378e6e1fe23cac8770f293f0e7c28828902320bc40847358e6a20327e0c811105e1eda7dfc56d1f7b0dd40e24fbb8fb220943c14fb98a223ede3e9881590e22052060c56d01813ed63d6886d0ecd3ece3e9887110813ec639c887c9f5f1dac4394fad86260d541414fab817e07127d4c1eb03da0d827d3c2231c811d9643b87648f5721dc3d54fa5875a0ebc2a54fa388e6134a7d0c0fb0d2a12ea7cfc295047308e41bb83609f3b06a42b081b89f370de408b8f809f33034c4da4f97838a07041bc812c9f2b15843814f93823a069a7c8c1b1029a07627c7c5eb079920ce437878681c3038400b80e28f4b1cec3d247238e4620cc2d44f8d84de22243d0c8550f411e76441879c9f1703c40144f898362076a7c3c47909753e1643b88749f07220c3b7488191161dde41787768ed7220c44040c1835e03041bd81c48e731ce43b541c3835e04640e14f81835e070a7bfc40f087d0d6e31a835b0a95) (q (ReplayFast.packedGroup 6 0x8a48824443888614cc2244e099066382485e801f22a5382630180691066433c105428185023eaa702ce05098e38220abc02902ae036a254d10b21b5128625484a0a2bf173c8af510380ce440a8b3c57d0f8620a28b2c0f11ff9458e14a82cea2c318548044e0389921ada312c6251c0540a620e9028866b0a8419a4e3f9c7e363a858c5cb0c3938fe8588e3f1b1d457e3ec90da85f30be40b350d980ca436271fc0711c7211447ea860f1c7d4576420861ca2b70e341cf51599f9621042ce51578aca10fa8aac8470b39454e16d8166a2a3044c07c514f8b9a188a86dc03921b545362ec83be954704f409d8aa2a29704f41ea51498bc20f2a8a3c53b0b2d45161ba8f809da70e3c0ea4e09899a3b4a702ce05098a38228a1c29701f1450614d80f89d9715b40e0462780de402a312c4c709923b2a2cec6270b3a1892858d0b11c7144fe41f861ca27b01bc04c44b5896a3e3a89dc0711fc944e603883dea26b11a44e840af882202ba601cc03180a152a7d6c3911f59446e20f83bca2173ecc87450f1a1d2173c01e88411f960efa874c5cf0c41436e20f90288d1b1bdc34686f4a163113c71b50a18ae23e2284fc2db0d8542662b381c0a12f14e425d500b84fa3eae30890089f2f173c83b48838b96187a005c75b001504c62aa813090ef3e9488540e380e6038a438c3f5212d21be0d78f9690db17e488d486980b643c242bc069216116f611385bc86b71bec1ad4855875244d2429c075013120f60208094907701ac04a483987e243fa41bc06521b520be1d490a0905b0e8c84c482580d243a2411c1df201506e60d481b8839b06ac0e648218ada3eaa0fac1df03e907e60ef81f8837706a40dd41bd835206f21dcc3a107710eee1d083ba87830e841e041cf8356073a0e5c1ab0395083e0f0820e87ab0e8c1ea420b83c2082a104c1e104111f3e1fe909e81df1f3c07747b98f9e1ee23bcc7cf0ef11db63e7876c8f8b20bc3e247fb905e20b23f8c82f0ff51f3641787f08e8b1f343a24477904a11da396c8250e591f8e41287e28e9f20943a747ef90aa1fba3d6c86d0f591f0e43b87c28e5321dc39447eb90ee1faa3e3c8830f8d1ec644187b08527214c149481f90a621a23a4c8710e911c8643787208d17215c34545a9907a16a240ec83b0b51206e41c85a8903320dc2d4452d904614b23ffc81d0a591f2640f852c8f8f206429647c5904214b23e1c81b0a5911de3ff847686831f241a047a78f8a0d023aac7c706811ca63e1834085271e9c14940ef8eaa03ba005c72900151c86390800a8e5b1cb400550dd835e437289bc60f07b1422e28a908aa17b01a485e50cd87e6433216cc3ab05b108760f4821ca0e7079c83941f78bae07da822c3af208903360d880cc90cf08b4433472587521c927f8c07b1fe1403e1d4900e9fdb01ec7f640f9836603e2349c6f90d2508fe0f5823e842f07a410b4413875a104a0dfc1af037d07060d781c0838f06bc0e3420383ce080a100c1e7040107f60f381fc83ff079c0ff421583d208521e4c3a907910f3e1d483ce8c6b1bec31a429f83da0a7a241c3af090507ee0f381fa83af06c40eb41dd836207720eac1b103a93e561b78f9487970ea41e543c787520f1a7eec0791fb942ee03c90baa1a301d48684fd180fa3f427fac3a91fe944d621c83caa2670d541a7830a843300a42dc821881c707a4071814d042944c60a28028a25f0ff488f4727831e1c9a106c5f903c24464106512d8b9e44a63ec909ea1f321043ab81069f6f01bc0f4827b0431144e27b8fb70a254246296834122522082846c06503c243e4846909087b70eac26183daa13f00f484f512b80e2401a7cfc3911f3d44a641787c8a24f0a84096457b905215ea3c8c7cd0f21436611390d8a24b14c42775123832e010c88e42f785ee0d82890c0db051a417c055867504c142a602383108fb342a43ec511f807a40947d9909e8f17089c3c5511d80de026a406c52d101a134a88dc2270126446681f8622a22f025488ac00f01bd3f760f483071fb9444e21787dea22307a417f8615042d086e0f4821b04320bdc7f450798ada41e2864c1e92191443e34186b710d2214c422861ea10b184c842510d9052200e43b8802a13f0e842e7909ea1fb016c31190fd2209440e1d19102a2171a3c2a580f7090541c603e8fd2896712cc83843bf87420efa884c1e1041943660f085f921b1441e1319060a0b301e40f4830720b13f260f48fc8a20b00bc0be808ea207131c1ea51018a5a2036406886d10393f2617e8fc8a1ff173483b50c98c2a4322833c74520ce188287ed0670e8943ee3e9808ea1f303a40b98142a1cb065487244e589d61392869c07b21a51286250854aa11f019484750f78ad212ea87ac60907bb0eac03883dc909721c442550f38bb2124434d50f1844a0b8c8118092a1df178485fc4ad217d1f0644187c1068143b60748173091a00f408350b1898e0e8c85850eb89222b1a858c2250c0642c4874c2e12179439e0cb90e58086025a871c1e91f9121ae35b886b0f214386360830e8983062404d44bd897a14c426050df8d8213d21e6c3a9079942c685883d4a1bb15ac0e0475d90de1d7286dc59f0b3a4366170820c85770b0c15d83608127078404950d78c5a190a86ac0e90285434e3048feca1a309ec80250cf84c6037a858d0b10fc5) (ReplayFast.packedGroup 6 0x6d41d4804700514bd650c899f0166276a979c5f707da12a21ddcfcb085e03f41dd52f197aa0fa45ed52ef8166274a976c73f01114bae21b84ab078d473e02e91cea5d3014483d52e780ba0f52972c1b3036213840b152e38bea188a3c2c78501194b862f392df886e0f2a96dc05d04564b6a96ec22525b7060404752d98b6a192a96bc2e3157d3eee7dd81f6a5ab01640b78088a5a7109420083bca5a3130c16d90d580b205bc86a52cf89be0c32395c4c50e5642e27cfc61700fa3e7a966c2c703f94b2e05981ba8c8f191432385c6a59315cc360815f09e518ce37d86330a954b1e2aa923c82bb05640ae8028a58b06a42aa87c2a5870ea41d6843ea5830e4c2b9815f03b14afe1c9814d03a94af62b9814f03ad203e22d8737101d4aee2b9814f03b14ae61c9815b03a94ade05f81c6a56b150429d84f2866f0734129c76f0af9093e1298337049d3c9e7938d3907d23cf2687c3e307f6343a93dc47309fe125a3f7c55d0fde49ea959c5210b313ad66798ed704523ad286ec11921b94a4e1bc9292a0371544926901aa56308cc12852af88e61f1a956c5671f354aae443870e84df034c32a826ea5531c642ca4f8d8caa3e3438952a78ce243bc21f52a582d60692951c71b073d4a8630a8216a53f1a6415a529d871a0dd494dc3330e3a0e7a94cc33324fd073e1c486b5039d0cb61b8832d073d4a5e03a8214a4e702cc1284879a4e621e294ac3890e210ace3d682b2a527045c0df52538bd207fa917c0fb24a521fe1b5922f0d321db443f927aa5230bf403c8fd8839f05043898881039d1e4e3e0879304994a3e943826ea51b0cbc1cf528b80f20852944c5e903f94a1e3bb87a2a50b0dc490952838e36491293ac46d24e94a0693d8fb10379489e2b19226a4ff0dd41cf527d8caa1c4a93dc6410aba1c1a93cc55d203549de2938594a4eb149c2cc5273900a125a836c21120d949c61b486990e0549be40884d2a4db0f44277526b852a0b4a934c53b0889499e2f383cca4cb1aac099830ea4c710342135261823a12ea92fc7b50ee549762f583caa4b7184410b525988fa03e292bc76d100d495623c84f0a4a71a5416952518ade14742ca524f823a0b4a926c87d0ff615e2925c0d3039d3f867f0845ca49315c47c847558eaa491e3d0826aa48b0e2c194839ea487184c1ec477981a6195422e87f70ffa1cdc3e187791112073c2658712a4831954388523f82820f4c7f181cea47b03fc0dc523b82463e023e2c7c5111548e64028492a46f15bc28d8594a46b159c8a252338d6a1c3a918c71d2455489e2b79226a45f0d942ab80b3245b04140de522b8a4248a62b18594a44f14542ca48119022222a912c61307b9488e2f681fc90f7104c2a547ef90f61fbc2155221809e07ea90fc1330d560c3290ec5e303f9486e2b38fbca43307f40fd85ab001a402290bc5670389485603d8fe4a4270e2c193839ea423016c1f98603011e1f741ea520f92fe034c4bc520d8bc6482e02281fea41346d41558816a40f05ec8d08fbb8efa024227bc03f236a3eec27b4f8b80e63e2a902c6030415480e23990908f0b1d0c423914e895f12bc3c252018ba200c439f873d1fe620cc41181f91f560d9411991ff8bf2016c7d5910905220dfc8fec7290f3e09ba8fdc077200d43ee87d84f6a29b12448a6428180ea0a028fcc743108e47de2fc8622a3eb0a840fc51f38f821e4c12851f1805e0ffc8c351ef809607fa1ccc39906c147562f791d4a3db1d0c04651c1809e4702867c5dd219d47ae2b98f889f3f17bc0298f9ea3d300340ff500d80f240328f3c04f0bda0b3410051e59016133a8f1c04d079147862e6802f02f621c21e7c5ef00a60f3a8e7c5f707ea00c42e891cea3bf16b411f8360a3bb00cc04751558e8645528edc02d00ae02328ecc0f1058a04b27e9c4e11fa5475e1638200a3ab014c1e651d3805a17cc8e751d19f660ef28e7d06701194736216843509b7136c26b854a8eb71d6c0fc51cb84f641828e4c2691f55471e2568724a38b178442a51c380a6460a25ac0510969215602688548f9310ac3f787c8a383178c8dfc2c5040146f603e8feea36b0aac8da51bb80f63fba8dcc5dd077946de30482d8a36b176c0fc511b8bba446a8d9c40f0c6946c614a830c902f205c18f475b8eb6041a8d7c5fd041546b618782e1159546ae2fe805b04d20234823820aa35301e48c151a7a34a086c2d5820103fe0ae412a8fe906c20bec10a51a584ae0b040fd51a384aa0d828d0c03d055207e28cfc0450621467603282e12211466e270913aa33317b4100518d807e0f9c8c681f8a32f45c44205195852a0e4418651938a5e13ca8c8c5ab1fbd05260a480f8a31f178c0ff518d9fe6210483b518b807e17748c382a923131f6c39881f8a30f12341df51858bba40bc7dd83bea307182c2f18f9fa19640241008f9f03fd46062f78200a2ff17bc0ff517d84b207fa8bdc17322f3440c263872b8e561f82889c0e9014600d4889517780da063c04a51138746444c8815175808a07ea8b9c8670ba21eba8b8cff303f145be038809881c709ec071516d90ce45ae7f988410c3d1d6e3ad8780a2d3011c04c5153822e449e1bc910b8ada3e02813c03f0ba218844208fcb1fe60ef481784150482409a882c5d10c45433e01f83bf03f212148934fab8bf208a4105444980b6))) (q (q (ReplayFast.packedGroup 6 0x89c685506d96921bf45a240af847602ec057415b82b641b29f0c62927c14ffe16793f103fd4ff635a8712a7f70a54352869f0f99410637d9040a7f30e0c9a282e903954fde024804b05a921862b48860999f33746688223199d4fd600680dea7e720f402080170185047e2b68379023d4d9e40884ce830b1d840c24821a4760de40d7856d22a6208483c93670cb14e9e1c993a6a0c71a9c83153ed8d4e15ac9f651efa7e247bc167539b8d2a4e6a90fc3891f061dac90f53f1859e17b416953ef80f6059a9f6c12327d14d969b28360a7d701cc0b0424b8466092a9f4c5171f0d4f9e33286f6a7cb10748dc53bf8ad210fa681c7670ec2060a67dd3bf061933a667d8ce9045a340a9f1c5430a6a12e28e8c42523a14ee69dc8cd31c8a08a472f53e18c2a1bba9efc55b27bd210e4268842a7bf04040dc53dd844639129edc15120d94f66080927aa7af00540138128a7ab0e3c1cf53d386de3e7223fc47f0d721a7c9b94ccb8d6a04f466553d18a6a19629e7c51f09e94f361f38d28a7970a5418453c983b201cc7c453c7812a20f402181bea78b21cc3b59232a78714e40ec53c1a0c207529d1d3a31a154efe30a807520114ef64429232a72b0e24919814127294eee9dd822b044a38c29ddccd1043e333a9dcd3b9044e089466e53b99c9e08c4668511780d6445a9dbc51f27494ed63bb888b24f94ece7718d0b04563ae29d8c22d1c614ebe103831b19f54eb60368166a75701bc8b053a980de432a7d1c4ff1f454e9e360815f06194d5e2b59356a27f157421087048d671abc3598723227d4e969508fd1042a01e427a53a399f2088c6a953a1827a1ad4179504fa09e1a6a9cfd17f05a94e76353811d05a94e6e0f782d0a7330d3c130539780d601cc0cf480f881a0f4c40753959102072a90fd345243e072a066c39501994e4e0f6936aa72304cc18652698a5e49a22a6c54d1f3544c60a59130a71f01ac04c538d828a49629c5c1a7271306840368098a70f146423c9086a6ef15841b7938703714ade06c93769c4b3bd471282e11e21047e08f92b6a70f3ec47ca538580f240227e3cfc70c854e0e087811f00514e068bf84bca0c70de4831537f892243c29bec15d03b14dee208935ea6f30d541a382d0a6ef035c0145375821600a29b9c2990d251cbe397914ca6e300bc0bd823110e14dbe16882d3009e07fa9b6cfdd05054dae14b8028a6d33a741168e42a51f40741c2928ea6cf043c0145365881e104411f53638096463a9b0c1c51f02012482e535f83b23e2403980dea3470ddc15c91a2a6bb007c0b3535b80de08529acc2b906c14d5e09181c6822315ac088517d809645f291dc37924754d560a081caa6a7150421f5351823a12f23e6c5c70d7e084c18546978d2e20d235fc6bb0d7e171a128c25108561e663e687988cb30de47c046578cae19642e352a78cfa4a9a91fc381247d0bd61f382f4a65310249944feb87fe3faa980c5f926014b7602d92dca5b70fcc96d518d8bba463283cc00f20f1087603e821ca64b17cc85852d58b9a4b8a91ec5db2649473e01792d4a3930d9c91e4449881211228c3c22f239d461602d91c8a23700dc88d50ab807e461217cc03d230d03d607a82f8835b013485540ef835a03ba23bc3a708ed0a4e0f282928f1705c43c552cb86d64b2a919c38324654cbe1b7932ea39701d48e551b9807e46e2902c06924094b9603d92e4a59b17b496652718ab249c2948c3ff2185453601e914c8317062c948523b8ad648ea7e9c07b1fa542161d59084905b019c416534f871e4282410c1af10414d361ba81c2a2ff014c8bf507380a641ca9a5c38f25754d269a281cb0d5604cc27952cb8abe4b2a9a3c5710a461652088cf81038a029c088534587121c3a917c36f0ac21d947c281b9245e3e529a1c55902020dbc0dc53418d761afc323533f8aca11b42c8533d9f061dac0e582e50e1d4cee413857c96cb15542be4b6396ca2d8c2a5400b814600d400553398276072a99bc5710e3e165a99ac57d20221c3a999c4fb1f4514b620685570a5949863539260a66305341c98308a65f15840dd4d8b898a362a996c045261d0bd601985cf10e217dc2e790770066210441f8fcb20660efc27f92e685e70bd419c82f2843b185c7ea8573043a0762407c473101e1342995c0310ba221c27d5c05b1f554ca62e787d92185433e7e58ff3219d4c9e01f85dd077d4c9615781f8a5d7179c9755323801a3f7a990d11904154c7e170820c97cb2f545f283e517b546262ee803f23113e667cc89eaa31345341579188a05f00fc2ee902ea0a70074829502da34205ec81687829fd705f47f552078bba481a8d0c5dd23414c7698e89810202266298ec105020625da98dc77b0eba050a98cc5cf23ed4c5e2e783bca62b10dc7fa425f8096097a989c04f261d4c46029930ea1e7217c34d50b380a242ca397c72f21e5097e2f4825f03fd4c3e12d9252a3af17b48eb475b8bb60abc3ad530d8dd60b4a3a0c74b0e811df63be8866a617010404c5043a08640ba984c27f01c14c1e110808c895317f41fc822309514c1616284baa60714741ec53018b9608a431052ff8ac20dbc38244b180fa12c28e9c4070ba208bc8e950b3836606bc859400b8016041a97ec7c1104d215e1f98856a5f705dc2639210a5bf179c02392dea5f30f9c7cb52f78366) (ReplayFast.packedGroup 6 0x52a21bbc1f50da61b341bb8f231e9a0fdc33e94a886ef181c1ee41f59eea07d431583cb079a52ac36386cd22de44f48b4809d271e3bbc6d48f591af60154036816d1c3e0b841bb920d1d9a00dc10f920886ef52ac17081e10d9a35ec2b4862b0d8e1b4c3248377043e3b3419d867d29690dde0b68f5906ee0804766803724110dde0b6848505420ddc08e924f1bce24ac074800a83eb3dd436681f529623b320facf75296e18ac1e5843d29561b1c3669381048245bc89e9169013a3bbc7ac8f5700da05b42e982ab1c3e07d41708816a7033dd4a5b862b079a52ac36386d30d9a45bc04e8f5927020aac4e154b7a9561b34a5b4ecda1ea3b32a5bd16f227a3bbc10f94b11d993dd636986cd296e19f47ae8665089a3dd2a5cc67d1eb952de36683eb0cfa3a32a5ac4450a824982a59c62b0c0e11149218fef081e1ae4829530780624c1aa58c25922fd52be0bb84c70a2152b612c9362a9571b3436a8e62a0a3180c82854a99e5a0f947a254a78d3616848ce4e459c6639141108cd2a93352646a454a59e9a0f848718e2b05c23beaa51c569088d528692286c29ecb3d6c7b2848b1e51527e1038e54a93b15a425b4f119c723da41558f10a93741c436090e28a27122c28954999daa08ac78954178032505aa4ac5632929525e2b290ad0b21525625b85390b294df61c7937ca92704e41c082529f0f158c28a8f868b37149c2cd50c5a7a643140e55491a392431499c47a785221e9a927c2950646493aa47c60907b121e6938869910f1523603a9004a9170e1c99a486590ca1ada995c22f26554b6e01892daa0f306bc83c548986ea4f529c6c10d271949061c39240a68f158c9a3523d807648f2963c367258d521e0188e38a3ff08a48ff5201845248021ddc3a1077538260398e088ef30e243bc511380c6444a0abc07302ad4f460d782c527a233c29c9c37927064e4c16b4a5d94ba2c542848a5a94bb14342838a5c95f70e0c57d5013a02615f2a42d4850a1a142456b54859486141c51f548385a2520625a82cea8ff0db4381547d86d606ea9c0c11d0d4e4e049ce547b8a3e3f529cec331273908660f482188293042c0a453bf895a4efaa3cc4ab05a551de7d89278a8eb01e48355473a4f22762a38c8290afd51be30b85c6a8db01341e5546b880e2722778c22f04423bc2a34d46915ae13ec56c54698a0e140456f545b9e5e3474a2d8d42a8cf150429984baa8cb0dac0dc4d7d8c8235f2a31c34d06860b42a30c4251ad5517e0798128815702ac1b0535786f24d5a14bc47d052d51660c08a3e9e5f516479783e91e8d5176a2c8d1d28b70f9c695545987ea100478d4b198aa2153c58c54578bd2192a81fd03f1f55052624081489397272c4e454559fea0f1c39285eb05a9177e2ef85e305a12c6e2f083cc94bf297c52e85031635297e28484fb14bd4f764bc850913714dd61bc939305a60b440f39382a6b315b421f51518796004c2e34297852e45420a4c29702914b662d592d89def4f747194edf8bce0f1a767c04326ea026a75dc0711d67011404c425384a6072a758c045271d33c6160935899d333c47598eb1044608bc6744eb399e208c41138ce89d6333ac1148eac99e333c4758821f045633a2758cedf0442344a678cebb1d66089467849cb88d6272a680cecf1d62088c1178d009d6333bc1148eb09d9f3b3c6a182211ded514e2db8482a79701cc03a93caa8a30de40d7936b9f524dac1b0476f8afe1dbc0e6544f870a0cdaa0dc5fd211d4d7600b935c8fdf19041b687ee9d7f0064006812e8d3b1a74a0d4ebd9d7a1c2475f544d8f2a0932135c23304d5512e8bf928920fe110aa20c291287150d683f9221037d40b6019902ca7d750d4a2085c6840741cc10185e9087d036e06d93eaa7eb003c9fa5449831e0762a23c00f001a0372a22d41d2759510e022809481b7007c00c80daa883414c01180daa4bf0e0492f522d86ce156c91640bf8ada045405f537d8ae64df28f7c34d23dd0106020819c9a73088c69c53fd87064ff2a1fc573214550f6911928920fe41cc9109408a87707c472140bf817e0702319c14d03410d6e319835a90eb184c43a537b8a764dea93dc10324f550e611983650e5150de1b48706a84f0c6415a42a58f2a1ca4152824c9f3b509c7ce54358042006c06d5433803e006406f542186320bc294fc36701fe50848e44fb586ce50947da929ea8630a7418542b186320ac29f4cf9d1f2a03ec9f45133a84a3ec493850579086190a19fc33f051e44ca3d3c13d20ad0ace15987a6a85f18242e3542b868a0c329f4c69527d106160c28766a6630dbca15513386160814135505787061ad482b923299f74afc0a68cfb26610cee2f1820084e309d4899426d84e20cec136542d8d82055487084b1279d50ae3b28f851f3a0ab47ca529f820a4a7aa14c5df0d51509e1578f94a84b0d9c2ad81050371508e35584f2a6ab0e049aa518180a64602a10c7670f5a0ac292fc14105e2497c0e5541f80d6037aa0ec01100320252a0dc6a30b8d506618b8ee2a7bb4f7472f5417801a04a2a0ac2d3009e0b42a09c017001a031aa08c023002a030aa07c38903954cf61c4933ca81b010489e540b871207329e3c395278d50262b484470a8212fa9f9d3f3012a501e0238442a78f4f1c06c806d03a950169ff8045059d500e18d8df4a803)) (q (ReplayFast.packedGroup 6 0x30546138c2323ae435c612884f0d0643ca5dfc07d200d187e1d586fb0a8e0d7c29e853503ce408c8bf85ef230238947fa91d5048251bc43a82a10be2183c20a848520ae187c63a8c8f09563234341869b10b220cc84d8ff11781187e71285f10c3e3fd420a917f0482210441f884b1066435c5df931118cd2efe29e83ab03ce14d437d854706be17bc43a93151d3e31cc84d8ff1177d415e9278c230c5a415c441502398864ecc6259023182e438c03e907105b6401c26184df189231342f9910ea04717e402d861f107e20cc88482db1fe2408c5d982ed18994ece1d583d10df61be40f385ed0dc651bc2e394a51856305c2f893b290330f6c2e5881918822b3e33b8c46903346048ea86a7296516a61ed8a3b16862cec8c091d50b5217343538b488b530f6c59d91d5090a3fd420a9181054245fc1208a3b168620642d285a70b522cfc2018b4109562d2434d885d109a190c56745a99032169c1ed8b3b1c4a079c2f7946f166e475424285f123020a8451d8b430b52213c425885f1082187c113869b16720b1c5a4481983ce0f6c59d85ef28de2cdc0f08e250c1e2d1c29e83ab0a6a1bec2a3835f10ea2d2c2f89181054247540298a3b1686532c59f93150b522d14427884d0c5a1efc40c86831692479c8eb8b3909562cb411382e3063e05fc5a054cb83c247542428e250be246041508403168212ac5a486830d362164391862d159f4c445a245a99c4a183c5a38ff5082a45fc120931521ae2d121edc3db0802079c2d483f91d761be437d83ab0b8e183c5a3853d0a6a151c1af887516962b3c59f51998cee2d12567c7090f2319fc5a645a987b60fe41fe840107620d4c1ac85ed0b522cfc7ae8c6b008a01c404d831121ce066c5dc8b9d259e30bc3c58c1a8b5317b42f485ab0b9e0e841a9835905b2464402a807b00fa01c45978b3716822d145a48b2b0bf219ac5a3862d04d216a45a586d70612408a2d4c1e10d060bb42d48791041d0f6e51d83db1d762d0a51dc1e70bc650ba1edc3ff07f6319463883db0dae320c3358c7f0cfe1c2464243db9fe230cc1a98359177a05d49678c1f061208941709023190618041ed8225147621a429282a1159e466434c8c80a0471be43099022a59f438c9679070a99301640ba91dca98f3ecc8a654c5806640a2a37c6fb0df20eaca3744e389c652f2a61c639000620d2a3cd1d5095a51e2a60d2f9297f3ecca5a54bd8df2185418386c2a3b3013c8ec54bba2b24a42a5cc3e7229952de59f8403168152d62e78401218d52ce2e585cd19124c546354e318df638c2a17c6fb0df20eaca1754a9882a529e025825920b9529637d854706be14f429a8c4d187e0eac43a51e1991a47845d254678cfe1bda9dac4ab23a94ece4249054a70300b404652d3805a172c969508f884a0ef21edc00d009e2e841ed908ea64314948ea524f9836305c98a8c2090db016c43651dd880247728adc05b07561bec37c81e71c4a171c2e485ed22b64c849c086c309be493a9c0d31f1789493e2fc805b263e188c5d98bc31776493c4205321a2b61be45de8c83188a32040ba86c30066023c26f873f18e2493e7e59290a2b71be48ad8c83188a1b0c1ff84df18e1456e37c840908023134621902389be1b0a7bbcc7107ea2d027aecf5d18860fe46314f7598620fc46164f6989e644ea7aec3fd080631027accbe708062f827a6c6bd09dd3cce79983ed07f230fa799cc5107ce3102777ceef07ce0fc46214eef98aa0ff461f4ecda5be3222718c60f0cb538ae0c490649c4b1bec37c81e7075217bc2e34e1f8ba6122c20e83b89be3316496f8c509bcf31cc96f8c629b53173c2e68c4a9af701bc7594d5da15e440a6adc58909b535262f58f869a171c6c197915a837f0dd40df4ccd898a17fc35b492b858a41fa41bc5f926411ef6667822f045238c23ddc387276a40720c2c101030a4f7a098c7651f0a1fec0988f948f0f15c41c781d88d7f00cc2ea83be8c9301b402184c08c6b0b8418f87bb0c6a20cc41b46358f7a1eec42d8833294d13ae1ab8351061110f6275924286ef168434d423da04642f20fac62b0d8e181c36986cd03ea0054006801306ee0144023843d2936402486586490d7e19bc331823d236618d4a33900e887b1b3436994ab03ea0ddc02880470d8e1b54029800d0c0e0f7433e843d05aa19241e883e11faa068c3608a3914763c44a5284051aba0aac67c46498c921e1c7a683ef1eb91e1e1f984051e8919266a48d4107d634d221ec43d1a9205fc65d443d830205ec6f843dda766089410f8cf886ef07d400686070da61b3433e8fdf07ba3d1479183f71e9907d636686d303ea0ddc33e843d1a4e35241fb8d40887b10f420283ff1e5910f679983fb1eb90dde36686d30d8e18aca5581f506ee0f341e58569087a35247bb8f4d237a0f8477d8e2b044a05d417086710c92118ca5994b11daa00c4904443d8d9a1b4ca5581f506ee10f420281810c9318ac1e683cb0ad252ac36a86c70d9a19f43388f451ed252cc1f091bd2962389477a94871c720894904443d8c560f341e5856929561b1c3668d5d1a6a46f41f08d0b199a05e403282e10cfa19c433294b31ab652c42fe8cf90556087c18f878722110dde1bb83eb07e619f46a043779a920fbca5c41f58da61b340fa83770cfa0f761ee8f3307c63d721eec3d107d6) (ReplayFast.packedGroup 6 0x36a45f3867d0de52dc66d48045047a0d2c1ac932508ae18b4420884b16e20624169820103f616ac12082591f6e190c5a7842516f52dc61a98359061a2dc413d935a97cf17dc0c9823d0c2a3f745f391030c4e3edc6f34be78bee08f4857480d82f245e20c9c19317cd17fe420883f108e3f2c81987431019064e32785ff032608f4982930d0d9e30ec1188227169635ec613530d8e362b42982c64f0bfe08f41a58353073e2f445688231044e2ccc6bd8bcc901b17dc01990c729924b9c1de8473081a155c40651d980ba00bc888c17b011d313e41986fb0df224dc2e386150c1a305c6248655240924be2a3853d0a6a150c33b892e8bff064c5fb86d7032619f46388c790bee1b2c63b8c4318e208f462785ff173e2d0411e85350a86479c1629221096e31dc63d8229183a0a1c8884c7b95ae1a6456145ff988608f429a8543008a027c25b8c77189e17fc5cf4c4f8b9e4c1261ec0450bff0b140ca941d02590f6e64286fd0cee31f20c9c3db187a2f5c371867d189e064c2ff848523b231ec5f84e2b847a187263dc491172117fe63d867d189e467c37185ff074608f429a85431c5646fc25f8a1aa60b1f648a64e2b8b9e08f42d585e9201a38ac5a48c89184a431c7d993009c57173c341861d10823f2ca5a83bf0772530c5a24c7b8cfa313c0c9919f0dc617fc1d1823d0a6a150c6408b430bb21a0c63d87d11c56286c25f91bf0b5617a48068c7d183e0784391862d18fe199c874c6fd190938ae242849123b22e8263dc5d9047a45348638ba1090a4762627cbe9047a17fc2e7861d107e40cc4168bac987b17fc33e823d18e2310c2e78c3d177642bc4164c3d988619f463883db1c562d0401985cf047a313c61e83bd0cee19ac7e58c7318ea21049924c4f8a7a0f44355854309de17fc8748ad9107e1ad441990bd15960bf460e4c3d8a8e14f429a85430452307480686770b5624be639917d18f50f6e355867d07b619fc37a43db87b6193a37fc6af1069114e22987c68c9f19f45f443db989e193c2e785ff047a1bfc118861d107e40cc416892f0cfe19ac1ed8b4c8dff19fc61e87090cd630da327d3050e122fec2ff823d21d220fc819882d260a1c244978463074619cc2c7864f0dfd24be8cf8bac8dff08f487488410b9e2c845a286ff0db62d22327c5ff21d220fc81988410b9e0e8c97386ad0c9e20d438d892ea60b4c14986866717dd4c363358c90a60b08f41a583530e2a0e7c5684c4f8cfe313c38489418cd6312237fc62d0d0620d40f181e512821c2c37f4e2b808a310c2e785ff047a14d42a1809f096e31dc30e8841107e3f2c81994b9105a2e7c5dd82c51c5546fe02791bea5fb30d41188b44a187065c04e46ff8dfe1c0497e8578a0ab08a4612503d844a415263dc42516c52ede6278c7b2186325242ecbef08ae2dca1edc709168d08f611e8bb71fea0f6c42e903d07de0fa4620503d967e0f8c59d485d8cfa21721edc23d176e3fd41ed885d167a30fc1fd867d18a12ede42e903d2302475411e83db176e43bc5ee8b3307e62f9a81ed03d10b9493e5ee8b3307d22f5a81ed0230a8e14d433b94ad088d408e2a385350882097c21f4bb7869614d41ac85430d4e4c3425d485d97d20f6c11e8bdd07ea2cca2d4d03d167e0fd4628423d87b60114759823d067646042d48c571dde0274037806d176e30641a983590336408c61645a987b608f48c0804506763acc036806f0b520f9c5f445a986a60d646228c1717663bbc85b9023185508f6759806b07b608f42d4910f10ba199492783e316fe115c634524f96f6115c624510f90b23fd242ecf3310b916a611e83db0b52178c2f78f3318ad16a61ed932d047a01142a3853503fe09642228ff50b523ccc62b86d30cca1b9462f8c5b0e123182879cc5120af2df42288c5a970b11345c2423d813a0f6c11e9057213719f462b50579d6601b41ed8bb700de30641a98359204630b40cd9056a0470c5411382e10612271211eceb302da0a84036806f20460fc41f390f3062a443c11e834b06b22eec84d8bb2a21f0d2c1ac8c1d182e426e0cb909a847b0b84113823ca1e70d2c1ac90570336065c615909ba13a0b4a82bc3db0a6a150c7778f7523aa027c98250239d6601ac33e866b1702115c63f4de79782115c5b8486998ae217662283e318c9206620183eb18ad1d2e62a8c7107da379a2d4c5a90e9631541f18c628e970fdc1f28c508b5330fc62083eb18850f6e1ed8ebb0b510f6e1ed8a3b07561bec2a3835f0a7a14d40f38819188a17bc8c08ff523aa51bc43a8c1f19064c4442c8c7d0e96174c64084ab10ba31c242cc5470a6a4c44a5884448e97206451d83db188a38943078c7f0a7a0eac0f385350df6151c1af85ef10ea320ca378c1f0be245fc12091d51fea460498a885518fa2d9c316885918e221743a58c8090bb0a848f382c7174230cc0be88688e9700b40f08485082a0a843a54859903228ec1ed8c450bde21545b3802d1c4a183c63f931518fa18b48bf81e728de307c0f0853d075614d437d854706be21d464191d5090a3fd420a85f123020a8412084ab19021d2e34180098d36216442e87230e96002405b481987b6101c20488190c3e08c4114884f1fae305a427c3ab0df6151c1af853d0a6a079c029917f0bde46047128ff523aa0904a3788750542183c20a8485249e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b1613e8a738c22196a520c0e3101b408c26e464f8bee457a140c44d17dd019e0718c4100ce0a043328c4489bb1bec26e428181c63104002853d06a611342278c4916f60a0460b8227045230ac59d80451076512498443db8cb63122002c0e3000a408c37d83db09ba311a1edc0e3000a3104811823d15aa19042108ab304b22d72033c44d189100160719023047a0f6c5ad864f0bc60f6c2ea8067007a03ec071823d101a001424293e3077e1b8c3e887db185e40cc3a28a41167e011418886d3177220b46364a4180ba4442002c6f90d521b7c36386e10542318c6368c2f091a0012406c0fb0a6a150c25f8b6b18d5193e1ed8067007a03ec0719023047a14d42a1864f0bda12fc40685f714824dfc6354a41a0523ecc7cb480d98ca320420e849115b9193e1ed8067007a038c811823d22fa193c5ad8c648c9f17542fb862110823f2c814879116c10f6e07190230df60f6c63384dd8bd2193a1edc06701f608f40f383db27c613742f6880d1482123456b4a418df61be46388629126e171a406c5470a7a14d42a185f7225e4bcc639825f16c5137603380fb07b64f8c11e8ad7091a124463b43db80ce038c811823d07b6203456784dd187a124456b44dd81f60d2c29a80b1083e071c56e8a73092204140808c81158a290419884dc959f019c0719023101a08f497992f9298e30f2406c5ed0dbe20349798acf22fa2da2567c6fb0c9d203637d8c7d0c9f096c32543db81c6408c11e8ad5047a119c2908ada80cf038c811823d159e019c20f8ad480cf2b3c1ed864f01c6408c11e8b5b00ce46fc16285e9244209645b44067a3ce30f44068ba1090a019c5b88b45298231f25b8c23d04be2ca45b88b66987b322412f8b6c9743173c2ec8c80901b203411e8b5b883a2b52567c3db01c6408c11e931318ce2b3c5ad8b60971b09648414b71a97e43fa327c3db009e038c811823d0c9e2dc45b08ad5084a4c3c6334b7181c6097c5ad8c6696d72b5c24586fd18c61b946374b5b81c6408c11e825915aa19045594b53822e0322567c42515a91e4601c908e8c9f0f6c327841d083e1e44406c5e322fa2da432e844d16d51e4620f841d047a1e4456b83b5076e019c4068b671652211602e92f923da211a033c23d0c92019c406c25f17d9019e5ad8b6716a6019c98f844d101a2d641408b6a901b113c5a74791a3ce08f48df82c50bd231ec644464f81c6181e811823d15a9137661c893b0df61be41a9835903ce178c2e3860b0c0e0c2c6128c9305c62b321edc0e3204608f45ce8ad50327107420f8ba304be2d42071c23d0326038c32785f707b6479c5eb85cf204a44bc41f88332066440c5c6879117523f745ca8069041a082c82882db04c6130c26e865517491e4627c83d10a7a150c35584c50e5713bc56c43db8c9e17dc071819309f208f437c85350a86079c25b8da90e56312c311883f108a40cc3df910317660f6c2478b9916e22cec63d90cd25ce0a841628c4d098613fc6158c4f063e16ac84f43db89f2150c29a84b707b51cae32780e303260bd42fb823d0e56122c2468b49174e2dc48128bc3107e40cc881472b832613e42a18535096e038c1edc23d15ad038e0c984f90cfa08f437c80e30f2231145a1805d07b617b48f393e317421aa47f5817d091a0b1c0d1872b1866320c1128fdd183d0f6e33e8791188a038c5a18033032608f4640848b25221f443eb87db20663f9c3a290cd295e320c5de8fdd183e4b7461986d107b51e462fb80e3032608f43c88b3b0452305c33586771892311c992883f206643348818c4d1fba2eca3c8c80d0bee064c27c80e30df22b3c3c885ed23ce2f1616393e30d511e4633b81930bee038c3c88c8926522d123c8c19301c617dc5e2879120aa2d223c8c6fd26521e425e2c1930cd62f14613d06d0f212f1611e8bc5191a4c944208fcb25a6115c5b691cb170d2f162fb9328959f2ce433b92fd159e4ca461c4acf89f208f42a385350bda479c8be93e3172e111c5678b5a901b17dc33e819309f2038c11e85470a6a08c41138b3b166e466433b880d0bda479c8be93e3165a111c5948acf891a109458e480d96760c5427c8b490916203459787e19fba1bca071c67d047a01143f085ed23ce027c0ff8be901c6173c5e28b97044e2e5433b862704b22e8c5d28b51264a00e48e840e3847a19f40c980450fc2027c5f485f718562b3c1138c170c4e44746249325107e40cc88184571766038c5bd4bc5847a19f40c98be90bee44b2002c17f098a001439547e18cfa1f845f44b7180da0624a2147e1832613e42a18535096e011411e85f71b521f846258bc522062f0c8bb87e1032608f42fb84f90a8614d425b8da918962f148818bc3008a30e41138c251fba19dc3138c89223a2dc46464bc5847a1f7c3f18fcb108e0be45d38c3d1872089c61286770c4e32249928c8c8fc336a42fb8193047a35743f081931b5213e42a18535096e2f145f3cbcd044e2f425e2c5f7008a064c11e8bc517ce30f48948b8c97cf01148bb4bc5a2ee2eca3f0c1931b5217dc27c85430a6a12dc11e8be7178a440c3f0881f184e122c2478c4d17321a0c66682db05ca4ea461585ab237d309e263853d07a213e42a184ef047a2c7a5e2c53d07a2064c27c85430a6a12dc6d48be709de011411e8c2722ee2f145d984c509162c7a613c19309f2) (ReplayFast.packedGroup 6 0x438c30b84b1000a107c5b4804b047a09640fd8fd50542138426f9195058a064a17fc28101c60014623841f16d2167451d8c7d000600cc2319023047a08a48d594a7170500162ce8a3b0006038c2319023047a2b5426e8c7d04523f5c61040038006001451d8b3d241a090461f85e301c6118c811823d09ba45f462c8b5f0baa10743c887d5109a435c3328c5a800700145ee80e308c6408c0018ebb09ba2d120c9c5a103250a0607184631019000e75d800280cf309433486fd1851000e03383ab01c6118c811823d0df61be40f38b43168e2cec2e5860f074210742e385ed16920bfc59482812162210441f8fcb10c640a470f914d0772000c5a08b2d0d2e168c2118b3704b241fc1628b39044e193a211c60f21c601f416d8fd50986137c35b8b4a85030a045a142ff8b96436c7e588410c3a0a062fc8bbf166d019e071823d00ce2d0c59d85f305022ca417f90da8503038c2319023294e114459540678502019a17fcfcb05fd019e033804503fe096402281ff0482172c071823d08462d7421085f5a64a210c86b4423808a07fc12085f30b96038c11e841d0837435c42582ff908242c2033c04501c618b411e8c450baa107414081ff22fa09040338b66850301c48c840e38502038c002909b050228ec5f4428181c6106c4a0841b01c60a0400282ff084619ac5a34423a2562fba140c41b01c60a0400282ff8cd6316a140c41b01c60a0411e84230e5e19ac64680330742172c17f8c2303c217e4114805b26024ca4420883f18ea3f2c41986d7262e442464786390d650bfe87182db05fe323c2fa86830c3a20fc43186b7098641c2306c22900b620da211c41b01c60a042e584230cd6186c11e835306b230dc118860d1fda4b3c1848bc118462b2c172915a8847106c071866b186e08c41d584228c1b185c3098c2310da323a211cc75047a1bec37c81e7084617b48f385c7174a17c488f442398ea52ec646441b81c618342ce84230be60a042e5823d0e021c2c7e5882d083613e45e882310c3e00cc98b864115660a2c568441b8502172c002823d03ce21d41188621107e211c41987430836312c2f6946f294a40f460b441b8b9608f40198791262e106c63b85ed125d106e11e8033262e105411881810f9e4b748ee805708362db4a538b868837079c2f691e7083521d66158c3118721f3c8f38b96905b038c306882d0d2a186ca33482d81c60a042ce860d0be6108c380870b1f9618b42e5823d09f22f44118861f126224d434b86be8e1717cc2e5823d22b91c0614085cb047a457459d82810b9618dc11e8fcb0f222ca48be85ed184d18362ce84230be60a042e5823d0c1a210441f8fcb10661cbc7eb870116762d243c8914d16521c2c59647018e5e3f2c14085cb047a1c048c28c17184a1e448a68b59172a1c2e12c892a8e030a043268fcb105a1cbc2e5823d0e1621d40f082290e023eaa43acc1716ee1e4403b906116b120b62e5823d06ba0d4c13182831f56305c3c8803316b252a498b470b8b96309438582631f551cbe37c85ed23ce1cba385cc4b170e1e4403b906116d91c061318fcb0be618b434a87010dae1b4437e8bb68e033f2c2e587010d0624d441a4701989a2e243c8807720c22dba306c2810b9638aa2cec00517b9108e0028ebb008a193411e835d06a635ec9c78c1916fa0a0c13489ea883751bc5ca42818cee2fb2071d02301c6137463340e3850231040028c51147631942e7823d083631a4071932488370a040028c511476319420d8c2f124e31042e7823d01c6167220dc00518a228ec632860d18d60a041208c41164608f44168c1b21c601f416d82ff18da106c8058c68883717d434185cf074218b49928841107e1c2c4258fcb106a218c86b81e30006079435b841b08461c0490183be905b00146288281188228ec63285cf047a20b4071c8411f961e44071482d8bf21872306c00518a228ec63283ab047a1bec2a386f906be14f429a81e70bda479ca3788750c1a1cbe3718bc48c1b31b460d835306b230bc185822720610a06620800518a228ec63285cf204608f41a5835903ce0a045b0882d18ce1e447e588410c1a31ac2f691e7259a488ca37940518364c0459f460d9882173c3c88fcb10820e8434a872f185e4c94634860d124f08c41138b3f0c4e306a416c6fb28ad1cbe62085cf0f223f2c42086fd18de1b4463685f50c390a060028c5114763194620823d009641fc0ff82a10bda31ac14082c50b422e72140c00518a228ec632804b03fe17b4635825f18ce31042e783a1204608f4140860d8c1a1bf4637872f0d9e31b2397d2d50d0617d441f864f8c9e2ad449386390e45193e31d864112721c8a306cc6b188214d42a18c63096e122c56e8641156d16862e7914d0e5e3f2c2d0915c8503012c0ff907f06960d6461793f104622cfc5a98b8c81c709645b04005800a038c5f0406988ae2dfa033cfc70f210016140866500ce0a0400280e320461bec5628069089e1834a538b5904523ac4594460d86ba0d4c5bb8b4f044e09645bc907f27a20322034cb670096096482e844f1701019e1408067000a08f437d844f148219a4562864f18fa32145c08c1f0baa1e4413f80690fa240cc82884c30cb61834641882d21722ef46388acf0dc61bf46404acf983e0d4c1ac8c33061608945a181912889193e033823d0c9d)) (q (ReplayFast.packedGroup 6 0x31446285bf0b62228c32580b31af92d6623388c492433cb47a283e91a8123ae2df85b90512196a1e0cd2716b234d20b1c027003a058c490893511d60f044b74b5987ce354a5abc3ad0752528a5a9ce6728c23a1a56ec3ab07522b725a6c3ab07522d3479383e7169f0fd468d4b4d87560ea478c884f1e792c8e233857e95bb4bc45984ad58cfa33a2567c31b03e20a4494f4acb8d4e14949a84497a84a495c24b4187810e061a563c4470cee1102562c23301a64a3a55bc3710e3625b2520c37114812ad672c8cd307ea397a53ac3e919b929be2978f9094830a5419082d294770a54190838b061128e6233901a92db0e3c9464939920a258c0598944926b25b408088ea89230ea47388027002a04a401c890f0922371a498c387202524be67382211ca922ae9dd8e449133226480e88aa925720a47c29270924f40442bc48758a7e1652425c21f109521b635486f690c7160445f485b8ade13c242cc38f23d5212e171892c8e5f15c435bc5670b29193e1ca92ba8c7314bc7c04581802a007404c85808c3f443424a458b9e5e0fcc20483ff1e3916161f283f11a3d16061d485810b0a0fcc1f2861f07e219f468f458787fa34b22c2c5810c3e16141d583a908120ffc33e8f1c8b0b0eac1d485810c3e34641fe867d1a5916062c0858507520eac33e8f2e8b0b0eac1d4945d1a8619f42c0c3ab0752160468e8d2b07c634da2c0c3ab075216041f783fb1e3516061d583a91e4a0fa479d44258a3e42221e0c13b1b650ebe2b292c280730eac1d488bf00720f0421283af17ca2f6c1f1864e884b0eac5ee83e707c6218c5f443af884a0f041d683af0b02161c2c2858b0a95161e1d5885b10c6064a2c0c3ad075e161c2c6854a884b0f041d58e8110960f943278e94878318e41d583a917ae39c47328bd507d61cbc7344039917e0eac00e80150752216443180391cca39ac1fa809919a90c4600e8015012d00e645f885910da0f9401c80b1265e1d942c04039917e21b41f3885910c63a141f28e8f07d2337443a8e5f1d3a007400a8d6d007210948738311012e37046fe816d01d20f042c0c8290b0223421e0c6b726623f347c286b71f2a17641e04425884a19cc74b4875803a00540cd809690db22fc1d5885910c639dc2008cd7003a005404c48638756218c73986791d01218e431801d002a0fa4436809919cd21b643183e50dca19e47414863875239c433c8e6690b322fc1d583a910962164372885b1cca0fac734485b87ee0f8c73a485987560ea442c8e6507da39aa42cc3e307f239da425c3ab075239c41f18e808c3f187c1d583a91095213e20093cc9097212c68c83eb1a35212e1fb83e51a51187e1ff861e908751dc965482d83c60794394480d86e2342a327c64f17be2f843978e8c8fab0dc414a8321245d18e63ea86390752161c2c68bd717aa3e923ecc0fb27a51f561d48e668e5f162c2c28fa48e171d9c40284948e030dbc3b28f85227e4cba35bc7651f0a4f4c2488f948d672d5c7d2464f8b1e2fe42c785830b122fec7d24639875239c230fc3ab075210141f98f188c33414c06f45ff8802173c2ff42fba1b60fe43ec42f785f60bda30bc10301fe29d2303cac714de040451c45f580de43922f6c057080e02322d0c0590b41168e41990332296442202ec05d0062410a2d0c03102ea08ac047459d892245341568fcc89bb063c9d644238ae2165220dc37502210f6e2ea87908327064c7478e8307da39d21e7c3cf1bee132473f43cf898e131470043bf889e36720c9c1931d0a0fc4739419388060fac73b40678ac6164a002c03f077d000e0338be1000a000c8c086a723a900160018005032617bc8df85350a8612ec8ea423da2062ec20c9c0050cfa519a002c00323020d2c1ac947900ce000c71285f1230208f416383cf07b631ac2e6861d07b6019c0019181058e31ac1e78e25000a185463685cd0d060a84420885b0d3612140c943db8006001437d83a90df217bc8249181058e014c97086e907b6321c64886fd19190f6e0018ff5082a014c97083cf1c4a001430a85f122fe090411e83db1d3e172c20d43db847a000c8c082c700a64b843748ff5082a0f3c8bf82410e12325464585cd0be90f3e0018e25000a182c5f440058006460416380050dd20f3c85b8b4d23321bf45a443cf8006460416386d70dd62fa418a84f900ce38941d883cf0c3252cc30f8229109d0f3e335800487730c9480042ff889e2e12140d1bf21ed064e42c83ce81c7315c2268c7e80cf118c002d10f000716747eb80050b3a28ec00180e3047a019c6228c1f0066175420e81e100b60ef43e887db0e8a02341128c330e5e320417f8c7f050217f40c942ff8cd243a2140cb8108a231fa0c9cc450baa0e8403b819318fe18b439186831906184c7ef419384fe38c2033c0050006038c2319023047a1bec2e58067182e08a4980860d107e098c419819308422d748be94a70b562dec8c283da8327038c231860680cf038c0028003047a53147e588412602064c1188c150e5e42c42f980671845064e11e8003000a038c8ac94c4800b167451d83ab000608f437d86f903ce0a046238c7d00660014643860f0b8e17b46448193184217e4114805b0f09064e140859d000a2efc64340058502311c071859d147631f42f9800303ce0bfc610946f0bda32249948c7300fa) (ReplayFast.packedGroup 6 0x2cfc59b8b47166a2c841ce85f90ba2088c882844d108220fc59e8fcb1fe620cc4408b2b00ee21a405880a7106e000403281f910462cbc1f08b4b000e0824586826320be057c33a8fd5168a16ec9f28157009a2cea003c365000e078417582910dfe18c431691f2906f000c59a82230bf244144208ff310d201dc2e89107106d21a60018b35165207dc33a8b448c331acc40c8bfb00d219a4001835d0a7a0d4c4348283179a2f247c482230c3122061348061106d21a6001834b0a7a0d4c0358727073a2eb40ec8bcd1792019489085d10446098c41b46b38d662fa240ccbfb0d6621a43748c6518e20fdc2028819188a21745a1486997f621a429e85430da21ba40718f5d18c6011c1f891771ed23142434cbfb07da100c37480e31eba315442ec04722dd0bfe00185d10b9a3032071d4b7080e1024631406997f619a43598fd701c61acc7eb885d00060bfc71c8c5118d221a41178b3f10a601a2434c65508ae2af413d8b7e85ff1acc7eb885d05fe220443448958006302c1178b469103000c2268c0b230e2d1a434c0030a8e14f429a8543167a300c62d822f0caa114455e827b16f90bfe42982ff20ad214e037885304f6445242ec85d1fae3ccc434485d9fae2174431c047227921762d48c6516860fbc62b484b8bf245aa071c0e318c91ace3738bfa8c9717aca374619957a11045424617908247da303c4790a2a12da2e1c36f01664a022dfc355068e0b3a2dccdf519a605bc6db45b18c2e181a248c4910b622b842818ade8b63142427f8ae28923290c52384fb1489114e008909288834904440901c875711548b343118726053419191b0843311cc2a78579104e1dac404870f0e1a133c19e8452802b005445c41db904e1dac92040cb845640b2062c5350a7a165a00ec38b003900e61908ffe804f394c75182691b39005614580c511a21c5c06288d1002a50441d581db08c600e447c855306da15fc4148f85062249e4381863712122d5c38d849080471c5c93c401d864246c200ac61908820eac00a801d012e15b406583750b62009c01185b9051208640ff889d19d20cbc0968f808b7319f40ed44418e36031446880cb0aa60eac0ed8463002a008c06384410afe209c7c18289113111061ba8027002a25b409681be875f0e2499c40cb8e36032a1d4d3a3044208bc78040f5925e390a065c56b1f7a06bc0658fa5075603142df801d00460a2411f83a906ea06bc1c7857329124f0407a8360875b1c6ca4443ab875a00542d881ff03b60ebc06792bf0b720074865934b06660eaa1d7c0150b6207fc1d6828908810eae2dc801d002a170c36183ab1c6639041d7809927750eae2dc85c30d860eac3258e7f1cc2394c10f893f07a624da325c01d002a0ebc32580991c89192e425822d0cfa393a220d34b0b72009c00e80150b86008c10c80df257e36446c786c31b3a212c1998d92875b1c6c14480c50753234438b85b90b7e170c2d893eb11d60eac7528e8108ae367a188cf850e0a4bfc1b688f883b70c4445f80c511a2076c00a83ad0752008c0618441088615a431b8619112a232497f84691f86406230cc0c50e2e2342188c0c511a21c5c0ed8311117d1606399870486230eb41d4935906ea15b42c080c511a200747c090e708d20eac1d48b4d0cda24820edc0c511a22d641d5801d002a0ea40ed83111e7e3ca404c8d3b07d222fa188c6710b7e16c432581db07560ea479f8f291ebe0f9c45f41db8622007400a81db01322d32188c0150b6207fc71c801d0132031446889290e2e0a2433d9005057735041108ef482c721745ee40cb82c6032a0edc9630c822512065c3ab0196031446881db0cfe1c5c63041db8196031446881db0cfe1c5c5c541db88ae23ac5f740cb91d60eac0658c6918a201a40b1c5bf0b6216e42e1802302c5032e2df85b10b72170c01180cb02c70a2430c40cb91d60bfc49640c58e3a031443185270a3616242b385650ac616e400e80cb0dd60ca486589350516228a065c0c501960e3c00e80230512076a065c863018a0c442938567121e146c2c485650ac600541d4802305760a2c33880cb02c62d4c23288be8623218c2c485670aca241448442bb90c6146c15d80c50b12159447585bf0b7216c42e186ef29420dcc3258680857703142b3890f0ac616c400a85c30d520dc41cf834d05164ffa06ec3ed080e3462062c86301ba160c15d8023002a11b4062828b08c6149c18886b3122624e206ec0dd127623ac1d58e731b2a2b762288e7a81bb4cdc00e802301b924ee475893b089e11346cd493b9b2e23ac22b8e88925b23ac1d590f292270eac1d4924f15ba3e92487c863004e0054293852102510ebe49f86b512590aee1458863035e243c7d285832436005401180c7075e16fc144823f003a0dd47c08027075a4c3c953821905760e5c00e8015013233a444e42bb802a06bc431802724fe066415d85210259243e90d8015004614f4145859708da031a462c7190b2d228e00a85b103fe16fc325802301960ea446288a3113a190449d490590c60eac1d4851b0a422414489890f07660f4c2328f1892df44047d14935a7ae0eac484896f12c624d41e98dba927724ec5aa82231d86107c6ba4b559e6a107c6c1493b9dca107c6bb49299276190449446b390c635ac2c4858316aa1aca475c8eb1171231644a8023002a))) (q (q (ReplayFast.packedGroup 6 0xab61a9835902bf01bc826815e84c31bec539423d97ba0fb45f041639fae09f413d816281c7156443c4063808e0f22002c01500c608f4002826101c607a4318861b00022fec37d86f905d61bcc30a8fdd2936171c17885e70bee19a41568bb1186e30d488190a726490bae00a81e90df61be42f5946f20920bac178c003185a08b460242eb80060ab46008c37045e2ce4429845716f10ab6001822d0462302c59a885308ae2dd20afd161061a0852031c0e31fae005411e800504c2038c0f486310002000c37d85470df214f429a854302be300c2fb82ad05d60bc430a85c7105e172411b907700a220fc819910325ce0f545d78b3500aa018c82c830701e206245ba92b71fb10bc62a18547000614f429a8c03055a1caa175c0e3047a057c2a18547000614f429a8c03055a0004318800504c2186c1a5835905d61aac2778b0b29021bca175c0e302be000c000800504c207a437d834b06b2303c30a882f05a22b0a156c003098613142638c0f297a2eba0afc001000a0984001834b06b20ab425a82cf1586005400080e304c21be437d81e9000a0ab42f585c7096a150c29e861509de08f40af82eb098a2b62175cc2d05522e6a0afc15f18750ab600086310ba2038c11e800504c20ab417882370bee41dc028883f108e40cc3a1910317a20aac96d8bc3169201e426042ad80060d641a5800105a209845fd871b160908f600282610c620004001834b06b2301c61885d1045a0ab462a907710823fcc4338b9f096a0b4430c8ac2800b0984071863100022fec11e8c431fae000c603803f186208b42e886f918aa463483b82a10c3221047e58005090a1aa42f28c73205219fc631423d84c2038c318800117f60ab417585d1047a30ac61f822d0bee41dc420883f108e3fcc819874310ce440c96d8b991766192459d423d8ba210fc61685f7047a08bc59c861d0bee210441f8fcb20661f3c8818b970c922ec211ec5f70ba20bd483b912f1672210441f8b97061240cc11e443f8ba208b427b843f0cce0bd462e864b007e174437c8fcb1fe600140fc848505421aa42f28c59205219fc62846678ba21be459e8b49231a41dc15088411f963fcc00291b9205e121435485e50c822d1221fc43f17b9192e42092e30d8a317a21fc22d231613dc2e885f7231a41dc1508841107e3f2c819800522061214325940d087d192e1848bac887f1be45d38b510d521e442f28ba2861303c40c48043219d0bae0018bc8855b3f5c071426181c618c41848bfb000218c407182ad04c2000c2e682eb180e08b47eb861b18aa17dc7bb874b22d6315430d8f770006301c2a3853d0a6a150c0fb940d16c50bae156800308120fc42018fd7180a2cf4628822d25be31643338c5b0be6220c4208ff303ee50345af42ad9fae3dd2130c1e904c230c47ba8c3907fa51bc2f58c2a84c30ab413081e905d60fc420183fd0c9610fc33986af28de37c477746af8bd61794623467398d63b34625464b87fa100c1f881e90c9651bc33985eb18d619ac646467392823d72325c0150df61be47778c5d18b617ac824443f85d60fc400185f31fae3bbc62e8c05096a08b45cd888306bb3fdc43342eb98ee0bac184cfd71ddd0bae00a8003180e08b42e881e90df61be42f584b50b8e2e7c2f8916c855b07a420483f5080231dc62a864b188509860f48b4116920fc41fe8b3d0c962cea071c63100022fec001835d06960d645f3843f0d5e038c1758309055a1bfc59a8b4116920ff459d85eb096a19cc42a82cf165a2d1459482610d651bfe001835d0a8e0d2c29e853506b2150c2048401180e31dc62185eb096a19cc42a82cf173e31cc1308b630d670aa41248ab0861330c42048b3885d72cdc2048c1c855b000c1ac834b0d2a0b445f38353055a2cd45a082ab07e20bac59e83e106122cbc1708abe855b000c1ac834b0d2a0b445f3840907ea301c62a80310c3246d4156877b07c220cc86c8bba8d5f18c4000859397ce4c345fd443f97f619fc3188f5917f60004318867f0cea14f429a859317ce2b6c5f385470a6a2f8435989cb0c921abc21f46b3975a2f345e885bd17d91abe0239389013918c65fd867b17d1186661882ab18ed185e5e882ab17e10bc662e82ab18590ab61ac8353061630c460e82ad18f10bae5a58003166a2ce41a98359166e0c2c156c21f25ad08de0018237180230341568b92846f40ec15582af172d082630593a882bf000c60782a91751055e0b88a4d145e05045294069a2361f4c9c0400780b64c1a000cbfb0cfe2fec35980010dba0bfa000c00117f601a440c86b302ae001c5e6805b062a000c0af91f7108220fc4238ff310661d0c7d5837f0da2303c593803103f2208c047829128721ecc17881770dd231e20afc6b300d220640008157179a185c11b82090d6601a45e685f903c23fcc0af8834846f2fec40c839d12b5082603486b30002055c357800682bf2fec034866910321acc0008157179a17e40018623107e211c41987431f56194411b8c6918162c9401881f9104617b41b291fe82af000c114822f17f9001e00086b310322fec03486690006001c6058c230ba2016c106400780021acc40c8bfb0006057c02d8157000e1b44607415f80d22f320abc5f30006016c8848833107e4b5400386dd1819001e2e8820c8003005430c86b310322fec03486690006) (ReplayFast.packedGroup 6 0x884762467391c616ec00d856508da45147ef8673020a234a2e0cdcf04423742260c6ff004a22d438e92310a7214842cc85630b8216ec2d980130b8a1d2c09384b908da13023a5c8b50e3a14842cc81eb246214fc29e81ed06ea0d8491385bb0b8a18c436183970cfa1bd23a3c3cb09711cce0ec839501bd1cae3de8ccf1c9e088471e47218cfa1bda34ece431cc60aa434e46ff9136004c00d8099116a166c19981e903ce2b52357cf850eca0da435746b38d6a497a357d3311f3a3b02350c6b50c411a7615593768d3732bc6568ca907ce32d437586df19560aac65c46738ce61a6c6f083fb1bb51a6e1f483ef1bb919ce6578cad07c632c2333c3cf1cea3a4c2668dfa8c4b38143128ec682ab05548704657802600940f681e705a20b3c3538128818f004c01080c32216031a325c2a910ce05fc40b4631835e18c2323cbc71f51190e009801b012d18c61c583751f51188614894208c33161468c42d3852a0c8c16946178ab21f0a308c3952141183e09d850304a51816281857c8bcf0dd42b392170bce3e02088cf892792044200fc01f003210fa225c44b089a1f0c442870c8bcf1e1c2c9934e854b0a94a1b45e58a9e1c5c39992708b8f0cc40d044bb8eca3e149f444b789764ba425b45bd8caa40522d4c7651f0a4f4c7d08702892f156c082849682af0aa40ab45a78d8205549e745a58b9e016c11491f923b9164e053804900290b1e2da8325052a16dc2d582c68b0300ec31090f11082040c8b8454980ee3f92044c057005a02222a0c54f0af9002e9e9800b265d13de9158521212d085e308827d05ee085a00ac0151f15106e00a841a89c700549be44c1802a454221fc01526e910ce00a9392886300549b543d7802a51421eac01527050dde00a869c86bb00548984309802a4fea17fc01510410bc600a92b68223005408842eb802a4d02163c0150f990ab600a865682bb00540ae4281802a191a130c0150b8d00a600a802884bb0fec9f241938bf2016c2e8822b0062064c884825d011e0c648cb91f684bb174483341938bf2174411591188293097482e40679fbe16d420940559fde00348a4400780b6480400340099fea10442188433082a45fc12091d52302019c25584ad001242a414b8ff900aa01bc038806b1c9235a473c8e7d1b7637dc6ca81e10ba600d407480a3016e1d1c3a7872110a21694321400980ce00247fa842d05e205240c98e7319ae51ac73b4193802a47542558ff5081e1044216853b0a8246042f781e7210a3fc49b982970b8e3fe41eb807703ae25ec4e489a9139e04ec6fc8cbd080e37f20a4d32100cf15047fa91d5230205240338f93023a0b1c87b40678bde019c1758e750292335c0c98ff5085a39cc2028986832705f40c08dbb237e3962033c1491fea10b42a4853b00a647548bf91810bde09848df811d00ce39d466b819305fe516472c40678a7647547fa842d00ce15240018f9f277225ec4e489d10a1a44d47414261a3aa3fd42a091810d4e43da0a4c0151fea103c208842d086210cc2a091d5090a460415080530bde079c1408261013600a4767816d01ce0a5c0a490f7242a1a846b48e79032639dc6dd85c7006a17c487c90b084c301bc036826100e239246fb8e79032616f473b42819fea15048ea856900a6460414090f5085a39cc03582ac80133fd42088431086610548ea848522fe09048c082a1095612b400490a9052e3fe402a806f00e201ac7248d691cf239f46dd8df71b2a07842e9803501d2028c05b87470e9a1c8442f85a70d35002600a91d5095a12ac7fa840f082210b421884330a9214ec2a08415090a45fc12091810542014c2f7800303ce0bc417f90851f3e3fc49b982970b8e3fe42f8860f00ee0c2466e8c9919be329c6718ce519a233842e580350d060022184c30904523a646cc84511d090c267288e4b08a2364217fc0031ce6335c73b82310452101c72c8e49234e468c03a807904f2075c7cc8d9485e300548ea84ab1fea103c21884330a821054242917f0482460415085ef03ce0bac3698d691cf2335c73e8e7f26e600b42e986830b8e17c4302860b1cf63924004c62d03c20022175c0151fea103c8c085ef03ce18242e3847f07b10ab66ca866515b90a06930809a84c301c472c809f050108f62e68377229d08de078818d09c24fbc03d906b07263f4c03083251ffd057e0279182812701141004061895a06348b24005895a3ff2000c061046e0004318815f000a2fec33f8bcd0db62f445f8823d17c201dc2038b332336439c5d6878b17210186000863102be00145fd86db05fe1b3c5f38bcd17a22dcc5fb85f900c221240494237800218c40af859282c7154c2c0415f82c60004002835306b2057c00082eb055a058c5fd8631000a3f5c36d800306b20d2c167823715f20bc4271807904c2402c32a889485e3000c1ac834b059e06745d68a51166605bc5c84261800609846168c0518ba317c5cd835d25a9098617f800320ee21047f98261166a2ce44338b2c84c3195413091e1186d0bae5fd8001000a000c1a5835922460bac36d82d085d72fec0008631000a058c17586db1fae186c001908117ba2f245eb861723190bae7eb835306b2014425683cd0b560bac7fe801901e23f6c367830c85d7000c0b68bdd17924cac59942ad82c62fec0008631000a3f5c156867f0b51)) (q (ReplayFast.packedGroup 6 0x20cc105826301be009a054c02f1b8a48f40fb8ea725d63a7a01ac02f17ea2fdc9708e9f006a09041248d7110aa10e42d591e3282602a425384db1fa900d69708e9f00fa3a6c1118dc500760814411877b0efe20cc426820b0cd63a8c01385cb05b210542d583ca801300bc03e8e9b1b8a2fd45fb80530bde45f40ff8d71048200d40e891d51fea129c20a90b719ca08a41fa8e7f0012136c2a48d9d1fe2028c70091cf0e8202da41ac0711d160fb473f41d1805e01f474d81d1045211220e8c0530bde07fc5fa8201106a45f46b891d71d4e00bc03e8e9b1b8a0744224d0b719c907462e6805b006a188c106883f108e0b6c41987430416023c8ed826302da05bc6ce8e0103a2036a017c07d1d3637145fa8e9311da3394204802f1cfe11247308871120a390402991d7112a3a9c72985cd045243f2482c07d1d3600bc73f88711d2623b467284091b8a1744117890521fa394a482c07d1d3623b4672822f005e39fc2248e611b8a3a4c0be84091f92067c51f48718bf217cc7298bbf1d4511260178e7f00fa3a6c74988ed19ca10246e28231089239040c991730c96394c2f982db1d4609f47e8444980fa3a6c74988ed19ca08c40178e7f081237145fa88951ca64554224402f9b8a3a4c4768ce500fa3a6c204802f1cc208c48aa91d8805f01f474d85f71b8a3a4c4768ce502fa10240178bf5120a390402991d71d4e1734247887122f608a47008e5300f22062482c17d265523b674988ed1c82217473f807d1d3617dc48285d11b8a242c73090af00fa3a6c2fb8047220645dc700490b845a45ca484cfd71ca52416023807d1d360fc48b78e7e91db3a4c03e8e9b11da0fc448248ed9d2623b4482cebb1cfd23b603e8e9b0bee17bc8be8d71008e37149c78d7b01323674729806d03c2444c70040ab81be074405547599fae39fa03ec07d0dca3aac33886df1d3e1bf475340e5889e39fa03ec0e51b3a01f43ac8ce491a336743acd0f50eb101f6072807d0cfa3674745844f048d01f60728d9d00fa380403d8758886310c443ac6630fbb115c751407d9b8a3a4c0be80e500fe04cc0cf8e93020e390403e8e53044228fc33e84051d1501f66ce807d0eb319f473f8431889e3a2a083c00d1d26041c27a83cf1319041ea56930f07a2452433e91d50012400a072cdc501ca01cc035807700ea38046728e7f1ca605bc074802f0eb639040838e9311a20fcc48487dd20a1041e006833b0542463c120930f1d3e42d48ea8ff50cca3a9c24284151d46174c08390d7109a1d62072c8ed1c82014c0728e9323aa12ac753930f08431b9474f82578dfa3aaa072cbf717ea23b47208fef1cfe21d472980531b8a2414672802f02fa0fcc98794ad231e0cec74f8d710482095c12a89090e7e1cf43a4903320a20f3c33e8e8b089a108475180b704fe028407281d10861242602d808a920b014c9c748ed91da434472948f98dc23982476c1ad11d719f474548db91b639823adc8e719ca088401885e1001a01cc03b8e011cfe4bec74990ef216a0f346e28ea7090a05bc074875a8c1b19c474f42479fde39fa0d6c0071d36239c672822113920fbc2028e7f1d2647ec1ef90d321de1bac75184c31c023714a0d8e60800f001c6b881ad19ca01ac0268098835b001c6b880a7035a3a7c11185d1019e2fcc018840726021834420883f04c63fcc419882303f2091c12191ff089a39fc03b9060800f033c5f988e719ca016c20391d3000d239e023938e91c70ffc46dc6eb1d25236636f8ea6858b46248c58ea70dbe3a4a04fc5f70446089c7208e61008a4cb404f91771d3e3a9c700848b220645e43ef81731f9637141ed82c51ae209648ba48d38bee4be4897883f1b8a40cc32491031c0123460398077079d23260be81771b8a164c70048bf801a3f920fac6f103ea1bda45cc46d20d122ae1e583cd086a10b424f854a914700cc1ff90fa913b00440068166913307342bf8451252920de032883686130c94184489580063e7a2e1c55f0b85057e001815e91070dc44b6458587e6161243dc2312991172e2e590d6909f0fe442747a786321e9a43cc5f3110521d600191c28c0f000c8d445918ac616420aac32b02a9007e008801e80730e2c01c45e38ac6181a049c5e3012521a60018bfc90a7000c60448518006304a19fc36f27d10ce619c833e877700f41dd4837844e4c7a184c39106111de60d58778906b000c8d1482f870e3e32410c22b240d206600191a6902f149493047d3800633c214ec29d0d251f369ce917f15951ef67d38e528f23120c43d474f893e41123a6ccfd044634b23a5c32b28590e6639586e7115507ae0f481eb03da2f2c72a8bcd07311bfe26493448d9314045b2469b8a6e21d216bc2d70dc60b3a339c6d70d920b52321c719267d171609984d08b2315bc28a85908b8314242a044c18aa61c5ca3f41cf8caa034c0e7449788e6125a012c5b3002600942e286ff116a1304354812d0c860f34339869b0b8222b234dc8b50026009437f84c1025a48d438e85b30b8a1aa43218673079a252c49e89651216021c07f8cb919761a6c37e84f9196e19dc2cc45c182061704285869b010e226a34dc5bb0036079c659851b1faa1a6a2e0c1e903ce24cc34c85c1197119ce2d98013079a009409685c50d5207a40f388db11da238c46c86990ce6239c1d98d231dce) (ReplayFast.packedGroup 6 0x2b47304031800e39bc1fd85a10e7e3f2c12e8e9f0cba3a8c228803080bb42ec730860b270a017401b809080f71f746ce4037806e3a4c36f8ea70cde108201bc11d19ca001c7378009098641c473f83e90c1619bc74f81e917ea0f3c85d8079270a39840af807b00ba06047208d9d1f7600da08ec0090986041e89191391d2619241e740098012041c0038e6f2176380408e87d71fce1bac3708e931d4e0ffc0bb848b0a2104760038e6f0dd61b8474992911d4d041e2fa8ce481cb1b8475340ad800e39bc1fd803f2176380437386eb1d561b8474985771d4e05dc28940919d16001c73783fb139100260038e6f1cc2002467290d11b3a024474583fb015a01744e440ad89620392048d0d11b3a01ee43a875880bb2fd45fb822b1c82013c8c7833b04f20af411c4031a1a23672004c0432279001e0038e9b0012339447388d08013001c74d805d1c0200248dd8e7e801300240038e9b006239048e08e6117ea014402e8e010c0e394c11280f121de3a4c0c081e717ee0fcc03d8d9d00e6164c00a8d71015a00b404892110e7a130c41990bd05b605ac0e984b323a901ee00384311d35017600480071d3643bc74980311c824704730818100fe2fd409981a500ba39fc42b8e53020e057a02ec009000e3a6c87780311c82470403f8133034a3a4c73081810bc201447f791bd229212d41e680191ca63a9c24282250c6a0a8483980c1024d00c60038e9b00ba39fc8de8e5300621d6c7f740319b3a001c74d88eb0012001c74d805d1cfe46f47298221006243bc749840523561994751405d800e3a6c02e822100f501760038e9b00ba01ee72990d10862367202ec009000e3a6c8778e9307e6014403d8e8b238a4b846b88e9f0bae092402e407b806200240038e9b21de01ec74940978bc201f602883ca80f74bec700844f1b3a01cc0d640378b2635c2003c00900a212d475385cd00fa001c03d803719ca025c7208031236a3fcc420811d24ce3a7c43c8ea3031641dc094418b87ea04a65df8e7e823b025c7208007001212d4753807d006e339401891b51fe621043c0885f05561214256823d08123a4a04bc009096a001c18a861b23aa12b4379403780f60024028806f006e39042f791d50402047404d4037812e3a4c03d800700fa002425a8ea70252002425a8ea7236a00dca068d7082533fcc42088390eb1025e03d9123001101ee00484b51d4e001c2e68e53025212b48ea8e41012e20dc0c98e0119ca062403d4097801204a425691d51c82394c003807d096a3a9c04b8ce507ea00c473f91b5046e1dec700883321b1025e7298009025212b4003819700f6380486c87891fe6025a03dc051079a16cc078806d00f600a204bc0090252065c25691d51c8201449338e9f0e4a01f40fb8d71012e10e441a4129800e0c5430d8009096a1bca003c0091cc2001c0178e40800f001c730407b80a21c9483c9020800f001c72981d119ca002425a8ea700a201ec09484ad24ce3a7c3748256825301f400480511d26085c7008fc90316403403c82fd0b563fec1e68573094a3d3203dc16d26560cac8718e7e800f0744672803100fa002425a8ea70b9a016c003816d03323a4c204909523ed001e0e88ce500b600c403e8009096a3a9c2e6861b000e3a4c20491f7041a210416d86ed1fe60e7419a81f8800f001c0e88ce5001201445fa8bf7095a1c941e685ab00f60fd42038e7f1d1647347ea407b83a2339402d85f9006201f400484b50f0a3a9a003c1d119ca01f40048019000e39fc03d8e01042e3a4c094946b1d15085e2048177147d04a602884ad000a1c9409482c3087210d40e240078032016c2fc803100fa002425a8ea70b9a0fd451f80071d16085c6ce80731c0205dc2d18e930ef647d4002421788ae19ac75141d1801202a60ca809c80fb00240548e61005e3904117822319ca17d4729402f8bde46fa004c07d1d360024730802f015308c41138254805f02a473f81d11c02085c0048e6100fa3a6c6e2802f1d4e4dc43c5825599ca218c729402f815239fc0048e61005e01f474d8dc5213a12ac67291d507ea47643be8e4083a3074410bc02f00fa3a6c2e885cd1c824ed475341d18012398403e8e9b1b8a02a473f802f26e242a467240a980123984017807d1d3637145fa80a91c8222548ea8e5309563a9c3c580b79fe23802054c0a90012398403e8e9b1b8a1744433822d22d502a60048e61005e01f474d8dc517ea17dc2fc85f31cfe394c75188951fa641c4313827d1c8238042618ce51fa2219c02c816f01d20b6c98d400980fa3a6c00480358bee21c473f400997ea2fdc0048e53006a390402985ef234a225440c81ff1cfe01d412a8d9d042e1f7201ac0091ca600bc0548ce500fa3a6c11780348153011c0cd911c806b00bc01a86e31d4d00d60048e53005e01f474d8dc5247a1dec3ae803508920fd473f8fc921c641c49688e00806b371491e8ff3108201f48828e9a801301f474d8dc50012390411180350152339402d80b7001e00340268d7103a23a9c91e877b0f0620cc3a1820b23b6098c06f8d9c83a31b8c01740b78012390403e8e9b044600d42e88dc5016e3a9c3d7923c816f00bc2f584ab0799001e00383be815342dc017403580123904017844900fa3a6c111820500b60fd42038e7f1d1600d4007800d009a401c6b880a90ef6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x964a098818806f17a412d930f03fa003c00682c10572086c7f485b5047e0bdc10a402780ae017473f803f000e39bc00a8ce50066002474d8841108e3f2c3a19317082a01a46b880271d1640a42f68e9f1b3a47ec75185f3000e39bc0048e9b0b9e00dca53814923ba390402485811b89009e00a8ce500ba39fc0048e9b000e39bc01988411f964c5c20a80691ae2211c3a1803f006e4774039883f106619ac7eb802680e72fd45fb807705b2029c2dd8fe508de019c4648d5b1d2501a60048e9b000e39bc4208fcb07b6436c74f86771d1501760038e6f002a33940198009108a3a6a01fc01519ca002474d80071cde2fcc730805d007e39fc17a85ff25f1017600491551d3500fe01f8e8b1cc2001c737801519ca00cc0048e9b0b9e17b443d8d9d1c0247ec75185f30c460bec4208d711f96017474991f125ba371472981e90b25017600a8ce500123a6c0038e6f09c23fb483885bb1ca6164c2d2817b1b8900fe73080071cde0054672803300123a6c5f980571082211c01f8fcb1cfe4c5c20a874310f638042378ff10e321bd202bc0071cde002474d85cf20ee188c01e8e7e807f0bd42ff403d801221c474d403780b601647298fc91c0100d600480351d35005601e80371cfe005474980091d36001c4698e6e802b002474d80151ca600dc73f8d7b1c8217dc03790e71b8a42dc4858e60807b002474d803d1c8208b47308031002a394c0048e9b007a39041168e610bea371401b8e7f0bee001c73787cf0fa240cc88187271c0100f600a8d7b1ca500de00a8908806342dc7494015802a39040048e9b1392089c73080071cde3aec85b8e7f013e3a4a00ac0091d36088c0188841002900c60048e9b0446001c737803f1fe6208c7e593170062190474f403180123a6c11185f9000e39bc2e786610cee3a8c74584a9110235c48138d9c802b001c98c8e6e80130054672803d1b8a02a401b8e410012394c730821f007a3714018801519ca19248d68e00807b002472980371c8200c40038e6f007a398410f82c4807b1b9c3708eab1d4e1bf43064037806e3a4c375801519ca00dc749919f1c02015c6e280e9000e39bc01e80311cc205c42ce88d880af0054672803721863a4a01bc4f90012394c00a8ce521ea39fc3018093054200c40038e6f006e01b470083cf09ea440c3ef875721da37148e08e61061e0b845894037802a3acc6724031802a33940038e6f00623a4c1f290f51cfd00c600a8ce50062390402280371cfe01c4304947b013500de00a8ce50062390402280071cde0f8c7458663271e01ea018c6eb1cc2005467280091ca6001c73781ef043e1b7c04e90c31d4e0b542928dc5055643aa00ac0071cde005473088e30cca3a8c3388e9f0c5a001c73785d50012394c2fe8031002a398402d803303c20e845f980372382390411080571d4e122c94888a321561f443ed817710661c8c398820b22121a1c0fc826728721ecc3104057802a23e201bc031000e39bc3388e9f0baa37148f887db0e8a0024729805b000e39bc019803102fa022a018c8db002b0024729805b000e39bc0198bf3044a00dc7208031002a1e243c78fcb0e861f8c96e808f1d2605b40bd81751b8a380407890d3095e39fc75390510bb20ef4863840d0aae121c4b74031800e39bc1fd88ea802b0024729822500b6001c7378033002a1f443ed90330e8a4b740478e9302da05d402e8e0121a639fc82884c31c11005600a8e7f006246ec7004031806e39040048e53044a001c737919d0bfa3a8c32e8e9f07b652b46b84015806e39040048e53044a016c0038e6f00662fd45fb8825240a42f4700826305b600543f2874525ba00c40478e931b8a05b402780f1095e3a9c2ec90c7090a04b415e82c900ae01760048e53044a016c332802680af01cc05580da802b00247298225217a0b749028825006e3904828860d00b6001c737803303c22fcc2ea86bf077a11cc2ab840d002a1ffc39f873525ba134a00ac40d1c02079c0038e6f07422fcc23983b50aae1ffc39a84d305f23714034804f085e028406880151b3900de0048e53044a016c0038e6f00662fcc2ee80370196371402b873f0e7a3f2c7f98833206646e4993902f03f246d42ab82a3054e0174745808d236e39fc90290bd20a208cc16f8473081a4242046c241000e39bc8dc8415264e40cc41980091ca617740f083a117e63674013865f1d3e0f6c121863d1ae2504c7f78e7f0c064814828872304ca11cc3e5868a80d311d4077852c804f394c7518027235d01760038e6f237210540048e5300b600cc034825d1ae23a7c024865d02923a8c8d58d9c80af0024729805b000e39bc01b82250066023201bc0091ca608940038e6f00660fa41ff8e7f1d26434c70086df02ea0b849048ea680630fa48ec40098cfa00246e280071cde00c46728e8b07f6017473088211c8200dc01e90d1295a36746b880570146107c045873f1f961d241de80b50b3e0eea02ec03119ca42ec7008059000e39bc1fd80370012371401e808b0e7e3f2c8a680e4806f00c467280091b8a05ec0b78e6121763802018d0d11b3a01bc12384570c4e3a8a004c009098600c40838ce4806300dc74580071cde00cc1fd805d1c0201640188e412382479c7308ea702ea1764045873f1f960ef420e841f1d3e097c6b8403180ba380401b8e8b0062) (ReplayFast.packedGroup 6 0x22da0ccc1ad0ab222dc38e8463033209744b481eb033225a42cc84f9116e159c481859b04f10976231825d03d608f213ec8b7035a0e841d383a3228a0dd407d921304f907ae2cb85710b3213e445b81ad07420e9c1d1859b04f207ac8a2837501f6491413ec4951002202411f84cf03561ad448c41eb91ea23540d581ea84f322dc0d681a904f2074410b838b065249143558133285509e61d083a7074a06a43ff81d1100a1ad424a810111bd0976231859909f20972132c8b7035a235446f8105003a237212ec5670aca097423188b7035a06641d083a7074a1ffc402849504ca04cc3c38279122223d42cd813b11a909e60d683a707420e943ff880509261a5424a80fb116e0404082827903a21ad42cd88dd1482237a13cc8b70332166c4784265916e06b40cc82171222166c08088f084bb06a42328906848f15640d6423f874e0e943e341eb8276085a0e8c3a7074608fa0d6c8b7035a1c740e8857101a248ac48641d1847a06b438e83a70746074448e892311ea48ec1ba934d122e491446b89190a0a04f41c186a11f8213420e8c71d03a2166c23182470ace0dd49a69299248a07ac4b34247835a224a0e8c1ad0e3a091c0e892b31219074611e825d02760e2438e83750b32491427c852103a2255c40987350d6a1ee444387130d4219544a6880d128d097638e92b311dd091e0d5823d117a223c23685050276230c2ae8216847b066446541eb871a08f20d6c247116e07ac293871d112e06a41d383a50ac21f0c0d682891151091e45b85712462231a0f5c8b70352066412e897312ce23bc12381eb12461e1c0998561042d07ae1c481eb2671097638e922b0ae215840d4889703320e9c1d283890f861dc44659339111d044638c81108333146c0cc41f78ade1c7c236859683cf4a54228940a833322dc2b781990e3a1ada0ccc3a104ca10540cc81e70e3a3a547389227201e0f2474e80470812339a0f3c19904ca240c421828b128506662b787150d6e066413c8265082a0e9c1d281e71126225c0d483890f8e1d8c0fb92cb04b909e638a8265082a4d2c91381e7111e224c1d083a7117a231c9a181010a161c2a132c56f04ca1c542ca85651185099e176908c84cb1c742b783a11d2a39c42ca92270b3210d41e3872512d617ac6e3848f1d5109862b392a884bb0a144504217874e0e8c10b40318ade00c212dd01709a109660268f8e84af00042a5425587b23f942d5800d079509261e585e2848f091c285850512e5091e47784fd11e107de0fb88a884370e9c1d2821a84870f241e3800d232109061d083a724e21a6481c423f82ba479211ec3a512ae251c069923f246e25ca11cc8bf079107de06981f6846f0a549d3421b8f8a490210bc15d1016134201ac565006908362b885670b2d07de1d183a51fc607320f4c1ab074e0e9427f861703d107b61d383a30d6a13520f5c7730e6a07420f4c80b03a1079e2b0855d120d074e91c87fe83a30e9c1d1813b09a106b606983a3074a1fdc22d819988c616620c9c4990a5612720c5cf171aa60894780415f82be3ce41f48f5482bf10041fa8f2282bb0e941d387c2829349c443e87fb0b8104a672b8e5f07ce3962093c4371dbd04462938422820704440818a2b020a2982081c0ff02062a0a08ec317063a295a088ca7d14a2040458440ef855e03ba083c6831c0503be82781f88027004c2c940e580260b1a06dc0130221034600985e68197004c20d40c78026138a05bc013285d02d60098432815b004c1ea40ab80260dda054c01306b902860098308813f004c17f409b80260bc204ac01305d5024e00982ac8123004c97b408f80260572046c0130501022e00982608053004c014406580ca4302029c05323ad01ee29781d880e7195456240699d6a01a477e82211a9501a611782231a09017615d8e3880af0f747718ec10442345a027c21f1e01012e78b8ee304463b0201fc3a927463ae41148eda807b0e6407a40378ade146c32140258cd20a0a010c553249a49c200dd0450a95004e0f388b50516226c44f8013115a07c438d8025119a1c5c7214013916a1c6c45a828b113e0dc400d81ed03ce0b4434a801311220b3c07d85c31182226c14488a7073e0e2c458820703d61c5c46692750cad006e45a828b113e226c14488a7072e0e6c00d81f1065e22b200dc1e70c8e07a44348207065222c2009c8b50516227c44d8289114e06bc1ba8013115a07c400d8397073a3ea44288717004a233200dc8b50516227c44d8289114e004c45681f106ea07a400d88b10c620e2c5f3839f0cf6214a00dc1e903ce081c18b8eac80270dd444d81e90026006c0f38021006e0254446832f087e33a436c9245117622c404393ae806f0de408b80c7252500d62b8846d118900ce7c1876b281e49949a2403188f214542794015a2fe013c25e4009860a0c0c1b04007800e39bc0048e9b002a0f9c2008e7f19ca00c47eb8ebb0f7900c60048e9b000e39bc00a840119ca0f9c73f80311d763902018c0311cc200540038e6f00123a6c1f38e7f007a1004672807107fa3a4c7eb8e5321ce3714433877b1066467405b403180123a6c0038e6f002a100467283fd0061009e31c81d8802b001c73780091d36173c5fa8bf7002a33940198027046208a41178e611ca6390401a80371d3e18744208fcb262e0f6c20a8d710096)) (q (ReplayFast.packedGroup 6 0x472210ec37f0c41007e08f8379052a0c94935815b003e02b410dc09b015d085e1c39440842b0a549174213a52e085403c8ed283bb034c41741d183e20c5c76041b78e3248aa0aeca15036e285410989a502ba26ec03981d082bb07740ae87150ae2074c91588831442289443f89fe84270db40ae8a1503ba1c540688375051226ec92289f103560e24069901d141608cc3dd86550eea1ddc1a082e70f4209ca0f5c467081a407406986551fc10776514871702b906de14589e082bb06dc4dd815d145207744d280d1142907a62b3811083bb2854145815d145206dc4dd89e1108628840e9c56508da4cda0aec1d302ba27c20e9c553070e195480a84691439074614489f0836f057422089f083330e240d58f830ed64fe43e0401583f6488c00a415d8512285206fc5511645036e38e9244819b17ac1e340cb89f2068203bc1eb047e01dc2aa83a7074a4b14414857f08d222f2063c6ef0c560a74045408f8d7a1ae40454013871e15cc009885880ef066403b88ce80f715cc04781dc80ef154c38b807700f611a4481407b80ee01ec488857f104e1fd406580cf0ed6031c03b83a7074a49043e388fb0356033447a407b8afe209c3fa81b70c9a032c067876b00ee031c03d83a30986036c19e81ab11ea4904919870f11f623fc35584c9029a3eb410982111faa2ed206dc15d1051031e03b88d500f6143448140a7a06e126a03bc07b00ee232c28084fb0a0623944b3934d12b501de06387170aa60e9c1d28077269a070c9c3834306c61a5495d870310e61f1c0d5891a80ef031c38b807b09f2036c0e8814f25764af41a1837d072a064c0e9807701be029c0e2853121121aac38788851f0a49c445741d38e2e0e9c1d183a509ea1aac387888517b2185a0e8c50709f207447cd852f0a62247438b8553074e0e940d583890f8622143b8934883a307440d5891c83a31c5c2a983a7074a1f1c43992711291036e06387170aa60e9c1d2896712ba4d2c49181ab0f8e209c234857e818f01ec447850d018e14242868966818f1c5c2a983a7074a031c0d583890f8e1f0c41388850ee22262063c95b01b6247203dc07b112607ac46585530e2e0e9c1d281e9116e459c0e880c7112d074607d81d107422f4c5f184ad118d07461d083a70a9e187c2a040c78ae60e841d18859071e06fc05381d9018e013473484e11cc9004e00981d8836f0e8c1d284588327053c28f81170b8d036e2b980da821f12040ac810f2285032e1d183a508b501ee0e881931202032c47a807b03a60e8c12e81b711fe1aac199814d257e0c3c00e821d11fa08f4486827b0a4a23ec629821a83a3064c0cc87171229032e0c9890103a601ec0d5821703a20ccc09981410d5623fc1c580ca83a7064c0cc85531229064e03d819303a622da12ec3a707461ad49b3923283a7066446781d3037e02c412e83a1074a230c23384290fd615ea0e9c1170232066446781d3118d09760cc85530aba25c20c9c07b03264d3445b42478232070c05f82468327064c463915303a722bc38b823c832706640c98925035609744ba81d322a6253a12ec199269a257a0c9c1990326454c05f894f047a25d408c81c3048f43741a280bb271a02a401483430a4a4e5c0ea4241872a026c0ea423d8ab209020c9c1990e2a15b40c9895e83a70e841d383a50ab21a640e9419383320e841d383a306ea4d347cd92131f0225d44a7895901f60da434c82910326200440388090e76134426782e5056901ee0cc807b11e623542a9819911e608f438b81b6847b1ad446f812111c107a61d383a50356459a090c375250501ee0f5823d027604f403d88ff0aa61c5c0db86ab024106de1d383a3099e074439a833d2555048648088f506520e4c09980cb861a0d14941407b898607ac11e81e9027604f403d81331236254c1c981d50e2e154c1d383a3074a459c2a48bd880f70dd409d813300f63e042b581b7124501ee099813b01960dd40908049124607141c7807a819704cc09d813d01963b4c44b40cb848e032c46342478266006403b8075048e04b451d8956848f0e841d18e65095a39d211ec23d047f1c5c0f5423d83d60e8c1d384d10e6a20ac2a9857c83db0ca418741eb8332233a06dc375071e036a0f4c199119e07ac24284c303d107ae2a783a7074a1c5c8b341e9833214a45f141b7871e01ec8a241ad840e0bca0ccc8b7035a0e841d3823d03d206a42ad823f100206640db84fd042e074424a849302661ad407d81050d2a1e1c48c8a41122d06de0ae880b116e06b448e87870266085c0f684ff12aa49244724199847a06b40f4855b035205743b8823f0ec607ac45b8389267206644729355284a25549428948833307a41c4823d035a156c0d4815d0ee24ce411f88010fce06dc0cc88b707420e9c1d184fd0816085c0e8849500fe04cc0a086ab01f60994199819c83d3224c45b80d1112e22dc0f48565228a03ec123823d035a0e841d381ab047e200424a84fd117907a6123823d03d622dc0d6825d12c2241c27e856701a209f448f81e911d10976123823d116e06b41d083a704f206ac12e87e90fda202440282810ace03448a2891d01f613f424a4281916e06b41d383a3120623d427e85c50f0d09760cc88b707420e9412e4279848e066445b83a1074a08fc3f4825d884e10a432080b124360a2c47b41eb8e3a) (ReplayFast.packedGroup 6 0x1bba223d07f088d0a961b48f85054916762ce8cf71db208a475b459f868a03e20b5c011001a05aa2cec59d044608bc684459d9dfe08846a745818b02167411382311a09167677e82251a95164e7488cdf02fa370a2c0cf151a2a08a477041779b7e36cc0bb8ca68af735147b582291df111862308a8e81e303c4825457789de20449fe455f865633ea14dc29b021a4962137c38704dd155e10b88848a8307fc840452da48e2222230c1f1150d111e8399289088d061627f8184883f10349574105881a157c0d4810508e64abc3e18763100222143fb922d0e261174230841f098a1252295c27325d90796085811b0051078e0f181e50f81108e4c2828b130a263c14484228a2715c491844239312144c4bf897d084625da289c71f0ace0dd40689237248a0594070920f2056361a26ac4d526a914461b785a8895f0a443594487a8b6162c30c400b81d2002a077c5db01dd120628183830d6a04f4295933485eb154c17a413da46604f425742f58e2e120424382f5091605742818605093a209c414876b1f0a48cc288848b15562a94406828b152a2a34a45947f0d561a5400e803928ea2902243c2f50916057430288270ed648cc2438b0702422c0a243c605104e1dac9198487161e0dd4145871b286a2b34a1d8ae6890f048450844818aa61c5c24082f5090e144655b8a10894f0e1ca4587cb0d5a1ac413e4487894e1814414876505ea121a240c717094e0bd42a986050a22209c4148f830ed61d94240849d15560dc410a9233154912061d784808a23127453544f786e24912173c29105cd13be09e86b51f45138e119829106ca07c4173944d0f65136e34c927a85eb1c5c17a44d58eee222c9fe421d827a0872190c32122c5134e09e813b13610b9e1bf82e689771ba43738d008527034ca27427d852609f2228c68905010bd6228848b02ba0bd42a885030afa20a47c2947287b72764965899c85eb1144245815d0a060f6c17a4215864a0852173c31b05cd11d638d8d7288a3114423a44af8d6a49ba254c32125451146233848b02ba140c14585510afa209c3b592330242114223ac28b094e140c2a8857d10523e1423a870124f2265223ac4a70aa2140c2be88270ed648cc14585510afa20a43b28451203611d43ea8994894f122c0ae44a595fa407c54c43db8aa2119c1ed43978a060e5a24ec3890c1d126637a830d061618a49c2448f870a183a142c683050a2192245c0df054e2842243c9a1239227ea240ca6b23922a7a23bc4710f8d11d64ca91c913a9037e38b80de854f0a2415340df81be0b7415388291f0a0a24a39446f8766498a235c37f040e09aa153c717054d1166194830c835b0c6c0d642a7854e27b42a982a713120a9c1cb850d1431106e32a846920290a9e23382dd08360a9c4e94451a036275a182c3051d05113e516850d1525106e2a8841a86cf4bbc4cb42f786ce0bda224c56724ed10fe27d854088630e0c218443785ba057221ac06b107903961c880e488670dbc25d42858ba60a1210cc4fb043110c609e86a0885f08b432544298ac613da0b1c71702c50ede0b685b0876b1c5c22042ab876e0ed41554427a4f22b92211c64106da4b2c05987690f2e4ac2210c5090bc9106e1c385bc8817209c3b5871724810a0623b828087bb0e1c32a871308b21aac93643db924e49021eac46714210f3e36886e909e90f0632a89c087770e0c1dd43bf8caa279a1dec74b276d0eee1c389e6875b14bc85643a9808e010c25c43a780da01c492a42a3874a13ca027cef7009e089c9d8404f9c7a087c727404b8096013c113822d1d71062e0c582a31a2e08a4771404f809e3b6a1d2d1bb09dd0e8e0ba8ca682d305a46538cd302fe336a1d0c6a30e8d0b7614582dc873b1a3443643998d1e50a216ec71705b90bde14880ff284d0b7616e83990aa626741b782f70ad2283c234857f097620a217bca110aa60bdc5914399850e0b744ce89e914264904098c36f110a04c4445439783b615f21bbc5c10ff24d0a1b1c53126a50d86352862b0ded0d767478e69231a39d21a0d241132d0cf6206846708b50cee23489b4866b11e428b92c8862711a44cf430988d227e2047c517287e145c35e808e860b19fc74a43038d521bb217fc2ff06060f9c53a43039cee100466b42ff9cca39ac1fa8cd482532ad4023812885f74c744d1898b01fe27f20aac5a71fae055216ec2dd0182154c2ba8a0f13ee28441b4846b0afe20a47c282f30e06145c34a9387130a14342378e8285f326d428389b8846f0c9411b42dd81824fb45088a0f14260b7417bc8270ed6490417ac28713d10bce509927113ed0bc6298919285df0a5418942a38546062a175cf27109e2d3c78c415f870e2bea055c15f0781023e23c80ab011e0f0ca4e42c781720b1a0acc573072a3e240ec815901350b9e10382ee85c3081ca0c42df88f215a440b42dd88d64062096c019001a04b2164c6771d190b1e05e8028858b1a4407b848285870c948ca4027828a042401342c18e364a6215ec047034d0aeea09930b25490ae612085390212450215ac33307590ab67d79270855709e414042a78aa615fc7e19278854708c4a004077813a33a2005c07700150a1603b8696850301dc40e427d80ee206a13cc0770e5909ce03b842e84cb156434c943684bb0404862423fa3c61c9484c423d8ac2))) (q (q (ReplayFast.packedGroup 6 0x7e150813d050e20340ac8379021e057400f867f0cf619d411b82f914be4f1c37482a1027a007c08f810f072a00041aa80b501ae036413b83d686ab0f6487185ab03fe340205ac2a1027a02bc36886dd0dd2043c0ae811f072a0d548bf84bb016a01e4312835d045e3db47a384cd1c4d0d766a38cc5099a34aa17ccac9090228f211bc2a1027a05641bc93c7054204f40ac811f050e19ec00f810f02ba15d411b82f906ba1bcc14f854086bb047c352854085f315d41bb4237821e14a20acc67b054204f40ac8237052a0c940ad8287072a19fc33a93f305f24ee4840827b22fe0d561d68f8885f315d4248852905f10c16281830482b319ec150813d050e056404e8395072e19fc33a835506ba4d74061844324d245fc7c4827b0e550e5e2ba815902ba0dde2a984910afa0a4e413876b05250d760ea81d920de49a21aac89d03b249a402683ac82b30a8409e83950362098c2b981591f1219fc33d86690cea09ec13b835d06aa4ee43e9872a86bb10d4a034355850a33647428e891d0e392c81f8878803f0a541ca81b106f2007c050d04101410d1e36f82d486130d541a385df26dd05c60b883a2860b13ec2808a6085f30a1418242df87ea2b420dcc36b0aaa06e2149d23313890a162ba9135139101ee208807a83b71d4c107410f872a043c08f809b015e01ea09ec717050a0a4c06f805d0e360cbc1b884c3248a0e7c14581db069a1a9ca0a936f027a0a7e2d785ab0d850a6638d84f683b7076c21f88271f061dac14c92331461076e0ed8a3685334d544c142858e2e0a1214bc00d24a50a1606f817f050a0a4c1b89283052601740bf80df065e140c261871b05160a5c14c848114ce03ac54542998d4e1c6c19793570246418c16a829922fa4d8c2d586c30ddd0a5e2a9860510523e1426185030aea1204545947f29161a54355829e85271c5c0bf829700ba28cc06f82930a02296a14bc0df052e05fa14fc5290de10a5e38b81ea850b154c24741eb8aa60e5a0edd39514b1037e0ae828503b601740bf81eb0e2e0b7406f8991108626aa06fc2dd082a06fc06f41db83b61c5c14b41db82fe01740ed829e85a318a43328671042b46cc04541db936e1c5c8a982df042a076c17c857c853f0a140bf805d053d0aae314808c853f1c6c2a9832f06e20b7438b829f073e0d3415584f906c24dbc35393dc855715f4414922f13210a7e9f693dd0e2e122c2a9857d10523e14a4586ab05ba047c38d832f06e226aca3f8695053d0a1638b817f08820a1214bc44102fd0a4e2a98292850b01744d942158aaa153c536417f93ca05e60bc805d13d20a2c0bf87cd13dd05fe4e989ad042a0dc4198871702fe141c4f54215932e06fe1b88331022e0b048f781be83771a5415584928333154c0b1857d104e20a40cc8765048a4cba0bfc36d0356154c2be88290eca3e1491781bb0e0a0a3c14a824513ce0e04394400b80be002c0dc417993ca1c5c4bf805d13d208540bc82970aa615f4a498827050a3e0c1d78afc82f3085438d832f05a20c242868a790712398c0bf817921890c262a9857d050a0c22168c4c305ea06bc2b693ed086e154c16883090a1227ba184d49313cd0b4638d832f06e20e2c14a86c10b4e000400e84d90931085617a83710aa60b445328377152e15a410a844f0af90b4638d8371023e0b4454c8481248a2a42168c1af0aa61c6c197837127da0b7454b8a890a1217044148f8509821a54184838b052a1b047ff91b105a2181c377430985ba1c6c197837115220e0c99a86ab053f04f41cf4285904e0cbc1c58295243d08561bb8a97104e20a47c18215086612942408a9083fb132c1d5418b8c760a1204fc4690afe10cc414405d80ba027c55b89e4813f27a402ec71700ba027c4fb838f0e360ccc9ea8345138633ec4fa8213293d02ae1ae8e3a80bb027c4fb828b013e27dc1c781b101560ca410981fd0e2e0ca438d89c300ba062c01f41fda22e5074769885909b9062e0fd81fd001e00442d7839b053e109a02ed21d013a0c2433e805c81571c5c04f89f70e36270c1c7839f068a062c10993a7015601d495c40ab9386062c8389005201245842db85ab27c21bd435484ab013a02ac4fc44278006477c0fe418b813a015e02b921d031502e62aa81a908e613ec10c844b099d027e55b809f01721c5c213815d0aaa490444587fb141e11a42808578884f0b7411b89d91406195492088890f4211ac4e340b9956e1c5c05c4193884e15e205cc99d22a60cc405c819302ba045c32c852f1f22109c1bc81c322a62c640c9815d07aa15e427d85011629109e41388290ed63e149198427161d027e2538717156e261455b899d013e4fb42a98a130a12490444587fb0af216a62348a0e827b1bbc8c79462813f0bd40ae85032476027c5098473027a280c1c983250b510a9e00982a68b534f2c95c40138ada451400981c48b4f151c9b245a38ad210cc58b44a78e2e19542538ab71309129e1c385552026143455b8a0e81d70e1c119836b0aaa06a45b290132916058c41388291062194435a863f0f821d9441684a701d606e214bc2970b46292a14bc5030a1a2bfa07bc297022603dc87b41318d6a48cc4089332817b04c491940b9822e4a4c32c80bd017214bc05481d7283e06722d2d2331411168e2808a488b43383c92d8e0a870b0e149254095812a) (ReplayFast.packedGroup 6 0x6a4055803d13de05744ef8a13016a053419392bf28664fd432a812f019624c205cc0ab0512284a057c9a3015702ac899805d01b2030c057814d257e035c355815d087e3f1405c40d9807a4d2c4fb40af807a02bc0ae40c3807a27da055c0c30a9e26744cb8655269602ac49840c38c9e05742a7864f015615f44148f85104e1dac061899d0a9e193c055857d029a4afc239882710121dac06b86ab0e1a133c226821881af0c9c13d830e818700f4938923314f502f6495843e816b28242ab85a4815f02f44fa40ab89f60572050c2172779026e144805c81270504098403d8aa60a8401e805d0126028404d801f01be02ac1bc8117016a02bc2be40b5904e20a43b58f8528fe48cc34a82d3154102ae150803d00ba024c050809b01be05e405580af8a022aa2055c0eb14d1028600f87cd054200f406f80a109f61404049805d1559028600f81bf054200f406f857d104e1dac1b8809b0126007c02e817924661c6c075921314cd026e04982a1007a01744d54093854200f42208178801721cc43e8f830e72072c7c181ab039a078c005403d803e1f3404d8093003e00f40df89b2812700f400f81bf0142024c0ae93951405024e00f80ab007a06fc2a680931426141c5074093803e147c23f81bf01420cc42be882710523e14501947328fe0e0499e933514221a5478986ab01261bca055c01f007a06fc4ec40a1822e0de40d7829507220284169403d807a20344ec403d807a026c057403d807a20344ce403d8aa602ac1b5857d10521d947c2870528fa0914a32882703560a844068a1301fa0e2499a9013033200f2049c66d0db2024a057c80d1365024e31586290612024c10a40ab901a284c283880d141d026e00f809b052a0534188832327b63e4495f853901ae07940d0819d01f2090402286728137007c05780ab01860e5495d815d06621f3405a86a50136482c7318e951c8613ec4e6822d043e3a741048e548157042c08d80d881370a8400f8395257605743e680c3015e0cc435286d9241602ac04d810b01b30624120409b8542007c1ca92bb02ba0cc405780c30f9a1b64352920b01561b14003869f0126154c0d085bf028a026c33f82831c7e438c06c84fb098a273473b822d1cb1036672e857d1d1e08b414940ab808e44ec06c8e5d1d1e38ec11680aa81b3140407240c3815e007c1ca92bb0512057427c81912276154c0ea857d01b2007c0cb833101323ac414982d5141e1b6c36f9369025102be00f839525760a240ae83310f9a154c07a80f7034e0694085811b0296026c01480af0476030c7318ce71d2a390c115946881ef13e42be8293141e03dc3728e6319ce089411586290c56395472191e9219503de84093b922fe438c17f40f5803e0e5495d815d0aa60cc40d880f5034e0694085811b05960afc0a5809b00523e2411d905a81eb13e436d86df0afa398c6738e9d04620a4a072c4fb1435030e334867b0fc20a0a05ac2d5008a02be0ff918f053e1bca056cf131daa08b410f8f6f04123bea04ac3db142102360438cbc803f007c15082870279007e00f80f480f706ac2be88271f060e248099335281607f4a07401f803e02d2012c62b05a1007e38b807b0a12009400f923b1425007e012807b0a06143400f8aa9054204f40468a5d0ad22c341c88295064a487c3b1887315020cfc58b408d804a01ec28185090a1a007c554901f0ee2284c2d18a8080f701ec2a9857d10523e144138f83292606ac01282a1027a0e2424e9013266a503ca0586ab0bf604cc09a80cf012a48ec89380af015a0234572895116220db4260818b02c5025635582a105863e143b28ae514fe00f4997824525fd02361c8821105dd01ee012801f136500f62fd8f851f2a1a0c7c2836f25fe3e5441687c10ba618b413e40258542203409e401f8e2e0a8409e828701ea007c150813d101a1a9c1ca81b1004a0c94092807b011a20ec13d82770fa600f2046c2a1027a0e540ea82a1027a007c1ca86a7101a0094192812500f645dc9ae808d01ee059c03c809522fe00f601e8236812b15a425e81230185023600f82a1027a0e54353880d004a0c94092917700f61ba4375811f046d009635383950226082c14a80e502b60234014809b03aa3e2411d8275012a0eb408783c3004a19ec16886bb0de1009635383b90dee3f7401240958cea19c404a42758cfe19f4335936d0ddd082e3538113072a049403d809b04e9044e2b4847d022603dc10584be84eb0e540ea83950d4e04949ae827522fe082c9bc80f7005201e4141866927cd09d69ae8395024a15a491d80c381863e2429d8ac6824b15a41e281251f9e12fc44e93c2821f14ec1d693bf273d02362b483c5024a043c25f847b011908de17c8ad2841745fc25682d482b3516c243858b0b0a161a03dc6a7072a06c42b9851701ee000404d807b10c1043e1e2812527ee502200fc01f01eb0bd405ac2a1027a20344c2401f813a007c150813d101a15d405a85730a52297c74a40b5803e0a8409e880d19ce02d41ca81b11f12076413d8277021e1f4c07a411f872a06c46738e9d045208bc72a8e4304ea1f4a087d4851d2a3fc43758e8105be3a7205ac2a1027a007c04e8575016a057429483051d2902d66738e63072a098c2b98f8904f609fc72a8ea5044a016c2fe820b106620fc1428e8d059219f475088791d39)) (q (ReplayFast.packedGroup 6 0xee047898680674d2c01d40238066008c4d6403380461c5c2a9808f1369008e01980230e2e154c1da817f132e25fc04d92c680671c5c00583b5051627a2011c023076a017c019817f090a06ac38b88a512fe274c020855306d20e244f5850d02c60cdc1299335202618ec31f81350bf61154228916680bf008c1da8033086e010638b897f0aa61272019c5530e2e002c1bd85250ad604640e38437272a279c19580a1058e010403789eb0066140499d402380461c5c1da817f13de44cc4cb4023804602e41da817f13de10844bf40238e2e02d40ae80a50046002c145805e804702d40ae87170042008c4c580bd1301029638b817f017a27ba02fca130e2e002c1bd80b502ba4e541c48553035610fc23984fb1052459c19b82532916404c4018f85014a18bc02f813f0d621ab405f81171422280c45981bb05a502fe38b82f281771c5c4c28149142502e638b80c1001502d638b848b05ba002a057c7170516002a056c28b037d02ae1ce829f0de902a61b281f1063a0ada04fc291046607c418b82b2812b07c4119837f05220c5c3c986fd0565024e9c8838480f7103495787e908dd01ae03590dc80eb0a1c005403f814614aa01ec55b27b100ee1ba82a6804f156426d401386ea004a00fc16d003d008e150813c804305b417a4015807603ba005c0150016009c011934d007a00fc04a857f10523e147ca89db0d2a14941998020807f15542a88a76807b00f400589da807b008c00a85550ad200f404f815c807b009c19980230a4a00542aa86c910523e141b787030d2a008638d81f4802b009c011934d132a002e03d8021004e008c0058333007a1c6c4fc8525139200540f881d10d5e3b5450288850ee2055401f815c8017009c010807b0aaa008c2928333007a1c6c0fa869528fe21f43fd86c902ba15fc1b5848502da15d400a81550712002c89a81d100e901ee03d8027004600f4292871b269a29f45388015287501ee2a9802700464d34199871b0a4a07d434a947f10fa1fec189857e804300844da80270046154c292871b066607d434a807b10fa51fa03dc0210aa61fec19d857e8047008c4ef802300f602ac01380ad06ea1c6c9228289004e0ccc4e989d7137e024c18b820701520572056c0ab22662652055c03d13a902a61de8ee280f7008c01089aa804702a401380210aa60ccc4dc871b00f6147c011947f0d2a07d450d407b8aa6057403d8a1a8153009c01e8333015213e428384fb01560dd40ae82c10e360a241c58e63286a4e947218e55043e2722055c0a90a0e00f44fc9133133d02a60138021007a02ac1ba82c10e360e2ca1a8333015202f405640a9935e270c4fa80a90126147c0ae40ab804e1c6c05580ad82ba147c74a40ab8a9e008401e843f10521d940559425135e01ec4fc40ab807a02f44cc40a9815a5262013c9d9004e00f401089b30aa602a4011c87310fa1fec011857e8153154c179947f0d2a283c9c3807b02b902860a3829a804f02841ea899d0aaa009a050c99d004226cc2aa803d13ee026ca128a130ad214942d483890aaa06a480a857f0ede209c414845508ee144204dc7630eca008ca38408f870e106a03dc50100f501061958151034500fe37f940e80473e0c3b581e68043008c020803f07aa00fc010802302ba15cc0a790a50d56146423c84f107a24af406792bb0c9e0df438788890e6e117c32a833d13d901069a5815c807f0084011815d029e06c42b484790ae6023c322840f06b5008e0208023004204649a68525007e2844a3993c5140501ae29281190ad6421c25c86a328d90106010824700470104011806b012b119c4ee406b80d606a402080c9007a025404d80b308e9026e4fd838f06661c6c14493d501420d142af4095804601041ea406b8082008c23389a08047008c04a806b013502564ec80238082032401181a9012a0e3c199871b05124f5402e83450abe028405986411afe19dc6c240a1940e02844f640958046155402080278afe20a43b280948047010401089a1004621cc3b59233004e29bc4cd4041808200f44ea89d900d70ccc38d93d5068a0e3c14489d3137e33ec05489d6808301040358463071e00842b4803d06661c6c14493d500ba512c1a28cfb04261a74055406b80820e3c199871b05124f541a28cfb00ba008429285530ad200f49bd806b088e22147c2947f0d2a1bdc33e8f108157009c4cb8993133622140f88057042e45d460840a984260b82020c0210b52010203ac469140901062a9857f104e20a43b587651f0a48cc4ce8a03037251fc7c880fb0d2a14e429290f6804f1494919899b029a3e441958539068206941d48241021a0682010c0ab00420ad45094021804e0104010815d01564af495d834326c214c4960934b02be017421286ab055a1c3a035c3bb24660efc3884041804e02ac327815d09f60e542a7804105820f540c940419f22053419580af0a5e045402081c0804300842338469143100fe1958632804313ec010803d13aa28e44fd40278156009c01f934b051900fe055815d004e017427d802108e6038c07d8463004e02fc2b6803d1d963e0405d834301524dec0ea93c1040601d40359397033a1ba4375803f0509009e05f8027028a086c0544027872a09040ec8109004e14e42cf40af9f22053415c40ab815e4d2c0558a12815f02e402e80af0aaa) (ReplayFast.packedGroup 6 0x159c0479237140a04fe0e7815c824b146c18141038de20e6437a410181f648d408140ff89fe040468193de81f313dc5028165280503d61ec85b70b6a3f9400b80190f21036e06d800a81a316e40b880d080d701ac4e340af86362c02039c9b5156601cc55e40a98a76165204ac3cb1a920f2202ed0d9044e2122020c0410075012e1b88320807700cc145803300ba029c0a4838f00961aac04a8299007602fc05580f903e20ca438d9245068a0a24185830d243201e48058124812b052455b80bf00ba038c1c180af014e0dac0d4803b052202ac0f880f50f5204fc3e0404b81fa02fc02e838704661c6c0a4838f014e02bc1b581a90156025407183290caa1c4c0a68885111208143d587290f420ce42b084f7007603e407f82a501521bf4a55804a812b08cc103814e80bb017405780bf06d605240d480df00660e3c199871b073e2adc1a2803b0156157c0718213040e0c5c04a8ee2829f19540a6c3870a5a1c4a0a5d4251f620992049c0d304de20bc3d186ab0eee024a0a4c14901fa00ca0a4c0c100660a2c03980be828f14740cf414589de3f049d0413f846603f209ecf850f2a0db4383939b049904a6094800a826337dc0b78dba825f04ac2509228825304ac0b441259d7a3b02091c2490bc601447c3411fa24a165208dcf071e160fa4688407b8c5218ac03d4119823211aa077c48d01dd046638481ac8227044c6834117822e3bac1108ec8822f08bc1148eae822b38e47788d3919fd044e1118cf481e312b40784111a0fa293a087c4c5098e38ba06ec343273102f605e82eb109e0372085cdff0216337a086d2e5013d042e0b78dc2821337f40b78dc081b705dc06d816f02fa37ea06dccdb02e632f2061c6990b3902f617580bd07f60f8c69640bd9a3e0fbc78e40bb81a63f841c240b98a66451a004c009251502d6353842881434b040ae408f86ea036a011c023014226ac38c82a102da023c29085632456489c2cc853908da057409d80b508a612dc83d83a0816b03246fd8d630a0a4bd2047c995054205b409589df01fe156ca1287630ece3e0c4048761100a02d46df851b017202f455c813b08e6023c26840b9875e2bca05ac50b13b5028601189950176028407f93d30ece1d8405c80b5017b0c740c340b981fe4f4c3b18f83014213e428280c3281e407c05c8133017a437c1948fd721c1008e05f8571036e042401189db0a162bb2084c571004648c44ed850b13bd008e4ca8109021602fc28d8521021a05740118463269e033c3c38133006a276c4ee880f13bd008e38e857102da165c2b2809d13b627744ef847301fe06a44df8087004632c2086c1a915de2bb401a8561004e2bac20f880082170424150816d0256148405f4109932a03fc150816d1b7e04ac05f8571036d015e38e88828097015c8ba804a81fb0a2406f40f980760c7405540d18b7232f40bd8db2813f2e3c598816f1755010600980c101c60e040d5803b06ea0da406880a70082070c05f80cb0d320a2406f809f0155034600980c101c600ec09c828901be02ac17387b70eee0e12009c0d1071e03e49a592c10ae6004c0ec800b02660a2c07180d9017e19041448ab70156037c271803a81f303440ae8021014e0a24090815d01a2038c06f86b50caa4ff42bb888701961ed491d821d007503de0bd8dc281eb0a4407f82b081df0ff47dc87ce81d73a3c2638e7681cb04ec12e400b8016108a071c00b1419037e00589f281b3002c51140d78016143a065c00b144d030e0058af68183002c4de40bf8016278a05ec00b15d102ee0058a8e8173002c57840b580162aea057c00b134d02ae00589d0814f002c4c740a58016287a050c00b15e9026e4cf84651341023e24a83e9030501ee37c86fb011501ae18d8a0280bf10e48f14041851600840ae851f006615bc130402180be008494e804100be1c6422485390a4e1664236806b08c6159c0888a1113b226cc5098a0f0c8215740d5807a80eb1aec14e405f80420176144803280830a1c010c0410986149c01080d106ea486c91a929b0b360ccc084838b051611b415d402180824ab401089f68083008401980ad0077002c5004021804207a40058021056a285a010c2a10986008401d8375269a1c7c90985270b360ccc33e80aa8077008438c852708921664070853908da01ac11f89b313d2283c5088a1309fa0ecc0698da28043002c1b482a100660dd49a6828b0e360b04199924506fa50d40108a9b155e2a3c5538a8708c21a6418b8bff013d00860d5800b13e6289c34c80208067002c50b40238ab21a6401187ff0f8e2014439849b083a0992011c5590d32106420b80a704c9008600589e3141a27441b2809e803f08cc417400b8046002c00f803313ed002e0058289004600ec02087170016008c0108287003e283c4ec816d138e50f404e831d010e07c46758cf90dd233ba020c02302da02ea011c02300670a240054023930a002c38b80748017017c01985550e2e008c02e92c70eca20a42be850d001627aa019c0330016265a019c041004600cc0ae805d0e2e017c3d3800b0242279a02fc00b008202bc4bf404193d2002e005802300ba010438b8553081615fc92088850eca4b1c18940418016010401180210e2e004c0f5815c80771434507400b80161c5c2a9803a80171c5c005828b00831c5c2a9808f141d)))) (q (q (q (ReplayFast.packedGroup 6 0xe3c9a785710f0e4d7c0b380cf27ea4e3c02b8463029a026c2cc859713ba06a47f885630466007c8fe83c90d560a3c01986eb291a166c28d80aa80af00249a780cf002619541c3808f13ba26fc4ca840d08ba1ff43d2826d00ae144c10389d513be275c08280a0811f19541c38009003e41d435587a30fe2117c1e8804102ba146c05a408d801226dc4d5855d0c820534206836d0466012c4c8921b01620942025c6410aba05c43cc8162804f002438f828b051215940e9846d0b2e00242cd80090ade057429d8173013a009c046804b12f226b44d4813d0072010432a808f0962523c89b81131a99023e00485211a55012e04e80090ade057429d817301c2012c056897d137e04ec02080d30072328c90a8ca4809702740ae89c112fe00e409d813d0082012c0b289e7198a33048428cca80970e24004808f02761584a4890c513ca03ec02540ad82ba002407280ad02ce05e40bf40e581ca0572046c9df137227bc072898a804f00242b7815d024211cc013808d02f9039609d8176811b0e240ae800902f605fc4bf89e701ca02344cb417f839e05dc09d898282fb00242b7815d12fa274c09d804104b60e120bdc38900120db40bc897f01ca023e047899682f308cc1c583890356034c32a817703ba47f409986ab051e1162013c0090ade0574239812112f226b44d580410caa15dc4d881791002009a0bcc387001215bc0ae876b0f3a2024389826b09a21aac102813303d9009e01384f7135d05de1198385250e09ba0b9d17f22ae097c40a40218ace0084928815c81b303646a2417186d649ca0b3c36f06da26520b1c0b30c8210aa041c009031e066c0ca88b90105057e178925082b7057c73b8e8f01fe39aa041c71902b644ec0ae86670d961b54214808300c6057e0af811b029e39920afce75020239a20add2510a620bc4912885a81d715bc27883cf0a621652054c5330151020e0758dfc803b020c00e415987fe00720a8c4010039053e1fe801c810b021400e414d88ca00720a4c3fb003905161fc801c8103020400e413f880a007209ec5050039048627e801c823f0fd400e411d87e6007208dc3f1003904661f7801c82230fb400e410f87d60072081c3e9003904061f3801c81ff0f9400e40fd87c6007207cc409003903de203801c817f100c00e40bd817e02f201dc295007501762fc805c81e3063407840e389d20b1206fc5e12069036e0888a3c81b30fdc00e40cba14611e41d240c18a16007205fc10f1c4e13347b640bd9c3a3d1c2648f52816b15bc08f408d851205b40ae801305b60594056813b09aa0f0400e809d011902b6056800b0026159c4bc828903ee04fc4bf40ad811e260a055c30b26b9029e0d38169001502960cf80da807b00f400e408780063fd48ea842d10c101ce17682e90ea901061e9801c807b046c6878d0d07de3c1201dc325290500e6043801c806702f400e403182b20072011c3b3003900260198023001200ec1bc838b0951002601d80310066004c06080e3004602b40538139101a037c055828b017e00243cf87b3023100260718031004600cc40680df007602b40538013018204e438a80ab065e0a2c05f80392476032c18d8207028a057423f823306da15641bc839f06a60d3c1a68383035e1e5409e864101b23efc01280b1049607bc93e87090b42002403b4039910e22243da87a1023100c6071803300460cbc07e82630076004c0608379035e1c6c056839f014e02ac1a7835302720c6c1038e1100123b8a011c03300760484020401d941e007401889f8803b008c00e8149047a267a018c031003a05244cf80232686286a018c149133e00743ec80a50e3a02d200ec01d004701cc4c3401d814a1c740118767100a1d8c7c180730292267c00e83af00622a741b7838f0f0e144c099810102562c2407f81851b8e00f418a86fd073e03dc1b98ac3251208ac6da40318ec63e0c00e83af065e029402b84c30e3a01cc54284f7154603e200ec01d0062008c4fc4031814a015c4da401d8ec63e0c0ae801d203e281200ec0a50a361c7419486c10dea00c401c801d0c160a249c240318d82029438e87631f06503c09980310205008e052871f0046489c08e414b85461bd208ec07302ba261c01180a50ec63e0c28983af1369008e052871f05421d9c4028073020204740118149133e15840058a6114c611b434c814b08e6125c31b849b09f20ec4a4b40238046029419482a100e605240958101029a0c746db414d823a05743b38805004e2b5a08ec2a100e6052409580a50202008c1458329006e146c00592f5019235846af809d0302325a081c56f0652146c36084f3256a0bc42a281028047008c50280a50ece1eb43b18f8300e604740a6851314321ec47c1803702ba4d542188a34823b281414880730292267c34c8fb505ee047451f414d814a2c740e98037155a4d5458f40238292267c2b08a05052201cc20a800b06323ed40398415001605244cf814d0516008c5678ad6829b01cc20a800b014a1d8c7c18513203e26d2039c0a50a4e166c38d83330e4201cc052859b0666052414582890cd611b433e922325ea03246b28d6d1ace35bc1168655157901ce38d80a50a4e166c199837100ae0cb427b834d071a0a2c33e836126de01cc37a92a1009e4ee4166804527150526507828913d6029400989b50e3e) (ReplayFast.packedGroup 6 0x12d40d340459dfa36c41348f788087011402181e8808b01740d681bd00da01c40f28531033207b40ad404380ba020c0d6816d0132010c022804f1baa374c6eb90f5029e3762027c4c3009e395c0778e5c809f397c87a8e58808b06b40418099008606840aa804500ba130c0b6806f21c613b487a80930312060c0f5804f23421e047f38e8f091a035a0f5c2a901de08b443387810f7e39340f58006830706247358e69085e060c72341899b8236fc0a78db88127024c6e48dcd029e372a049ce351c7a03bc71d406f8cfa020c0d6809280bb06f40d6805d074e45a202ed1d510ba38dc02e885d0106396202ec0df10ba39dc0d6804701064e2c2e8885d031245a40378df700ba39220f7c2730f12083a0f6c6cd09e907ae171831e83d306b40f3c18d033905fe0de84a2801305fc0044105820a00220a3c1470011007e00f800881d703ac004415f82be00220f2c85b0011015e02b8008824b04940044037806e00220f1c815001102a6054800883bb1a6c00440b5816a002204ac0950011048e0918008825f04bc00440b9817200220eac4490011074e1068008806b00d400441d18c2200220e7c72f001107367c3800883974d1c00441c9a60600220e3d237001107169138008838748ac00441c1a13200220dfd08b001106f62b780088377160c00441b98a2a00220dbc523001106b628e80088357146c00441a98ac600220d1c5710011067e2368008833b1664004419b8b2e00220ccc5950011065e2c78008832b162400441938ace00220c8c5650011063e2938008819700242b785910d9a032a095c52100110316062812b1a7e05146a8412b82a205247b041038b560f32062cf371a4a03dc79540b38222047c69f407b81662672010c0090a7a14d400185950a8e0d7c2a1817e8007002400180210a4e148409582fb1721000e010800306b20b5c00485270a42505c00490e70a3611b403d91c70205008629a81c5004248ec02f807b0189040e7f28072818b0024956809d17ae2ccc0a88be88093040c00440218012148400485351f02163c010812d0a363f940048535038a017c7c080490b1e0084832812d21ce004c0628072820711b400540c586a60d6436986eb061a02bc08140018012000438a80c4820730b459c81031855063638c800883171aeca1840fd81fa33020c3cebf1fbd06160098a10820b0414a4a417d8cfa01ca072c0e502f905ee0bd8e6683070b8c00340278c02009a0bec17d1e510606272924282ff1c542c6825682fb3cfc0818d3a82f733640818e7281cb039407e81191a41039678f81491a5d01f603e84b3002f16ac07280171fbd01567488cdf01f2056408e8e971cda015473c417999aa051466e41779b7a370407b8ca682e705dc0b98149028a344a0bbcf071a22054478741739a1a03dc7844171829239aa0b3ce210292385a0a5c14b1a89058e3758346829704647a4413b82063862099ce07198e088470641219ebe05246a54115828a054469d4113a08e0222080c1010226046c08f8d44822734bc07c8f48820b1bb4214829f00f904066a58f6b023a3d3a07fc0ff1a8a34840a78d4a81ff03fc79880f91e6903fe0a881591ed503ee07d8d2f1a8a03fc69040fb81f63cc408e8f1e81f705640818f4881db052409f8f3081cb16b41e184128137026c66c40e199b6046c66b40db82da0bea056ccdd015a336a067c0cf01b639ac07e8e7681b705140888e6481a714bc298814a819f39cc73381011d0902ee05d80cf099213346d240cf9b16362205dcda71b5e131c6c640b19cb2396c08c8cd281171a4c04540af81b602bc5648319158102be83e80ae815b053c66a40ab9a4a03f469940a19e563d0c0818d3e81373a140a88e6680e701cc66a8cdd0202335a049c15b00a20af2047ccbd011b133466b407380e639ac0818e7680e7047c0a88e64807f03a402c803e80af15bc430404b8a3e08e2013c06505da21aa011c00d0799007e29092668027004c1c481ab004e0a2c01180d30caa012c4ee836d02ee08cc00f91fd00e60a3c503838b0652024a025c65501a60e240d580090aba0534206877908ba02ec0ae87f70e6e04cc2b787c3111211c4389851b2845008e01380090e3e0a2c14489c113da274c320814d0046012c33586770cfa3de402b8d55013a149c1998f710dea046c912808c80af00e407c800b0a4e3dc2025c0090b36027400580391a7a198469d4023804e0a244f6814d0516274c320801303920384004871f0096010422b815d00ae36ac2c889ef1dbe008c6d04057801219dc33e8db10236146c6d6404b85120a2c4e9802713da19044e080090e3e012c33b867d00ae3d3c7ab87091d3e0234697803901f2002c2938f48811b02749d583331dda089c78640578962015c74f87091e063df411182291dba3aec6ac4057a44a184c03485811fbe0cbc00681fa80971934144828b13a6009c4f6864100121c7c02586711ece3cfc384948f1d3e164428d862b0d8e27bc1e38f6480970a244e0802700121c7c145868125b2166c04e800b007234a42588fdf052e0452009c02700121c7c14582890012015c45289c113da274c4d6855d0c820534206836d00264d3c1b38997019e1fbc21581a900961fa43f987c9046a1fd43b6879b0d0a117422d81bd049e194c020848901da07cc1404057870e002432a808d0026)) (q (ReplayFast.packedGroup 6 0x6ac0c7807d08a62c6c1e4819f003d01f60c790b30a7e0d4429b8357025613ac18686d30d9e185403e80910336027c024407d801a08441e69267079216b432d819f0d01015e02b8e150276330a02bc057023205247094077939a1a644e14065996632d408d8cae80c3331465f814f198d016e4c28039138d00d666381111985007e0d5805b2152019400f812b06520bf48ea872b138d007e095818f00b601948ea801f009a09641e685af0b5616b4822818d0026031c1838077138d007e095818f00b6019401d90a90382007c005945501b605da00fc18d0172064401a844508a6007a01dd1d501e201841bc803a80d3152c43b80e30ddd019e0598f611aa204647a940658356016c095818f113a059401a83c880b741347f8803280b302640b3815101ee385202bc0fd197d015604d80f702e1014e08c811f1c41012e66c804599ba044466b402f808a043401781191aa501167b18f45023e3502017c111021900660d1819a802b133469440058032001400a80e5008a403c0c88b1b009a49a4017804b033500be0178015000a014c79f811d1eb5014e0178005027e052a025c6e50031011600a802f008a046408e812b1eb501160178005002a3cfc09f812b029500be0028015003234bc69d810f029600bc3728d58805f001469780151a76043c0a5801901ca00bc026812b163500be38a802f03220054934819a805f001400a80e5003234bc69d810f029604ac8074019802a001400c8d2f1a7604446a54019803203dc08c8f4e80333d7c08f8f3e802b001400c867d005d002600181950376471c02884ad087210b445580090b5e005407981ad090500be73c811f1d2d00b62f0812b033e0f1a00cc0050032040401686e70daa356474f86630e123552016c019000a03ec080819f012e029a00cc0051a5e06ac00c401d832a06ec1e483c7001e16bc2d6874f0826002200cc04102b9005602880f310de517a002cbeb000a0ec400a80ff003206ec0cb8195003a2d140cf81ab038603d200ec1511d2d006600a8005022a048200ac005291e00540d580191a7605647ad40158cf2005200cc3b101da036200ad48f037a00540cc819100a900560d5948e800b012c0028019002a3f5c02c80571dfa078402d801d010a01a42c091d500a600bca5881cd1be6360c1ec92150a9244dc92185f11c5a36c40228e9f05da03a405181ee803b3f5c77e8beb003a03847f890851c5a3a7c17680650f121e347f9875f00ce130c0de84d70372435421d91d51be6360c76b90bf005a17242d581f91fbe0a840964067803a421474f8fd71dfa3fc471680650f1e1d0c01184ad239e37ca00ecfd71dfa06445f58f6b027e3d7c216801d1d3e019c90a815d099238b2033c60117d6130c0de854b09ce38b417680650f1a1d7c40f90d5020e37cc25a8f7a80af0164025800500322faca478fef001a2c6c02b842d037d016602580051e6a00dca47404b800a00645f58e6d004f09540de804b012a003c0068fdf00ce16ac1e384a30245006663e8c470bc202da00ac0051a42352c2f08609002a4c8c1e540158bc22d145f5948f1fde00341e681b900ae10b4065400597d6186c0028d21168a005c6a280bf1a7600546ab84b5196e009c0c8842d003a3f5c74f8d050032130c0de80870a9601a427382671991009e2f580cd0796003c006825500ce05fa00ac0171a8a02fc69d8b4517d6005474f843d003a184c921804b1fbe003404a401d832210b40c04015802e351405f8d3b168a186c5f58683002a06442168fd71a0a006426181bd010e152c03484e701de332200cc15d242a13246644015968a186c5f58ff519e6090c2428fd700d2005465b8255037a012a00bc1ab0269001607b8e6d000a005c00e825517d6006401184ad1bd205bc7f88e22803b001407b8beb09c2007400c8e86803b471c08540179cda03e40028081003a03dc7ad8017037a31cc5f58fd71df2009c2c9804b80fa1c92013c1bd098603e407b8f5b18e600e45f58191085a152c27284e71d3e38a4013816f0d0637b425a8f72802f41c477c85f9242a09542a491371c5210e46d68f711b0209a405180d4800b03dc07c861b000a3d6c00b90710af641c477c9215248609542a48e291d3e10e46d680650226360200bc0f901ee00147ad8c7317d606f40438ed1045e012c0d484790a9610b400b83cb001e0034033404b84863f5c77c805f1b0206f42618c7317d60644216854b09ca139c74f8e2905da01943c6878f0ebe1d0c86a80891bda36b4028810305b1001607b8beb009600640708135098606e426f84e123aa3a7c7118e39290e3f5c02c85d1045e3bcc17680650f121e347f9875f03f243540a182a11bd2039c00241358256008e7f2802307b103860d681b703923f94011c5ab0045012e00581b7009500660ca81bb085a038400484d71fca0f6400c9452816702cc69980f71e8502ae0558d3302363542055c11d01f23d4a050c0a10156052408c8f20821b3d5407b8d3481df1a0c01340d581aa04d409b81da81ab078413c82730f1e1d44107813901a903860d481bb093e0022056d045001101be056806f02a203e473440098012152c0cc80038696000a045c6df0c56022a06bc10d001502666618cbf028a331a037c06f0159024e22980a480df3a3c0ac8e6a80db038407c811f1ce901760a68184809f) (ReplayFast.packedGroup 5 0xf3400285ab00320f6400180010dd6001c0044019807600d2003c00300021ba4375802f0dae001c0d5815d0dc6133437e8f40802b000c00086eb02ee000c00086d70dd606ac095815d003e008c003800902de0052007c09b00aa05e2004c01b0039000e0d5818f025606ec0ca8003001244ec0cf8fe5001a03d40da81af0366035ca0b802880130004375818f001e012c03990b30011003e0c7809d001e000436b80070dd606ac0c7815d011e0124098811f0211003e00086eb0356063c095804b00e6003c0ca81bb113a05941e683c9036216bc21680ac801f06ac0ae812b00021bac025807300be07048ea818f064a0bf43958041010236ea000c001033e004c0c789850002064401686e5035600cc0c7800f00320592007c033007a01e4007802d0da61b7c00090050ce209c41b18075004900f6007802d0dca00cc36986df000204ac01e818b208a064431482ab1efe031a01ec00f005a1b4c36f800102560d3401e9045005a1b4c0008191001e18a41558f7f011500f614e867106c500ce025800f035600b4a47803d00ae05d436980a1011a0572016c00f005a00cc7f8805900d206ac007802d031e004c02c803320e205cc92180c5061e0b9452a402d805a01c4026402d831e20f4000800f03c6063405c4001801e06ac0c7800b005a01740298001032a016c89d806982e605d40bc8cd8800300b40d5913b00d206ec000805d00a600b40c7800b035604ac07a8bcf02ea2cc2034c18d0032017402981ab005a063c005924320e20c3c269815c8003000c000405d9fe200b202dc1ab005a41c4369830f07be44e40c7800b002604ac0c9941700d616e2029c1ab00a6523c0164053805a003c0d5812b00a601640dd819500062eac07a4053805a06ac89d404d801e033a016c00f005a05f4025c18f013900b60c7809d00ba00b201ac89d02ca074c810402d801e05ea00ec0351981006e0298e1d01ee3862007c07d0356063c095804b0012003c00d819f0016018c068401b800606540dd8453079a0f242d7842d0035003e0258003032a06ec0cb807d035604ac007839303b200b400e842d00d1003e02581bb0356063c095800f009a2c6a007c18f009606ec095805f024e475400981ab00b60214007800d113a1cca042c04b032e06ac09583cd1f1e0a7c377405b9f12074406e828c809b22740eb81d9072a4fd2025c01702564754009818f031a02e402586df0da6037c58d900f21de058c058804d032202bc0cd84450a720a74155404b831e004c00b809d00b6012a03ec12b23aa06ac0c790b300fa06c40b2834906ae0b3c5d58b8f178e055c5e74081876e012203ec1b10256))) (q (q (ReplayFast.packedGroup 4 0x3437685b70b56080435481cb002e0064501814113650066680806101f204ca00bc9a9138a12bc4e1400786560054004800302ba06340cf8255002e001c08283c8800f1bb47fa8331001a01448648041000e006c00c80f91e963b1c6f18ee90b9a212c91e401999da019400c8d30803737947648f5100330abc4e14007822e001a00bc2551fea05b436584b50bd6033442a83cb039600aca23816b017602f43128017023e046c1ae401783be02f400b8d2b1bc635e470d822f007d005e05580f90992330200ac083031a000c0cf86f7002a011c92e4015801244ec0ad400f830a01ec4ec4009837a06340e1818d006e05540d6800f00c6403c7fa80cd07920f1c37b8013001a16ac86583310011003e00a818d035a071c00b800f0349005e0d68017002a00c40c681530031005600b81ad002a010a00ccfdf07c216dc2d580d30662049200bc1ad031a19f40ce401587a2056a007c331037a07540d681c301d6057c0a386bd030d002650989c7018627da002c0010339000e0f38001800a000c00086eb216e003a002c0010dd642dc0028017008a046407b8e76800f1d346764005825600043758003216e475436b81ab031e38e40028013002e019c0ae801f147a00242668d29045e3cf2002c12b00021ba400190b70356063c00a805124ce) (ReplayFast.packedGroup 3 0x4c001819f0016336c09e815d018219f400381b100120324143899d0026001c0d1819f08c64cbc3b18185142627a43b587f5081a11e41ee400d86960082004cca1193e2ca408d814f193a009c64d400780020024003867d00dd0026001819f000e002c004800d079204ac008867f038900460ae8255027a01b4747400d800e0004028800d0022000c0cf800b014a05a42298161060219fc0de81dd016a066429a80268013067c0018679201e025c8a4812b038a024a003c09d00070004001867d0012063400a80070dea1bdc921804f0061001e00a800902ba063418a833306620cac003803120e23f9492183d9242a)) (q (ReplayFast.packedGroup 2 0x68c006800f0006067c0058009007201fc0d8818d038602a4097812905f6004c00886e1019a37ac0a88dde802700e406089cc802301dc6f740098012003e0008007031a073a004c003013a00040cf80070026000c0058cdb027a0574060866b0012003c1438a13138e27a419a8655274a280c1038d068013) (ReplayFast.packedGroup 0 0x18d000a00040cf800700120034001800b00722adc4e3400d800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27055 : (runProg 6 (evenMask 217) (s27055,get4 s27055 0) p27055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h32 h39 h62 h63 h72 h80 h84 h88 h100 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s27055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z933 u84 84),(R (R Z4833 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1834,Z6360,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z150,Z3880,Z150,Z150⟩,⟨Z1193,(R (R Z5138 u32 32) u100 100),Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z6664,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2887 120),(R (R Z7460 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z472,(R Z4147 u32 32),Z472,Z472⟩,⟨Z1396,(R Z5587 u32 32),Z1396,Z1396⟩,⟨Z2247,Z6811,Z2247,Z2247⟩,⟨(R u62 Z3176 62),Z7622,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z585,(R (R Z4738 u8 8) u72 72),Z585,Z585⟩,⟨(R u29 Z1565 29),Z6148,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u47 47),Z7017,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R (R Z4870 u8 8) u72 72),Z992,Z992⟩,⟨Z1940,Z6432,Z1940,Z1940⟩,⟨(R Z2651 u56 56),Z7371,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z194,(R (R Z3991 u8 8) u72 72),Z194,Z194⟩,⟨Z1307,(R Z5247 u32 32),Z1307,Z1307⟩,⟨Z2166,Z6725,Z2166,Z2166⟩,⟨Z2982,(R (R Z7482 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z503,Z4220,Z503,Z503⟩,⟨Z1440,Z5874,Z1440,Z1440⟩,⟨(R u124 Z2280 124),Z6843,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3317,Z7739,Z3317,Z3317⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4759 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6212,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z7129,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z4943 u84 84),Z1095,Z1095⟩,⟨Z1972,Z6540,Z1972,Z1972⟩,⟨(R u62 Z2754 62),(R (R Z7409 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z293,(R (R Z4014 u8 8) u72 72),Z293,Z293⟩,⟨Z1344,(R (R Z5341 u32 32) u84 84),Z1344,Z1344⟩,⟨Z2188,Z6770,Z2188,Z2188⟩,⟨(R u124 Z3035 124),Z7521,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z531,(R Z4293 u84 84),Z531,Z531⟩,⟨(R (R u29 Z1483 29) u61 61),Z6004,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6862,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,Z7773,Z3353,Z3353⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4785 u8 8) u72 72) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1737,Z6280,Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R Z5014 u100 100),Z1146,Z1146⟩,⟨(R (R u39 Z2003 39) u47 47),Z6600,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7442 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4079 u32 32),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1368,(R Z5398 u84 84),Z1368,Z1368⟩,⟨Z2224,(R (R Z6789 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u124 Z3093 124),Z7583,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z559,(R Z4555 u100 100),Z559,Z559⟩,⟨(R u93 Z1499 93),Z6072,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6910,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3434,Z7806,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4807 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z6320 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z7257,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R Z4842 u8 8) u72 72),Z958,Z958⟩,⟨Z1838,Z6380,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z7318,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3884,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5208,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2146,Z6680,Z2146,Z2146⟩,⟨(R u49 Z2907 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,⟨Z1407,(R Z5610 u100 100),Z1407,Z1407⟩,⟨Z2255,Z6815,Z2255,Z2255⟩,⟨(R u63 Z3216 63),Z7691,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z593,(R (R Z4742 u8 8) u72 72),Z593,Z593⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6164,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2472,Z7059,Z2472,Z2472⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R (R Z4889 u8 8) u72 72),Z999,Z999⟩,⟨Z1946,Z6448,Z1946,Z1946⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7378,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3995 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,(R (R Z5258 u32 32) u100 100),Z1321,Z1321⟩,⟨Z2175,Z6750,Z2175,Z2175⟩,⟨(R Z2997 u126 126),(R (R Z7487 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z507,(R Z4256 u84 84),Z507,Z507⟩,⟨(R u124 Z1446 124),Z5956,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2290 u100 100),Z6848,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3323,Z7743,Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6228,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z7144,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z4969 u100 100),Z1114,Z1114⟩,⟨Z1976,Z6556,Z1976,Z1976⟩,⟨(R u120 Z2776 120),(R (R Z7414 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4024 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1350,(R (R Z5352 u32 32) u84 84),Z1350,Z1350⟩,⟨Z2199,Z6774,Z2199,Z2199⟩,⟨(R u124 Z3081 124),Z7533,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z542,(R Z4431 u100 100),Z542,Z542⟩,⟨(R u93 Z1487 93),Z6020,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6868,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,Z7777,Z3373,Z3373⟩⟩,⟨⟨Z724,(R (R (R (R Z4789 u8 8) u72 72) u84 84) u100 100),Z724,Z724⟩,⟨(R Z1760 u100 100),(R (R Z6296 u16 16) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2522,Z7205,Z2522,Z2522⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z5062 u32 32),Z1167,Z1167⟩,⟨(R u39 Z2035 39),Z6616,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7446 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5449,Z1376,Z1376⟩,⟨Z2231,Z6793,Z2231,Z2231⟩,⟨(R u124 Z3097 124),Z7598,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z563,(R Z4567 u100 100),Z563,Z563⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6084,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2360 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3455,Z7816,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4815 u8 8) u32 32) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R (R Z6328 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z7267,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R (R Z4850 u8 8) u32 32) u72 72),Z979,Z979⟩,⟨(R u109 Z1906 109),Z6397,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z7352,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3978 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u29 Z1255 29),Z5223,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6700,Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z492,Z4167,Z492,Z492⟩,⟨Z1411,(R Z5656 u32 32),Z1411,Z1411⟩,⟨(R Z2266 u60 60),Z6831,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),Z7711,(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩,⟨⟨Z600,(R (R Z4751 u8 8) u72 72),Z600,Z600⟩,⟨(R u93 Z1590 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2482,(R (R Z7069 u16 16) u80 80),Z2482,Z2482⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z4925,Z1009,Z1009⟩,⟨Z1956,Z6508,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,(R (R Z4002 u8 8) u72 72),Z247,Z247⟩,⟨Z1328,(R Z5314 u84 84),Z1328,Z1328⟩,⟨Z2179,Z6756,Z2179,Z2179⟩,⟨(R u63 Z3016 63),Z7494,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z511,(R (R Z4273 u84 84) u100 100),Z511,Z511⟩,⟨(R u124 Z1455 124),(R (R Z5970 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6853,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,Z7749,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4772 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z7158,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),(R Z4981 u100 100),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1987 39),Z6572,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u63 Z2802 63),(R (R Z7419 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4032 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1355,(R (R (R Z5363 u32 32) u84 84) u100 100),Z1355,Z1355⟩,⟨(R Z2211 u47 47),(R (R Z6780 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3085 124),Z7547,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z546,(R Z4469 u32 32),Z546,Z546⟩,⟨(R u93 Z1491 93),Z6036,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6872,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3384,Z7784,Z3384,Z3384⟩⟩,⟨⟨Z767,(R (R (R Z4794 u8 8) u72 72) u84 84),Z767,Z767⟩,⟨Z1765,(R (R Z6308 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z7224,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u24 24),(R (R Z5078 u84 84) u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7452 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R Z5459 u32 32),Z1383,Z1383⟩,⟨Z2237,Z6800,Z2237,Z2237⟩,⟨(R u124 Z3101 124),Z7606,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z568,Z4603,Z568,Z568⟩,⟨(R u93 Z1527 93),Z6108,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,Z7823,Z3462,Z3462⟩⟩,⟨⟨Z894,(R (R Z4820 u8 8) u72 72),Z894,Z894⟩,⟨Z1826,(R (R Z6340 u16 16) u80 80),Z1826,Z1826⟩,⟨Z2575,Z7277,Z2575,Z2575⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z985 u84 84),(R (R (R Z4859 u8 8) u72 72) u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1927,Z6416,Z1927,Z1927⟩,⟨Z2626,Z7362,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z3984 u8 8) u72 72),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2160,(R (R Z6716 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u62 Z2965 62),(R (R Z7475 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z498,Z4207,Z498,Z498⟩,⟨Z1416,(R Z5718 u32 32),Z1416,Z1416⟩,⟨Z2272,Z6839,Z2272,Z2272⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7733,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z607,(R (R Z4755 u8 8) u72 72),Z607,Z607⟩,⟨(R u88 Z1641 88),Z6196,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2486 u80 80),(R (R Z7076 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R Z4939 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1963,Z6524,Z1963,Z1963⟩,⟨(R u62 Z2742 62),(R (R Z7403 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z281,(R (R (R Z4008 u8 8) u32 32) u72 72),Z281,Z281⟩,⟨Z1335,(R Z5321 u84 84),Z1335,Z1335⟩,⟨Z2184,Z6761,Z2184,Z2184⟩,⟨(R u124 Z3028 124),Z7500,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z518,(R Z4277 u84 84),Z518,Z518⟩,⟨(R u29 Z1473 29),Z5988,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6857,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,Z7758,Z3337,Z3337⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4777 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1733,Z6264,Z1733,Z1733⟩,⟨(R u113 Z2513 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3842,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1133 88),Z4995,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6584,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2820 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z343,(R Z4058 u84 84),Z343,Z343⟩,⟨Z1359,(R (R Z5376 u84 84) u100 100),Z1359,Z1359⟩,⟨Z2219,(R (R Z6785 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3089 124),Z7554,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z551,Z4495,Z551,Z551⟩,⟨(R u93 Z1495 93),Z6052,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6877,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3415,Z7795,Z3415,Z3415⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4802 u8 8) u32 32) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6313 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2530 49),Z7242,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1179 88),(R Z5105 u100 100),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z2110 109),Z6648,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2883 120),(R (R Z7456 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,⟨Z1389,(R Z5511 u100 100),Z1389,Z1389⟩,⟨Z2242,Z6805,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7613,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z575,(R (R Z4734 u8 8) u72 72),Z575,Z575⟩,⟨(R u93 Z1532 93),Z6128,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u47 47),Z7002,(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3467,Z7833,Z3467,Z3467⟩⟩,⟨⟨Z907,(R (R (R Z4828 u8 8) u72 72) u100 100),Z907,Z907⟩,⟨Z1830,(R (R Z6346 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,(R (R (R Z4838 u8 8) u32 32) u72 72),Z934,Z934⟩,⟨Z1835,Z6366,Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z7311,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z156,Z3881,Z156,Z156⟩,⟨Z1200,(R Z5150 u100 100),Z1200,Z1200⟩,⟨Z2133,Z6668,Z2133,Z2133⟩,⟨(R u49 Z2895 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,(R Z4151 u100 100),Z475,Z475⟩,⟨Z1400,Z5589,Z1400,Z1400⟩,⟨Z2249,Z6812,Z2249,Z2249⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7626,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4739 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6152,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2466,Z7022,Z2466,Z2466⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R (R Z4871 u8 8) u72 72),Z993,Z993⟩,⟨Z1941,Z6436,Z1941,Z1941⟩,⟨(R Z2652 u60 60),Z7372,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3992 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R Z5248 u100 100),Z1309,Z1309⟩,⟨Z2170,Z6732,Z2170,Z2170⟩,⟨(R u124 Z2986 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z504,Z4227,Z504,Z504⟩,⟨Z1442,Z5922,Z1442,Z1442⟩,⟨Z2281,Z6845,Z2281,Z2281⟩,⟨Z3318,Z7740,Z3318,Z3318⟩⟩,⟨⟨Z615,(R (R Z4761 u8 8) u72 72),Z615,Z615⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6216,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),Z7130,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R Z4945 u84 84),Z1102,Z1102⟩,⟨Z1973,Z6544,Z1973,Z1973⟩,⟨(R Z2757 u56 56),(R (R Z7410 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4015 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1345,(R (R Z5342 u84 84) u100 100),Z1345,Z1345⟩,⟨Z2189,Z6771,Z2189,Z2189⟩,⟨(R Z3051 u127 127),Z7526,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z536,(R Z4331 u100 100),Z536,Z536⟩,⟨(R u93 Z1484 93),Z6008,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6863,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,Z7774,Z3357,Z3357⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4786 u8 8) u72 72) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1755,Z6284,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3850,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z5015 u100 100),Z1148,Z1148⟩,⟨Z2030,Z6604,Z2030,Z2030⟩,⟨(R u120 Z2872 120),(R (R Z7443 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4082 u100 100),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1369,(R Z5403 u84 84),Z1369,Z1369⟩,⟨Z2225,(R (R Z6790 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u124 Z3094 124),Z7587,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z560,(R Z4556 u100 100),Z560,Z560⟩,⟨Z1500,Z6074,Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,Z7807,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4808 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1819,(R (R Z6321 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z7258,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,(R (R Z4843 u8 8) u72 72),Z959,Z959⟩,⟨Z1840,Z6388,Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z7321,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3885,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5210,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2150,Z6688,Z2150,Z2150⟩,⟨(R Z2916 u61 61),(R (R Z7466 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z488,Z4162,Z488,Z488⟩,⟨Z1408,(R Z5611 u100 100),Z1408,Z1408⟩,⟨Z2257,Z6817,Z2257,Z2257⟩,⟨(R u63 Z3229 63),Z7697,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z594,(R (R Z4744 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1580 93),Z6168,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,Z7061,Z2473,Z2473⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z1003,(R Z4911 u100 100),Z1003,Z1003⟩,⟨Z1948,Z6496,Z1948,Z1948⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7382,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3996 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,(R Z5259 u32 32),Z1322,Z1322⟩,⟨Z2176,Z6753,Z2176,Z2176⟩,⟨Z2999,(R (R Z7488 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z508,(R Z4267 u84 84),Z508,Z508⟩,⟨(R u124 Z1449 124),Z5960,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2298 45),Z6849,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3324,Z7746,Z3324,Z3324⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4769 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z7147,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1116 u24 24),Z4973,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1978 39),Z6560,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2785 u126 126),(R (R Z7415 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z298,(R (R Z4027 u8 8) u72 72),Z298,Z298⟩,⟨Z1352,(R (R Z5353 u84 84) u100 100),Z1352,Z1352⟩,⟨Z2205,Z6777,Z2205,Z2205⟩,⟨(R u124 Z3082 124),Z7537,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z543,Z4442,Z543,Z543⟩,⟨(R u93 Z1488 93),Z6024,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6869,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,Z7779,Z3375,Z3375⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R (R Z4790 u8 8) u72 72) u84 84),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1761 u100 100),(R (R Z6298 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2523 49),Z7208,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3857,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1170 u24 24),Z5064,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2041,Z6620,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7447 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4088,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1378,(R Z5455 u32 32),Z1378,Z1378⟩,⟨Z2232,Z6795,Z2232,Z2232⟩,⟨(R u124 Z3098 124),Z7599,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z564,Z4595,Z564,Z564⟩,⟨(R u29 Z1508 29),Z6088,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3456,Z7818,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4816 u8 8) u72 72) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1823,(R (R Z6330 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z7272,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R (R (R Z4852 u8 8) u32 32) u72 72),Z980,Z980⟩,⟨(R Z1920 u103 103),Z6400,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z7353,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3979 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1278,(R Z5225 u100 100),Z1278,Z1278⟩,⟨Z2157,Z6704,Z2157,Z2157⟩,⟨Z2942,(R (R Z7472 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z495,Z4168,Z495,Z495⟩,⟨Z1412,(R Z5666 u100 100),Z1412,Z1412⟩,⟨(R Z2268 u60 60),Z6833,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7717,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z601,(R (R (R Z4752 u8 8) u72 72) u84 84),Z601,Z601⟩,⟨(R u93 Z1591 93),Z6180,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2483 u80 80),(R (R Z7071 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R Z4926 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,Z6512,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z267,(R (R (R Z4005 u8 8) u32 32) u72 72),Z267,Z267⟩,⟨Z1329,(R (R Z5317 u84 84) u100 100),Z1329,Z1329⟩,⟨Z2180,Z6757,Z2180,Z2180⟩,⟨(R u63 Z3017 63),Z7495,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z512,(R (R Z4274 u84 84) u100 100),Z512,Z512⟩,⟨(R u124 Z1458 124),(R (R Z5972 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z6854,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,Z7753,Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4773 u8 8) u32 32) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1723,Z6256,Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),Z4985,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1989 39),Z6573,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z7421 u16 16) u80 80),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u39 Z320 39),Z4050,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1356,(R (R Z5367 u32 32) u84 84),Z1356,Z1356⟩,⟨(R Z2212 u47 47),(R (R Z6782 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3086 124),Z7550,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z547,(R Z4471 u32 32),Z547,Z547⟩,⟨(R u93 Z1492 93),Z6040,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6873,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3385,Z7785,Z3385,Z3385⟩⟩,⟨⟨Z768,(R (R Z4799 u8 8) u72 72),Z768,Z768⟩,⟨(R u39 Z1770 39),(R (R Z6309 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2527 49),Z7238,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1174,(R Z5079 u84 84),Z1174,Z1174⟩,⟨(R u45 Z2084 45),Z6636,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2880 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1384,(R Z5467 u100 100),Z1384,Z1384⟩,⟨Z2238,Z6801,Z2238,Z2238⟩,⟨(R u124 Z3102 124),Z7607,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z569,Z4651,Z569,Z569⟩,⟨(R u93 Z1528 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R (R Z6945 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,Z7824,Z3463,Z3463⟩⟩,⟨⟨Z896,(R (R Z4821 u8 8) u72 72),Z896,Z896⟩,⟨Z1827,(R (R Z6341 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z7278,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4861 u8 8) u72 72) u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1930,Z6420,Z1930,Z1930⟩,⟨Z2628,Z7363,Z2628,Z2628⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z3986 u8 8) u72 72) u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z6721,Z2161,Z2161⟩,⟨(R Z2970 u60 60),(R (R Z7477 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z499,(R Z4211 u32 32),Z499,Z499⟩,⟨Z1421,(R Z5732 u32 32),Z1421,Z1421⟩,⟨(R u124 Z2274 124),Z6840,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7734,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z611,(R (R Z4756 u8 8) u72 72),Z611,Z611⟩,⟨(R u88 Z1643 88),Z6200,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2487 u80 80),(R (R Z7078 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R Z4940 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,Z6528,Z1968,Z1968⟩,⟨(R u62 Z2743 62),(R (R Z7404 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z282,(R (R (R Z4010 u8 8) u72 72) u100 100),Z282,Z282⟩,⟨Z1336,(R Z5322 u84 84),Z1336,Z1336⟩,⟨Z2185,Z6763,Z2185,Z2185⟩,⟨(R u124 Z3029 124),Z7516,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z519,(R Z4280 u84 84),Z519,Z519⟩,⟨(R u29 Z1474 29),Z5992,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6858,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,Z7769,Z3339,Z3339⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4778 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1734,Z6268,Z1734,Z1734⟩,⟨(R u113 Z2514 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),(R (R Z5002 u32 32) u100 100),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6588,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7436 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z347 u72 72),Z4070,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1360,(R (R Z5377 u84 84) u100 100),Z1360,Z1360⟩,⟨Z2220,(R (R Z6786 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3090 124),Z7556,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z555,(R (R Z4515 u32 32) u100 100),Z555,Z555⟩,⟨(R u93 Z1496 93),Z6060,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6880,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3417,Z7798,Z3417,Z3417⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4803 u8 8) u72 72) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6314 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),Z7248,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1180 88),Z5115,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2115 109),Z6652,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7457 u16 16) u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,⟨Z1391,(R Z5521 u32 32),Z1391,Z1391⟩,⟨Z2243,Z6807,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7617,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z579,(R (R (R Z4735 u8 8) u72 72) u84 84),Z579,Z579⟩,⟨(R u93 Z1534 93),Z6132,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7008,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3488,Z7834,Z3488,Z3488⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4829 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1831,(R (R Z6348 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R (R (R Z4839 u8 8) u72 72) u100 100),Z936,Z936⟩,⟨Z1836,Z6368,Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z7313,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z157,Z3882,Z157,Z157⟩,⟨(R u88 Z1229 88),(R (R Z5198 u84 84) u100 100),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2136,Z6672,Z2136,Z2136⟩,⟨(R u49 Z2901 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z478,(R Z4152 u100 100),Z478,Z478⟩,⟨Z1403,(R (R Z5598 u32 32) u100 100),Z1403,Z1403⟩,⟨Z2251,Z6813,Z2251,Z2251⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7688,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4740 u8 8) u32 32) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1567 29),Z6156,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,Z7030,Z2467,Z2467⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R (R Z4883 u8 8) u72 72),Z997,Z997⟩,⟨Z1943,Z6440,Z1943,Z1943⟩,⟨(R (R Z2653 u56 56) u60 60),Z7376,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3993 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1316,Z5249,Z1316,Z1316⟩,⟨Z2171,Z6739,Z2171,Z2171⟩,⟨(R u124 Z2987 124),(R (R Z7485 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z505,Z4235,Z505,Z505⟩,⟨(R u124 Z1443 124),Z5938,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2284 124),Z6846,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3319,Z7741,Z3319,Z3319⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4762 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6220,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2500 49),Z7138,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z4946 u84 84),Z1105,Z1105⟩,⟨Z1974,Z6548,Z1974,Z1974⟩,⟨(R u120 Z2763 120),(R (R Z7412 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4016 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1347,(R Z5343 u84 84),Z1347,Z1347⟩,⟨Z2197,Z6772,Z2197,Z2197⟩,⟨(R u124 Z3079 124),Z7528,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z539,(R Z4332 u100 100),Z539,Z539⟩,⟨(R u93 Z1485 93),Z6012,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6864,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,Z7775,Z3359,Z3359⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1756,Z6288,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3852,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1165,Z5059,Z1165,Z1165⟩,⟨(R u39 Z2031 39),Z6608,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7444 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4083 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,(R Z5443 u32 32),Z1370,Z1370⟩,⟨Z2229,(R (R Z6791 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 Z3095 124),Z7592,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z561,(R Z4562 u100 100),Z561,Z561⟩,⟨(R u29 Z1505 29),Z6076,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,Z7809,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4813 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1820,(R (R Z6322 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z7259,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R Z4844 u8 8) u72 72),Z960,Z960⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6392,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2612 113),Z7326,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3974 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5213,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z2151,Z6692,Z2151,Z2151⟩,⟨(R u113 Z2921 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4163,Z489,Z489⟩,⟨Z1409,(R (R Z5653 u32 32) u100 100),Z1409,Z1409⟩,⟨Z2260,Z6829,Z2260,Z2260⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),Z7700,(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z595,(R (R Z4745 u8 8) u72 72),Z595,Z595⟩,⟨(R u93 Z1581 93),Z6172,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,Z7066,Z2475,Z2475⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,Z4923,Z1004,Z1004⟩,⟨Z1951,Z6500,Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z7383,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3998 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,(R Z5270 u100 100),Z1323,Z1323⟩,⟨Z2177,Z6754,Z2177,Z2177⟩,⟨(R u63 Z3011 63),Z7490,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z509,(R Z4268 u84 84),Z509,Z509⟩,⟨Z1451,Z5964,Z1451,Z1451⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6850,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3325,Z7747,Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4770 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6236 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z7153,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1117 u24 24),Z4979,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1983 39),Z6564,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2787,(R (R Z7416 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4030 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1353,(R Z5354 u84 84),Z1353,Z1353⟩,⟨Z2209,Z6778,Z2209,Z2209⟩,⟨(R u124 Z3083 124),Z7538,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z544,Z4443,Z544,Z544⟩,⟨(R u93 Z1489 93),Z6028,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6870,Z2329,Z2329⟩,⟨Z3376,Z7781,Z3376,Z3376⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R (R Z4792 u8 8) u72 72) u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1762 u100 100),(R (R Z6300 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),Z7209,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1171 u24 24),Z5066,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u120 Z2070 120),Z6624,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2877 120),(R (R Z7448 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4094,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1380,(R Z5457 u32 32),Z1380,Z1380⟩,⟨Z2235,Z6797,Z2235,Z2235⟩,⟨(R u124 Z3099 124),Z7600,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6092,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2364 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3458,Z7821,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4817 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,(R (R Z6332 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z7273,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4853 u8 8) u32 32) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z7354,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3980 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u93 Z1281 93),Z5226,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,Z6708,Z2158,Z2158⟩,⟨Z2946,(R (R Z7473 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z496,Z4171,Z496,Z496⟩,⟨Z1413,(R (R Z5710 u32 32) u100 100),Z1413,Z1413⟩,⟨Z2269,Z6834,Z2269,Z2269⟩,⟨Z3264,Z7718,Z3264,Z3264⟩⟩,⟨⟨Z605,(R (R Z4753 u8 8) u72 72),Z605,Z605⟩,⟨(R u93 Z1593 93),Z6184,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),(R (R Z7073 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1051 29),(R Z4927 u100 100),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1961,Z6516,Z1961,Z1961⟩,⟨Z2731,(R (R Z7401 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4006 u8 8) u32 32) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1330,(R Z5318 u84 84),Z1330,Z1330⟩,⟨Z2182,Z6758,Z2182,Z2182⟩,⟨(R u63 Z3018 63),Z7496,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z513,(R (R Z4275 u84 84) u100 100),Z513,Z513⟩,⟨(R Z1460 u84 84),Z5976,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),Z6855,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,Z7754,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4774 u8 8) u72 72) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1729,Z6257,Z1729,Z1729⟩,⟨(R u113 Z2511 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u88 Z1122 88),(R Z4991 u32 32),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u39 Z1993 39),Z6576,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7422 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z321 u8 8),Z4051,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1357,(R (R Z5373 u84 84) u100 100),Z1357,Z1357⟩,⟨(R Z2215 u47 47),(R (R Z6783 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3087 124),Z7551,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z548,(R Z4475 u100 100),Z548,Z548⟩,⟨(R u93 Z1493 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6874,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3410,Z7786,Z3410,Z3410⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4800 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1789,(R (R Z6310 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z7239,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1175 88),(R Z5081 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z2090 45),Z6640,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7454 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,(R Z5468 u100 100),Z1385,Z1385⟩,⟨Z2239,Z6802,Z2239,Z2239⟩,⟨(R u124 Z3103 124),Z7611,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z573,Z4655,Z573,Z573⟩,⟨(R u93 Z1529 93),Z6116,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6954,Z2435,Z2435⟩,⟨Z3464,Z7829,Z3464,Z3464⟩⟩,⟨⟨Z905,(R (R Z4826 u8 8) u72 72),Z905,Z905⟩,⟨Z1828,(R (R Z6342 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2577 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R (R (R Z4862 u8 8) u72 72) u100 100),Z988,Z988⟩,⟨Z1936,Z6424,Z1936,Z1936⟩,⟨(R (R Z2649 u56 56) u60 60),Z7364,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z3988 u8 8) u72 72) u84 84),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1293 93),(R Z5237 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,Z6722,Z2162,Z2162⟩,⟨(R u124 Z2975 124),(R (R Z7478 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z501,(R Z4215 u100 100),Z501,Z501⟩,⟨Z1427,(R Z5754 u100 100),Z1427,Z1427⟩,⟨Z2275,Z6841,Z2275,Z2275⟩,⟨(R u124 Z3309 124),Z7735,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4757 u8 8) u32 32) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u88 Z1650 88),Z6204,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2490 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z4941 u32 32) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,Z6532,Z1969,Z1969⟩,⟨Z2744,(R (R Z7405 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z290,(R (R (R Z4011 u8 8) u72 72) u100 100),Z290,Z290⟩,⟨Z1341,(R (R Z5330 u84 84) u100 100),Z1341,Z1341⟩,⟨Z2186,(R (R Z6764 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z3033 124),Z7518,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z522,(R Z4286 u84 84),Z522,Z522⟩,⟨(R u29 Z1475 29),Z5996,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),Z6859,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,Z7770,Z3351,Z3351⟩⟩,⟨⟨Z696,(R (R Z4779 u8 8) u72 72),Z696,Z696⟩,⟨Z1735,Z6272,Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1137 88),(R Z5005 u32 32),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6592,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2867 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4071,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1362,(R Z5383 u84 84),Z1362,Z1362⟩,⟨Z2222,(R (R Z6787 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u124 Z3091 124),Z7560,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z556,(R Z4527 u32 32),Z556,Z556⟩,⟨(R u93 Z1497 93),Z6064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6882,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3422,Z7802,Z3422,Z3422⟩⟩,⟨⟨Z776,(R (R Z4804 u8 8) u72 72),Z776,Z776⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6316 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),Z7249,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1181 88),(R Z5117 u100 100),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2116 109),Z6656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7458 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z466,Z4139,Z466,Z466⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨Z2244,Z6809,Z2244,Z2244⟩,⟨(R u62 Z3169 62),Z7618,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z580,(R (R Z4736 u8 8) u72 72),Z580,Z580⟩,⟨Z1553,Z6136,Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u47 47),Z7011,(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,⟨Z3489,Z7836,Z3489,Z3489⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4831 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1832,Z6352,Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R (R Z4840 u8 8) u72 72),Z941,Z941⟩,⟨Z1837,Z6376,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z7314,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z161,Z3883,Z161,Z161⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5203 u84 84),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2144,Z6676,Z2144,Z2144⟩,⟨(R u49 Z2902 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z483,Z4155,Z483,Z483⟩,⟨Z1406,(R Z5599 u32 32),Z1406,Z1406⟩,⟨Z2253,Z6814,Z2253,Z2253⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7689,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4741 u8 8) u72 72) u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6160,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2469,(R (R Z7053 u16 16) u80 80),Z2469,Z2469⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R (R Z4884 u8 8) u72 72),Z998,Z998⟩,⟨Z1945,Z6444,Z1945,Z1945⟩,⟨(R (R Z2654 u56 56) u60 60),Z7377,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3994 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1318,Z5253,Z1318,Z1318⟩,⟨Z2173,(R (R Z6749 u16 16) u80 80),Z2173,Z2173⟩,⟨(R u124 Z2988 124),(R (R Z7486 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z506,(R Z4253 u84 84),Z506,Z506⟩,⟨Z1445,Z5946,Z1445,Z1445⟩,⟨(R u124 Z2287 124),Z6847,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3320,Z7742,Z3320,Z3320⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4763 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),Z7143,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R Z4947 u84 84),Z1113,Z1113⟩,⟨Z1975,Z6552,Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R (R Z7413 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4023 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1348,(R Z5345 u84 84),Z1348,Z1348⟩,⟨Z2198,Z6773,Z2198,Z2198⟩,⟨(R u124 Z3080 124),Z7532,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z541,Z4395,Z541,Z541⟩,⟨(R u93 Z1486 93),Z6016,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6867,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,Z7776,Z3372,Z3372⟩⟩,⟨⟨Z722,(R (R (R (R Z4788 u8 8) u32 32) u72 72) u84 84),Z722,Z722⟩,⟨(R Z1759 u100 100),(R (R Z6294 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2521 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1166,Z5061,Z1166,Z1166⟩,⟨(R u39 Z2032 39),Z6612,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2874 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z406,Z4086,Z406,Z406⟩,⟨Z1375,Z5445,Z1375,Z1375⟩,⟨Z2230,(R (R Z6792 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 Z3096 124),Z7594,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z562,(R Z4563 u100 100),Z562,Z562⟩,⟨(R u29 Z1506 29),Z6080,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,Z7811,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4814 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,(R (R Z6324 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z7264,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,(R (R (R (R Z4849 u8 8) u32 32) u72 72) u100 100),Z962,Z962⟩,⟨(R u109 Z1905 109),Z6396,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),Z7349,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z165,(R (R Z3975 u8 8) u72 72),Z165,Z165⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨Z2152,Z6696,Z2152,Z2152⟩,⟨(R u113 Z2927 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,⟨Z1410,(R Z5654 u32 32),Z1410,Z1410⟩,⟨(R Z2265 u60 60),Z6830,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),Z7706,(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩,⟨⟨Z599,(R (R Z4746 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1582 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2478,(R (R Z7068 u16 16) u80 80),Z2478,Z2478⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,Z4924,Z1005,Z1005⟩,⟨Z1954,Z6504,Z1954,Z1954⟩,⟨(R u49 Z2693 49),Z7386,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z244,(R (R Z3999 u8 8) u72 72),Z244,Z244⟩,⟨Z1327,Z5293,Z1327,Z1327⟩,⟨Z2178,Z6755,Z2178,Z2178⟩,⟨(R u63 Z3012 63),Z7492,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z510,(R (R Z4269 u32 32) u84 84),Z510,Z510⟩,⟨(R u124 Z1452 124),Z5968,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z6851,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,Z7748,Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4771 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6240,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z7156,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3814,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),(R Z4980 u32 32),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1984 39),Z6568,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7417 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z300,(R (R Z4031 u8 8) u72 72),Z300,Z300⟩,⟨Z1354,(R Z5356 u84 84),Z1354,Z1354⟩,⟨(R Z2210 u47 47),(R (R Z6779 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3084 124),Z7546,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z545,Z4451,Z545,Z545⟩,⟨(R u93 Z1490 93),Z6032,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6871,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,Z7782,Z3378,Z3378⟩⟩,⟨⟨(R Z750 u47 47),(R (R (R Z4793 u8 8) u72 72) u84 84),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1763,(R (R Z6306 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z7212,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),(R Z5075 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6628,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u120 Z2878 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z429,Z4095,Z429,Z429⟩,⟨Z1381,(R Z5458 u32 32),Z1381,Z1381⟩,⟨Z2236,Z6799,Z2236,Z2236⟩,⟨(R u124 Z3100 124),Z7604,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z567,Z4600,Z567,Z567⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6096,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3460,Z7822,Z3460,Z3460⟩⟩,⟨⟨Z883,(R (R Z4819 u8 8) u72 72),Z883,Z883⟩,⟨Z1825,(R (R Z6336 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z7275,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4854 u8 8) u32 32) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1925,Z6412,Z1925,Z1925⟩,⟨(R u113 Z2617 113),Z7356,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z3983 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u93 Z1286 93),Z5228,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z6714,Z2159,Z2159⟩,⟨(R u62 Z2952 62),(R (R Z7474 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z497,Z4203,Z497,Z497⟩,⟨Z1415,(R (R Z5711 u32 32) u100 100),Z1415,Z1415⟩,⟨(R u124 Z2271 124),Z6838,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u63 (R u62 Z3267 62) 63),Z7722,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨Z606,(R (R Z4754 u8 8) u72 72),Z606,Z606⟩,⟨(R u88 Z1637 88),Z6192,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2485 u80 80),(R (R Z7074 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4930,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1962,Z6520,Z1962,Z1962⟩,⟨Z2734,(R (R Z7402 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4007 u8 8) u32 32) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1333,(R Z5320 u84 84),Z1333,Z1333⟩,⟨Z2183,Z6759,Z2183,Z2183⟩,⟨(R Z3023 u60 60),Z7498,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z515,(R (R Z4276 u84 84) u100 100),Z515,Z515⟩,⟨(R u29 Z1470 29),Z5980,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6856,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3335,Z7757,Z3335,Z3335⟩⟩,⟨⟨Z671,(R (R Z4775 u8 8) u72 72),Z671,Z671⟩,⟨Z1730,Z6260,Z1730,Z1730⟩,⟨(R u113 Z2512 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3841,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1132 88),(R Z4992 u100 100),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u39 Z1996 39),Z6580,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2817 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z340,Z4055,Z340,Z340⟩,⟨Z1358,(R (R Z5375 u84 84) u100 100),Z1358,Z1358⟩,⟨Z2217,(R (R Z6784 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3088 124),Z7552,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z550,Z4487,Z550,Z550⟩,⟨(R u93 Z1494 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6875,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,Z7790,Z3413,Z3413⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4801 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1811,(R (R Z6312 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z7241,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1177 88),Z5093,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2107,Z6644,Z2107,Z2107⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7455 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨Z2240,Z6803,Z2240,Z2240⟩,⟨(R u124 Z3104 124),Z7612,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z574,(R (R Z4733 u8 8) u72 72),Z574,Z574⟩,⟨(R u93 Z1531 93),Z6120,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2452,Z6966,Z2452,Z2452⟩,⟨Z3465,Z7831,Z3465,Z3465⟩⟩,⟨⟨Z906,(R (R (R Z4827 u8 8) u32 32) u72 72),Z906,Z906⟩,⟨Z1829,(R (R Z6344 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u49 Z2578 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R (R (R Z4863 u8 8) u72 72) u100 100),Z991,Z991⟩,⟨Z1937,Z6428,Z1937,Z1937⟩,⟨(R (R Z2650 u56 56) u60 60),Z7369,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z3990 u8 8) u72 72),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1304,Z5238,Z1304,Z1304⟩,⟨Z2164,Z6724,Z2164,Z2164⟩,⟨(R u124 Z2976 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z502,Z4219,Z502,Z502⟩,⟨(R Z1437 u60 60),(R Z5768 u100 100),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 Z2278 124),Z6842,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u120 Z3310 120),Z7736,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4758 u8 8) u72 72) u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1655 u80 80),Z6208,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2494 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R (R Z4942 u84 84) u100 100),Z1091,Z1091⟩,⟨Z1971,Z6536,Z1971,Z1971⟩,⟨(R u62 Z2752 62),(R (R Z7407 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z291,(R (R (R Z4012 u8 8) u72 72) u100 100),Z291,Z291⟩,⟨Z1343,(R Z5340 u84 84),Z1343,Z1343⟩,⟨Z2187,Z6769,Z2187,Z2187⟩,⟨(R u124 Z3034 124),Z7520,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z525,(R Z4292 u84 84),Z525,Z525⟩,⟨(R u29 Z1477 29),Z6000,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6861,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,Z7771,Z3352,Z3352⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1736,Z6276,Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R Z5006 u32 32),Z1140,Z1140⟩,⟨(R (R u39 Z2002 39) u47 47),Z6596,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u120 Z2869 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4075,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1365,(R Z5397 u84 84),Z1365,Z1365⟩,⟨Z2223,(R (R Z6788 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3092 124),Z7582,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z557,(R Z4535 u32 32),Z557,Z557⟩,⟨(R u93 Z1498 93),Z6068,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6906,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,Z7803,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4806 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1815 u100 100),(R (R Z6318 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2550 113),Z7250,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u88 Z1184 88),(R Z5127 u32 32),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2121 109),Z6660,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z7459 u16 16) u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z471,Z4143,Z471,Z471⟩,⟨Z1395,(R Z5545 u100 100),Z1395,Z1395⟩,⟨Z2246,Z6810,Z2246,Z2246⟩,⟨(R u62 Z3175 62),Z7620,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z581,(R (R Z4737 u8 8) u72 72),Z581,Z581⟩,⟨(R u29 Z1564 29),Z6140,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u47 47),Z7015,(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩,Z3491⟩,⟨⟨(R Z932 u84 84),(R (R Z4832 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1833,Z6357,Z1833,Z1833⟩,⟨(R u49 Z2589 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27055 ok27055)

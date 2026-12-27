import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s33003 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 107763280150566) (lf 90117)) (node (lf 22542605918217) (lf 1008916280780783688) (lf 22542605918217) (lf 22542605918217)) (node (lf 98530627489893313900199942) (lf 810743596075876398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041038983332) (lf 10403020812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1122313) (lf 3227975) (lf 8560226107782356140102) (lf 1122313)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 7527172400960118521908) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 16846340214) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114358739894408) (lf 3506559) (lf 114358739894408) (lf 114358739894408)) (node (lf 135801968418983) (lf 9371846796239801221150) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 900825483825446976) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028069) (lf 7674737322161552801800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1288081172555022350) (lf 864786796906020910) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 16980091053) (lf 9371954888128416448552) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 1117004865827668044) (lf 8523620447) (lf 8523620447)) (node (lf 2072827) (lf 828753600833699860) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3227941) (lf 16376070260) (lf 1597579)) (node (lf 828755251310133384) (lf 5637783619) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 9298023799943902789678) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 138001058529300) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3277145) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 774706002963824670) (lf 16308920467) (lf 16308920467)) (node (lf 44535523106831) (lf 1144013269854961716) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1044943975603830854) (lf 7449731119) (lf 7449731119))) (node (node (lf 172037) (lf 89620801552414) (lf 172037) (lf 172037)) (node (lf 136901614297257) (lf 1144001175227105310) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510256201) (lf 1135012667535769664) (lf 6510256201) (lf 6510256201)) (node (lf 69826975162455) (lf 7231862344203410636812) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 417827) (lf 1008905279020490804) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 7084369473998944649260) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 1008923970718318670) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 90170020102166) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 130855843250256) (lf 10000343173)) (node (lf 1417261) (lf 117653516222531) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 1116988373153202222) (lf 7047028745) (lf 7047028745)) (node (lf 128108474212521) (lf 11007123492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552835717) (lf 3178857) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859493557) (lf 7379508364282998194206) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 864791189650931766) (lf 6510223433) (lf 6510223433)) (node (lf 7315726417) (lf 1130538762373087342) (lf 7315726417) (lf 7315726417))) (node (node (lf 47830836371475) (lf 819747494782369827) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 8264925063722461151272) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 9372081002112122585152) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 82472901722126) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 1135007172595253302) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 9371810775139363586092) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1144037459110920276) (lf 1876163) (lf 1876163)) (node (lf 16980582593) (lf 936849887629803542) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 1107994372333289542) (lf 2617368583)) (node (lf 1062952877763625100) (lf 1008923977362178134) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 13154607172) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3375481) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 9371765731446508404766) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852433477) (lf 1135007169977630774) (lf 7852433477) (lf 7852433477)) (node (lf 9224480056519836713138) (lf 127552476479496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675913) (lf 918828892922937388) (lf 1543675913) (lf 1543675913)) (node (lf 1548349) (lf 9298059825442386935848) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1144024264971288648) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264583272) (lf 135249460641806) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88859811120682653817520134) (lf 1116998268757762112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1144008871808450604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 138001058430984) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 108862657576996) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548875) (lf 3391773) (lf 129753513033766) (lf 548875)) (node (lf 1333122667058085924) (lf 112163272900684) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 127008023060679) (lf 7084369475098456277038) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 1044920335097200652) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004103) (lf 3457357) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664260750) (lf 1144052856904466556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 9298059832039456702516) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 135252279517302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5570207763) (lf 136350381572163) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 9150503881753393463326) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 9298059838636526469184) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135043461982863588) (lf 8781587002582412951560) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10671546511) (lf 1008901980485607470) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 783720898799976492) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 9371909871923351961676) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3211559) (lf 127556503011396) (lf 1089541)) (node (lf 1044936279962452104) (lf 123156241842254) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028807) (lf 900815588623450158) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1130531059751780372) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020005387) (lf 3539291) (lf 3020005387) (lf 3020005387)) (node (lf 64324987412501) (lf 9297933719155262193694) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028197523471) (lf 1144013269855010868) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 1107994370387132486) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3556941829) (lf 1008893184392585246) (lf 3556941829) (lf 3556941829)) (node (lf 864792845495992488) (lf 9371909846634584522782) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 991317) (lf 1116998268757901376) (lf 991317) (lf 991317)) (node (lf 113039213253971785714155574) (lf 91268860657676) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 7896026213243641315372) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1117015860944044110) (lf 843877) (lf 843877)) (node (lf 17114783983) (lf 8560027923010472411158) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 130857453863016) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 123158389325908) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035271) (lf 1008901980485746734) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 882795697320525860) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43432789794827) (lf 3285391) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915996881045) (lf 7896017198347805163550) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 9298023804341949300790) (lf 15101206733) (lf 15101206733)) (node (lf 202317522337872) (lf 81372987424776) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 118208171532435) (lf 92369916166184) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 8264952085320225423400) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 9150503904843137646664) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 828752500919402510) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6641602578041397330052) (lf 900825483422728227) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581241) (lf 9298059827641410191404) (lf 1581241) (lf 1581241)) (node (lf 1892547) (lf 9150593984532266614870) (lf 1892547) (lf 1892547)) (node (lf 139654890193088) (lf 7674728322658879438870) (lf 139654890193088) (lf 139654890193088)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 1108013064030961768) (lf 4765048839)) (node (lf 34637770711055) (lf 1144031964036055126) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 819754093462863924) (lf 15772246155) (lf 15772246155)) (node (lf 8389501035) (lf 13959913552) (lf 8389501035) (lf 8389501035))) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 11437512784544503578646) (lf 864777995511398430) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726246480931749908) (lf 1116992771199762486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329415221) (lf 135249057988616) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153933104447496) (lf 94568939421740) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389140541) (lf 963862685006020648) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 9298167929425630068808) (lf 8389369941) (lf 8389369941)) (node (lf 16712130793) (lf 9002947934765865107470) (lf 16712130793) (lf 16712130793))) (node (node (lf 127005338443943) (lf 1144019869408149568) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 1135001672419541036) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1130512367248523272) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 8781587019075087368230) (lf 1204357)) (node (lf 128104447402149) (lf 963882483530252364) (lf 128104447402149) (lf 128104447402149)) (node (lf 963880284776317062) (lf 9150404811357684154414) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 747682759824424974) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490266249) (lf 3178833) (lf 13490266249) (lf 13490266249)) (node (lf 3691405331) (lf 756691604454309918) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132676) (lf 9150503893848021368884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 1130517868833275972) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013723795) (lf 810737553727979550) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 963857187447881758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 8265060184905422045248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 81373255860236) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1581215) (lf 1144021519413788718) (lf 1581215) (lf 1581215)) (node (lf 4228309023) (lf 6715425585324827770924) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 9298276018015710412876) (lf 15101321431) (lf 15101321431)) (node (lf 114852565098911132447113276) (lf 134150351650836) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 114362497499206) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 136347495546947) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 918829986730311726) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032745) (lf 738675561106538518) (lf 8121032745) (lf 8121032745))) (node (node (lf 5167751181) (lf 3473761) (lf 5167751181) (lf 5167751181)) (node (lf 11363716799950764785684) (lf 783713201815928862) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750412365) (lf 9150593965840568942644) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983726) (lf 1130533264412213352) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12080816274) (lf 1134996726899245086) (lf 12080816274) (lf 12080816274)) (node (lf 1116998273120764072) (lf 9298275992726942973982) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 12691900407449786155080) (lf 9150548936441364922432) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204444672231) (lf 129751768203276) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 55528357437477) (lf 900819991971561526) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 9371765739143089799212) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 1144050653250650190) (lf 843843) (lf 843843)) (node (lf 9408965512754617893054) (lf 107762206408726) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 134156391448686) (lf 13221798021)) (node (lf 103915460010125) (lf 138549404860500) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 8265105211006091182126) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 101166211096614) (lf 1925227) (lf 1925227))) (node (node (lf 43433863536647) (lf 3482023) (lf 43433863536647) (lf 43433863536647)) (node (lf 9002857885867424759972) (lf 9371756724247253647390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102158438002440724053245970) (lf 918834384776822838) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 828744803935240200) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782210711) (lf 1116985077504344104) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 7896071247040891846696) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 963880277192065096) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 9076536752677232869390) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113556504708) (lf 105558753935395) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 8265060173910305767468) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 9372062999808240975958) (lf 1925283) (lf 1925283)) (node (lf 138555109933248) (lf 9002947939163911618582) (lf 138555109933248) (lf 138555109933248)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 7674737355146901635140) (lf 13355786375)) (node (lf 11142328842320922066958) (lf 1117015865977405536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162629) (lf 9371765743541136310324) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 16846225512) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171597) (lf 3473789) (lf 1171597) (lf 1171597)) (node (lf 135802102669491) (lf 9298023791147809767454) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667591) (lf 9150548930943806783542) (lf 7986667591) (lf 7986667591)) (node (lf 68727329300565) (lf 1044936277747367944) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 4093812749) (lf 1008900885470511148) (lf 4093812749) (lf 4093812749)) (node (lf 499757) (lf 1008898681950863400) (lf 499757) (lf 499757)) (node (lf 1024093) (lf 112155823816780) (lf 1024093) (lf 1024093)) (node (lf 16712114361) (lf 6125057704176870785044) (lf 16712114361) (lf 16712114361))) (node (node (lf 127005875364007) (lf 109962102161480) (lf 127005875364007) (lf 127005875364007)) (node (lf 918844288368394372) (lf 9298122878036193493036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241477) (lf 1130537656016338952) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 891813892295540772) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 13960151120) (lf 1204359)) (node (lf 101716168319113) (lf 1117004870861127756) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 864786791201767470) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 10403086356) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3342675) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 6641602572536254922782) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 963869282075787316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 1130534361507938372) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 101717107974313) (lf 963857187447930910) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120967255) (lf 105558754050112) (lf 8120967255) (lf 8120967255)) (node (lf 69827109511223) (lf 7674521151578461880332) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1335331) (lf 98961684193332) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 7896017206044386557996) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 123151745450062) (lf 17114587295) (lf 17114587295)) (node (lf 16980484285) (lf 1062950677062189076) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 134153707094086) (lf 2483200005)) (node (lf 11745452171) (lf 139646433083459) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9371864819434403758126) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 138001058545686) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552835723) (lf 3162467) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 9150368773764572102686) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223439) (lf 9372080995515052818484) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983726) (lf 1130538761970434152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080563219) (lf 1144001175226966046) (lf 2080563219) (lf 2080563219)) (node (lf 516139) (lf 7895981175048344272936) (lf 516139) (lf 516139)) (node (lf 778315) (lf 9298167925027583557696) (lf 778315) (lf 778315)) (node (lf 136905775440055) (lf 9076734909961325903884) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413531813) (lf 1008906383028650038) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028284) (lf 864785692092792876) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1135024762163740756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114800353) (lf 129752439291926) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1044942878038360132) (lf 1543577607)) (node (lf 1062952877763674276) (lf 139648916504660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 9150593962542034059310) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1130537658029604902) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3277173) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424645268) (lf 7896026205547059920926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771729391762) (lf 9371864823832450269238) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 12349145096) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851410) (lf 819749701120606252) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 900812290088566824) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 963880277192114248) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 12349194254) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30239724199943) (lf 1008911880586788928) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663171) (lf 963864884029276204) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 8560226106682844512324) (lf 11208417415)) (node (lf 96218744414351) (lf 1144037461594194016) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 8265006135112823734324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429613) (lf 16846274670) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155209) (lf 3383707) (lf 1155209) (lf 1155209)) (node (lf 101717107859607) (lf 900806792530427934) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 9371954895824997842998) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434528969722038816768052) (lf 7674728314962298044424) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 156136825651220) (lf 1135014320024813612) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559213) (lf 8265105207707556298792) (lf 12953559213) (lf 12953559213)) (node (lf 138553499295948) (lf 1135019264605536332) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056315) (lf 7305649324896429572116) (lf 2056315) (lf 2056315))) (node (node (lf 8486285992611741450374) (lf 109962102210632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 698140415009931276) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 9076680879959936892964) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3408153) (lf 108862791794726) (lf 548869)) (node (lf 57727112241189) (lf 1117002671837872200) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 7896017207143898185774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 16845471756) (lf 1892455) (lf 1892455))) (node (node (lf 4899282953) (lf 3260743) (lf 9076734941847163109446) (lf 4899282953)) (node (lf 855780147877691534) (lf 1144050655733727352) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 900818886755680308) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 138004280049768) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 918821190637289502) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 900825484228100160) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028021) (lf 8560181037701221892104) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1288081174635470870) (lf 900815587817930787) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1135012671898681516) (lf 9298275998224501112872) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338079) (lf 1135019264605585484) (lf 6510338079) (lf 6510338079)) (node (lf 2089211) (lf 12349243412) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3309861) (lf 16510287990) (lf 1335443)) (node (lf 1044936279962468516) (lf 13086916686) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436416071) (lf 9371810776238875213870) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 882790749048438804) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3359067) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 7895981169550786134046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 52232238784527) (lf 963869282075836468) (lf 52232238784527) (lf 52232238784527)) (node (lf 69826438324303) (lf 1130531063107223622) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 434197) (lf 86867056287774) (lf 434197) (lf 434197)) (node (lf 106115288703145) (lf 8265105202209998159902) (lf 106115288703145) (lf 106115288703145)) (node (lf 8120967253) (lf 1144019866924728384) (lf 8120967253) (lf 8120967253)) (node (lf 69826975031351) (lf 7305649320498383061004) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 1008913530995081268) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 7527091331768779194412) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 1117010363385823310) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544902398014) (lf 828752501456273430) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 134154378182736) (lf 11074084997)) (node (lf 24741897609229) (lf 117660831105108) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 1135002771931119662) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 16845668388) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 918828891447050372) (lf 3211625) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 7527082316872943042590) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502292552) (lf 7896071254737473241142) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1657385143260479568) (lf 1130538762775740532) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47832447049751) (lf 864783498371137576) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 9150368779262130241576) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 918844280381472840) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 7674521152677973508110) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 7527172396562072010796) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 1135043453861691476) (lf 1876131) (lf 1876131)) (node (lf 16980385985) (lf 1062950677196406806) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 1044949475108126800) (lf 4764852231)) (node (lf 1433647) (lf 1117010363385823267) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 7084369478396991160372) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 16845930564) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480967) (lf 3449251) (lf 10671480967) (lf 10671480967)) (node (lf 65424633159703) (lf 7379562407478526738462) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704818709) (lf 1144014369366589494) (lf 5704818709) (lf 5704818709)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 188437) (lf 918841537910636588) (lf 188437) (lf 188437)) (node (lf 4362575925) (lf 9371846801737359360040) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 8265105225299742343240) (lf 8389402717) (lf 8389402717)) (node (lf 16712130805) (lf 8707745986390446866446) (lf 16712130805) (lf 16712130805))) (node (node (lf 88859811120685952352403462) (lf 1135012670153392192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 963864884029325356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 882790748243132424) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 114360215797796) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 130853024677926) (lf 77978150488493595035746308)) (node (lf 1333122667058069512) (lf 112155823800355) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 118210990497927) (lf 819750794927980590) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1107970729880502284) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111943) (lf 3490125) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176664227982) (lf 6420223629252828135454) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 9371846808334429126708) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 891820488761327684) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 756694358199435294) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9298077834343338311710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 9371846814931498893376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618513076) (lf 6051171644292049518604) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819095703) (lf 1008913530592428078) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 8264925065921484406828) (lf 4362592287) (lf 4362592287)) (node (lf 8523604047) (lf 9150593979034708475980) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050675347516) (lf 127553281785876) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 872488965) (lf 3227943) (lf 129755526299716) (lf 872488965)) (node (lf 1400875) (lf 123151745400899) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 8265042160611307880494) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 1130533258775068692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3318163) (lf 5167489035) (lf 5167489035)) (node (lf 64324987297813) (lf 9371720695450234617886) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465414) (lf 8265105214304626065460) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 1044949473161969744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704687637) (lf 1008913529518686238) (lf 5704687637) (lf 5704687637)) (node (lf 1116998273120780468) (lf 9150593953745941037086) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 794697) (lf 1135012667535818816) (lf 794697) (lf 794697)) (node (lf 140204444672243) (lf 12349177868) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1351717) (lf 1144013269854871604) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 8264961094718503436332) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 1135030259721961550) (lf 942181) (lf 942181)) (node (lf 17114783967) (lf 8781388851895389683734) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 134155988795496) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 136350381572180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 1116988373153251374) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 891802894427799588) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863536651) (lf 3375473) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702859460773) (lf 8264952079822667284510) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 900819986669961270) (lf 15101206729) (lf 15101206729)) (node (lf 202317388120144) (lf 828743704423596040) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 118209782145171) (lf 1008898681950502947) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 8264961092519480180776) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 9298077857433082495048) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 7231862345302922264590) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8412526040113757855906) (lf 900827140743299136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1597507) (lf 9371846803936382615596) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 9298167937122211463254) (lf 1892515) (lf 1892515)) (node (lf 1144052860462039232) (lf 8781532967083465801750) (lf 1144052860462039232) (lf 1144052860462039232)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 1099009163311087726) (lf 9597689991)) (node (lf 61026049777679) (lf 1144031966183538774) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 819754093865517108) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 13959651408) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 3391869) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512780695877238806) (lf 7896071241543333707806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 1135007169977679926) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 882806691161735176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302683) (lf 107213927120940) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1008898681950814248) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 9371954905720602493000) (lf 761941) (lf 761941)) (node (lf 16712130745) (lf 82473304375316) (lf 16712130745) (lf 16712130745))) (node (node (lf 100616656707719) (lf 1144019866924638272) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907571875973) (lf 1144008871808499756) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 936833943771676680) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 134151425392676) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 9076734924254977064998) (lf 1335429)) (node (lf 101716168335497) (lf 1008918477656555596) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035937878814244998) (lf 9371765740242601426990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 10403037198) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812293645844612) (lf 3211601) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717969971) (lf 8264898036627138740254) (lf 7717969971) (lf 7717969971)) (node (lf 8117504253868195217548) (lf 9298077846437966217268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413527748780) (lf 1044942876092203076) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 819744752982736926) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1008893184392675358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 9150503900445091135552) (lf 6510272597) (lf 6510272597)) (node (lf 1135043461982748852) (lf 7231790286609372577804) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1843359) (lf 819754099167117364) (lf 1843359) (lf 1843359)) (node (lf 8523341879) (lf 7084360466799689891884) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 9372062994310682837068) (lf 17114603743) (lf 17114603743)) (node (lf 16980549869) (lf 135249863294996) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 127556637229126) (lf 1409392645)) (node (lf 11745468587) (lf 136352529055822) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 918829987132964910) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 10403102742) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363716799950764670996) (lf 783713202218582046) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5436465229) (lf 9298167918430513791028) (lf 5436465229) (lf 5436465229)) (node (lf 131407344877742) (lf 1130534363923857512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 98966046916740) (lf 1134993975838007326) (lf 98966046916740) (lf 98966046916740)) (node (lf 516157) (lf 9372062969021915398174) (lf 516157) (lf 516157)) (node (lf 778333) (lf 9298122889031309770816) (lf 778333) (lf 778333)) (node (lf 140204444672215) (lf 7674728317161321299980) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88255274378863047984037892) (lf 100066497560630) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 7379562415175108132908) (lf 175926223028284) (lf 175926223028284)) (node (lf 876611) (lf 1144052852273938510) (lf 876611) (lf 876611)) (node (lf 17114833145) (lf 108861718052886) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 135255903092846) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 138546787287107) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 9150548926545760272430) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 891803996086911014) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 3178869) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 7084369466302363254814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 8265060179407863906358) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 7674521149379438624776) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782145159) (lf 1144006675268616232) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 8265006128515753967656) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1008916274136858696) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 91268994875406) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1368103) (lf 105564055699520) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 9150503889449974857772) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 9372081014206750490710) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 9076734915458884042774) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 1135030262339436640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 864790089736650804) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 15838961772) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171593) (lf 3506557) (lf 1171593) (lf 1171593)) (node (lf 105015777091751) (lf 9371810767442782191646) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839052823) (lf 9298122883533751631926) (lf 5839052823) (lf 5839052823)) (node (lf 68727329300533) (lf 1062950676256882696) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6241296397) (lf 1008900880973979692) (lf 6241296397) (lf 6241296397)) (node (lf 8389107757) (lf 1116985074618368040) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 963882476215320652) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 90169885884436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005875298439) (lf 109956397858883) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 9371909854331165917228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1130538755527983112) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 1044936279626416164) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 15570763880) (lf 1335431)) (node (lf 128105521160357) (lf 1135019269370642508) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453701) (lf 864786791604420654) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 16845537300) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 7084324430306089467934) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 1008905279020580916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 1130537660042870852) (lf 7449927727) (lf 7449927727))) (node (node (lf 172051) (lf 918841536971112478) (lf 172051) (lf 172051)) (node (lf 136901614297269) (lf 1008893184392724510) (lf 136901614297269) (lf 136901614297269)) (node (lf 794711) (lf 963875879145553984) (lf 794711) (lf 794711)) (node (lf 66528440148023) (lf 6125057699778824273932) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 303139) (lf 963869287243235380) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 136347495596110) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 1071957876316946452) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 135253218738246) (lf 4630683653)) (node (lf 15772016811) (lf 139651063988302) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 95663149400110) (lf 7047094345) (lf 7047094345)) (node (lf 128108608430249) (lf 891797948437413910) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11610988677) (lf 3195235) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573477) (lf 9297942726354516951070) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 7379562420672666271798) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976937) (lf 1130534364192292972) (lf 7449976937) (lf 7449976937))) (node (node (lf 3691241495) (lf 1144021518340046878) (lf 3691241495) (lf 3691241495)) (node (lf 1007679) (lf 8264916056523206393896) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 9371954901322555981888) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 828743704826249230) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 95119098552453) (lf 1008906378532118582) (lf 95119098552453) (lf 95119098552453)) (node (lf 21475369022) (lf 7896071249239915102252) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 1144031961552699476) (lf 1892581) (lf 1892581)) (node (lf 17114800321) (lf 130851950936086) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 1062957276547874884) (lf 2617319431)) (node (lf 1062944631225090188) (lf 139646433132611) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044945627757707400) (lf 9298167915131978907694) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1507483) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105864873598986) (lf 3309941) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 7852433491) (lf 100061195911222) (lf 7852433491) (lf 7852433491)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 864785697394393132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 7896107275837910876200) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1008916274136907848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147509) (lf 114358739402766) (lf 8121147509) (lf 8121147509))) (node (node (lf 56628540203047) (lf 1008911876090257472) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 1008900880974069804) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1130484879457419272) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 8560036937906308562980) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 8781587035567761784900) (lf 13355901063)) (node (lf 131403384971431) (lf 1144037459110920259) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 9150449850652492824628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 16375832692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14026907785) (lf 3408255) (lf 14026907785) (lf 14026907785)) (node (lf 135802102669479) (lf 8265042151815214858270) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 9298276005921082507318) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 8560172030501967134728) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 156136825651212) (lf 1144008874291871788) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980123837) (lf 9371909852132142661672) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1144026463994495052) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 9002749779680795328532) (lf 1024123) (lf 1024123))) (node (node (lf 8486322021408760414342) (lf 109964249694280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 9298276000423524368428) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 738675560435449868) (lf 16443547845) (lf 16443547845)) (node (lf 3162383) (lf 8560181053094384680996) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 114360350015526) (lf 90119)) (node (lf 57727112241161) (lf 1135017070347386952) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 101165472776204) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152082650513412) (lf 3293511) (lf 8707908146763358076998) (lf 9740205152082650513412)) (node (lf 1071961176664260774) (lf 1144052854756982908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 900818887158333492) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 134152767889524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 13086867491) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 918821191039942686) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 8265042170506912530496) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205941) (lf 8707754990291166740488) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1288081174635470862) (lf 107214061289518) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 1144026463994544204) (lf 6376054863) (lf 6376054863)) (node (lf 2056435) (lf 107762072190996) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3326245) (lf 108864805060676) (lf 1597587)) (node (lf 1044928033423917192) (lf 117658683621454) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874311) (lf 7527172397661583638574) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1130511268542185492) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 61028331806735) (lf 1008905279020630068) (lf 61028331806735) (lf 61028331806735)) (node (lf 61030076637231) (lf 1130533262130511942) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 696341) (lf 107212987596830) (lf 696341) (lf 696341)) (node (lf 136902151184565) (lf 9150548917749667250206) (lf 136902151184565) (lf 136902151184565)) (node (lf 794709) (lf 963875879145603136) (lf 794709) (lf 794709)) (node (lf 113039213253971786519461942) (lf 9002749775282748817420) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1368227) (lf 1116991674574110772) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 819749695416352812) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 1135024762163740750) (lf 1843421) (lf 1843421)) (node (lf 14093884496544365527102) (lf 7231862349700968775702) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 135253889826896) (lf 13221568645)) (node (lf 59926403964941) (lf 123156241842260) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 1144009971320078382) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 101166076878884) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 810734799580200990) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 8265006136212335362102) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317522370664) (lf 76974940848136) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 84023517546408279781031942) (lf 918826693899681832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548459) (lf 9371729708147047514152) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 918844280784126024) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 6125057700878335901710) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905692565637) (lf 1144014369366499382) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559225) (lf 900814488709169196) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 1144050653250650196) (lf 1925351) (lf 1925351)) (node (lf 16711950529) (lf 1071957876451164182) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 1062963873617641552) (lf 2617434119)) (node (lf 25841409253391) (lf 1117010366271782998) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 7379517383576880857140) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 13288824902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 11437260579116744491030) (lf 7527136360068471586846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7852433429) (lf 963870381587464246) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867123) (lf 130851011411976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 188425) (lf 94568939372588) (lf 188425) (lf 188425)) (node (lf 4362575917) (lf 918826688598081576) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 9150548940839411433544) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 7674737325460087685134) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059377319) (lf 1135012667535679552) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 1008900880974118956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1130511267736879112) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 127554355527716) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 134151559610406) (lf 1106053)) (node (lf 101716168335525) (lf 112161125466188) (lf 101716168335525) (lf 101716168335525)) (node (lf 127007083520135) (lf 819750795330633774) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986864231) (lf 698140415144149006) (lf 7986864231) (lf 7986864231))) (node (node (lf 11342520453) (lf 3359055) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 7084306415907579953182) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 918833285265195060) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598572) (lf 1130512371275055172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9371864810638310735902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 918839882334961728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135043461982863540) (lf 7674485122781442850828) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12819095695) (lf 1116988376039227438) (lf 12819095695) (lf 12819095695)) (node (lf 8523358271) (lf 9297942734051098345516) (lf 8523358271) (lf 8523358271)) (node (lf 6375989279) (lf 9298167931624653324364) (lf 6375989279) (lf 6375989279)) (node (lf 14020088513050675216444) (lf 129752305074196) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 130855037943876) (lf 1409359877)) (node (lf 3154485291) (lf 123158389325902) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9298059828740921819182) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1130534358286712852) (lf 1908841) (lf 1908841))) (node (node (lf 3020005381) (lf 3375457) (lf 3020005381) (lf 3020005381)) (node (lf 11363464594523139899412) (lf 7379481342685233922078) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 100949364644900102929465358) (lf 9150548929844295155764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452463) (lf 1071971070926241872) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 98966046916740) (lf 1116982328389730334) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116994424628740264) (lf 9298167906335885885470) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 991329) (lf 1144019866924777536) (lf 991329) (lf 991329)) (node (lf 136905775538391) (lf 108861046964236) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 29140078370853) (lf 1144021519816441908) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 9150404810258172526636) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 1144037459110920270) (lf 827459) (lf 827459)) (node (lf 17114718431) (lf 91269531746326) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 130857722298476) (lf 11074183301)) (node (lf 95119232770189) (lf 136347495596099) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1135002771931168814) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129196200) (lf 11141341222) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 25840603750407) (lf 3408241) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 9150395795362336374814) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 8265042165009354391606) (lf 123159329734856) (lf 123159329734856)) (node (lf 1990771) (lf 7674512142180183867400) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 1008898686447255592) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 864783492666884136) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 9371864833728054919240) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 7305649321597894688782) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412490009117514285188) (lf 105564055650368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 918828887218683948) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9371954913417183887446) (lf 1990891) (lf 1990891)) (node (lf 139654889996480) (lf 7674737329858134196246) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 1108016362565845102) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 1117015863829921888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 16846028880) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 783713206178758790) (lf 3416479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437512784544503480342) (lf 8265006123018195828766) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839151175) (lf 1144014369366638646) (lf 5839151175) (lf 5839151175)) (node (lf 68727597867061) (lf 891813890416492552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269907) (lf 963864889196724268) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 1116985074618318888) (lf 499765) (lf 499765)) (node (lf 8389369933) (lf 9372062992111659581512) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456441) (lf 828744804740546580) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005875314855) (lf 918844288233209928) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311429) (lf 8265105209906579554348) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 1044920334828765192) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 135250937036836) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 13154844740) (lf 1597573)) (node (lf 128105521160359) (lf 1008918473160097859) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 7379562416274619760686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 16845488142) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 9150341752166807830558) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 9371864822732938641460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 1130531062973005892) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 864780749256523806) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1116979577060179998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885333) (lf 9298077853035035983936) (lf 8120885333) (lf 8120885333)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 1843393) (lf 864790095440904244) (lf 1843393) (lf 1843393)) (node (lf 4228243487) (lf 7527082324569524437036) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 9372081008709192351820) (lf 17114587351) (lf 17114587351)) (node (lf 16980549821) (lf 882806691967041556) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 129755660517446) (lf 2483134469)) (node (lf 11611234443) (lf 138549404860494) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 8265060175009817395246) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 16845553686) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11610988683) (lf 3514795) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740197) (lf 7895990176750040891422) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412361) (lf 9371954894725486215220) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017663150) (lf 1130537662458789992) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12080816260) (lf 1135014319085289502) (lf 12080816260) (lf 12080816260)) (node (lf 499763) (lf 9372080983420424912926) (lf 499763) (lf 499763)) (node (lf 761931) (lf 9371909865326282195008) (lf 761931) (lf 761931)) (node (lf 140204444672183) (lf 7674737324360576057356) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88255274414891845003001860) (lf 100061195821110) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 7527136367765052981292) (lf 175926223028284) (lf 175926223028284)) (node (lf 942147) (lf 1008923970718318676) (lf 942147) (lf 942147)) (node (lf 17114833121) (lf 114359276273686) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1105927) (lf 3506487) (lf 891820490707484740) (lf 1105927)) (node (lf 130303739076749) (lf 138551552344148) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 9298122879135705120814) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960491) (lf 1044926383417786406) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961448981879698046982) (lf 3195253) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 7379517371482252951582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 9150503894947532996662) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 90169080578056) (lf 7986896979) (lf 7986896979))) (node (node (lf 819742003734659206) (lf 783720896249823267) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 9150449844055423057960) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1135017065582280776) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 7674593210272011567118) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724216359) (lf 105558753960000) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 9298077842039919706156) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 9298276029010826690656) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 91270471270436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 8707755023276515573828) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1135030259721961539) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 864790090139303988) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 16846258284) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026924169) (lf 3539325) (lf 14026924169) (lf 14026924169)) (node (lf 105015777091735) (lf 7527172388865490616350) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986667543) (lf 9150593966940080570422) (lf 7986667543) (lf 7986667543)) (node (lf 68727329169461) (lf 1071957875511640072) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156134677839884) (lf 1008913530458210348) (lf 156134677839884) (lf 156134677839884)) (node (lf 1024061) (lf 1134999473396285480) (lf 1024061) (lf 1024061)) (node (lf 16980386013) (lf 1008918473160114252) (lf 16980386013) (lf 16980386013)) (node (lf 16712016057) (lf 828752501322055700) (lf 16712016057) (lf 16712016057))) (node (node (lf 6715398561535624495238) (lf 109964249645128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026930679425286276) (lf 9150593961442522431532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 698136016963354636) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 15839199340) (lf 1597575)) (node (lf 128104447385737) (lf 1144026468625399884) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899528773) (lf 7896071250339426730030) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 101165472841748) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 7379472335485979164702) (lf 12282388627) (lf 12282388627)) (node (lf 44535523139599) (lf 1116991671688085556) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 936857584546742342) (lf 8523735119) (lf 8523735119))) (node (node (lf 5704425491) (lf 107212987547678) (lf 5704425491) (lf 5704425491)) (node (lf 106115288719529) (lf 1116979577060229150) (lf 106115288719529) (lf 106115288719529)) (node (lf 712777) (lf 1008911876090347584) (lf 712777) (lf 712777)) (node (lf 69826975260759) (lf 90169349013516) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 1008905279020367907) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 9150395803058917769260) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 138546787287118) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 1098979474081218580) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 127557308317776) (lf 4630814725)) (node (lf 15771984011) (lf 117653516222499) (lf 15771984011) (lf 15771984011)) (node (lf 5436416009) (lf 963865983540903982) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 1044920335768289302) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13758472325) (lf 3260771) (lf 13758472325) (lf 13758472325)) (node (lf 103916265447589) (lf 9371729702649489375262) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 7527136373262611120182) (lf 5436448841) (lf 5436448841)) (node (lf 7449976913) (lf 1130537662727225452) (lf 7449976913) (lf 7449976913))) (node (node (lf 5838725143) (lf 774711505823563816) (lf 5838725143) (lf 5838725143)) (node (lf 417835) (lf 7084333443002902364200) (lf 417835) (lf 417835)) (node (lf 12765696389844770111562) (lf 9298276011418640646208) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 8707529813608332689422) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517145063557) (lf 1008913531129298998) (lf 99517145063557) (lf 99517145063557)) (node (lf 21475369020) (lf 8265006130714777223212) (lf 21475369020) (lf 21475369020)) (node (lf 1925349) (lf 1117015860944044116) (lf 1925349) (lf 1925349)) (node (lf 17114603713) (lf 135249997512726) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 936857586492899398) (lf 4764803079)) (node (lf 1062952877763674252) (lf 139651063988308) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044949476249747592) (lf 9371954891426951331886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 1507451) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105864873598982) (lf 3252619) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 30239992635415) (lf 9150404802561591132190) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933397) (lf 1008906378532208694) (lf 5704933397) (lf 5704933397)) (node (lf 16577880243) (lf 108860778528776) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386419851398) (lf 900814488306286627) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056347) (lf 8265042157312772997160) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1117002666804412488) (lf 1810525) (lf 1810525)) (node (lf 8121147497) (lf 127552879132686) (lf 8121147497) (lf 8121147497))) (node (node (lf 56628003266567) (lf 1008913531800387648) (lf 56628003266567) (lf 56628003266567)) (node (lf 1613893) (lf 1116987273641574444) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 10402988040) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 12349374500) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 9002947964452679057476) (lf 13356032135)) (node (lf 105015105872015) (lf 1144037463741677664) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 9298023803242437673012) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 16846323828) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1712269) (lf 3441023) (lf 1712269) (lf 1712269)) (node (lf 135802102669463) (lf 9150485867354883948574) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 9372062982216054931510) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 8707745983091911983112) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302559) (lf 810743601377476654) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 9150593959243499175976) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 963882476215369804) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 9076536755975767752724) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707295297670) (lf 1008916274136809507) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151012359) (lf 9372080991117006307372) (lf 56630151012359) (lf 56630151012359)) (node (lf 16443547813) (lf 1130493675819008012) (lf 16443547813) (lf 16443547813)) (node (lf 3211535) (lf 9002902910864219226148) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155659) (lf 3375389) (lf 127554489745446) (lf 155659)) (node (lf 57727112224777) (lf 1144024269602144328) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821735768159698950) (lf 9371756733043346669614) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986815079) (lf 891797947766325260) (lf 7986815079) (lf 7986815079))) (node (node (lf 11342520455) (lf 3342663) (lf 9076843033735778336848) (lf 11342520455)) (node (lf 1071952929991475342) (lf 1144052852273938499) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960662733) (lf 8265042163909842763828) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 138005085356148) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3422724115) (lf 13086916643) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 8265060166213724373022) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 9150485886046581620800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461493) (lf 8560226073697495678984) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777367054) (lf 1008901984982138926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592311) (lf 783720898397323308) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 9150548943038434689100) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 108861583835156) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 114362363281476) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 117660831105102) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453641) (lf 900815588220796974) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 936833944576983060) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 9150359766565317345310) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028197556239) (lf 1135006070466052148) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 1071965573368102982) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5704425477) (lf 963859941058854942) (lf 5704425477) (lf 5704425477)) (node (lf 136901614280873) (lf 9298122870339612098590) (lf 136901614280873) (lf 136901614280873)) (node (lf 696393) (lf 1008911876090396736) (lf 696393) (lf 696393)) (node (lf 113038991888536552793096246) (lf 9076536751577721241612) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1400995) (lf 1135006073083625524) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 819749695819005996) (lf 17114325175) (lf 17114325175)) (node (lf 1843409) (lf 1144031961552699470) (lf 1843409) (lf 1843409)) (node (lf 115457101795695841518534718) (lf 7305649325995941199894) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 129757942218856) (lf 10000375941)) (node (lf 59926403915789) (lf 123151745450051) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 963865983540953134) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425576) (lf 138001058660388) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 25840603750411) (lf 3457387) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025301) (lf 810734799982854174) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 9150449851752004452406) (lf 14027432137) (lf 14027432137)) (node (lf 202317522370640) (lf 7674476113383164837896) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 100615985488019) (lf 92369916117032) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 810740297540993064) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 8265060189303468556360) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 90169483231246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229436549) (lf 1144021519950659638) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581245) (lf 8265042159511796252716) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 1144052852273938516) (lf 1990887) (lf 1990887)) (node (lf 139654890193120) (lf 1107986673470193686) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 1099005864776204392) (lf 4764917767)) (node (lf 61026049810471) (lf 1135024764781297750) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 7527091336166825705524) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 16845946950) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 3219847) (lf 11745353871) (lf 11745353871)) (node (lf 11437512784544503578662) (lf 864777995108745246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 64327135043605) (lf 1008906378532257846) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 134149546344456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 172041) (lf 107213927071788) (lf 172041) (lf 172041)) (node (lf 532541) (lf 8265060171711282511912) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 9150593976835685220424) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554745) (lf 8560226076996030562318) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 96218610196615) (lf 1135014321366990912) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 1116987273641623596) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 891797947497889800) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 129753378816036) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 135251071254566) (lf 1138821)) (node (lf 92919941079177) (lf 112163272949836) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789314) (lf 8264961095818015064110) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 738675560569667598) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004101) (lf 3457359) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 7379454321087469649950) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 936856485035114564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 878297595452440606) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 86867056377886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 918839882737614912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117027414004498612) (lf 6051198665889813790732) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 8191210140077751713934) (lf 1135014320159031342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 9371729710346070769708) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 9371954907919625748556) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050138345532) (lf 130851816718356) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 134153572876356) (lf 2483101701)) (node (lf 3154468875) (lf 136350381572174) (lf 3154468875) (lf 3154468875)) (node (lf 5436416069) (lf 9371846805035894243374) (lf 5436416069) (lf 5436416069)) (node (lf 8121032777) (lf 1130538756333289492) (lf 8121032777) (lf 8121032777))) (node (node (lf 5167489029) (lf 3408225) (lf 5167489029) (lf 5167489029)) (node (lf 11363716799950764785700) (lf 7527055295275178770462) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1712209) (lf 9298122882434240004148) (lf 1712209) (lf 1712209)) (node (lf 139654017663206) (lf 1130534362313244752) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10000416900) (lf 1116979577060089886) (lf 10000416900) (lf 10000416900)) (node (lf 1116998273120780456) (lf 9371954882630858309662) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 991305) (lf 8265105220901695832128) (lf 991305) (lf 991305)) (node (lf 136905775538359) (lf 114358605185036) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 24741763391493) (lf 864791194952532022) (lf 24741763391493) (lf 24741763391493)) (node (lf 9371810785588483047582) (lf 9297978762848117375020) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942183) (lf 1135043453861691470) (lf 942183) (lf 942183)) (node (lf 17114718399) (lf 12349259798) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 135255768875116) (lf 13221666949)) (node (lf 130303739125925) (lf 136352529055828) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1144009971320127534) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020815994978472) (lf 16845684774) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 43432789794823) (lf 3457393) (lf 43432789794823) (lf 43432789794823)) (node (lf 6936804533563976614036) (lf 9297969747952281223198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 9371846809433940754486) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 82472499068936) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 1008913530189774888) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 864783493069537320) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 109956800561224) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 8560027918612425900046) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8412526037914533249156) (lf 105558351306816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 918828887621337132) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 9298276023513268551766) (lf 1925315) (lf 1925315)) (node (lf 139654621561024) (lf 8781587010278994346006) (lf 139654621561024) (lf 139654621561024)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1108019661100728436) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 1117015860944044099) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710733) (lf 9297978767246163886132) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501029) (lf 15570526312) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722761) (lf 3441021) (lf 9597722761) (lf 9597722761)) (node (lf 101717107957927) (lf 9150449838557864919070) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667603) (lf 8265105215404137693238) (lf 7986667603) (lf 7986667603)) (node (lf 66528305913909) (lf 936849886690279432) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269899) (lf 1008900880973791267) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 963862685006069800) (lf 8389107765) (lf 8389107765)) (node (lf 761933) (lf 9372081006510169096264) (lf 761933) (lf 761933)) (node (lf 16712114409) (lf 7674521155976508391444) (lf 16712114409) (lf 16712114409))) (node (node (lf 100617059360903) (lf 109956397858851) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649893058) (lf 9150548925446248644652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 1130531058946473992) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 882806693040783396) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 13289062470) (lf 1138823)) (node (lf 128104447402121) (lf 1008918479804039244) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575395639430) (lf 7527136368864564609070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 891797947900542990) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3293523) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 9371702681051725103134) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 98961684283444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 1130533261996294212) (lf 8523735147) (lf 8523735147))) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 1144001175227056158) (lf 106115288719541) (lf 106115288719541)) (node (lf 712789) (lf 9371864829330008408128) (lf 712789) (lf 712789)) (node (lf 69827109511255) (lf 6051207673089068548108) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15033958558) (lf 98966985932852) (lf 15033958558) (lf 15033958558)) (node (lf 8523341871) (lf 810742496161595436) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 117653516222542) (lf 14967038111) (lf 14967038111)) (node (lf 16980484317) (lf 936849887495585812) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 130855172161606) (lf 4630618117)) (node (lf 15772000427) (lf 138551552344142) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 9150503890549486485550) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 101165472858134) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758472331) (lf 3539297) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465225) (lf 9298276004821570879540) (lf 5436465225) (lf 5436465225)) (node (lf 139654017630382) (lf 1108013062084804712) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 6420241649148895789096) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 9150593972437638709312) (lf 1007709) (lf 1007709)) (node (lf 136905775440087) (lf 9002947933666353479692) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274414894044026257412) (lf 963870386754863158) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 864785691690139692) (lf 175926223028284) (lf 175926223028284)) (node (lf 548899) (lf 1117010363385823316) (lf 548899) (lf 548899)) (node (lf 17114833089) (lf 127553416003606) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 936856486981271620) (lf 1006706695)) (node (lf 846771849111306380) (lf 139646433132579) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 936859236700815496) (lf 9371909855430677545006) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 109412288176133265261412394) (lf 1130531060959739942) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9961593097067773902854) (lf 3228021) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002857884217955877012) (lf 7527091324072197799966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 9298077847537477845046) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 91268592222216) (lf 16577896691) (lf 16577896691))) (node (node (lf 963857191810515078) (lf 810742501865848876) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 9371810772940340330536) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1144024264971239496) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 8781397854696597929998) (lf 2039929) (lf 2039929))) (node (node (lf 56628003282983) (lf 107215269298240) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630403) (lf 94563637772332) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 9372063005305799114848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 7231871364596804927524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 8781541999571487998020) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 1135030264486920288) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 7896071253637961613364) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 15973179502) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1712271) (lf 3359103) (lf 1712271) (lf 1712271)) (node (lf 135802505339063) (lf 900806792127774750) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426781003847) (lf 9298167919530025418806) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187077582389332) (lf 7305793433487435923464) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 156136825323532) (lf 1116987276527599660) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559221) (lf 1144006672785244200) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 1117004865827618892) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 7231862348601457147924) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8486322024707362447522) (lf 109956800512035) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026932878448541828) (lf 9298167914032467279916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 698139315498287116) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 8560172045895129923620) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 15973417070) (lf 1204363)) (node (lf 128105521160329) (lf 10939433038) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 8265006131814288850990) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 101165002874900) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3211609) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 7527046288075924013086) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806791) (lf 1135006070466002996) (lf 61028331806791) (lf 61028331806791)) (node (lf 8523735087) (lf 1130517868967493702) (lf 8523735087) (lf 8523735087))) (node (node (lf 3556941843) (lf 86867056025630) (lf 3556941843) (lf 3556941843)) (node (lf 136902151184567) (lf 1134993975838146590) (lf 136902151184567) (lf 136902151184567)) (node (lf 991319) (lf 1116998268757852224) (lf 991319) (lf 991319)) (node (lf 69826975260727) (lf 828752500785184780) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 1008905283517022260) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 139646433132622) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544902529118) (lf 8707754996888236507156) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 129756331606096) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 117658683621460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 1008901980485697582) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 1071941933532561430) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13758734477) (lf 3309923) (lf 13758734477) (lf 13758734477)) (node (lf 103916265447573) (lf 7084360459103108497438) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 864791189248278582) (lf 6510223437) (lf 6510223437)) (node (lf 7449944145) (lf 1130537662861443182) (lf 7449944145) (lf 7449944145))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751533025017898) (lf 783718699776720936) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827037) (lf 9372062987713613070400) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 6051207674188580175886) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229469349) (lf 1116992774085738550) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575609) (lf 9150449846254446313516) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 1135030259721961556) (lf 1990885) (lf 1990885)) (node (lf 16980582625) (lf 891813891356016662) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 1044943977549987910) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 9372062977818008420398) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 2056376) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480971) (lf 3277175) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 9297978755151535980574) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 1116992771199713334) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 114358336749576) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551422750854) (lf 900827139401121836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 9150485872852442087464) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1135017065582329928) (lf 6510321749) (lf 6510321749)) (node (lf 8121131113) (lf 130851414065166) (lf 8121131113) (lf 8121131113))) (node (node (lf 88859811084653856798556166) (lf 1116998271643877440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 1135001672419491884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 16845438984) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 107763145932836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 9076734940747651481668) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 1135043456478969976) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 9371810779537410097204) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 16510050422) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1712265) (lf 3473791) (lf 1712265) (lf 1712265)) (node (lf 100617327796375) (lf 9298059819944828796958) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 7527172407557188288576) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 8781532959386884407304) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1288063580368977934) (lf 819750800632234030) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 16980091061) (lf 9298167911833444024360) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 1008918473160163404) (lf 6510338127) (lf 6510338127)) (node (lf 1007723) (lf 91269397528596) (lf 1007723) (lf 1007723))) (node (node (lf 1384489) (lf 1008916278633300040) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 810743595673223214) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369543845) (lf 747682759690207244) (lf 15369543845) (lf 15369543845)) (node (lf 3244303) (lf 12349390886) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p33003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18540f051538c3a454a8fbc6170d6547d61e7819d0c2a078420282db09d61d428f9c88523c6077a8f8c10302b547be0239168a3db0f3c30984f1080947ae3678726a3d3003400c812ea3cf441443f51e5801a00641638132a3c722ac41651e18a9612428efc61f0f52468c2e686b8a3bb45cc46051db8d1a47662e68708a3af0f342f384e107c5460e3cc835e8a1f0f5c22391828a1b14342a4850ea24b01f489251d58dae17ec2eb51d389c60f8a436c3d510d901961718064a3a3184c27d8404a39f22ac3f8431380da024a188c31106960c4a8e6c5ef0ee6192a032c19d00c9472e3ce82630d6920ae41587ff91ba1ffa8e4c011001a05528e3c00d02ad0196305806503c1471636b87670ea1103e1eb840e9003232440042d980ee104a16ac2d906860b52881d0a103052e7e03e91028e2711342f8864482bb057463e8373172505761b4836306ca2e7a0acc15d00320562386c1a300920722349c7130b7e1c32348c6930b7a1a428e1c4c50ae6126a8e0c8f1107b234441e51bf8c1218d28dec22d04e546ee2ff81d0a3730e8c18551b78216055a8dac5bb236716f435850b184e61df485851b18bee43b20d9c19b006a091c0d951af821604ca3a9c6d70e1d1d3e3a785c70ea546b681f90410d7640f28bdc33f22f623a20fec62703f946ae1ce9116a353410c3af903ca34f0f542b983f690bf240c19f886f10bd469617488fd10a7238c42951a38c3e1ea43a651a18e9a1d2c184850891ab21fc47388d4a2b7456c80d519f834e08d4013518780ba461a8cec01b0bad466e30a8403879e100a837c75f20dd46661e780690809236646488d8a32f0a5c1af5195868e0d6412b5193809e04ba8c8c1a50c46175a8c7c8270fd94636109862300de07e28c5c8e70fdd462641388c0912345cc4485187879e100c43ec08510fa23943f6518584660a0a44dc8e31135460e02283f4a303175c3c286db0ab545fe30b8646a2fb0cfc431917b91f2215a8bcc19b21f606da8bbc389076d45d61b383b687c30f341f04f13806a00f478943ff879e0ffa8b9c8e510f945c62a38559092545be0cd81b28f171dec3c546d98f0a1b628b6c3cd0bba10c41f046d98db2156a8b5c5dd086a18d28b4c10b025d459e1c8813b030545961ca80d30309451e1c49146a2c70dcc33d878ea2c316741dc90ad916622d443541358ada19c485641318262004409a47d98346010c2fe82c50432073a3ebc00b0fb21f5a20bc07b082d457e2ce87a522bb427c456480591c6201220bc3d70a0a189420b515b8eba408a8acc3ab0f61455e2f883eea2ab17cc1088648a2a7069417c821503f545462ef81b2a29f1e541af514d8bde191a8a5c29f06bd452614b830ca28f0da41dc514586fe0e040e851438216056a3d8c7830f6145061ea81a300a2009a46dc23304ad1f7e3ef88daa27f17fc02883f2a27b22ac43c481f91ce207a89dc2a5065544e622490fd8c3644da412c10d06bd1f8e3f18824814b05bc05248a191922282409d0fd102510461eb8410a26f0f5c20951358c4218a41425131834a44c2892c3d7224944ce0dd8026a26307ec30e862908b544be2c1858d17b5446e88d8812a25b1a5414450b38fca20623f5c7eb1025223e859888ea2571964357512987923eba893c78303fa188c31387b0a24b18a420951238c4e07ea890c1a503f9447e0888154a23b042c0aa488d911a446e47c88aca2331734385511784660a2288ac3d7082d444e87f859ca2230f5c3148416a21f069431481fca21b15cc2628492a2171ee43dd87b31a711fe646e87f89b231edc3dd8d90a21323e444651078ae6124a882c8e710e5440e31481faa203202445747e58fca223a41dc8ed10751fae3f588ad0b3943fe47588aea1fb23e447450fb90f222ac41150f98aee126287bc37921a543d6321845e913f21cc473889ea1e72134471880aa1e321cc47388c2a1df1bb41b7878ca1db196434646c791ee1b1a875c84d11c623ba874c61f0d5d439e11982848c9f1864322464d8c9a16ec32750e58b8e173435750e38b7616f435750e18fce23ca86fc0a70cce434a86ec61f0e9923de47b88f91195436e860867311e21b1c467c7e5119d43061b890c0a1b3427c47450d78efa162c34e879ea19b0db486650d5834e06a41af50d38466097284cc77d0d3a4262868c4670ab5433e3c083810d121e6a85ac77b216943363bd85710dda1e32865c865101323b440450c9a1720ed2419c37d046606e4863848904b11f563ea88330461431e0dc90c586fa095a425c8ed1095430e1ec83db0ab542ae15a90bc8d9742ac36550c18ae219cc3c750bf852e42f6119837d06bd42ee2b88178a17323ac43250b7851e0ba285ac5710f1921b62fd83f4904f239441346b7a12a0eea35ac6b50b8a1ada3f4c7e910d922e63ea88b90b7142c685887a4a167234447f50b191fe210e4688842907f23e441f50af8216009a856c6c70f1e42ae46688eb91da23aa852c77d214942a643190a791f2204a852c58d0d3a0e643d290a3830a4286480881b916a206a84fc8f911ed4276053825ca1370df412c5099871a162c3d290978772425647b88f910c5203e2bf858316291f9e3f3880e877b12e42bf859c87770ef419983baa12715941b38178a123160c1c58182a11f1a84364508d88ca1242845c3870775422625c84bf1aed) (ReplayFast.packedGroup 6 0x35c251c7fd0ffe441444083e10b52100a134c06d020e23947f041738bda19220b8c06d020e2394473804511f23f8a083c8e7002201b47f191e302ae056c4f7810705f23d242508ff0820f05f4020803f008a00a47f18f47094212742518ffb1c963c8c7fa8f791fb2025c1e69151033a018443887d30ff6042408380d502e605c4132826910b927be7a3806d11ce00440ad815702fa478c7f18045007e3fdc020802913de27cc7b882f91fe23c7c7f78f751fe6018c90c4f719fc2018c8fe8f1b1fae3dc47ed9219812e454408d87d310e147f6031923711021ffc06b91f5812e3c727fbc06d1fed47ce04688e6a3e33c6c2398fd6a3c701b42084ff788223fdc7fd84311fe9239e03688e701263d1610f8fdc91cf01b4049806d08223f8c47380f91e8a47561098fdc9e8b3d147f084a11e8d474e43183b691cf01b420888e71fc53d160ff8fe11faa3d148e88f7305b6450a7a2cf45079e3d1c7ea8f1d033a466c8e880970066221c16d91f10fc147468cd91a1a3c647e28b1c5ed0c894546239916c9fef109420d8ff6a24f17dc1f950ef80661f5a86dc617225520ae06c882b03bd430631181f891f310bc2118ff491db0b6c0ac48e78876108c7fd44158c521052472c61b0829238e03491f491bf189c8d04879886e21e209ac77b026923763bd90da91a3183c8f948c9834a449a463c3d5250122fe2149254917b0f548ea48b580d24862459c3cf23a122ae0cd915091531dec8b147918ef61e420dbc19b036d06d60cd81b487bf0f341ef43e5879a0f920f1c19d03c510161e7840483bf06740ef47a18efa1e823d3c77d0f4d1e8e3be87a28f3f1df43cf48a78ef64302452c77b21dd1e363bd878c88030f3c2004407879e101a3c7c77b0f1d1e963be87a4914710d48e9486f8ec647f2408c86f1021216645a8858911722d44594861916a222a3f0c8610fc11fce43087f2908f22ac42347dd91561f72442c8ab1109195e468865691132344444483191a220c2426c8e3109921264768848906f23b441b485b91f2216a427c8f9109d20d646488349133232446f489591ba22523fbc8e70fed1f4e47287d28caf231c32b45b9917e16e244bc8bd0b7114f6454853c90b7228c29e4859914e14f2424c8a50a79134644c84d0908f225c268433f90b60cfa41bc859067d0a564248294906b211c14a4231906e08c23edc8350461002e3ed800a8fa71f4c00547dd8fba002a3f0c7e10015476e3c985f523b54a0e2e6868ca46f185403484a10805483e0319236a3f301a48fc51bb8856483a16cc3d705b146360d191ba8bcb06948c641b38bca06ca8cdc06923353c4e01c8f12a2cb16348b25145834645128abc3d522ad455630e9154822f05b408b46e18f0a1b8211fc1a7047d07e60d281f883ef06940fb446b87b211aa0e8c1a303a1073e0d181ce8397068c0e541cd834607320fac1a503e90fc61ea83f087ef0f541fb46658f0e199220ac3d708290a8e0d482a289b30f6c26c41c9834607220c7c16b031d1e6e3c0879aa16b0dd485a43f387aa0fca1f7c3d507dd448e03c9122a2a701e48a9510f80fa443a89fc3d5227d433e2bb90ce9e8b018c0348f44a50312141f9527f86a60d34186525f8ff621c28e2c43524bd4626282862504c30bf48e241e18c1606748c481e084b7096c1a28260a4fb111c89b485d8a7a0cfc42e88a6a4f701142238092a4f301c489b5277812e03628e9c03b23a549d603892738c4244da938c6590d1549be8f38402a4db062c0aa52178bee485a85fc3a3217d217645a885c83f7084c03781a5231a188c13d827f03f548861e29220a4d701bc1099200905f218441752698f521d3a933c04122d14996233849683f707ec931c2ef06bd495e30f9256a4c316548ac525f807645ac87891d2a313462431a5123834a0c24891524b834a0bec31381f6a403069490047678ece492a8e9c3cd0bba474a92ed0cb0765494e1e79252a4b7067413581de87c70f341f15259833a07828f9c19d246e09ac8f952578f521d2a0fec079034a0c240fe51fd8bea47f292ac5db0ebe46fa5cfc1a5173d494e2798404a4a347a489b524f858e0f241984b9f85f22e7a926c0772229492e36b85fb240948063139200a49319643d486aea48f013c8b45245918a1fc645587f10109444603e911089fb140427e515f8b02457a921c5e709ce1be23fdc8e50ff549060208092a47f06240ab485791f2215c19f523d87920cba91dc37d05ad48e6254922d246f183c2548402a46b1734359441387ae186c2258412a46706945cf45ab8b561c9a918c73b0a190fd61ea83f4a45f100c916c0d924571ffc44052298b7a1aca913c6190c8d48962a8854b0a0d488e1a28282a42f0f540259216a4430afc198521f85fa0cba15bc2bf056e0d7a90ec2c70261486e2e485cb004d48661e782e323a247e48f1d1e31109485e24783f2a42b123423f855a89fb13f42ad52138c3a191a908c72b0bad483e02e91eca41b1e4c3e4430786020c1c1af520b858e46ba45dc8e7117616e2904c1a503f521e601884e123ae1bdc3efc7df10f1481e30d84450be2192a902c2c70e1d480e32c868ea4030bec0fd51ff8cb21aca8ecd1d90d1547f636b87930e11462e3d486b490e7202440a472984760d7a392d18b10e516be39485af0e4947ee01891d68ea717bc3a951f9833a)) (q (ReplayFast.packedGroup 6 0x4a0630b876f0c8d49de03b92729fb7139c7ed410780ea041a91ac5c7246949be02481cca27744ec0da51fd8bfe47f23f8c82d08321fc28f8c04d23e149a63b9917e9bfb17fc0288dfca4bf07e485f9208a4ab01e417c9208859b01342fe82cd039d494e02583f0a46f17ec1fb522d8a064452915c5ff00a20fda90cc23f06bd483e2e685bd0e1d48060158057010947f602883f4a3eb09ac25151f3858604b2463c5f1089a012c4634f0b84223c2a8f8c21b0be647ae16181cea3c717bc3b78644a3ab01ec87e51d18bd60f8216cc61b05b13fe6308802b1ff123e62f588f89feb183c7fa518f889a19227fac02b1fe945be2328664a2a30a5c18750ef90f61fcc0424ffd8be20fd27fdc61100b63fe61358ff7810a463c0ef4ff5893e461a16cc44905b13fce31481f89fe31f4c3fa80b29fdf17f40e74fd7852e0e8c1874fab8a7e142a7d2c04301253df61be90d29ef302fc24a4f778c2e1922793c5f303993c9607c84968fc721ec3f181b49e43138c1f14f1f89e6108c2024f178c2e1912787c5eb22de43ec1f14f0b8c3a17cc6fed20903f2073c85f81cc9acb17fc0e749ef869a097242ec5ff0399214603884128bcb010c0e4454380e243f2251c60b040a077a24dc22d071e20dc42882e8892b12542a1849a878b0a043119120820f0a0486040dd874a0c3a003c06724a500060008f46800b05f40cb4001800e17940838451089610647f18fa5000a217403782170c3a07e413180f90942037403184a313de3c5c6fd8dfd080221fc44091050ffe03640b180011e1e475c7928f1f0ee60b1c1e281fa8947018c2508097006e03646b284a281bb018c7bc80dd2456100242ec0051f4a3f8c00385e5042e01bc07c861d03f2098c08384190942018c78588810ffe47d406c40059f4a3f8c00385e5042e01bc07c861d03f2098c08384510832454c891806309423c847bb91b702fa001442e87ff006e22048f68f269eef3c7c03184a1012e00dc06c8f770ffe138c44091ed1ef93c860318f211ff2025c91691ec9f4b1794083844b1fc13de62798fa48bcb3f947bc81071f56001c7f184a100c61064304840311021ffc07c85e481af04ec06b45e59f523c742f2809704c603627bbc09708e63dda7d5cfe51ef2041c0318fe30942001c03784190c12100c44087ff1f56188c04880f903f2098c06c80971e3d3eae7f18fa98d7e3fa27d3c297059d3e8e31381f881bb3e94790805f24ed036e11d85d6800b037400280da9ef713d43934f0b80c6483c20084f31f5520062e2868a878b0f1419841458cc204e604e823e800f3d1c7ea8f791fc6041c20c8f7b1f42001c2288fdf01f248dc43f819d00c612841e791fd1e3a025c01b81390fad001e08384191ef23f8c7f283f91ef63e8422a804509e6106491b80631fba220c40088810ffe12841fc86c11e163f9c2fb8fa71f4605f406e80d703aa001c0a24fa39f463f727d3cf4b08da0fda7d1c3c91ea13dee91b887f033a018c25083cf00da03e48fe8f1d02fa025c8db81571ee6040c8774f799fc6041c7f0844b00e23f9435f8f1b1fd13d462cd81969e9f185c7a6c5ed0c8d3d2e8cd889109851d962f786190eca191a7a4c3a706bd3cfe163877106613c8e03691b69e37188488a4f0b9faa017c7f084a1116a23448e88fed1fd20b6c3b592689c971b5c3b1925691cb15cc24844158cb21e4c34641079fc6041c7eb88e500de10547258f3f1e9a3c6c0498045007e01047a58f0b1e923c8c7a74f4980ce3ea427d8f5124023d2278dc2131e91392e472806f082a3f5c0838fe31c96085c30e809303f200a4022803f0082098c2518f1b0942058c7bc4f1b9fc6041c7eb88e500de10547258217012600a4022803f0c3a07e413184a300823c8c78d4f7781b2497c1ef4f238c3a085c7bb8f23239a13cc0b18d5909c23dea791c1631ee93c6e02f8ff51e463de47f880971fde473406c8ffd0ffa139c2f3910507c9128e7d38fa51e2e1284031809708e6128c06c4e4b91ca01bc20a8fd7020e3f8c725805f1f46024c022803f1fc2128478d4f7782c63dda78dcfe51fbe3c6c78e4fa3a3aa23927a2c03722a1392e03784151e8a024c022803f1c953d161098fa291cb3d1c4728fd49acb1ffc44084f3080123964728fe30942041c7eb8d651e8a48dc43f8887105e3e8407c91fd1fba354430a819d00c60f3c27d81410286078c0638f1d1fda1f5c7ec80370be23f7a7edc5e707c523966b288e51e8a3fc43ba864c9acb3d1c7eb81071fc6239c07c8ff31f423f847ee8fd5079e017c0ce8fdb246e47f443f8883110e04ec09c813d113220bc0f180c71fca3c743eb8fa900523f7c4368feb0ebe35943b591eb1fd93fce2508fe0951f2d6c09e8a8e8017002c06c4fef88da11cc7fa80450be20fca7edc60b0c2a3fea7ebcfe311ce3f5a7ecc6190eda192a7ebc4231fc1302e61e81431815002e3ff800a9f5300dc30491511ee3479c2024f1b806e4544304926e9c973c5c7d48fa71f4a18242508063006e49bc8a849f3842e19224f7c4f31e2d239e038841091cb01c447242698b32063a0b8c4670149041e7f1806d11ce00440148045007e041c0b8815702fa47cc1348f4710bb128403191fd10ba448c30e81f904c603743fe87ff220a220420185a90c263fe479388f988e60f8242ec06309423c6c7eb91f1012e) (ReplayFast.packedGroup 6 0x377421b80f503fe00a40098015089e17b47008e6922e211cc43d860d0cb23d3c328c5d70d161d5c36687890df639ec2f388788c1b39841e685ed06aa155473b86470ede1da473d86e11cfe179c27091d70d9e175c3068a0b10e2194445c487b85b204041ac834f02de05ac30b861d050a03b216cc0f503fe4d8c2278e610082386470084e305b239a48b88473085e023c6a242d98bda153c2aa84530c92186c30c8e651cfe141c20e84f11ab103d69b1844f0bda15641ac83470a8e03d432c861705b2377402182570d1e124c2298649043e396a16cc0f50c2e113c2f68013002a19642eb93631cc2380421b887b227239944f9816705b238624f9c05d086e1fbc3f6910522e647ec8f68e7b0dae39fa43dc0811cc23804734917108e621ec3478e1900a606ec2718b6481eb4d8c7308e0101ea37744f98e69231e21ee21b802902d6013472088f910f61fcc042816500b6396c71993191c9927ce9b18e6101ea377421b8029089e38041ac834713e6013412b8e410bd60b643f7910523f60f8473d846d0f261a4216cc16d0a9e15540b592011c26059416c8e5b1c6648fc88e82fd0a0d27ce9b080f5a6c6398422785ed00823864271914108a603d430e89f281eb39dc1ac834f1c9a0a1407a8e1304d6023459f5141a6c639840208e1909c63804734917108e602345b2444f889e45047309363808a3774027918ea2833804739844f2282091c7208043009a4d866ee918f82ce38628a0c5470ab20f7424c8e011ce611dc227834706b209749b0804d1cb6463c70c82c52281463e70c918f1cf54d862a3855907ba12647008e7308ee178c227834706b209749b080531cb604c41638bcf09c239ea9b0ce410052010470c8123036e208c89e812507c93fde30a8ff6a6b7106421f92771d414d5e0918e1ca1df43bc1f0518f89ce2f3a8a0c1231729259630e81f892c305bc0b580ec889f0d1c1ac825d0ab205b42a3816f02d639cc70091411c82091c227849709320f5401381a50b962434726896103fe4d6c0d98e65103a1854034882703be098c076896501a6384a4b0c1a51c9a172c2e1893d0406463c737444f9c82091c0b6816f12c211d423b8e691cc20f5401381a50b8639341f9844f089a37741128201127945067008e73068e0d6412e855902da151c0b781a322824d7c01384991cc207fc1eb84770bc600dc732936113da0f84048887b1bba1fcc9ab5361883e1084737821d1bb94d7e0b6816f26bd3fde0b7816b01da098c7fb535f839a068c2e08026a6bb0e2c1db496182da05bc4b08963004d4d6e89b9359888e1114112535780ba02129aac7a705be09ba6fec62900fa37f29a9c0b102f54cfe2588561016205ec94e933ea6a3158c972534f870e0b941db885310cd4d363c3865f0ab54d2e0d381a505054d262b290eaa68f05240a78026a68b16043be856510914d0e11c8288a6830f541ec8490a67f158423d533d8dfe1c1c2eb533b8b8e16ec387533988be115c30d9114a66f44042ce533588121152999c5510a96142a1cfc39f075a1f3a998d0791e0e108484052d5a13e4bda145c3450682079c96a428785160d34143532f83ca4cb693f8284a60f19cc983478b8be60742157c6ed06e619cc3c588ef11e2213441e82aea6571bb43778d5ea653189c0fb532789aa045a992c1d504dd09ce11680d304e54c8e34f93218732163c3d2531fa03a1e4c810531d86d606b415952c382324b0a98dc56d0f1d4c6617c8079223944b6062912ca62f2114139531580f207d2989c5f90395211640d8844a623075413642af835a092419e82aea61f1a7c3d0530d851e0aba985c22d11d223c441f883d119e09bc12482030d89092e116824aa613427c96948a98ada22a2447c6f5111d11ee231847aa60f0e3434e858b0d8d4c162c987b0a60707bc8dc53018fba16e238bc5870e2d4bfe1c687a2a5a7162c96952fd91ea4aaa97dc36f0dea1e32979c0bb25e54be611983ab05114bde2c6839925a54bd634f87a4a5e702d401352f183720882977c29705a54bb62a58496a5d717dc1fa52e9a1921e32973c13706214a962c792a4a5cb0ed4971d0b90f1d4b8634e86c6a5bf154424b52dd8ce2118c430c78f08f3218423c488f86de223c3c652db90a6205a96cc201200d4b5e0f792d581ca0a0a969c69d0f491c5e38b87a2a5a318c480d52cf8b1a034c0c352cd84ae17e40e752cb86ea15c4333878ea59306e496292c78f260962962c1b905a14b0e37182d285cf075417344ad88c612b2960c11905a94afe03a8026a57b02fc12e46c78d8e1e9295dd0b30959470633988a72382092295cc39921461e8a95bc6a90f4943ae0918178911f43ac15846638f4a223c25640a384ba028c331846aa56b0b5c959c35304b14ac62b486eb0f194abe29c847aa55b162c95252ab8dd642d242cc85912014aa61ce8288a54f1c8c3d152a587261c643d152a381ce0a22950d0e31eed4a7e30e81f69007200c0b4529d91122032430c86111e54a6e2fe81caa53311ac2ad529791e2222423d48039012200a94ac257252708dc3455291809a0722947c1370e2a0c3a946c1e505054a2e2f981ca882301ec20852898be64a1e02181cca50317bc94050af80e642ba942c61503bd0f1603a83c4a4b301cc91f433f8c16016c2519259051e0e3c1398843067d126e1b5828f0935))) (q (q (ReplayFast.packedGroup 6 0x18242028ff71c1e37ec718809701aa05040a189410fa53fde07a8055089e02143f691730c1210141e787fb0fde066c7098e011c66025c3eb814101a92cfe21584191d4210fc21c8ff71d39194690d815f089e19449b98e651c2639bc73b86050952461a328c08102be040490d919501ea01542278e730cb22cfc9b98e6f1cc202142ee87ef220a0f84359846d0b76480a0afc0f5010201dc08080f500fa19441a7807706b20a0c006844f1ce64da40af92011c99057e221815ea40339dc90d80f500aa480441691cf010a39bc21c8e60a40318440ef826b1c253fe604292011bed194607a8077010239bc0808e0101ea01dc709807d1c9a01542278e7324723fe43288e76a473106421c92391cc1444e889878ea473120c89f4651869e03d403b835900fa0a0c9b48e72889f39cc209c413089e4db40ff923926fe03d403c8650a47339bc1038e40889f113c6ee4651882607fc7198e6f040e39042fc937f01ea003432881611c31104e2278ddd082648e49c44413882618640ff9390a473113c0ff938f26fe377407a807900f601cc72d9319010639dc07a80551c9a3804709826b012e48e4732538d86360562209d38d069e153c30b87b108264e3c0ff85ed26fe03d400681cf089e396c162861b1e4e19341e487cf0f92433c91585a708ad4dfe024937ea71f113c9c7938aa72317b4917538f8c3a4e362f681ff245e396a9c5ce4d1c8208046ee538982ca38da921c74706291f7e3ef9242a6ff17e412a81cc889f113c0369386889f113c0208172889f113c71b81631c3903be07780f4981709ac2548c0b1561113e227938700da38ca5b2c4a916c9489e3b69226a6e30cc43c982d6889f113c006803f01e93f6609782d6889f4dfc07f81ff270e01bc22793190bda01c4037806b26e202247ec538781f203d29b8c54f026e1554288834f06b20a0c7348e131cca393473b8e7f26e209ac27d8c3c889f39bc2278e4ca6ff03fc0ff85f9039a09549bf80f501124baa9c2c61f0d654dfe12a85590a8e124c07a806b00e239a47098e011cc23994250937ea70703f407a538182da05bc0d2807d004d4dfe239841b0112350a9bec07905f207d2415c26b0c221294415537b81ca03d29bcc58f03094d6e213935aa6bf01349af53778ae20dd43c75375a1520eda9b9ce6f085a39929b8c4a509423a9a7f9c07d1fe54dbe2b8878ea6db39341028e6ea6d7204447a878ea54b163c95290a122cd3fd62138ff4a633006c00e861726314da631091fea6cf120c12e5365818a04028f9c7330a0d37de0b6802d243647cc6fb5363825606d28fbc65923ed4d860b6816f07aa0114013496186b20d3c4b053598422191a98cc5ed06aa155432c8f4f0bae1dcc3b686e0a47f42b41de4961850a2582615cc2b185314946145119a2321a32917c7750c8d486e017802b1bf521f602e887d2375473630b86aea2831edc0cb5139886e10ac7454ff79d16238e2fb88e2967f17dc59f4d4581ee37aa5b2c063245d2cfe24192029417017420249f382ca38fa4a2c16d009a04ba47cc659232103d607a8e5a914703fc22a444f840639020f0c3d507ae116a07ac0f51cde113c0b6816b11f2055c0aa82db05f20bf47268e7f128a282c4f9887b0eba078449e805b1186377488288a2928b15542a7850707ae39fc3ae816d02de2cfc01381a31c82177c10181e100b601846ee80f31c2523e671988f902e6251259fc419086a10ec7308e6902bf17dc0af4a0b888210d46ee80451cc127ce10182051c82010c6ee48f99c6623e4020894582c6386247cc8f91c6524f6303875d0c6923e60b28ddc914701140208e6111463862471c48307dd21ee2ee85df1cc2014472048798382095a328c1ff040e396c8f58e4082e705b4097415f89060fca07ace01089e15640b6854702de03d40af802707aa39840b98e69092611cc1ea8e610b9e17b434587931cf6138450741739c0205bc0b680f502be009c1ea8e61006e0f5c73285cf0ba60b6422785ed06b20d1c20e817304ae390434785eb08da0f84438882722e603fc6ee91bb1cfe396c3b6864703fe08544718e4c82e719440b986468ca3396c1eb8e6507aa39842a785550ee61db473d8e7f0a0e13842788a4282e7086c72d415f9c02068c7208035068e0d6412b85d1034a03d416c844f0bda05cc0ff865108321a3c236887922e24d642288e651bba01740af87ed010921e620c81a31c8211342248e611cca17ac0af887107c119462f6864508271dd472d417382e6377432884131cc9194607a82d9089e17b432884190c9119460b98ddd1c02068c720803501ea0b6422785ed02be21c472d860d1cc223e48eb8e691cf6114c8e6460d88a20fd20afc1a51c9a01a430a816d02d645cc00391ed080a38cc73f84eb02be0bf472d41739c02068c7208035034a39341a3835904ae03d416c844f0102080402d893d02e602c420c8945098e04048b884451fee399216cc16d02de486a07ac44f0bda38041ac8347002a004c9b18e6101ea07fc16c8ddd086e183443c86510b8a1a3c12b804d231d19466ee8e61086e21e42f686490c8e11243288e650cb203dc02e8e13012e21ea43cc5ed10f2131c324487b9c260d641a78e77051248e40fc826b1c9921e61ac834f0c2e187430d8e771c9a0a14732805b12c2384c04b826b247118369b18e6105b2) (ReplayFast.packedGroup 6 0x4b0e1d587830e8a1cfc06d52bf8096117a06dd0d501b60d7a95cc38b070e2b6a793c0491e4d4a261c49288a56701d490452a7a1960eea946c1b904494a261c38c0ea50b0a6c1af524986be435411b85d6a3a30df48e8523980f22322916d37522cd486e00f815aa423117c22a80712229480603781f4a15708cc1be80072156095a8fdc33d04dd47d6050823ea3b3070412d51d184b2470615a835ea37f16641d687b0a3731be446c8896a33b1ab42eb51958e7e175a8c7c23722dd46361c390c8a30f0e2c0c2516d827605fa8afc6ab22dd43ae1d2835e8287050c2c48182a0df15442484ffb8ce24c6a7fcc1bf04513fde119909a9fb70f9c30048bb8bae3dc40f8830c8dcf1b9c45d4f718e5e1ce42eb40dd852e0372790c1b904513c7e1ba91c09e1f1df48af49f3883e27ca75bc36926a13aa61b8933e90fb10ac43e4ea1872e4bd23acc5db0eb11cae2f4872a9d3b163c95c4e9386da43aa745c37d258939fe0338f1e9cf7016c8fa4847807a3c3a01dc03b1e411dfe1e9884689a30f4c268429583420a5232bc77f0cad20d60d088348463067c11847d5833e1f523edc19f0fb539de1b88e169c23163c7084e098726382259fc375167d39ce01e91d09cdf01a49424e658ad24bea730c43723f5395601d8fda9ca7188491648b380ce22ca726c75d20dd39261eb938090bb014442e4e3f843a4a2271ec051231938c61cc90a7213e38c271dd2f722ba0ef2718c58f1c22060c38a8e23826e142a70cc561097e167270bc56f26a5384e2c084b925c138461cc87a29c1f0dd42b8880911d605e496190b49c1b15a4092837502f1382e0f291b89c13161c9534e07a13e1e8416f88569c0b0d341a082589c03162409e81829bff160c3be859d22be22b434a90a7235603140c24dfb87464a322b3c4630ace14f26fcc353068606e412c4df7850a0a2404d92be9beb0df495982d09bbb0da49584b3f8ae205ea398c731242109a61d68268951f11f4245855a941717d447c49f38c1200c42ee89f3237e14a428f8f7107c527ce01888c3118244148b983e305db145c50542eb85da0cdc17544a380b6128a4b0c04f07ed150e2288542928300f42f583e291db01b48a148d18a5e14b428f8d628fef05b40b787f6916b196443dc6210d5d20ae2fa91d88eb3181c3ac86348e570aac0da40ef801a44da02ac75f0c6900a603980ec800f001c6ee802900d603ba014c72b270e01bc03880ff083239cc3f192171cd2015420c844f1ce6108c21d8e171c0e394c7508097005220ac75347e38fc63a742178e8a8fc710742118e8e8e57113c9c3854f0aaa05ac038808900da021c2848a8f1c650d562f5803d06a9122605f868a86ab3f6c15587e282e703e411040d5803a4672014c01b003a17b432c86170bae191435783550aaa1cac8f186e0800f001c0b9918e800f003407a804b1cc210dc0038e73005221ec72d40298912399400680f50052001c2278e731c9a035473b8ffb01e2384a06ac61b001a03d400980150bda196406a4489801a03d400980151ce6001c2f6844f00ba396c43d84891c9a39dc4b088d11c2521ee30e821527211fee07880f48913196430b80d58bae122492480d489131a2c060868c800f12242208489000e39cc20c92171d2610cc07e8eaa8913122473747f78346012401346518bee012c3fb4489800e1fec244804b0092011c2278e411cc221ec70c80f11c26015c04287ef220a207c9b183e28913001c3fd88b50ca20f5c9c0844f11da39cc3f79105091122d632883d727021fec003844f02de030c12088b51156208c8e788ed810a016c02b80f11c2122d6739816f0186095472047fb8ca20f5c00380811ce600a4018802f005a4e043fd8e491c4617e49bf825503a20b0c11346518ca2001a3fdc5f70fef123c1fb4651889e39cc0b78e6500ba194404287ef239e441440f88c50fee1224061804b008e21ec7308e19237e3f6c3ab91db1cf512262368489091e39a48b68e608fef113c739824104aa22ac720465182de00a4018802f1cc2390424782550185057e2478458800f03d400380751c9a001c3288e7302be2cfc73787fb0c1603d402a844f010a1fb441384a30fee399435091868fef03d403989f28ca3001c07b8e730cb203d4003807300ea057c22788ed26f619447508e551c7a22d49c28eb68ca3057c00388ed01ea0154006844f0fee20b48e7865101091fde227815f000e23b49bd8e730cb203d40398075270a1fdc7298e3b00ca3aa23fbc0f5000e01cc03a8055089e1fdc01580850fda45cc71988b31cfd23b69ad8eab085a3a723fbce091bf237fc705842d116919460158df71c09001e0af80071cc903561aa85550f261b82003c0d502be03d402a800d089e39bc21686090ca201e4476802b010a461c3f787ed0fee45cc4a08079000e38324a0c0f500f239cc2fc801b001a00741aa8555012e12a40038e3f0cb2188c8c886b30d5e079c0e781cd048202cc236868b267a1ea437040078c12001a476c609085a113c6fa8df911da1fb48b9800691db3fe470246518ca21fee0158e008283187c0a04651885a182407a8055089e02143f69173080a13ac413808100fe05ac72688ed23f1050632c87a90d6103560af80f51ce60d641a78b3f1cca1944131828303de01e40f38e6f079e03d402a844f243602143f687fb22e6)) (q (ReplayFast.packedGroup 6 0x175a9cdc3a52849385e125939b1c2d53460f28dfb050e514e1a99452a99f190c11354cb8746079418e94cb1036240470893210e2a1a5499654cb863a0e642c793790306031409b94cb1bf553361c8884f214e0b940bf81d3018a0a0aa65c3531c15532618681d304dd52aea5594a8a98f0e4c39191a51c1144662fa9118a98b095ca5ac5f92969530e0f78282a9830bfc14154bf853a0d7aa5ec23321a652ee12c8049297317cc0e754b7840e406aa5ac043039d52ce853909f251e0d4c89643398466437c47d8815225909d6091880284e309d419c8270a96317cc12d54af8d7a1e3aa56c667092952ae40888f5219952a62b88e92a567187495954a786da15ac0958178911f15c4095888ea94b21949e250df86ea15c440488eb21bd44b61cc912ca947201c74941438722050a86fcb3f21be1e3aa50c39325a5527e0288d64a93b202c42682aca937213440b54998ce64ff2a4bc5ef0e15525687982b0a92742d4a48c571291f23cc3f38e92a7fb15c41ba93fd167d523612e825900923fbaa45c049008e0b3aa19d43310c552261c692d2a90f0d94124519d8d5646720a6c14d04d152161bf94390f35520e8b4945aa9030b4c02682d0a8ff163c1cc8182a6f30e649bc547d808a1252a3dd45b00860b3a739c4191ce54f369e68d5b0a52359aa3cc5c70c8d51de1db90a9279551d6a359438a8e7102422e52c18dc64b02a38c5f30bde0b52a37c13f02762c8aa36c695018a0a1a981c14d260551ae2fa868ca8d3425c3d254538f52514aa33c1a7034a0a12a32c1ef260601cc1435463919e1b12a30c5950f61517e80e8fdd048e3caa96dd2db05c9428e99083990b1e428aa2ec2071db1516e167944103994f569ea93caa8b317e434654578e461e9aa2ac2970e0a1bf445d47298f0e1ca2a29c27b061951462f68647281b171434642e1a13e50343be8391214e427c9bc82e1018a215c1158288a89f05340a38026a89b5124a25c07905050b861c9858f1c220b840c152858f0a4a12a24c2890506188c904416982d2219aa23c5291b69511637288b8a88713542ad42df85be20da9e8c3650771285e1d293d09427284c50b8026a4df510493782cea51f163c1cc90a7213e4a3aa20c2cf0bfa0b4aa1fc3a5061950f603d815aa1d70a5c87552f5845a4bd2a1dc2d106be06ac11582488f2315b43388790a8730b442fc931a900b205c0b4c80502d150de111822900de4482a1ac90110363802a19d09f1c2150c60e9830ca60317e48764e07872e20fc70341db871a0ee20ecc1db03b24c02a17d2d317b54ebe08c93aea85b165c0c7542b8e6a0c3aa14d0b921694f3e14b93cea84f049497e54258b2e05440c75423871e0e5c67c52f58d424bd2a10c7e712014ff640893fca83f0e541cb8b2ea83b166486153f58c2e4fd2a0cc56b2831505636787dea5b350547f292d91dc15056a0a8205040e3f52331c58b0cc5506e2b58367283304940bc42bb86a60aec12c541783ea3ffa8e8c78106fa474412c8547058a1e6a987c38f261d4fee1be82b527f5505676a82031dad504e1fb922b0096095aa08c5c90b9e1abaa07c015004a04ba9f7c61927de1d32a06c695264142ee1ba90baa8171874114540989a61cb437e933ea80f1dbc3e35405a37e500e3b587d0a2070e642c7910326414c261c99308a803107c78053e387324f8a9d3c375274d4ffe14b830aa7530dd42b893a8a7fb23d43c853fb849e0d7a9fcc06d02a94fde8bf864727eb18643d853f386a6095a97ec3752176204497e53f19036240470853ef8b7e191a9f6c6a11b59200e1ba880321750ae615c835ea7d7213c40353e991e61f9c70653e7852e1cd418653e580da056a9f1c2330506439c062869527aa4de26fac1c31be94f860378fa2a7bf0a24141862327bb01bc90453db8c2e1ac2203c6a1080d4f6602082d4a7af046416b53d5a1424c8297dc3ab25f54f4e2c38ea0a7a31cec9e7c151061d0ba609d82e8a79b14bc2938dbca797163c8b353c98ada11d43c753c7a652443c0fa80790a194f161c383b6a5c3046497053c3846e0962464c599075a23229e0c29902160b3a9dfc35305ad4ef61b4878ca7771d1c3d853b9a5a62c4a987c719261d4ede0dc825aa76b1ab48ac52fb8d5a1aac97d41bf8e0a06fc16a536d814e097a464c8c926da46fa9d9c79305a94ade2c592b6a51f38449478182a76347f42a0855109314ebe0d582d4a75b0e2c92e53ab83524c5a896d321225a4de29d4c78f21c22cfa9d3c8eb101215c459f878f014e199c7be52ed8a7e4bb29d2c787046e0d7a9d1c37d03861c141684e079c0e09ba9d0c4771afd4e7e339822d04914e760b68299217903ae2b88375273a05e2074c0eb01d14e7687090b4a73720f4406539980f207e29cbc5790ab54e5628b8dbca7271c24169538f8b1a459a9c4c38b27034dd4700537ba15206129b9c37d06a60ae412b48c983fa232403a8268a45316ec914536d878a232403c818e9fb71a1c7ed536983aa3ffa9b1c3e724214d6e1a9834506b2036a9a9c353068a0b42074c0e9004d4d4622e848308b533be677813d15b54cfe14d86e08fbf1f7c72a531b85a20b4c02681cc92eb25c44ba85d6a63319cc5e852618e66498298bc299004d4bee1be90bd21aa0a6c2eb52f5a2ca0e5498b52e18dc60b5a8cac74523294b162328467047d) (q (ReplayFast.packedGroup 6 0x45cc73d8e790c42187c73391bb1d0139ee73d8e15118a473c02d8085005603c470155f79cbe086c73846b98f0e0d6c1a887830c4249dc14186b8abeb059c71455cd80b612a4ae655f3a3424662a12c7870f0a0f5ca1255f18d3a30baaf7c78310f537a66f48de508563a326f4c41d086e37a2af6c2191cbd57ae73c86bf1cd957a635f8e670c4239e2af3c7870f0a068c1ea85ff0bad57962ee85db1d35578e8fe84c52455578625f95df8ce2444aaeec4e10bce1be2aedc60b0c6953061a994c0abb31a7c78755d78716160c8b052f581a64bd2aeac3730ce6444a97dc78325f5574e2c185632a91558e1d1956287cb17ac1f255d186fa42f49d286b2a48301b492055cf88ca125a306c0450c19573604b826b01b1466630a9198ab97417420e90569cdf098c73741b7807a06daae4d02109c24052ae3c8eb26ed571692e9092ab87202485d55518b02554497f515d8b0616748ae8e10ab8306b47ee55bf9f3256f60b38ef2a2f303e424a43e5a2f20f92addc06f03f156e605f825aa95b22bc40488eb167e4ddc05394ac90e742ec4398182ab6f0a3ca6352e386d219cc97193d0ab6b1c0caca516f8cfa45baad9c363076d4aee06992ba90bf1df4116885f1d414f9e1b681788843108421c842d20494d2618d93e693e701744f9515f8476457a95bc397256d1cae01c872a89af0db49a442a18542135a729c07b1ca50d1e1ac80070cce0d1c12e5467805e3f8a19fc205067d37fe1cc8dfe9bef519c6fb52c986fa4b22889c563222556c629585251a05569e1b395a6a9db05b4a764df58bde37d2ad7c397121d56b628d852b0a4a3562609c38d07120e1c60946018a5614945ac41c7838e1802ad5c341061d56a673b8ba0ab4f49740bd55a59dbe080480255a38b02160c2be8b28ab43202470648a9a1c222a2acfc38b1c01567603c91b6a13b383c59f8353213945d61c59174ab3722bc2ce511ba2361672accd1230a0d199611e8664a0bf417c21c9014884340a42109032a0bf4164210905eab2f070c300441f9dc23b6c20f8edcab2b0dfc3cd5551aaa22402ac9c34b06820b42ac8d0ad0775563e087812eab0f068cac3558da5b247047388ddf040a393aac5c38d1e1d43ae0b590eaab130d9c0bd5587834e0962ac2c5610abe30caac1c36903b556062f785f305a155fe292851b1a4955f6292851b1b7155ee1cd839d221d0aee1be82baaaf30dfc99e879a929314944a455778ee20b5aab5c1a32ad51fae2c187eb030155d605e8026aae717e49435571a496559c197556f85aa0b4c1be81cca4930df4924556d89a61cf4285556b834a0882ab4c8091ced559e1d387b0a56b0df495a556586960d0416b54f3874e1cfca79511ba236060a9bdc38b26f5558e8ca87b0a3830af48e04f498f060a5c7a455618bf61c22aafc353068a0b5aaaecfff1db2081480d555b8a5a14942958d5caab30e1ca9e55578ac6158458555558ac6158468a5553a14e459a98bd0d5262e0d7aaa8c88b0b39553e85c83baaa9b171c2dd8708aa9714b4aa552e986d24ba2aa5c525163937766ee8369219155262ce911b0309551e29685251a51551616986d7272751049c955438a36550629685251b6d54fe76c81671f05486e00b921aa25b427c8538233074644b2a9ece7721964f4270bc0b10cea385aa9dc3951c010c0e0b58303031d518ea3188feaa7308b41375537835a3dca386c85d26261c3424a5533a5223e0aa4dc1311ee920161478123293653fc1008804a9370a3c1b681232796526c15654ff873204eca9951b3a2fe185c8d9536f86ea20244758b3f26de029ca7f54958dde5252a9acea121b23feaa99d2db279554c686c878eaa5f15c4a4788a6a8df0d7c177828299df51bc67742e987220ba2a96c5ed21d9548e2fe870aaa03548ca808cb2aa471bb4a91552b8642079493f8dfaaa4f17e40e84f1580f24482181c30306bd06fe19381be86070c0ca934ec79d8e059c78a55298352008c00d81570629549e08895258dba0a8a173c1d523f60b9aa66c13b2999515e1c99456a9670e8ca5955238dd63292402c3930b1e04ec4028182aa431cec0ab551f86c60ac2a8ece651b31546e1b4878eaa333b842148edcaa2f135408b83570ab546063129180aa2b4f2c38c82e9902e214c174543587220e6467c42e9851e0ba2a18c399286a1c5a40cc83b106e0a9c124426d902a206441b8843051a50c41365513a632363433a8bf6a63319c498c5511a54e3a4aa87c38106bd54361328856aa17529c624550984ae1964a83c5f90d1552561b69495294d54164398e92aa071cd43d855018dde36faa7fc66704b543ce8798e92a9fb06ac14694fb86da048ca4ed49d1d2553e686f8864a9ef0d0c12e46df8dbe13541514339873a0de419c54f5871a538aa3bc39928ed53ce14f830ca9e307941d193e2a8d30e34a3444d789ae1b828d2c39328ae1c8c09f91a4a69f0a3c9a754ef8752172c2e886af28cd53b63c282a106bd53ae2e585d10d5d53a6853909f2259539e1b181daa8af161ca2b436f86de3feaa72d4a721c23992a71d25d1d2553860d181a50445532619e828d29914fb6a6d93ed18b9537e1e4901ea92b04aca4a54dd8376030412d54db8d3e1a7461f54c7827e531aa6cc8fb10123a4aa6bc387071a33e2a6ac3c91e55534e36b874ca7770e9c9dd54258c36) (ReplayFast.packedGroup 6 0xe2c92e8e0c96cb1b8c08c80ea96b70f641ea93410926199c5acc0a727512d1e27084e301d529ae1eb83d5087a10ac83849f7807e4afa482c2f324c5237e32c865d0511235e2dd85c50d1d23563b48644917b04945a3405780ae10fc0424421a2620e8c4b2441f8842107a414c3730ce6158c3c74759897e12e46a145db8bb62df43198d668bb718c43178b5c8a1f00f41f144858c4a22f2035c051007639246fe403b80d600ec736435d8e6e141a02ac8af077900ee02a803b10ba48ac242835b06924d9a1a8c37521924dda035c351007617fc1ea87870f0a01ac8c8882881f7399c2788e8080d70d44414803b0bfe015403587591c36151472f406b807617fc07d850f2bce187c1a88055293e0a9403585db06b91d6607d84e51cfa176e3ec8e5e86bb39f42ed875f06b9124603491ec86bb399c7278e8100d21b3c8f688d50df10d4607d803b06ba114473840fb81f60d448c08e6686a303ec733803b2bce188441440fb87f212bc01d95e701f6187422e91fc81f7377c02e84910076579c02a949f00d61e0c73a8e4f26fe03ec701846d00561d64738882906a202143f688271cde1ad23acce4f0f021e0c30b8e79093e397c7a587750b361f1a3a7c85d017e44fa378d421256d0d768fe803a86a302041ad835d06a2563472f44918076199c02a885d06b60d2412e80550076217405f922a807700ec2488e7b1ccd12463a7803b0de23a8c24886c11d491d3e3a78e710eb212443c395ef1d75124637884af092203ea3acc6bf0de11d3e73886c10de339b434b8e5e8d4b475c8788758840b1d74740403b807608122eec87122e647b2176c7830d5d00ee3c3878305da4734738803b092203ec3608e7485db39e401d849105da1af407d86bf1d610bb62f987870f021a2c35e8e74840b00ec73640fb8f0e1e04a83403b80d601543c283490f020d5c10286a50c1200ec2fe82cd0de21d5c38882c505da27cc8e28ddb28f603ec3b18e2e81f70fe42a685530e2a13c428380fb16b50bb601d8055059a389407f82ec81f71e1c3c084c70d1603ea176c1671bc900ee3528609040a00ec1fc806b2bca1d3c74d8635118245cc2ee80ff05da37923a7c6a5040a27cc3a784e101fe37c23a7c20500760fe42eec06b00aa1772352c20500760fe403580551d2a1a9475a84e10bb91a9601d8e95040a0fe40358055059a38a427185dd96b203fc22d42058076015407f82051bde235c2ee803b040a3a5407f8def07f2116c0358eb509c239846ae887122e646ec75c876b1d05177601d82051d2a0fe407f845b00d61e043ab86f11d6a4cac270875b190a3a0c75c82c30d4a38a2102c0ff07f21e142a687830aa617743ab875f0eba1bc46f88ec3040a237c72c46f18bfa37822eece630f0a1e0472f952301fe397c02a85dd0bf215146ef81671c35177601d80ff07f2116c3048e5f079e01ac73e8e750f0213846ae89f71abe377c2ee8e610cd221c43b588b90d9e3a02373c7810f061f1a352ce950bce1bc472b80690c2a06741e787810f06139c72a8871104e45cc37391992336187c2758eb30e9e0b6c0f186a90d4a3714a228dc68de31e143c1862705f61d32373c7850f061d2c3a684eb05f6466472b46978f021e0c1e485a70f99151602691ea807717cc6058b65098e15146f9863703461e143c385f30bae1e0c357805d007629ac70a860f079e01ac3c08db70d3a1a5c2018a371446241443f86f10dcd38563c08e991d761384507867114a929ae3b4876f1d8500ee1fc854d0f06154c38a84f10a0e00ec535869d144d37ce5b2878309961e043e34de18f0a1e04384403b80d6015474c8ebb1d8200c42f191bb10fe44148eb803b1d7e0b347164db780aa1e043c18a1d151229743388e9709c6138471582cd1d792d9607b8b649ab31a8434f8d5696cb03f470180550be63ddc035864922aa180c73c8e4f1c2a025c1358b64981703fc60540fb86b60d2407d4c0b8be60fe402a854d0aa637946058df11ab2191c30c85071be613843ad84f11b6d35666ac87691be535666f88de50be60fe403587870f0a15342a981a30e2a141c27084f11ab2290c31b85d6981717cc3c287810e121dcc6f045458f0e1e04345406b80d645ac20c91fd1bd1124602a85570a8a124c9bf849081f703ec12e406ba2d603fc74680ff1d3e45acaf3806b00de01b47338fa51c6a15341a8835b05061e0c35a818f06ae154c7388e151c9e39e430c83150a22302a7d2c4251cd93a7e20c8fa49d1b3a34217841d1d3d3a3674684231d21460673d8e7091af0b34afa48d38df2002646988d711721fe400480b2a2d745ac20c91fd1cc53e9602a8fa4a2d710d402a8e7b086e37bc20c80711f4939ee0d185f3284920a635f8e7880ab01541068e5e80ab393caf680551bbd1d663af916a80ab57dc02a882711821d640ff8e5f1cf622fc73e475980aa209c4608829220a57dc72f81ff230249143ac95e6a3034604922ce7b2bca491474d8031087214a41f14e9b8ebe3a6a922c4412bb546068fe84431ccd1d66af48e6c80ab57dc22081ff1cbe57dc3ac860b00b6398c2ee8e7b1cfa015401892449cf71e143c095228eb357dc72f81ff0f0e155c3c2835d0a9a15143c081a307aa17fc73d95f923023a043ac8e7d2a470b143b89522abf339ec73388bf1cfa17fc3c28781058a1c4273dd5e71182))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c00e83db021214e42e485c107ae0f543dc86450c8e121e0488456821304241e588a30b9e17243578487143628dc54484b30d3a3abc7568dee924b17042e48de082130f2c45181090b82173c34683d50ae60f6405f84929147173c2e088a309921a2a451c01d11460f6e9c183da914700ec1ad8349095e06542658259139627d45028a07260e257a29cc3d707aa14e4451845a8a730f2c29c8195139514e61e5853912c60f6c3c0892492c700749c1492b8b22141a29cc3cb0a72281c3da8925890e281229cc9f50b9e17243ce869d29121abc48187e90a7237bc3c09583140914e61eb816b1d5a14e475349078ce219cc4b148a98b221422419d0351fc2091c79647e38042279a325c39d23090f2e1e5841907ae0f54419890708461f8c454864b2b95241e3f18833079610641eb83d511524154325c5c90b82192a419c3cb0832007400a841d085e1f8c41980928c97087c3ba864a919b008453b48a987ae0f544549073087641c2454c429084641e23f1c0ff0795168e1d394d08a4703e412d43e5807a0f921e5c527079614ac52443cb87aa0f5c6f483cb0a4610742158de307b5148e1e583d507ae37a42918de707b5148e1e583d507ae37a489c83db87b20f6c291459f8b060e4488d4539940e27d448c84a1093e428a084c57326810086084802107ae0f5429c8def0b4e1f8a29cc3d707aa169c74645238b46167c2ad402182120f5c1ea80210a460f2c29c8833085e10ec839821f20a920ce1e583d707aa41c421a9081043e417229cc10907960f54211841d085241e410f905687970f2c1eb83d50a7110e621c940088df199c237467b8b2e065a2e9d4191491148e0848419003a0054049802102120f5c1ea85230a7314e477b84231df114e6217841d1e01148e0108109079710dc535402180420f2c524452186fa06e49df90c689db36dc85d44df915239da1e5c52b021100960cf81a1106d00860848521168e539425787890b9e17242e08025003a00542e98021134603f407a83cb142615e4516846308f2199c33d897504b63df401d898b2186137c4038e0c89bf429c84f9165256e24ac2cc8a7c88f315c423c9376879703fc07b80fd095e04243c485cf0b9217041eb85d307aa28b41e584df12ea1a3433988a71dfa41d47b188f1085a12a446786c289bf28b42e485cf095e04241eb83d5106606e49db898b0d664dbc33386a120ee2334361842d1dfd0f2e2e085c908320f5c1ea8649083d042608483cb090e2d1c5244487940238540848375168e283c2438865032a064c4eb935d124911be9f4937687fb0ddc14b83171c1d0f2e6ed8571079611bc1fe8a0107aa22bc40488eb167e4ddc05386670933131c24a446f821211bc4578487901223ac59f847726ed11be6ed8571079716742bf8e570af60f2a1fecddb0ae211bc291859d0af60ff2237c109115e321450743fd87ae0f6c2ce857d0b0228448f98a1c821304241fe8ddb1c5a11bc52441098212131c50043fd8932121c6ed857107fa0f2c2ce95a1115d12666ed85710af60ff42ce88af101238341ec83d50af6376c2b8853f07fa167445788eb26ee199c4048b3f014e1264237c539141d0ff60848ddb1c5a38ac5004109890e376c7168a0107ae0f541ed9071021211543b4907f09e22984283859514fa5044516869d20f504266ed83d5090e15c40848b5b0a7e0f2ca56859c87970f5c1ed857d0afe160451391f3147504261eb8ddb07aa41c47478e911c5a15c43c4877b079615e4861857b0b3a22b4457880911d642ec59f90b526ee00cc2f08df3015619ac237885b02121b4427684df0efe134451189070b720ff43f044879bb638b41ba85711c52121c59f8809102222bc47a859d0afe28cc9588a22890f029c2438ddb1c5a38a43c485c10ba60f547178a191bfa1c247128a229bfb376c7168e29090e029c7178a1907aa0dd42b8857f0b3a22bc4759377256237f250cc57107aa286451984950afe199c2ce90ff26ed38be6ed8e2d0a7238a2243cddb1c5a38a450084871cb2029c26385390f1215e47174e599bb638b47148571167e2024457859d0afe395e2968a328a730dd42b895e11ff619c429c8478890f376c2b887890b9e170433393770d161f1c47984870f06222c2ce857b0b0615fc861816b123938be1ec83d50932148e50c8523141d38b62d383d51d223a3c6f74e299bb628047148e2b945a0dd42b88025003a005401084c725ba284a714ca710f1217042e983d514921c24712c6eb20f938562628e149bb7376c5004dfd8cce12545074ddb895e0f541eb845508ae17242e08ddb1bc302443234ddb9bc212bc1ea83d708aa376c6fe8e158ae62d6a6fec025002a04bc1ba83d51bfa204447a8ffb141e04945a38f849bfb383450784b31445376e25787890b9e1704012801d002a0f540108dfd0d16284c6ed86710eea416a6fec5cf0b9217042e983d51492383440888f526ee229c3338f7912e937be2d085a52185378625783d51bc222bc40488eb1bde2cfc9bb80a70cce12546f9ce0d141d37c63b486469487146c2928a42949f14942968a4e9bdf0dd440488eb27922cfa6f0c5710a4a37826f2c4b9097e28226f0c3bd1445302e2968a029403302c500852513f5376e2398471275136de8709376990b202447590bb09ce42d2605c9fb06ea06540c989cb1232) (ReplayFast.packedGroup 6 0x1a3207dc03b1c86380c1238e7480cb187410b93dc805f397c34b802e80af00ec721402f92be39c4176895f2bd639c4736843b1ce200ec7218e4f040639b43c2802f0d72399c02b95f309d6495c07d40579ce239b401780570f0a1e0c16d90dd0409015e0178e710076390c2ef8e4f0406182c3c18b5f1ada18d411288c1104e45cc02b92751ccd015e3c28069080a47e4275872324ae3a02017ce710076390c2ef8e4f0406182c34a87570ee21dac31a8e7d1d02230c460881f104e1cac0328e1b1c6a00bc0209241064e46ba017c8c5239e230441388c3103e39c401d8e430bbe393c10187790f02377c112802f09462d8402b88ab036a08b41b9833e85db263c311878705d9263e4af95eb1ce1262e07c8256930b00ec7278e430402377a4b5c96b0d421a7462b496b9b4e1a7c61e49679ab257c4613495f8f021e0c3ba83c90f9124ee0928176926b005412e8259013644ca492c3a128c124761a98345059d246e028885d1efa3592487c015016e55d2212ceed1de2109477748bd824622f23fbc7f716e2146c5b747f78a4a145c5bc44b5aafe12d23f5c0150bf223e23f1c0150fee03d23acc011238d172626087588b830054a79919c8abb039c0cb44b59a4e145c69743cb8a4a2faa199d2b721424592103c86326b90426856801c8043039c1d49116802b042410380150aba293a00ac109002a081c010895e83b70ea49514021802a065c103856502d6076c3c083330b0200842bb90c30b2e290a199c52514b9076e2e4820680433794ac5859d115e202434e941b144500761b381da802b1f8c4b38195040e064400e8b5b0b3a22b484f83cb002a008454489351d4237fc4c740158fc6259c0ca8207032200745ad859d115a442484f83cb002a1e0451683331276246c750890f23560314492891c86671f8c4b38195040e064400e8b5b0b3a22b484f90a7066612d4750916514750cce3f18967032a081c0c8801d16b616744578809115a429c1e58379002a0e748d582330b9e37fc06287eb030a459c26b81370666271c4d681790b820c1c0b080f31a8912d684f8991130a12d200ec7b7032a00724b3c1950aca081a3f1c3cb032a081c6f28a2d0fc5249634e84ac90bf0e6c2e046bb862e4522347c5811d41174e1cb95d88b9f0e7487343d58276167a1e5c195040e0f541e585cf032a149410345cf92d627ec2638a0f13ba288a2e4c5251315170618b915089630f2480d43d992ce3f721ebc39710bd0f5625883d90b820f5c1ea80f908ad17061e58195040e0084502852d0f82280a1ecc3d907aa124c2e984948af30dc4a0c44b1832a081c35d84b10b9e1704347903f0af2199c00a91ac8af31aec2e485c10af21f0432246bb924a275c81e89d7002a410435d85cf0b821a3c4eb83c920c924962e785c10d1e275c49289ed0af21dd483249ed8f8224961ea83d7124a115a4f3c247207d275e0ca8de5040d272e078828883c30d6c0f0443f884a10fc77b49858d3e1a744c24979ab4a3f8a4b3cfff0406406a48cc0e7273512d699095af0f4912c62588a09097627d2258c4b1096a27b2483c3931e1d22c6a9893208fc700844eb45d38b9e17043f1868e8af3241c4bc86751435133606280a70201078601d8258802b173c2e486af002a042400ec2070aba280200ac57913ce12bc0848207079600542bb84c70ba6272c5388918802b04244f380fd01fe03dc00e93830b9e172435983ab0f0613340f080150b82279c9018109099a03f44588a0912ce19d40588f30802b007400a83810466095c78582829163279c07f81e10c5a04241038565095e1a541de88b1119e1b222bcc57913ce0f2c0108c0b098e28126f0c3711c2d15e608489e72822302c2bc8783003a1eb49c190c298171edca084a8980422a225adc5810b0624ea4f3c109040e17242e083d707aa50442ae89e728220f2c08482070aba302a4f3c4571bc211524eec6751d511f8e2bb868c8abb2d6c0c8855d0f661f8a2aecb5b0ba615743d989dd13ce0ef26edc3691ff536de45b87e92115321640484d696b71eec7a84a81a66e3a4a538c56506ce575a4c7c021131d10b62168ef894c30ec40cb4a49aad222ba51bc4b10b39174e0b585d2940314b450049e7915e20244f390929403008454049dd804228da4ded10109ad268e0d6894f851e53ea466c4b308c64a5a2e9c783283911ee259847a840f29c4a07820714023e0a103c8cd13ba0d9c103831b137a0e1c1d988651012174a103c9a3040e0c844de88cd13ba0e1c1b394e30ad62922103c5c1002a073c10344fb8ad65442103c94f140217241eb801d1ee63e1c5ad8f8b0406081c7bf8ec924d6482492a8f931ed613ec9188a6096b728041ea8f850ee63e442708a48968f08b478f48cd919a29c65388529149129f685c935c94ef0eac873471b8e363f1a50ec377143929ae3818a5586fe0b4a519c297074e50aa466c7c1119928b61ec83d50d1202fc87c4a27a19605e250ec297062e0b4a50cc3692789284e1b3917694230a5c18b839b0615281e19381b905a928060928a4893cf00840928a5493af12e451b498b804229524bac2132411258e1d3934892bf14944eb4487843a073a084c1090f7e121a29cc36d29e9121e29c85c90b820f5c1ea86450c8e132c24348a3914612a424f8f54914740442508f5687b70d9c84c41098212)) (q (ReplayFast.packedGroup 6 0xf043e2492d925a1bb44884e59934a14b44cf47c58792397c3e24e4f85a22d941674e43834a068c7388e430406393a4a8c5c30baa1c3a3e2c7c5078e069c00d81a9270e0d7a3e2c1a703520f1c1af83c9034606949c5956b032a1f144a6852d12a1395e71b8a7f134e1bbc5284e379c6e265c37589a49c8f039c1414e45824654da71ccfdd1db208047ff4e378dda1bd45254e358ae2387ea47937693d3048c7cc4981834a006c01181a902ae50fc0ad47dba6de52923d1c38b071a24da391d09914691bde2b58655870e39422f4c1a503520e940a8873b06290e1671b8e6484cb0994092826504cf048c4cb4265832a064c13287bf132e274c0c982671262369c3dc893684cf29441c58d6484cb1efc3dc856b04ca265451389a884cb0db4a5394e51012278c498886526b9097e9c48a3e831b1f140d381a31c5a09941338995070e063486a87811c8e269c2b883512b4e199c053824704be255a0c6c38504ca38b413389950046004c09683ad13521df41d4897d070e0d9c0d2818b031a265c092941b1f023db479d880705ba54321c2ce2d04ca008c009812d00360554488813b1eda04944cb42679c5a09943e281a70352099c1e0835e84cf064400d802302aa244409d8e3884cb0a3c01180131c5a04b43e28757034a069c0d481a30e460d7c1c28e3502460db470f8f751f0227a41328e511b4e0074299856b10c6219484f88571012212c3d187a502ea547c38f82670caa090c04c85e90dee23643ed426593d206940918f811c3e0db414783c104ca201ca5389d284cb0f041c290a710ae4f2c48a83a9031a09944c049e9870a391472883c113d139461b694e29c8b15942b88a790f7e2a1271ac3a11c6938de47a87e92b651c8e2e185d50e460bb2132c2651eb138d61d68e1d8f72065a3e2c0130036008c0b58e2d025a1f140aa8e351c3a244409d8e369c3b008c00d816b0f8a05540d281a31ca2391471b8e1d05c60aac74487631d0938d601187c5002638b4096935713251f161a7816b034a006c01181a90f8938b600980230352068c09782ce9c57160c2c7858d1b5938a69bd83ba8f8b0c2ca90830c891312cc256442583ca452212ac16d02de009c3fd934a80eb396c03a80bf09120e7411982552136070c03a939d009227d45028695084a42fc0c887c5097212fc6688b0327aa35ea3e2c233091201d41ce837721aa4e7471480f901e203f44c8828300f21d3e7e08f9702c23bba12ac075073a08cc1bb92851c52095416a85f501e211e614488f90505109603a8e29084a11e412a93b288f30e741bb84250f861f0403a8489217a08cc86a939d213637e415d81c3009238b486783f701f203f44c88e2b08b24f32212c075073a122485e828d217e0ddc86a939d046638d484d8df9038601244fa8695140a10947168f770f8a1da40c880bf01f203c407e8991050638ac03c84570a1a0f743a78dd91b1e36b43388463096611e23a7ccef22062c8ca638ada884b08cc71a909b038601d4244839d273a0ddc86a8425017e03e407e89911c56504c22c4425846638d484d807509120e7485e8df90e9e01d40788191073a08cc24490bf217a01d471a8df92136070c9ce804913ea28140ca8283289201bc03e80fd084a35a46b5833915f5109682f84249c6b01d405f8e2900ea095416a85f5073a1a2c07888de80eb122485f839d217a08cc1bb90c704ae070403a8a2301c25122717c3750972444a03ac37704660e74942807501ca378a03ad1ab00ea173a716d21322fe173a714c23309120ddc1ce8e2926e60d1c1af4e2b80ee01f41414e298912011c1ce939d025d3896258945d1fb912261ce8377032a38941ab803b05a21e1c1ad87850f021c243b787631c52078424482569c530d5c01d82cf02320b443c3835b0f0251ac71480fb291647bc07c80f1025e45441148019289138a6371878101d62fde5fb852517d138961ab803b05a21e043c187050f8d38869ba81829c370e24a9e4e179012506a70ac23b22dd380e85491649bfb13540a4850a9bef1d0c39e85d69be70e346f7c7171bd3425400e4de786d24b926f1c2331bc5379611991171bc70a0c86987eb04ad289e1b38a270039377e08c95c29b4f0e346b2c3630ae2538a6acd0a722c9351695d916498af0d9c92e941898170be49004b61849e094c1af46dd8c321b742eb4b5f806210cc02d90ee802b026c02380149177171418d82970b8e16ec45d4b5b90ba55cc24a4a898ce6229c47888f3107a1f9ca4393af2175143e2f584e30a1d29c632c86210bad29761b4935c8e470d5c3c0834900761c8a527c04b0ca20fdc2fd879a802b00548574a43802a558a51dc015249128b600a9578944700549d54a1b802a4c5a507c015289d282e00a9454941300548ce40e9802a03a2502c01525f5036e00a80da940700549ad4a01802a46524fdc015258527d600a8df68e63005439848f9802a23e24f6c015141522ee00a88ba93af00547b849c7802a4d1a4d6c0152679264600a92f2931f00548cf495f802a46422ebc0150bad009e00a8026918701c493e48c186364522243c043090d11d673a8e6d08ea380a3bcc04507e11cae7d1830f03e91c8e16787108d730da48c693bc8d2f0da48c690b48c6b4364708460b91e61f9c26b44a38fd24f1219fc76f292d0bb601d8e471d0e0aac71042058bda) (q (ReplayFast.packedGroup 6 0x24841c6838714b226cc28c8679147d144e1b385e10aca17a452889a70a26299c48494e28bd317a429289968bd353942b28e5107160e1c49089b30a3617a451f45e1828629cc4cf8199a9ca29120a1c1430ca6066445287170e4606940d481a30bc21c743908341061a1d1c34b472183461c843ca89588e430d9c1c393c50e420b72391c8a503321d5238bc8a503321d5445286530e2d06660cc83670f721c8c54241998ca6050c13281a30f7217840cc83870f4617a44e14653914a223c3dc82650636194a447c8a50eaa22942e18013004617540d481a3025e1c2444782d6914b050c452890987160e341c38931150a19e44e048a598ae2942329c571034e068c32989c30f2a0e1c4bd8de72b4e0df4333936c8ca70e34329801d18ae0df443288eb114e25a2447c37d0f2a25dca1389688e9729fc4d294e5149506660d185e103311c5e1be871c82871d2c0a181930e2e15c41b3888f11ea1e34496838b2712538c4cd488f86ce1fa4408935d2176048c4884717834e068c4478b3f014e431438b488f902223d49bb8667034e068c84d87178e2e0e2c4868795aa9e229a38bc57106ce0edc43288eb0e2e4e24971890c8eab38dc13380ea82871ee40a1474b94ce0d9c9c4874a884b0c64212474b832624c2390c6e310ca377c16a41998ae24b8c0cc871d8352068c7274717914e25b20ccc37d12f5050e0a182650b96069400d80230baa06a40cc8755063638b41a0830b0326055a2f0c38d06ce15c42f04653871a1c5a0ccc14304ca06641b3865303261e8c38e9381126d1c761db8863213e38249c489128e2f0d9c0d481a30ae20b749708a268ca7050c132819906ce26dc53494770326249a2f0c2dd2582289a0ccc1a506361e520a1c3670332050c38b838d0e96242453f8a650b0e315c6d3801d06a20b7443185e1213e1e9497f86530e421c748dc479593020c423a5c717071a1d2c6f78a668e971c5c1c685d50b961d2c1b381a50352068c2b88df305ba289c37186ed0232266c16b8341032654a238bca850d2f2a0c1b3869710ca4d7438b469791d64aac52c41438d2e29a44e1908b10c6429c0a18717832624da34bc38d003a218c84f86970e2e26dc9568a248d2f299470489be870b158c1b48a7d11490b8e3b7877129c1097e1c28337111d09162c19166831709140c587c504be0b8c4ef8951063226fc525866d870e315a16ed429076d097e12286e303161f142e185d50eae097c385831905ba19b44f190b5135e23a485391670b1a2732336c36707160edc4318865214e23ac37190b51382459c2c68a3485bb0b744c9891485bb0d9c336819305b919b6498869712250b764b893c510ca23ac85a852d14e5097e3ab82450316170c2ea825f06321c3a12fc2dd130e19b44ab836718ae097c49042dd8f8a19b40c582450eae065c2c889870f02172c0d2801b004617543ca87b50f46263418c81550e9a142c2aa90d5075e0d9c1db886310ca429c84f8809137226c416e49b9a83629624d8d37928da4c824c6c2450eae25424c3c7c5136119b63e28193130e09140c9866d02d61e040d381a912e20e948a749718a5a26e2336d08b10ca2024a0d852d14890916122866d13b2064c1dd88651012506c5224679874a06940d48151248519b6296824513b20b8c0c581a5033206a40d1897712120d940c9897d14da26342b2822d07120ecc4318865101223ac849817b09ae0464090811b0152269418c82d7137e0dfc53f877b1d6e4ef442b86790cda091c369897092af0e2c1c38912848b09144ec895712ff21941dd495790120b76a0d8920848b2764171818b0f8a255c4bb8365032e091453f87b51506426451742458ae21dec1b2838b034a006c01181a329c64d741a895a7134a218c123824506323f5442b8155137e0b747d0495793b2062c4ab83190026008c0d481a3025e0b5c1b0935d10c621948538809283626cc8b3858d143d255e3e2819713b20b8c4ab82670a5e14a44bf89f901224d74432880910c6429c1c5953d02ea029c0bc85330ad6283426493650309276617187c513be26c629489d2935309ac80249938326261e29689d892e307647ea42e383161f14193826505c625c24bec1a5034e0ea4723497193b214944e942e385c6062c19382650f8a065a4abc36306ca255a171c18b064e099419082e312b2255c4b883870aca3942171c2e303161ecc193826506420d944be94ef133e26e453c94d7130e56cc147877d045a45f24bec36529de304c1db886310ca202426b8993135226c44be42e383160c9c0b582650f8a0e0c17187cc93631df4116869f1c0d25fe4bb852912d10b8e3c183ad21a90b7e7b98f11048e3e32133c12504cd062e0c5956b29c2172c2e180910c890636a19801c83175384321876f0ed255ac0d281a70036008c07f80f305c626c40aa897f0326062c0c6828306c2406416f84b9098227c216fc7c5034a27644c3928912e2422c11688651cba3ffc16f9022936353843b486430ede55ac07f81a50352068c186959304ca40644d889ff097227c24d8c4c1096e28a24bfc01b004605544d881930a5626e2171c7c5034a069c0d481a306220b8c4d78959136239c4168959306fe0a0c4e0897f045a2a22738c2651372130480c42e3a0463ebc1718ffe9cdf004c011812e9ccf3d4c7b082e31e81398e116917a8f8b) (ReplayFast.packedGroup 6 0x163451094271461275e3dc87bd13c2509c4ea420790b6081a42cc85925a5274e2c6858f1471271e0ca89ea938719c49bb49b186ee465a4d7c1a922a126b61268926934f03a40c749958a5a347a4c8cdc11bb2539465a497d85f20bec9994971852e29524adce9327d642da4acc3d107a621224a9c3630246253692e817492930dd488949418cfa050a47bc6c911ee4c8249fc5750f3524d65e78b9529ca2f5248ad501196236f437a8dd4922701a420e91ed23ce25023a9c7730ea5243e1d1831d265d242e27a84f11f7d235607382869177064c580488f9f7e13c47e342ab85565052367c6cf0eb63dea370c6e10a82154424b922a908f186446a40138026269a3e2c01313851cc60098912802b004c00a4717802629c2385c0131bed1ac600988ba8bbb004c49a45d78026243a2e0c0130b81121600984848ba3004c52145cb802628b22e1c013141d132e009895885c7004c50440e9802603a2133c0131401099600987308353004c4eb41a780264d820d2c013138d068e00989ac82e7004c4c841438026175a013c013004d008e49d81cc803701444fc40138bba05cc0ff871702e6390c2ee81ff0f8a099c1328331108e069c0a1801b0026068c0d292d90126132c38585d10b9603cc07c80f51e9225c4358802305c6223a011c5dd0f8a09940b981ff0662069c423801b01ea3d243e48013004606a40d187931fb10b8e35e86c12091050e2ee817303fe1f1413283310ba2170c1be837f02861a344ad89e30ce6223a132c8470bba0c6c1324267803605cc00981a3034a4b6472188470bba1f1401180f901ea065c1d290d512160c6c096826705c5242e2ee87c502e607fc53287d0908f05cc0ff8013034617743e2832f0ee20ca401181a9108e0d047ec488f82e606940d190471fce080c804484782e617740ff87c5065e223c4858846911f05cc0ff85dd0f8a0cbc3ba888f1c861dac194816b237e43541bf81930f99223e528897d111e53aa485ca67032d223e2ee817303fe1f1470e832e908f17743e289af02e607fc1978775034a006c01181a302aa245409d8fa11f5a080c7db45dd834a05cc0d183d9111e1dbc42381ff0026006c51a8fdd1ffe408c04984510896572420c9015202e250403485dc911f06940b981a307b207fc2e585c30c8d211e0d2817303460f640ff85cb0b8637c2385c173034a068c1c2d03d1fc6080c80242e382e606940d18f731efe080c7c5419982c63eba0c5c16302ce3b3a0b9c1731216062c0d381a903320b8c1bc95870cce001c44783c10fb61f1a171c173032e06643e8816b02e6242c0c581a703520e7c3ed41999216069c0c5870b218e1f140d1825707020e140098023025a0b8c13381991f22278c37a89d28e17242c0d281a301f208843ba822482e7068c0d3890b031605cc1c082572b0e1efc2e585c3034a03e4112864508321e4c0d181a71216062c12b95870482004c01181a9025e194416b82671ee63e447c284e1108d17562c8911482e706542e185d502e60994385814313c6265449f8013004604b40918f9082e706a4485818b06fa068c73782d70dc6069c84d81730646431c053866702864ff44f141739216069c0c590c7034a068c0b949478e6646fa4a1c397216124fe4ef86ed1329242e485819312922532485c90b0f8a250a485c90b14f2254c1b3838b034a0ee443190a7213e26c449f8333128d29e64858a7906ce1ed44a685652bae12e44a34a798f8a250c0a1819694e70ee49b7886494db380c8a34a69a2ce42a48454a678f7e050a532c37f06612966338835094a317442e586b294971acca024a4586fa3d2251fc3a90fb528d60d281a31c7128ce9199598945f15dc3cd4a298382288a512c2270086088a50fc30505fe0d7a005c05f012e002a506c29d264d282e03e898c940717fc2a249ff8c2e1c4a4fcc2c51fdd27c6008800d02b522ce45991e71ca9279e17c82ef022d27661b989cdaa9e1e3a4e1c16d13220d1a4e0c58128d126fe4de83bc9373096ca4f8494936f19c49d449b387461e143c191170f0e08cc141895fa1c6257a4d3c3a304660a0c0f787810702269c4c8816d297d269e1c08781074608cc1a3914b1bc926961b3886310ca429c404909102c605e214fc3a306a60a7c23c499f93ce3cba4cdc689219e0b3412d4997874e514a4acc31b12b124ee01d8b60887315ac49d4431886210e24c9c34b2981263601d8f0a8dbb06a436e49878b2e37f235dc39b0d75260602391ae92f70c6c51941b78bd606da490c34d1241121e2f9848683c30d240f049778d02463a15fc2bf026120661b5881883b306740ec4971874651ba173c38f05cd25b619b94c892d31df470349598746282a4abc363269d25461c89514926f00ec9fd493186e64e7a496c5ed1be9249e01d91c092430d6c50149138b2a456470a8df692230a7c370490d9fe60c42484cd59115922961c086892579223e0d381a90f060e841af47db8f02543a3d1c66706a11d2e3a5864a8eab0eac1af474b81e2095a391c3670fb51c861b393888e3b15bcad347178b96170c91746b78d6e4c8a34bc3672b8919e64578e188ca70b1c19545e987460c522f0c3670ade05e228cc69f2205144ea319320870b26540ccc1430a2639642898143070a066453943859cae0d9c2b2874b070a525419b94e2870b0d9c528838505ba)))) (q (q (ReplayFast.packedGroup 6 0x50a656ccad004d03563a4874101a937a6204863b08a937963b1876b05a50ae601d82b8885b4cc4218842d20e1377e0a781a5131e02926acc6370c7a050a6a8c52b0a4a35824d3c3a9134d32b64c781709947007c26a9298980714b42928dc497ab14b42928d9a972b0a743ed4b698abe158458242e78e320b9a5b0c1d505c92b6612b825b0bda4a4a544c4d719592a1e48e92c705a92a160dc90c704b61e4c9a94133803200340994a838a5a2c9253fc5251b7529f600f810d243129eeaa194471b9117a60f885e894f34a9ca0d4a7598ae2f8a48bc917050529c62b58e5094df044ca1e4a678d4246f2532c6850cfe050a52fc6a10911296e2df928292d31a7c116896911d129566a8863316d1294e1f48494845f08bc0ec4a4d8b0629323eec7dd0b712946404909c949b15fc5884a4987d2014a523c785229527e61c6838b1651002e1c589f88007000c00541d9800607623f0c0030fc11f4e00187d28b73000c2dc48978006225a45cc00311711f7600187dc8faf000c3eb4a43846a170a520c38b07122ad251ac58d145528c60918125194528ae1c8813b024a21ca3cfc38f216d1a9e353879f0c2612aa510cf21251a0c644644a17a73a42fc0ad4a15913a3262507c52d1b4528061918f2093f30e1c56c46b9862e1ae24edc58d1b4127662928b1893ab04dc38a885f1805271e42f959d0d7526ee45390b927a126d688c90209343163435080d322ca42cc24442e985d2459a2dac37f0cce1e4c2da499996ca0b424c4c38d212e3a824b9c865228d256617f89178222245a494c3310621248e1c49160922f01e40ad48d3864a01d244ec4b90d3a562a430c4b92ba9216602f80c70e5b2024475872c8e6f0e5425c80d32ba51cb600183750ae242ec0bd8ffb020a00cc7f846b986ee0a5c70785b08b6b0b5c0d594868b67292470c45b1902a23ec708947f0e2a04dc42f43d386d204d2095c62f096e423a001c12b141e000a1e8c6250b610f3e05395a682570f3c1e8812b14b50f3e1e980030aca16cc39991bf0d2a04ac1e78a208b67285c001453d8e8e217a1e9c917032e0f4400189d9141d0f460018a0f00061594292853d10223a4c1e883d307320e4c4918a17133226d40a8873b10bd0f4e00185650a4a216451043d18006275400183d307a24d14430453d800615941e983d10efa160429e45b1a22a105c03b82688b5b1cdc396814282571494001c917000629ec5238a01122e04ac4ed8367000629ec3be83d307a215ac4e34515862e01d2095c917148e245c2b5812b100e14a45378e0d0f8229d2095c917000629ec4ac89f88007245c0018a7502561ecc537412b922e291c095851514bd13ee1d3873f0f610f361c595a68257245c0018a750b2a0f343db89db06ce04ac8df9159125226248bb8863214e28d2095c917000629d427d86e30b5a1c1c09545ad89f616c43718917000629d437f812b948e26842b5812b113a2044a5344fb922e13ec494800314ea1edc4ed85b3131216b41c38919137516c648b800314ea1edc4ed82e30b6113ee27d8917000629d43db89db06ce0f341c5935d10c621948538809148e15aca5395a71342029c2db85b512e654f450a8a2f0d060b8c51845b5922e000c53a85b5146116de269933e8b6b434c1a38685140913ee48b8a47122e000c53a87b713b60dfc27d89a08b670e242d6c9170b5916c64c483890b5b315c52345858b1a034c714456d851e52521e6c917000629d43db89db148e1d1c33689ba840f1a143cd4003922e290448b8a6f1456081c521858514be000c4dd815112f62684a728a468007245c1e689db0ae21e242db85b5000616c42d685b3070e15b472892e318ae1ae446995a69487245c2b8877b07a60f4442d88071c1a291a103c917125228ac48b83cd13b60dd42b8877b07a60f442c68206879b245c52187bb14dd09ce350839504e504ae1e683d3025613a2521c917148314a452349f9832224a22b6c91713b629d44fc856c92b30f4c1e8877d12b128e62cb81a5031d28d68b28a2a946328ac8b28988945b08dc11a9298879f12e41e749d58a4a275250bc5250a362902507c5250a5a29324ecc5250f76296a446c67313b10f3e1de888d079d28268568a189403162c51549f9896628aa4f5c3ad0e8e4f3a1e7c3cf07a215fc25549e581c6037c01349e3a64212949bc49e1a7ea1912436c04b10d9274e2b78e50938f216c403941892b3163c42d456d879a0f442b648598efa0f4c1e8858b10b124e69538e769267274c8ba492f86d212cc4f04917925e245c4ac819312720e344f1492f92b2064c3da8933138e1ee449749e398ae248a4f0c6a102692186432801c8adb0da42b6886093bf553c86649d39c2e21924e7c297142d21863388860938f509c49149ab8966198a48bc19512b2064c48b4959939e25644d587b5138d273e4d587b50716256462b8a5a92b326ac3e189d3139e4bdc2c7877d11f625642b589d493a7275c1cc89d293af37a497b47e58fca12aa4e9cc57144126ae4d589d3032a27924e9c9ab13ae2a1c1cc89d293af26ac3de89e50716274e62b8a529357275c4e989d7135527164318a5c93571dec1e983d10ae20dd442d8849100e218c474881521765064749878d22ce1b8c4d5935d13a926ae08c816328fe26ac50e89c493af1dec1e983d10f7215c41ba89d7040e) (ReplayFast.packedGroup 6 0x8dc4c781c50285395675e85069b6312fc6d84e4f83464cfa6d8c0ab0f8239547278ab98a5a1584407859d115a427c73d8db115724c8462f4db18ac2174c59989a11b6139ee73d8ab1188238ec62f4e7b8ba61a846d84abd8afe28da558cab10d3a2af272ac7b70155393e0c880aa9c4b3a5c74a42a3801a0a8a710c16d2a2d008e2fc8022934b15944d24a378ac228da70dc3c91c49385e7c293c69beb054470b42c986da3a4215cc2c9057121862bf886093630e6c4d84db386ca4262570c38b15c131961198dfa941739245054c0b8426302a212c3a308491ac61d186b085bb0d9c16e434f8716388212ac34f04a91a9621a86a4986714b45844c0987120e2c5574c07ab66322450c8c6494270d9c2c0898892ab0d9ca3440ab942625540558c310712315c6b840ab897202aa5c7cc571b392e367288ca0942712fc0554a0d824621ca4aac0ab097212fc686477f9cee2f02368c6712a351a9e1998d708d4715fc727466b820a000a2dcd5e10afe2ac2256c6711d6d0f4e1be936f07a62942055c0ab1ea10f4e0dc832e852b0a6405d812e815702ac14a852518650a560558c091caa15fc118c5251ae102ae6048e7b09d60f4c0558231095a15842bf8a37115e23ac40488ad2212427c2318e772126506c5c78b8d12aa046cac59551268a1a9ca8d86a30daa1dfc2dc4231a0f6386c2928bd681570f4c2b08a13215215842bf8a37116e1fa445788eb101222b4231824109d60d9c849958928363a4c08c811b015636cc3bd951b277a286442d866b0da21dfc118829510ae00746098c0702a24e6c50680e31be936ce00e8c609427284c1c4856106ce29646d9858122c12e1e1be8a50895b2e1c26f8c4287a712b41e98e7d8a4a30ea1e9d09506ce45dc43288092836251c34a83d31b3912b62b0857f146e22b488484ad116e1fa445788091426424273dd08f181239f473d8c310afe15942ce88b70fd23a0273dc3890aca42b42b2857f0b3a22b4457909f10124adc73d90929cfb15848478c09213a39f485650af8a4a325a856d0ad0b02315c6cf50ad86ce4582854cc4502131604084859ca13b15848478c090afe28dc45788b710121fa4509909ca143506c7498c00942715842bf8a37116e1fa4509509d803a506c62750978a5a35da847d08f0f66302484b852d1881425e3d99095871214b434b81251b35423e847857f0f66302472a8c378a5a30da847cc09211e15842bf8a37115a442425688b70fd222bc4049091a116506c606508f981241ee2bf85611c9d3026604906e9beb23ac9bb866726de05cc1be81c11be941be2928d189813302483790778a4a343a837d55520cb14942bf8a37115e23ac4e18d2aa0bf347c69094271a31345668a8d1320b7509c6874f09875a02ec05a80f1147112b62cb93bb27361a542564c178b361f42604cc090aca305c2e98d170f6614b46894c09aa8e1ecc82d8c231832158435a869d120e3c24604505baa8e1ecc2b0905b20bd3c260a8939b01ee03cc7e781651e11417e2e98d22a0b7551c3d9857f0ac228dc456909f256e40d62928d2c9fe3049463a467786ca45da2dcc6770b7112b606284ac9fb727946ef4fd9a8121c140a1466588d219927e3c76b0a193efe3b592249f571dac2854a5191d629427d2c3752bc13e167f9924b05f214327bdc04507ed29469658a509eeb1cec7614f7187d21162178c7410e920bc27b1cf110c8d12b62bf84ac9ec3263c12b4f5d8cb24f6a7abc5f505ad3d5629685251b013d2e7a38f5d04063d4a79dd005040640f2798d167182114462ca87a90a210a8e00881bb05451e5e3cb867f25313cb6039911e9d33249c12b42f185e23a6278fc7470d7533a62928ce896e714b42928b729e2b17b4a584f11881218642864f0b8a7e478277fd55d1fe61172778c353022e263a721d1ff1c853bbe2ca93ba9d9f117422b85f122fd0d6e1ad82569d871d1c3e34ec1846a0292721ce430d653afe3a081429223134c4884ebd83fa142275dc1b9150d01fe205807e8aa7097474f868a86070c0c2a985069d73052c50649118e82244251fc227147e08822eec98f0bb9192630e86489d6b52ec12e4eb386be154ca92850a9d63150429f835c9d5f011491b4ead84660de496690f69d5350246ac48018b762002412c16d10493a9e94a825a9d4b196c3454ea383724d4c8634e9f84ba17e412b4e9b948e1a0236fd4ed0d01154e2a986df06bd3a669d281429d2f3fcc30e939924613a5688787690c3a3c542864e91851e048c1584e89888210d477c490992120ef2535c7031d1229aa747c455008a1172746c2970e760e8c18d915105a63a26a4091689d0f165433f8685140a1c2c8ac4e858a8241ba741c6250c321172570c38d070e2b82740c01d187139f61c68389188939ee0928d849ceb070c382863d1fb539c62bb85ca9cdf0b8c3984e5d8e8e0c4270bc7471c2d39669d8825a947f17cc32249b9846628fa060c0c129ba26e272bc16d28851c062698680840f0e0438082069cab1594727c367124532b665680b9004d390e11b825c8eab1e0c11987549c6f15fc2444e2d8b06552270bc50d237e49dc1344e098f621f6c31182330d65381e50289f49c07054c0a580269bfb041c6f74df7a6a6095a6fac98f04b90a8e15185c72411273e18d89ce9be715047d54def852e0c52340c6870d02)) (q (ReplayFast.packedGroup 6 0x53c09b939b075208cc78494490506431c0e9830312ae422c2b0886510d623ac445859d0afe1b4464f43038ac20c0c2bf8a37115e202447584d70da231ba181c56119c231a430586d085470f541b780ab01ce4e6c15183030a5a2774aac8cde8607039c9cd852d17ba2eb42bf8db7146d0a8e1b781090156039c134814f029206449cd8783075205ac2cd82331e124be4a2482830d2a431c3e883810fb6095c1518ddf08c22f549cd859702d615fc51b88ad221212ac1fc830287ab0dbc0c884cf07aa27744ca44cf86de0644084906f0f66158483243d582120dbc0558561099e14b40c88783075205ac5df82331e120f541c087db18f653f412b44cf8322305a25dc4cf10b506f60de8228821312fc055836f0b7212ec073939b1206158408444bb8752039ca16814f02924e6c2b08233222e05cc14194490d2a431c4de84bb0efd26f6311942d0292053c5d8477f81ce4e6c11983a9285a05240a781732892431c14181d3026e26f22dcc4bf01560dbc60381910ac231c45e0877f0cea16cc05885b9101931c6055836f180e15842c0859d115e202473b85610322039c9cd85810b3a22bc40495a9115a427ca508bb6980f0ea4073942d029e05240c8939b0466445c0b994490d2a431c25f939b0ac2328481a4bb1870243940e24b8d89be3382481c9032ab228262928cec92072ec43368bea897716041c6958b0f4a12bc25d890302021fa40488c06937b15844de838712ae2e3465c857f141228da4decce318e215fc4de8a3699f702440804cb7915e2af2650c581120e16744de8c6297fb07946fd8287047649fc3a486ae966b19c45ef4b31879252ca56ec3a3232d2ae6a508ae695571094a424aa981c2039401349a58642079404894ce86df0dbc7a8496786363f5a33cc367134a4d721eac381075608cc9ce83d50a8e001c1a386670176426c3cd89f503861bfc17143d5875608cc7438f7d213602ec0e18e0686df0f543dd836f015619e44b387c11669259e33c89498b021f044a48e1911a622bc6428ace8cf31eec33c85830f8215842d98e1917fa22bc46988091d2632e233cc7c10b060e7433c90a729d2459c1a982331a8a2aaa33cc583115a38621eac36f01560f5433c8b310a5a1edc59946798cf214b42b08add097e241c34e8b148cf3160433c852d0b662a9a4a4c5b3155119e61ce856106f208cc28a8b31002603943e287db051a0a740b98257035614b4a7d8acc87ab0dbc055894907aa19e473b8966955716cc5d743d581562aac1ea852d15712b469ce91d10cce1a1400390ab250a05cc07284789573158455c813b2112167a55cc7b719f919e62c1867887ab02ac55585610a5a42241ea8cfa955f14b465b4679901219e2555c23306f20e742b0851515561edc00980c501ca1f143ed8a47051a0a740e2817303e2095c14281ab0d2a53ec6508ab907792aae2c1852d196e26f470c49498b060e742b08949115a22bc853909f29d220248b3947f1c2208cc7498e77026e1c54555885f1c762e92555c5611c762e5a4a4c5831c310dbe55780ab0f761e2426f8b6906de2aac2c084bf1d0225221b7cb690f761e244698fa50b020dbc3058ad09a8b0c7c9474c3782760e445064aaf815614b45574b6986ea160caf04aaf955e137c7d28583154d2abe2b08379101e42242ce90df115d1a9e1c781d52a71172672b80268abf20242bc4535a20215e219dcd911b2502ae19d80ab0abe14d461c87bb186d14d62af833b015617240c885630a6614d46d884b90d42351458687b72aad17262af833b015617243dd8d7b077a22b485391651c6d1726055833b0abe17240c88c328b930e542e48db101a639ec71645c98e6e425a2afc33b0156157c61895851c762aba2afc33b015617242af86a703222da22e4c33b0d3e0e5c05585c91e1e0644486c4b91605172674b833b01560ccc34f85d32206172409b813b02ca24346684e97867630dc2b28397212e1aa47878e7b8a5a4222557c191155d38de0c88b0c83b307641374db19af61edc6bc433b897e0cea5f3c4091d612cc62968b3092cf14b42928be68b732224957433b92ce0cec6d880ab032216e2625c5250a5a312a2dccabb06ea16e24b3c0ab12ce1eec19d8db10322158471b859d0afe160458b4e378ac222bc47585d31d2d259e19d8db1015606444b34ab9915a442471b49678a5a2cc4338880f12910cee19d89670ac2160c2ce88af01561eec4758db11e62158471d8f848677259c2b085830b3a22b48538db11cf615842c1859d115e23ac4568ab90b2a3bbc3a386951e624424853846309560fe4283850d099e04dc42d833b03052ae60be8ab89e63270c62149678ac2160c2ce88ad214e259c055839522ca060c09b8f310f76459c0b2890d0ba6338a486c31f121a024476c490d8e760c7c48692309e6315842c1859d115a429c8b28bd49d7b14945904e7b8b0614b47984c2f879240624b3c0ab1cf63af4055955b1cf61eec4b3852b185d259e2b085830b3a22b484f896726413e164e18c609d7b06442958aac9cf702acaad87bb0ac239ec2e98f849cf715841ca8e2d01a639ec75e4f85832214ac5804ebd8a56355a1b7cb3506de2b4274bc9c316693a5603c8154935341044d48f5a9d23188c9cc4e818ce219d45544c298a5630a273dc3971e1e259e2958966838b05cc532825d04b6) (q (ReplayFast.packedGroup 6 0x2eac1c38bf098672fe41c68bf0983b2adc56e8aca800b001449c8bf5154a301c5c580e72736147c5f64c0787122fc662b8be4800b0ec40024bdf869611e61a9829b08f12f763c9943893eb529c69340af96c2347200ec58f06ce0e343be801d28d2219434e8025015d04167b1864c815f163c1b3856f071a0074ad3834f144e218c0578105214e000c0c24547870208cc12c90d307561e0c9ce81c313ea1ab43558a050a8e172a5ecd21320352ec61d39502975f20242f04a5f81a6297a5d6c3a72292454474887b094ef08cc1d58381002603c407287fb21a63a7c5238a6505c607c453b4791954a2d8458946f586ea1bd4a5390e10f212ea60e189992881068638585b6833f067c0d08856974b36d4a538caa97471a7445842e78d3e0b9a5cad1b507ed26ae231869d135523f634f88b08cc71a7c23184b301a6198a173c8ff108623f442982e68977163c3be84bb1c612e36a7c8a5c96d35204ac74b658372431c7518b6512392d862b78675016239dc94e847a966b08dc0d14b2784ce1ec2586c56f2b110aee15d948c95af0e0434285ef0f352af683c84371e0d2a261988add065d2a0e11983a31729293622f861b08ad07b60dc81ed25e2088c07c861924fe431a521c00d01d928de80a901908e63caa50bc24f1239283e75383531ead276638a896c8c171cd48df89630c460a5c0b583a70f06574219dc51b0676015430549d58b02201c4048811213e22bc47a9321295e16724cac239004d182e2928d7c897f04fc09e8ad2895b0df40b583a506360a5c977948105a24e949d182b90352182a1b7c31927fd0cee19d836f0f6612b402a851b097e39dc40488af157a283a25fc52d17dd0cee256833b00aa146c4ec857f146e22bc4048e7706ce57845f844ad80aa0dbc19d84ad0a3612fa486c38113a91a8e1d6891704d115864578809214112fe3d984bf0ac226543518a17121a14b4629490d875a05ac3c1890c93ab0a5c9d289d4942f2934ac88e188d4714b43518da2932b26541c4838707162a0c2968c5319e2039c009499586ce0edc296886510122a22256c33b06de015428d84ac92930df487546d1871256ca256c7830ac22b5c0b583ad095a08cc0738269050601e450b8949115e2af46d2899521c21b424a4c561101223ac3688948895b12b42bf8a43146d12b66d28c3d071212b2521c4bf0ac222bc4758a43161a1a8c6d24b0d8ac21b4256bca4d15ae0da4af04ad78cf22c9a564d3850d66188c35d479f827e1e7a50cc3171f4d0cee19d80551592146c5dd8a191ced2b260c8851b06760dbc3db8055149a38644578809159239dc5b48bf0959339dc55149d997b2137c6d2477f871e2d8219dc33b0efe2b22486c23301ce2434134477f8a3606441b780550f6e27642c1877e86770cec564c0552afd275614b83a70632275255ac1b90f060df48758235074e0a5c0b593a50386070413385c3237e37f413449d59d16068c3a281ed22910cee28d836f00aa1eec3db8191067627542c18a8286770154457852d0675290e4e18c549433202465b8d1a93bb03c413449d5946e283c3dd8d1a932b3a4c64c49499d2632ba481c23915b90dbe1b78055115b146c53f45b3852e0e940b587db046a0df49d285b2912f0d4c1a282d2906b20d444b460b948603721b7c36f00aa146c2c0801d10d6222c51b85251b2d0ff60f885ce86df01541fe836f0a3634d22e9c1251a5916ce18d8703274652040d485c322a10dbe02a81910a36568c70c88af11d6270c6e987c10a5a0dba1fec0550b360ff40cb851b0b02158425f8e190ba616cc4578c1d177623ac1d480e71386445c69986950026241c66143fd8a3606442c0856107fa149429684bf1c32174c2d988ad115e429c4758c471386240c6ff916717510ff60c885810ac2252470c85b3115e0ff455188090a2a182a4a4c5810ac212fc70c85d3115a22bc55a90a710124574a3f8e9313a92436a258a168eff15843bf813b097e167a481c94916491dfe7d28cf28c173a4c56444cf811204021eac31b170d0dbe28d8dd0867720245448d311b9e0c5c5c34303871a0e2c58642318d3a440a084c38707162b5a055c38b24590156055830301ce4e6c118833b0212133c02a87b306dd0156073939b00aa0f541c38cd71746218466843d58aca0f542dcc3670aca15fc25c916080ab15941d480e7285a053c0a48137273608cc0b982832892074c86385b909ae255c404805519a116e66498c67191a48fc50c44cf846215940848525113a35c21eacd7925c62f32118c231021241da1b7ccd9070e315c6c2433b82123d52181cf5104630644084833b0f7608c458687bb0aca0c0c1de8d7a8607160c45688af214e20248b384d719b232543e0831f06ee0a5c7078d9484630cec2b280ab021208c44868b03077a1a74457890710122b5c1ea87c1060508c62b281091c7608c219dce7b099e042461981090156160c2b2859d115a22bc8539167067614b466a433b91d62024296856506760dbc414851517a5133e0848c330a5a35dc2b28e3a87fb2cc445643d59d262b0a1b7ce9319210c0e45788ad062e52cc1fe8b0a821312fc08442a3ab220ef2084c10906de158405580e727360f5415187b306060d9c2678387278a21ac445859d0afe54f459a8eb717bd133e26789dd1719133e5d78ba50afe577a181c0e704d2) (ReplayFast.packedGroup 6 0xdb40bc880b102221341648d271a3a162c26d856689130dac2898cc5091234da051c55b0f2e028a244c55f18f109261248a7a86d70dac24e8513183e31e46888aed0ade048c34f83970efa4f9c403909f221234742c584630966122425587a710b6031427b939b1a5d144e1b5838d0a26195c1ed8c9a8caf0e341b189890a6639422b6d4d925a5144e2b68c34893b0dac24e8d11183e0e643318d1c893b163ca6d86b728d20d8c602436b86d6144c3d98d8f196a127462e45138f6634ea238cc5d1b5a26846c7436b8cee144c3988471180a274c19b836a88e31274238456d93a63012289cd8b1962316424ec38913a511c66528c0506f70e2462b436ba92a3122190c79d19a62b6c6078b4b0d3e18c447b851308e240a48d9902c85cf323c3318c9a855b0b9c987424b9c56459a124c51f2729090e09b813f285a37320ecc0e12685031e06680c70fb904ae67c856d1b8102be72b85d681530c5c14b95810c8e484c30c86ba800b001412180a903222ef2054c243032200141b58d3b06e202a46628d1d1a4e5064a1094a08153090c054800506420dac1bf878121d608ec0578d110aee14dc34182ad0f9d02a6002824306420dac1b88d3b183e08b41cb869f1bc234442bb85370cce34742c5837b198a04ac41c88cb0496092405680a907ae250c75086c70d8a0a4c14888ff093a177c421865703b10dee29b86671a76307c1cb822d06fe05ac3c08297074a1f3c381831b28761bbc41c436b800a1ecc33b432184860644121800518f21d8419080e7075202bc68887b31a760dac662828f1a3a1a748d28d2f285a053c0a485d71a4e15ac29389a31a0a2aac5a9436b800a31e412187610642048c3d98d3b0fee34745a9869d026239147c790e303950c863b0800518f20dac60f822d06423314147838f06f634ec3be8857100e27d21bdc78922150c860028c790ec2048c3d98d3b0d6a536c1bd832116a606b47c792911fd11d8600286779a6e14a4693455f8ada349a1bdc00518f2048c0988f82848700141218bbd0f822fd42948be48487065c3e0914106f62cbc1218adb1626157ca504243832e0dec8a08b2f0cee1d8459582430aee0a5c18b87911526521431887072036484c3b286ba8f23109438a8b1321ae157e58d855f11f51d860cb87c106f62cac8a08b2f16261a745658761066e525458d4761965e2c4c2c58acb0f4a23ec40494a716351bbe3be909f107e215c4ec87a08cef0dec8a08b2f156e1a7c0cb86b529bd0dee0cb87c122820deca1a86770dde33d49e5881b12024b4c6d446efa54a337497b88fb101215e46734677a28216de6eb85291b810ece9e5881b12024a949918c5885d3459c17488150eb60eca1bdc19706f616dc14b83170f8219dc3c894cb2966201c4708bdd0dde28bc37187070af236f45b886310ec21c545ec86ba8f23065c8a08dc10f8214a46eb4677832e16dc33b85b1101215e462a46ef8af239dc6bf4677a28219da2dbc197228216dc3778791194a15e459888068f2304c409183c91f051bbe65a87c11bae147c6e68dc11c56048c2bc86ef292a201c4058337214e21340c2931d018a2e0418e8bfc8d4f048c7cd45b7832e450433b83c9026216dc09186b529b63e6a33bcc5d25ea36b22dac73b03ca0c84a9580f304410ece42582c884871e4458341758b1a02aa095c58b0d521df484f883f26aa215a002c00517e204ac002836714c22f6c0ba909917f105d6073939b17da1ecc28f8bf4825700146038b8a800b0d9c121800529ae319a002c12b04860d9c00285b502ea0eec432880928361ecc6de8247103105d63d98175066e0e1c6368cf5292a339a0bac3b310ca2024a0d8ce702ea32922dac36719a60e1c2da83b28257090c1b3812b2512319a095c67714c2090c94483670f660ecc431883f1076315c353812b1b791a9e0628c4914ce3662095c269029e05242eb928918ae0ecc43488cf10c620fc6738c491b321a8409586a71ab62dc4555c4c719f520ee94487b318ae36f440cc51f1b6919de0028c350cee16d64328809283635fa121c36714c2001439882430b6a30cc1dd47f781ce07946fd952b11aa174611d90e88b6b039c9cd83a502d616643d9826910320dfc14b8f490e5208ac11c85c315561a0c62985d1084a1ab432383bb0f26199c14b837f0f02219441d85b528760b0c02082f925b21fda555c5772b2a39c438386ad0ba120661dd80e727362194404941b174a1ecc40c43658a3a2aaa121c24306ce0d941c48c67a7a230ce43288092836370484c8d98848729842cc80050e620d9c12182b106fe1e042bb859902d63d24962855b186605440a384d898674b142bb826923ea03c407b867d092d2aae28f8d668487090c1c48a791891090e1d98aab273603141214aab8f660ecc432880928362e9440cc51f1b791cc653c8d7e82eb048c1478174855b0c6c15645b798662b2a29bd5b50f9d0ac691a84fa848721944048863107e090c533950b18090ab6381829703522aaa123c2470cfa1a0c737870b0dfe16da123c5772b2a457c73887070d5a1cc2121cc9b294e36620bac84b101205e40ba82ad056214dc12382431031276e2c489da98ab312497a8d9898a719f4341826686cb0d9462e9099187d30f61af827b062930ce60292f5193524e63418e70800b001449c87b318650016002893917e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ac092888b06cb0ef46cf4363846a05c2190c6a913810b9e2928dc6858b427c34742c38afe0ab625c89228557158c9718b96852b0e54967424d871629c2121d1ff0b7643b2107c38b1375061e35080d304e2061c0e992e68413060c0c2805f8192017c39641d783ae09bc3028208840f46fc3b487d083ef0e0c1af41ed83da3a2455e41ed885e10ec21e8efa839f3c1c2148f00827f003c521412b811e02240134005800a0e0409580bf0d12433c869813f0f6e56e40e782c527da1ad480f41cf827e0644002812b027e0e0405f868921a61edc9f686b5079204c43538c9b180a2b2c1998cb4827f04ac2bb80050d1204fc29b80050256433c05f868904b617f44528235046e04fc0cb838121a607dc3b886fb0ede1d8c35a93ed026207b40a18043039e0244043820f1cb23bc431581a5082107de09f87ce83db3e6c0b38ef4827f00140cb812b070202fc34490d3219e096c09f93b7156a0b141b1413f800a0e0409580bf219e1a2486981970f66096c2fe813e83b70d944688dc8827f4cec3878e430dae46fa095c00507021e0409581ed02d604fc11981db01ce0ea44dc92851bc60a0c9ce80bb02e6188c0f3807914ca269c15d853f2b2904fe0f68191027d062e0c58f6b02ca3b2209fc3210f66090c002812b03da16cc381838105ce0934a11829503aa0e9409f922b07ee081c342853f04b20d34156413f800a0e040958243064207b42d987030f660b9ca118295049a07541d282a5027e0aac161910f03ee4ca430e81f5240201e420f83b31f8e116c6b185171ab50ece81090151f5e3e0c80b88b320450b0e3ab8fff201a40047bf87750ed6139c803900f1b8210d438f87de855704bc1618019282d04fe00283810256090c19081ed0b661c0c3d982e728460a5412681d5074a1d5c09f82d705aa0d4c3ba876b04ae029c155910f2402107c22d8d470e3a3412155cfd5201a40047bf9007201e10d4155413fa2d204bc00c829903ea0b4480690011f5a1dac09f898709c236d21d2c00d017607040fa82571ffe0d4c3ba82d700824b6214ac29516a5063e08b89e5031d0e7e05d91d8855b096c95a80bb05590c8612181ed0f9e0c84197836391923ffc173824d03aa2d4c53c8b70864307b43e78599073e05ac095800507021e0414b90eb156a4e9411a832105ae1e4c383825b04ce02ec70485c31bdd0c8608c867707760c844328baf18690c861c483bb18ae21945d78d7e852b315c5b84243800a04ac0dc82430e060c9c9a98294855b45a4078818e848700140f6812b055a0934173838f06421f3c2cc839f037205ac1c08243276e37e405d93a506c60b5c0d193f501f228821b1d16913b9090e3c98242864334dc62b8dbc85cf307c624928918ad090e002812b03720e041c785291a4e35fc845871d10ca029c4048242849b3314944824c855b05ac1d2890d0f9d07b6095800507021e040cb81ed046601d41ce8ad083db00140cb81ed02560b9c3e087b706420d8c55b8b2f16560ab45494321981e33d46738cf916961a7c3188321024a537c1db804f17290d8e1d985b685cf0e040dc8323150a2a1c05d82e706462a140dc8e8b25921bfc3838237028603e4a0592f0852b431c1938a07052a3a2a173c299025d093662b8ce68487431c2f0835327ad07b6002812b032e0c5c3e0838103da02a43db824316564b4454942438256001412183170f8207b41c080a906c616c440482e70dc61e4c21c82cd24560c5c3c08e5b263e26c41268f83202a535409293a08873001412d80a701f210e470d8b7086c7375c9688b8085cf0c5c14b8a1d290245a40978a1110be00647d141ed852e07b49648b351d15090e3c08013217e03943e2412b848606443e08243091204ac6368cb115964a943db8cb482570d8c244824305ce0e7400282330256127414784ab1b162cac2b794cd294512ae1c98951160e2c4c2b7856c893b334c56d856f29d2528a244c24305ce0e74002823304c60e043c0801314ee03943e28a83148e07140f88489183a4f8c65a4489800a090c1738a77073a08cc00980e50f8a1f6c1468381150605cc12b81ab093a291c0e281f127c61224583449d9b1e12262b794fa825704ac6eb447193e246ba173c24303220b9a1b5c20320150b9e1b1836b180a32d4565941f05cd0ede7c791b31f150dae1b1836b1b1e30d458383331ae90dae1b1856f1d26201c84f836b156e2cbca0f93b886d70d8c2b7836b06c611c21b5ce93100e427c9f6932086c71edc121c00506d608cc1218c791a2215bc1b187b31a760edc0098cc5051e12240ed83a90d2a0a0c8d289bd1a5d1226576950527950ede06280e715da54149bc43639a6e31e40028233091233141b18d3b032e56dc0ed80e7075234bc4de828286c70a3c002823307020eac74994fb0a3e201c0d58d2f299a095c7848aec84870dac24e87b30912535c26d800506d612743d984890956535c119819703b6039c1d4828303a626f41d48363076e255c431813f0486427ca508da08957535c255449d893a1f3a255cc6d13a6334a24ec36b091212741c384ab09b7315c65244ab86d60eac0028233032e039c1348283026e074c4ab449d800a08cc1c08c6d19a615bc4e98337257253ec0b580e7137206ac3518f0904ad1226002855d00250dae289836b198a344424487b31a7631e43be856f0246) (ReplayFast.packedGroup 6 0x79c5ad93dd0b7118e61f383c906ee131c34784572b0217b420582990c71195e1e493f70d1e4f7432b4205898e1f3c3e38377073a0f2429582051ec6195c347923327ba189c2864657aaba0f6404781cc83cf476c2fd8494834714ac2bb808b0d4e38540a181a30536393c5b482d281b71c2406d9393128a0b420afc3770756057c7fc822703ce095432b829b14460b8c0ec46578c020eac06d835f0e7a09ec49246398bae1252300c6ad0e8624922e1c2970a5615dc1e4839d06ee52142e186ff01ee15043a480db1242530c9c145c3852e14ac2bb839d06ee2f74a4286ff0a821d2406d814302da15648468497232649ba2a0c297073a0ddc35d885f03e207bc0a580db0a6f175c07a450188be11742808a8e8117024435384c721ca44ac357892108ca423424b83e901e202dc0458255143514ae2dd85bd12710a2e84686ae840b4724a4183531e5a5132045c1e70116056c11341c7852e2b7401d82d080ab015419d41bf8a824b7a0dec0f916b505c639484ca829f039c1d4942d029e052451c85d70b6d057e04681bc82b70a1c14186171241015602a82a50956166c07381910cc6056c14b89cf06364c0c0af859912f6258c5d8814703ca1aac4cb85d7099605c42e181bf02022d6c9ec41bf898e56b20afc31b052e198c3e6837f0aee14dc3fb8bdc82b7056c15284ab01ce057c13480550f66198c1d4865711be1a34a2c82050b7606fca268353068a4d4c16b925522d247bc0208101098e4b64300415b854a12ac0af915f01ce09a402a81c7064e14ac3b4876f0c7218fc38781430536502499f89f102b6563c14582d28a570c9c0738269037e09948df82e30dfa1dda0dfc327037e499c7fc41c7854a12ac073815f04d2198c02a83a9289a0d140e383530eea1dbca409482838f0a9425583a901ce057c13480550cc6071c4f8823d24361a8c8b495ad098e117407c93df02562d6c1a295772781071e8af826907525024930814f02921ab417186ef1fb20fb40e3415f8b3606443e685770a6e1a0c15284ab00aa1c0c1bf80e7075211e4383867702be0c9c3ba852b054a12ac3318191098e4d4407c8b5b05ae04642cd851b096a29fc2b28a2682bf0a94255859b03221f342bb87070cee0ea429b868301ce11e402a837f0cc6057c5ee470f8ed218e4150814282bf039cad684c70c8602440af8aaa8e0f0a9425583a90b3606443e6878102d60dfc2bb85370d06039c23c835f04720154a04942d1242052453587750e0e14ae3338d512b621494295838d1c26353a383c12b08124d4237dcd190d3a34b2377c99528911b5e11d82888c7718ec32081428d470d4c14b86a280ab015427595428d530d4c14d82e305091a9e0f4863b044d1a5e1a989168d1f0f24aae8e1b2466217422c40558322015233bc0e70752444446a828321ca438c31089208cc7039c1d4816b04660df401080bf250a378a32bc8df28d51816119837d10f1015602a8c168b734d4c141405580aa550211ec07b0479015615284ab0b36015412387ce8b6f08e40b8455d8aba2c7a2b3c65d0d1915764148aa0895712ac2b381510b6e157439b85b90a4a0ddc5ea83251b3e294447d93228b731cdc2b183950b0614942dc8d9f03060dd40b185e593aa05e22dcc81b1202205440493231b3e15e45f0455d8b7214942ae45b98f822f541998c028b6f1eec1ca85650b66034c5ea45b39c5a12e45ea456d8d421a7c58b45678956054408385670f761f042b683251d7a1a3c47d88eb10520ddc52884f68adb149458f4567820e552a29ac861077a14d458f4561a21e39522afc22d262115766ce83331b8d144e2bc8bb689ef149455042c38ce60dcc47e42ad8d1256e20a8c2c3020e312c25587bb09ce149419287c102a20ddc62782ad14a220542d8824518190ab63e0852505590546630856502a1139e2928ab289b71cac50844ab820e3d420a8ce3b1885041e0838151032212762928c1a891314b463d43d18a4a31d20eec1dd04e10e961ec85e52ab90c861118a252a4d08f61e88f1b237d05461908107074a06442cd84b50f660cec0c881510afe56c4292823d1a56199c717443981fe51f21dbc6a11a450e960c8954686430c840838565032240d41cb86a909723c3a190c10702a306448374107820e05442b28bff0ac20ef2161c525180105462968107064205443d98c9d0aca0d9c1614151820e15941c48151228e1a5c435812511160ef464b4151993e15fc0a84321820e42bc190837b8a4a32a2190c3670641041e2968106829b038c0a642ad874a30ea083c33b055a041c1bd43a5989a21845c4437b8a3614946234107855a0dec0838565074a31046088db707790e964a387330f6630a44c384c7047a090c8ff91f7017e1024747850d244a3f6a1bdc37b0aca273c62f889d18810dee60985b91cf90ab629683a5055a1ecc1b3837b0aca0e241dc886b11160ef46cd42ad86760ec42cd87d1055a0edc2b18389228e1a5c43581251116146c1de8d96882347ec3bf43b78ac60e248a386971bce21ac092866711160ef411e852b1a9d08f64a38733098e261c1d98269029e175c24a83e9034a119c0b8823d092e2f9c35943b3898e038c4f285d714a50ab61c481510afe2e3a0a8c52506ce15941568d9c820f0eb49cd8eef13d61d1c0a88def0632041a1d2ca1307120d9c2b283b90d2e)) (q (ReplayFast.packedGroup 6 0x34820aec6fb2205053e0108d2c820f0aac0a7810702ba0914162d4e7190a2192122c24509390576122815c85471a7460c4245829e0644122814f020e14941cb85651ca20a8c68c42ab8322053a122c14f032200840a7810709ae202443286d12069053e0a7824509cd0a8e37884d6848b09140a7836309a2135c1628806848b053c0108ebc82a31804749414f848a053c0a885830aca135c3008e7c848b053c0aec02102a231142b289be829f053c1b18333215e135c403909f2645053e2b28909004214946cf41479c06142a010c0550a5a0f443a682450aca00840ae814f028e0a8c1de8861116e128c5c842a389ee0aaa0a3c48907a214b43a685650042053c0a380e72736146c3c6414f8e9a0a8a0a3c6790cc5008619d848901c21d34296856507a20eac05f82330ac6039c13485b3004212bc25c84c10202320c555812b028e5132010c74d07560cec073826904660a0c03c8021289216742be857f18d232640a781bb0e451676073826904660eac141874d06d20084292859d116e1fa49e28c6a8043008434a80e706764e6c0f282f9077621a44359019119e222c26386c90a360ef452a45b38aca0a8e1518c9e8ac71d341e8867909a114b61e8874d0a5a12e453c8c968a5b1ecc3a6852d0aca15fcac8859c8a5b14b464e43d18e9a09141e844898e9a041c0a8848906c616cc3b08acf0ac616e48a347618e9a0d8c08385b30a5a1ecc56642ab8556327a2d9c67909131d34083824509120d8c55f87b318fa158c2d944898e9a09141b184888e9b135c40488650776091429284d7101222bc347c565077a3462102c38b040919de1c5868e848b19dc19d81910ec20de405f80750f6e0ff43dd874d0aca2abc86f8815115e0ef4562824518d11d363b08677067602fc119837904ba199c3db856506da135c9b5874c87fb0e8439b86ad07f91d863db87608f1b01545cc886119311d863dd87610f1a14b402a8b9d10c232723c6c76100aa2aba3b0c7610e9a149425c94ab1b351d860c8874d0ac614b44078a808cc7198c54c473784660de487b83471d3519de3db83630cee041c0a887bb0ec214b4566873719391d862b28acf1212327a33bc7bb0e9a135c40888f5101222bca55856306c60ef433b474d8f76135c40488af0aca0ef42968dae8e7b1874188473180da055a395c0f300011c7e5738b6115351c3e1a195aa852b297c85982948e0f048c7f846d58d123de227cc0bf0d120e0486944d18a4a2b1a253c59917621f421dbc69f076d000e00184a7019e032442d87e109f21b5426845478f060eac302939d0a8e2aa4333868517be001c85e46a987561aa21d2c1ff07491c161d1932c88730e2413740a986ee02a215dc353057500fe01f84388abf0e3c2af4249aa8609220d0c5bf03411c0eaad93cc8c730e2c31c46058176181237ec58313b512ae0a88c0486c70a9425540b981720d8a377c1ff1dfd0bc617b82f08db70df475d46c782da328a358c16d14f91aae4cf8fe28d4f1bb4986456d8ada2ac2351d4b311d11a3e1c48aba8cef32747328d9a8cc72b144308ace8caf350469694e518fd18e61cc83951845180640388090b86566a2f2c28903e224822e1d0a7213e278a0c6c367069e13d40c645b990d6222c1de8ac48b6705444848c72804b009452b459f9b662c3a18ac3a7062915067da84f3206114d67e984f32105140633386c689ef0e1c63444cfa61223a21e5c8d722c50b9e5cf915308b50b862359396848f099c8a842398cce001c5474205870e2b7a012c77d0049036e91992090c3a1172045c16f120501d63c183ab273a0df405f8075068e1d5203ac37d046602fc070860504ba3a7c06d802680ab0cec2cd82a509560154045819706fa08cc1ce8075017e0d1c74c41e783e237ba045c33b00aa166c0cb808b0f7608e40f3851b0a4a2f8a0f3c239115a08e410281e7054a12ac1ce82470b6223ac414957c848f146cabe882906e623a4170852519c908e610282e707960a94255808b064a0ddc0f38247052e08e4a6585b1263623ac37185250aca2fa41ba878c848f079c12344798ac60dd42f242478aca38ec1238525174e04ec122859f2206205435e95c685cf022ca048205054a12ac0f38479099e0b9c41488e9214e091450444798116502415284ab08f2133e358873b0472050c3c3854088f3079c2b28e3b048e20a447490a70a4a091466d42478a4a367211cc3770e0a3a32102c05509ee079c02a85650a6a149458741e781161f0402a8f508117022c19d41a3898e133a072c0e10256131c08080e51492009a0afc0e50ff5038611c80e108ce02dc05240db81ca11e2045c08b2a86166c37382a50956036c1238eef0e8e1f4435d8377079209ec72d8adc81b7550c02a954b0b361b9c15284ab0f9e1f1c60194cb0b85022e02a954b2ab6550c2cd86e7054a12ac0f380910116091c5ea87d106ee0f24300856502be1904102839101b60d4c14d82e3255203142d940dbaa86165415284ab07560154aa580db03461cf42698e22840b14b467441a38aca12e42cf408baab6024415284ab098e550c02a954b0b361b9c3e787c718060ddc1ce83c90aee14ac353808b0346385438a94d30e9a1b6c7388e9d0536199c06282d1000e0a1c108850083cf556c26395430b362dcc10283ab048e16543e883c90c02195c31c80f301f2) (ReplayFast.packedGroup 6 0x74c0c8889d0ae20cf429c8269026e0f544ce90bf2a22139a1ead08b12ae21949d384e6867b08cc01780050b020cf44ce908b1b4e21949b784e7124e2e1a19ec0050b0242fc6d384e684e3295c00287950b01034626788a68197064400285810ae20f544ce838f113a032c97184d68197227400283d5133a14b4002858106ea0e3c1da8863109e20fc2b892e50cce2194497851b017e1a8412085251ca2139c9db874d03aa09c421c80cb01a20cf4396877e87ab16043688a5f14ae15c41c4914725c621941ea84d694bf139c0c8889d07123592368c58109ee297c27390cd11ea1fa43688a5694bf297c1c48a5694bf0a5c2c08a5f14ae0dd48bb89bb10ca383c1be84d694bf0c5c3e84a578322227252ac1c11d4d0616338818494a700145fb415182a22fa2528c7d5035a20a2524d42125ed05c61ce8377052e05c41684a2f8bea0b4233ac7b30cea19cc3b08a2f0f2d02b62b8858f114e4ea427688e9015a046c09280028d971b2c9bb4a438b7650320b0cfc31f3205847794a399da2059c7b6428ba2560a2a514ce81153e19cc58546eb86ae00ec16746a797ee1bac3ea43fd800a0d8c2c186670ae20ff44698e1f11710ff61198379017e095c0d580050b060dd41b1866711664ddc477884d0f8e01d41fe88b90d4e232a513c8b90b0652ac4594a25817e2d92510c0050fa110464ed83bb10c620fc4278c5712861e3449181d50821285600281910fa1107e20f82272aba1d3205dc37d06be286c51480bb140d19ae33884ec830b0dd44e184ed275223a401990a7033e060c33581849427160c4e188d08d1f19c434746f58b02146c27386f512950dee2c0837b09cd282677894f6940f0d0c9f949fd817e12548fe95b893eb16340c141e78c02459437441db87461d240f340218042076a4f9c02127d900160108004922b008448a4991804226422edc0210bb527c60108cee93df0084a1a49eb80424c624f1c0212a252776010941e93b70084944496f804225ba4ecc021171527560108ab6939f008462d44c38042130a4e0c0211ba926fe0108d8c937b00846ba49b98042362a298c0210a61269e0108c0e93470084636499f8042334a4cec0211999265e0108cc4932b008467a4987804233da4a8c02119f1252e0108d5a928f00846bf494580422c6a4a1c02119cd24e60108d26924700846244917804236f2486c0211b7d24260108bec920f00846b1490380422c8a47ec0211a5d23de0108dc891c300846e548df8042373246ac02115f523460108b069197008456d48b980422b2a45bc02115d922ce0108b2a915f008469c48ad8042344244ec0211a09222e0108d3690f300844ce486b80422e6a430c021191d212e0108ca4907700846554839804231e2414c021196120660108cb2901f008465a47fb80422eaa3fbc02115491fd60108bda8fbf00845e847dd80422ef23edc02117c91f560108bf48fa700844a547cf80422de23e0c02116911ede0108b408f67008459d47a780422a4a3d2c02116951e860108b528f2f00845bf479180422e023c6c02116e11d860108b668e9b00845ae474380422df2391c0211b551bce0108d988de3008466e46e980423472364c02116d51a3e0108c348cf300846284663804230fa300c021183d16e60108c588b670084589459d8042326a2cdc0211b51160e0108b2c8b0300846b4457f80422cba2bec0211b1d15960108dd88ac7008462e455d80422fe229cc0211ad514b60108d528a4b00844fe451b8042351a27bc0211acd139e0108c8689af00845e344d18b1e0e2c09d947722ce0cd496d44c1a422102c22a44b984665424869400d801e003430280ec89471d1c0a342958b1a0a5224ec7432769091669584b91a42008469c849d03262bc4122813b1992128c6a087c906664bdc39d8c2111f6259c40494a718f9128e01084a31a7109160108d390326091457844b9804234e40c98af11a5604dc122c2451a82128e3dc84a2896b029409544a38a5234f224ecd2b0a2e34ca244c13d046111e6490828885bb17b493842a98f0a1e1c0a141dd83aa4022094c5f326b1047e51f864c819b0d044f740998ae20da43bd91752b4e0b741a8886310ca1ba437986690ce220fc0cf88092176047c09482a910ae026405987f50fa61f5445c80cd0d36077202fc05f03050f460108b23165e4f4c55b43bd804250bc5fc439780424ee4597437b804253946ad4365a7e251fa19dc0211b56547464d42c5858a393483342c58dc61d6c72690688557412c8178ee713e640e2151c695280905463398671179d053e33986711769041e0108dac80ab1a7c151402180aa05440c8802102a215940a781070a4a0aac48c8c9709721a7444e890718c50aae0108565029e146c50a8c7682a3053c26880210aca38ec0a790ae8043053c010837a829f05442b294e509ae202445782ab1b4e204447a93770cce048c19d814f020e1a3c0c8836308f21572155c02106c905462b2814f09ae202443285250042371c2c094e71b3a34ac3008191163d053e0a787c1029e15940108c030b020644aa5815117a9053e0a782c50556053c1b685650e0e05e4403909f0a4a3304a508d188557053c2b28539020e166c15584b4829f15942929511029d000e84f90a70efa0e649bc947f264238440cf800286c702fc87b42ab9232065a122d1030d3a))) (q (q (ReplayFast.packedGroup 6 0xddc16787a70ce6113c27681191bca51044fd87c6859f0a5c42f8377059e379408c851a859f0c5c14b8e0b032a001428a83a301521f1c29e82cf11ee4b443e742cf800a0ddc09e86731c663ee439494748547509c3c6424d90be065400281910f2e160c12685650f7614f44e080a911c218c409e8fb6849b1c543ce83991c221f1c480873b1036380447040d3915e1c8c00485830b1a0e2c1dd8a691c52218c4c380d3214e427c4e7959f03064bdc47081370aca1d1c3e8896710320934486426f8c22496a0ccc1991f05099619182ce840f13dc29c871913390776092884a83ab19cc4b4878e831f1a0c4a0414d907224e4a7288ae826b04d482b843b20b104d621a842f20c5002609a8191001229ec3a641358e9a1e543a68009026a27648a3886501c7202470687da8013064400280090f99020e1be808304b5037e1be839f0382020e507825680131d3404180090cce037a004c74d026a002404180e30ae205344ed83cf06fa04d40a688c90106276c3a683690012064400293b704ba08ac97283b50d1e19c4431899f0ec220fc9b481d5054609ba0a6c08300121d340c8800504ca038e2b880df0ce228b2041c009026a1d340c88005115a19c404180e3029a129c93885f509da046409183d5107105362cc83ad000a05ac4cb88c9029a24ec12785f924e246fc49782070fa21c5439988fd26ee23a4427818f03820a6486389e50f4209a49f2955c831f18043cf8838829b23242cc83ad000a05340c7892f040e088a0c7c005111905364648997115a180400287a103aa3ca40a6927105ba17dc96c900101fe11cc1c2414d8b320eb4497820707b1038e0c880e28107064404180e38e9a002445680c18ce22d62041c25b0e9a064400488ad0ce204d407140098322002406095b9010606e441c874d03222522041c19100121d3409a80bf0da2180437486a1018256e453890bb101a20c4403883f03561e840a6949f1ef2020c263889c829b0df455a825d132e08ac1c7932481c71804276812310724edc55a87a1132e23240ee40c183221d34004866714ed002609a874d018200240718191000a05343e840e38ae2276c72883a880131d3409a80bf01be199cadc866f0cd215c41b4846d04821dec0c88005054a0df49db825d045608dc07189db07724ba462b95a710c6219442b819f10122e1c36990bb065e00cc3ab86f900121b443018a4a81c72ad436840df8ae20da44e640c18da204d405f874d098e0eb42cc80df066e199cadc80c11ef2527c5558131031206fc0718a09031d0cde2b883690f1e13b447a81230fd2451c25540df8322001406f82658c161f4206fc0df026a276c62b86f281bf04d44ed80bf01be09a4555813718ae248c350841081bf04d42cc83ad0f06131c0c8800502d6037c07180f3017608dc3e88e7504ca1ec435986170c42117211ece35101d04d636880e70efe04d411e83370d2e1fec1c38c570fb50cde3a68571047a04d43bf86550ff6268c0918e5109da0cdc333867129f6267c0d595b88cab1d342b8877f070e19541d4cc57109504d609a8919047a242428b87da847b1d343ca877e826b1d342b880050322129c356869501ce09a448c823d0efe1e0c1d4816b0466319485f8e4724aa1f440a681352a223d6480b90190942167209ac57106d212bc2638135145b5444430477f8e9a06443bf88ad145a29ee3ee867314ef13b4538c125127128b603a88391293539449c477f83221d3437480e702d619c45b084ed0fba048c1198839148a1a5a3a6c191000a22bc3a6877f1232238428b890c8eff00143bf89868e9b00140c888af139e0e243a646b79c1a204447a8375284e3fec689418586ea28b40c2401d8d6e007242cc3891291082e34f93232206428c42c88fa8007163c00141858b1e1df42b7867106ea2e8c0c24083810618cc1054a6b8c8e29343264a6197062a545aa8b4314da2db2343c68714c1299e32f849694c30f9c8e141cf839e10f421d84231e0505d630081750cc5297e2d986a113a905d64e789d5134e0da40ba41cf839e1104215908088d300142348582895b12b457a4929951a2cf45a6833316ad242e1d382671bde24a221fc2d7052e0cba218c90b20c110b61d38b26876f0edc2168431087d295e5848d1312663602516c58f2a69270e91582d70bee25824abcb4f16aa509c122494987162a2a497d4030f612376903807b2671233633888cd1385223691492708aa717ec49f44cf899e30e43508d7a899f1a7c34e8c30895b30946a18a6d1a950ede21683b70866106c78143b79df6109c839405580aa0edc611435986b228b2234c723137e26844e740a5846a02d405284690aa50fee08c84ec87ab1e0c55a955f1291053644686d1029a0f542ce94e50de50f5630584ce829b1b441ea8df5067a053400284a724e6223400284a70d2a1dbc3ba83fa87ab1b4419e84b7029a0014253927307aa03fc818842920790fee80b84b707f615c446e88fd2a222424256883a911b1b44002888d125e37d4470492f8a3a0cf2446c191000a261c457877f870e1d3662b890c8d2f09a41d6878302d608cc85e944d218e3c2434b46d1832210e228dc67309d9133e2b886e9111a1fd221cc0050f990f56a8c842b088240ca19ec193019509c65c38864819705ac0028581005e032c61583a901ce09c426b82330506) (ReplayFast.packedGroup 6 0x2ec01f91170972029c08482cf05ba32f42c68b3f2aa6201a16ec37d17190b3e084858d059a0654302878307564e7455482330506151c03a837d014a02ec03c8269007e09141028367059e48b466b42cf8a8e0b340ca8245075618143c1939d155201d41be91170972029c2b78b0d101a22242a383ab046618143c1939d155201d41be91170972029c259847b0cce09640e18a0501fa39a2084c2cd032a18143c183ab273a2aa411982830a8e01d41be80a5017601e4134803f222e12e40538109048a2c2c102871c82130b340ca86050f060eac9ce8aa904660a0c2a3807506fa029405d807904d200fc88b84b9014e15c41678ae50212569a167c07506fa151c1d586050f064e7455491170972029c16742cd8c0a1e0c1d5939d155208cc141854700ea0df405280bb00f209a401f91170972029c0e982cd137a26dc39142cd859a160c46882cf8ae22332166c58d059a267c4db8986859b0e4409d9167102a205c4048853167e0b944df83350ade05ea05dc7c501750a161ba8a7284ab48ac112424da1e60b220f8c529121907261c88857045653320e3c17316c906667c586c11f1905c690985ce82bf065400840f79f523f9207ac2830ba20a1a029d04b0d7e4142008c15f00a6071c0b88011101e048c27686670ce20d8c2be401181ea23ec0c880110e2a384486b85b281eb014c1bc90df038d014e0af81f1038e004438a80530f661e441ba8571032219cc3c786350f4d014e0b8801103e2014c18f8769074a0c240f783c701ee386c07c80ff01ea406472f901b060e1afc13d94de81ef4a440cc40538322071c2b8837502be05c400280f7117221ac407859d00a62e8a0afc0110f561ea43a387350f0607c40e38171073a0f1c1e4824d039208cc87392f902be0c1a0e4c3c9000a0724989901d13c61c342638702839300140e483c91c3603fc39592d114a1093600293f70bda52f480e823d2956014c435423d8ce61f520f8c31d03e20c740f28005002205c412687c7134a1da41138223064203e407f8e3d026a125437a41f183ca00441ce94f30e8a168c3d480f3050a089c11085f31241071e00281c70f2e00440c88583299615943dd87471382147c47041c7800a05c440c801103fe048c0e3823d049a2fdc94d929103e23e4418f8914849b00441ce83790466192c87380f10c3e43dc74f873724e108f601d81ef05f61f8c0f88bf706f208cc18341f183fe0904a9941c782e2001440c81230022071c17d81f117ee06b4a4d41f180220bec0f7837904661f1472f8306838f00140e38bf706f20766119874a838f05c40028819024607fc12083c9038d072e82386bd209105862ba800481ef048ca55851b0fa900461e480110e0a07c40f7890f074605c40c88195000a058445c81cb10d646ac11983790f8a03dc07980f10b3a1cdc756825710c200ec02684b3143e1d3a0e5c819121e1f04382805303b2203c77787bb222216744149017203e18c424f86ca82c30654002819100221c14487817102c2072a0ecc6a326ed072e091890f038e52a4403881111ea433445387f70faa52cc3dd855c838f1e5c5fb95332b8105860ca800503e207bc0b883a3235608cc1bc87c501ee03cc07887371d5a434c12b8667007601340918a1f0e9e13b439184b3137d014e33988188023014c01f83c7002100fe1d192d680230654002805302c200440e3803f0d22278c80e405384f649fa01fc1610022175c07a81c7032a05c41d18a4700a60a0c6fd81f1007e1c340e584c70b7a1c0c3dd86ae807f37ec0ca800502e2076401f808f2a5a07241bd8633203507660ca80050202131c0e48e1b0c9a1eec95041c98f2e1ecca9787c080a7058400885d7038e065400281910d2a05c407b80f305020c4409b81c90442014c24a813107d20fb47bb85c10e220e9433a89e903b1014e11086672a5a46c41d2805307f61e5a0e4c70d1c7a089ca968494838f065400281910d2a0e8c0b882330f8a05cc52390d304ae3a7c6f186670fd6170493880c507fa428c11e856482c305c40e38353053a04b40138aa901c2264c6fd816102e63ab20b0c195000a0724126869102c2095416641618d22278c0b0425581f20952166cbf729ca1f6a12ac12305bd093640c886b09be21820e3c255032a00140c88695074605c4186830f03ca0a0413d8137235e0d7c5238783007626cc0ec82ed0dc60cfc0e380f91c36048c19b41d99172440c40741c78dc627b407d8bf7292621aa0b8c51506ee0c5c0ca800505ba046412686bb10be10940b8827b038e1b8c1669281066e499c70d4171849a1aec0f7819105ba271c42f8195000a0c5c14b8377074607644928e030f8e522c02680f502e1093616e8119032a00140c88515059e0c241268bf70fee03ac35c855d0f761a9c3ed41c783ca07bc14b82d126be071a167c2dd032a00140c88317052e0ddc1d193ff02160e3c3d4839f1c9646dc791925905a201ec14186610f8e1da40d485ff059d0e7e3d480050e761f1a1c7c297062e064416e8195000a51947ba91b685bb0ddc14b838f1bca0c5c0ca800505b90e3e1bb8317052e0b4c7d386eb032a00140c8851507461aec42f842503de516c3f187590e5226c4265827b124a1f1a19bc0eb0f2d0b3e22d841e849b0a5c18b8e0b059e093216ec2972a890b3e18b82971c16217c0ca80050322)) (q (ReplayFast.packedGroup 6 0x7848b340e9800a1604074816b2956139c40488eb167e229c9bb80a709ae199c9db85db0c9a12c2074c33d11aa004406580050b021eec29c858f1456252a008c525067a23540028581002230ac05d85390f7605aca5584e706ee0c5c14b8e0f102a459429640e79c064cca03ac07502a61ed40734075867a01d40cc80e91bb623d43f4914714ba2ab2074c0e9067a01d4256419980ea0cf433b81dc81d30d9c0a984c9067a06641c483b910ca23ac0e389bb26ee03a433389fc838f0cf457f85851aa9066619e8075155a30b44c18c270133297402fc38b1376218c43290a700bd01d603a8099041e054c073809907161ed40ee40e7838e02641c58c571ac102660e380991176054a04cc1530332039c3da8afe80eb06640e383b101322f2c5808233071600bc1038d6f070213e46a682090426322c38e80a7068e431c5b1864d00ea2a2480d42138716071c1038d6f09f2274c6a642098f7e054a103c38b038e0b746b28c8a8133054c3da809910ca081c0cc917501cd081e04c886506ce06649ae8afe8133202404c8bc9007e3224a538d5e81330664074803f040e08241c580988413066447593770cce03a401f8ddb02a6320426489fc840f2024a548ac081d303a454e405f8b1a0e2c02f9186838f081c10481c7042600745e14213838e0d9c10994770195084e10981c706ce0e3489691d284270d9c0e3858f1312082400e8c2484130d9c84c820706ce0cf45e28af70b1e51dc4c480cb184e13e489689c51aa9081e1c68db318ae353a0eecc571abd071e0a98193071a315c57c41998326054e002858106d20cf446a81dd1296081c0cc85391dde0cf446a838b000a1604017856904be139c104897b12c60c6c0a581530c464b8c26b81c702e60d1c92f420991aa0e2c6ee816a840f032c1c3821283c3163429641dda712241a0ccc38d042505ae27b816b032a341a0b5c16b1aba24cc57e416b832613da0a4c12303b903ee3df800481d32974107895d0716218c43290a7178a163410440e792fe0da4404941915f1032e0658cbb133a064c56a838b18ae332a065c1951339027e65d8d07254a2b8a029cd071a06509c684403985da014c8a980cb08be0aac01c82a907ce17ec1f585f706920d5c17c80792412083488e815505ae007c0f08781018603ec23a893480730be48a98053019611740b5830909fe140c22f80790556482410691210072027c07491c9223e055400f819501ce0cac0a4810104fa09e450d837f0f91052690a80c30ca23fda073c195003e083419381490202485406186511c0a039c88b8e5721c6469a0a4c7bf04fa03c413c835f0706096c54785f70d16469c32d8e5681d3064c04fc2f922a6014c065845d02d60c2427f850308be01e41559121013e0fa490a81990292069407485b683330be40b580792412448488f8199155505ae0b591c91c91039e235865f0dad027e8a980530196117415582f900f2448404f810101ce3cb40ccc2790331027e002830922a6014c065845d09fe140c15582f900f244844fb8207034a027c9cb420785f201e488f8155003e030c1198199832e0f0cabd835e8197014c8a98199224a081c0658193040f0be403c80390612074c09b82070e2a0bac56a8365199d0bae175885510a6206c4338335072251fc0c1858d1aad0cd61e4908b15c50aae02980390612454c17c807903a651cc3148627039e081c1e48193133a14e41c9889d0427315c4a54207826e055408985070af6164446a8539133a27bc8b3881710a60bac1728207051e139c19284d11139014e18482f900f2084c605925500a628cc2a6854f0b22165c9fc911f223a0aac0cb80050b76084c1ce8377064a4e741af92872a9a557a155c3c90651014e17c80790072044c0aa8191032610e201cc30905f201e42ca8053093a25d401c40538b2a01e446485610226055201cc309066a165417c8079093a482419380530071066689281ce80a7064c50a4039866a0be403c83090b2a12749048327041a07fc1d58337054a1e0c8a991c9223a055400f816d02264e7401c83c504f2456450d850506fe0b040cb81cf08ba03c42d2855b00a61a44547865b08da1c2c2ec81cf055606647f18f8906aa409a0ccc0f71e2606d44108823112a44f426191d7067d014e8d6819900a613940b38d5d0ebe3b8201cc78307564e740b6801f032e165424e9209041a07fc15287830202030c23692150ae607b422f855b224a119424092250f521c2c2ec91ad01ee066401c81b51042208c44a913d0986143c19fd025093e40b219bc59505f20e841919239093a495219ac3c905f20cac70e87b900110c861d5930486130be4183c15905db064c004417186f252f47a785ed02e10b7e8b286f0859f48a48bf42cd852e0e6c26d42698b66275495b857e82131a3c4e740c186ee286205dc5710586082a03ac6310c662bf46a4801d1ad900fe16681950c0a1e0c1d5939d155208cc141854700ea0df405280bb00f209a4084803f1af22c0c16e8d0c807f0b340ca86050f060eac9ce8aa904660a0c2a3807506fa029405d807904d200fc88b84b9014e15bc0608245040a569a060c6050f060eac9ce8aa90a8e01d41be9117018212e2084c6050f060eac9ce8aa90a8e01d41be91170972029c1678571119a01d4166819504661e0c1d5854706fa18149ce8aa9014a) (q (ReplayFast.packedGroup 6 0x28472980c301ba485427f8a6e81bb449404d84430c52230c08040c380a2282c724912500d6026c0f280a104fe09ec2218629118601f401d82ed0202447c0aa835f003e094406140a18886028a04dc051224a110c505809b05020284051d1ad0146072a050c629249a48ac04d827904fa00ec0288e490bfe18a410c8aa90142074412986de81430a6415c9326813748ac035820d0076014472486290bfe443c04d80a1026a11f40a584fd02d2165c06e855b0e0207420b4c09b003201ac028820d0c52230c0978364829718a49264135807617fc0288e49224a48ac04d80a1088618a4926910f0c5203c40df92ed092e142c2328ebe8143443c314807d0ae6122c2bb924d1be61d1c3a083010e76050c050866100ea1f2a050c665001203b204dd10f0c52026c0a5924c81370144724910f026a0bfc0fe8137245600ec892844300d60834314807d141617fc013809b0142287c1b0914502d238f44d882cb0eee0b140b99265249a086627f8503151d05ce062857309161f542dc888b13820ecc11683890ef622cc136817e82d3026c49d837924ca15cc1d98196826b09f4182910e81ab3b7c77086bf1dc9028e8d686bf0d824132046c62900fa1752043c08d010e009a006c0050b4e0032039c073131d010e0b98f60801b00143da800d00861a2436a84f9219e56e42fd86b50fb218341844043800a168400680f301f205841c0878102d2010c046808701220b7400882eb06b2431c12b8487043204d2021c169000a168400680f9032a03ec0b083810f02028c02180d5065e0aec49f825d1d5e08d411b86c702560cf215dc0fb000a065400680a30086035419785a1032605841c087810cfe1a143c986c71ef64fe415d94b505a60a6c532833d1e224cd215dc0f904ae0cf4044898e8087003407c8005032a03ec1c0808f0086011412d8a0726e20cf206ac00d01463ae400285a101e603e40ca80fb02c21e041788353069a08d411b8359131e380c09584d300e201bc1f8864d0a1a0c2c3a480d50662299415d959685e30d1c1c0825d04ae3a7c3c994b512e20bc449382f50a16143403882dc814700142d080f9068e05841c08781008204bcac7801f014505a600287b50326065407d838d02d20cfc092838f86ce371484c8d9a871b00143da81950a52147c6928d9707b636ea0b4c00d000a064c0ca808101f605a419fcd3115de34fc2448d1e82d30d9c1c6833f02d245d21c6cb1521322cca1c1cd1b1a6a4bdc575436594720d8e0b181651d950cde53581ec821b0d8c0b181671da50036086833702c200340f68ad701f6186c3228357a67201ec0e2d1e9031504360b0800d03da2b5c00280fb066e186c322837b0c8e064c3da86d507021e042c8840b038a04341ab86c70b9a19fc1b2893f0db6483a1abc7c502e6055408083931552263c1d790c71d6504360028161001a07b456b80fb066e186c322840b0c8e064c36a8381026204340b9812f07260402086c0050b2205843c086c7021a173411b8356838b00140b08591001a07b456b80fb066e186c322840b0c8e1b543c081c50d8e3ae414e85cd046e04c41abc365259107160028161001a07b407d8ad70c8e064c1c08173038a04041c989110f26177219bc00d08ae004400287c301f61b540c987b50a5e149c19b42ad8f6a001200cc01f003203b2006c00d055a0402006c357001a04c4a9f42ad82c20e041c1400d800a05840c9835707020034156838d07ee48ac527868504b50e3605f899b2a7d0ab60b081b91e422b5c15683f686af03ec0b0800507020d5c86787c30f361a140c9838d02020e3c19883f7072706ec46d813e871f05841c0879b0d0a433c4b090cf02c20e043cd80050f861484197829713850e361ab81610702433c527435782c20e041ab8383817e293a1bdc19500090d961c0821b0c7619fc9e1435787020d5c12b88a524550d8e7b781651d990d5e0028101032608cc11a80ed00ee032c3c9825b0436006a0f6c1ed08be00421aac1cf1a610cfe09e8d871a6200746e8433d8022193409a43379b8a34a452b801d16390cd625e80108613406c184901885770d1c1c087810f26096c06682bb0bfa3fbc37f8a3a865b3b94100900a86131afc80f42eba24e154c1f942dd8aa21354760802685572efc3e18bfa84e300240cb4213a22249341414207840e294a104c9950b3616345158916840f1c8c97a89ce83c324f48ee849083bb52ac4e741cf8a3e145c69441c7865a06660988693122a05247ce416ba95616720a9ca510e8503a648d825a819f1fec26f899e819711740e78010819311641db8010813f163c34f932307ae23fc421896c80eb0f041e3835e80a7517c3fb401384e2451a008c075002222740098d0b0f7201d40088053002201d444e80130f6a342a009c07500222274009819315c5004e009809f02d5004e00880751a06163c00980cb019228ac68440c9802201d43df889c813f05f403a801100261d5c04f401380ea00440648053002201d4067801319fd033e0088075067a2b8c1cc8d0125a60ccc47d8c15101213e45d985791a05004e680801100ea0cf45718399134226ac5b08c15018a004c5d940c9802201d444e80c90f7e3422064c33d0ae20dd4008807515c6272468092f7214a1a7447d80cf0192440c45886730e5900460ca833d11aa004406580e9102a) (ReplayFast.packedGroup 6 0x2cc7ef801105b60fac17e83931fda21fc4419105113239843938feb0d9a1dcc90242e7a3420e4a15bc2b702823f840938fe522a63f5430a80951daa01740598fdf0062004416d83eb05fa0e4c7f6887f1106441444c85ab07490ade04a8ed501663f7c0088031024e3f948a184eb07b613847f58773058e194c1bd86928283025476a80b31fbe00440938fe500ae390403d84491fc6059c7b98fdd013a3c742398140813b042c0238981004e027415b83d724d9050604a8ed501663f7c00881271fca112403d9339012a3b547ee81671ee602cc7ef8011006213ac1ed84e1243a3faa093c0951daa02cc7ef8031024e050435291c51fd63dcc90e8fdc8283025476a82cb0c5a07fc96c82e71fb9049e31680951daa0b2c22d8607023b105c7f640b3812a3b540b392471ee5025604a8fdd07c202cc2288fe5024e0bf408e875d1fd9049e1f080b3012a0b6c7ee84471fc211447f2860901fe3f8c02b8e411f42019c73f81631f52221c7b9882f057e07ec7ea81e304c60f8405984511fca111c07f8fe30d823f9c0a0850d04dd047604a82db1fba0f8405984471fc211447f2860907e603fc7f1803905fa3f547f6806907263ea44418887113220bc2d791cb03c502567ee83e10166111c7f084511fca182402283f301fe3f8c02b8e4107c63dcc0b18fa100da00e41c08fd51106221c0ce8069114210041cf84e5023a049c7f587e1246e025401381130d823f9c547877107921e4c2d087d088030f847ee87570792024419743e387c604c21f6c7671fd50f8e7ee83e10166111c7f084511fca182407f8fe3058e3fac1f18fa11cfe221446288bf03fe0f241978fc704dd0f8e92380b387c2024405983e107c6112c7f2875f1fd61d747f68fdd23123e840b18f730eae493a1f1cfe107c6184c30a8fed1faa49ac7ee43e39fc203e47ef80ff1fc63c74239803701660f841c0887f220a14a41d4438187e603fc7f183e1070212840798f46816702cc7ef43db87da0e7a059c3f301fe3f8c1f080f301f23d1c78e8097006e11cc1ff8fe108960f6c7f280f710ea21dc36087f911423f9c059839f116a090427081cb07c50ffe03184a107be0d821f9c4eb04dd0fb644f83a887d713c427983eb1fd90f861f68fe105d60f821f6c3e103fa0b247ef85431fc90fae17e8fa087c7476c7f543e181fe3f8a1efc891075d0f6e22388511fbe3d147f243d785ea0ada1eac05f1ae10c0e1c5830329562b0a181cc09007e0c0a1e7c3cf10ca2024a0d8bce879f45d41768a9e84d73eb47dd826b1e810e2644784f308610da61b3894c84ef03140bf884504ed0a4e3a18791254a1e920ebc94507aa075c1498b1d00262b1c4a2819515d2277c3da8b1e85271ee44a24013928a0f541498b1f00260f3c5908795154206e401f936f12e62aca149c945032a2ba40eb87b51289004e4a282930f6a004c5508b1f07ae1e545744293928a0f540ebc3cf1641004e4a2800d00262acc01f819516420a4c5744013928a003458f83750ef615c41be8a91054a247c1eb8ae906d20e24590917725d2379c431886510d2199c338866f0cd220fc4048831160a02fcadc8013217609743dc81ab065e046c1158b1d03ae0b6c42b86e510690f5e0ca894487ab065457443cf86d2167c5504369801a0a4e58f836921322c3a148c911031d031e2af82910526031a0f3c8f50fd223a48538263228e079a1e2cb4712de157410587f68787237c2bf953b0ac50eee00687c8877346841c643b7869a531406643b59e6a13cc78c43b38d560bac4194085883202121d7c41909850eb620c83e2875310641ef43a588320f821cfc4190a610e4e20c8404871b1064201438188320ffa1b0c4190801004621b801086b310d40084343896e004219fc52f00210cf62198010863b10f400843018a3a004217fc42b00210bc6213801085d7108c00842e9883a0042166c41b00210b2e2208010859310ec00842c58c5e004215dc36d29390ae61be8df6842744d410941e188520782159c31705990abe2ca84a282c30584a42426586ee0992137c0ff0e550186030826e8253187409441a18b9a0682140c1610b9509f62f8860c84f3165424e426d82c256520c3c395030d06362c3818c84a70e8c61e4251855228ea126cd3117de37446d98da2845b2f8c6dd8d251b66365a106ca49295107f6217801083cf079c45b41d186ea1dec73188a683971ee40bdc7bb04e104be09f8019025d05ce293801082d30e4409d81690a660ba20b4c24d0eb6256a0a5d27f11820c341a18eb4826b04d40a2c529128904d63dd88b280a71fdc2c188a711de213447987e700a622e41bb88f1107a057c18b829713aa24c40d589990181014e2c185710fee0dcc45982a50dda0abc091817b05660b243d380a70356232c18e89b500a5037627984f11f79030e30c8df081373ecc27a903a811b15cc12d95e3092d01ae02885ff07ee00ec0288e49224a110c04d862911860404035910f00fa282c05f85d7091e38f405181451362023426a9114811b18a403e9215011a19ec88a40a192221d0436c933308ce380a035c5ff00a24494221809b00d60fdc31488c3091e0402035d1250136110c31488c30202030c01d85ff00a2282c724912500d60834050827f04f618a446183650572074412888250259030e01d805114163924892806b03ca))))) (q (q (q (ReplayFast.packedGroup 6 0x51843e781590e3510ae1e482ed000a07fc71c83c10f8e17cc9fb80c30b2a10a44f881591f5d10a617680a906221d64a5c44278eea38e2084c0050211108e0029450883f01bc860441d941a30dc1ca89a688370f64a5a955c87c70bb43d387a50f220f8c3e0441985da27c41e1947f1196515c48141b385da06cc4654417a2ca041a096c12d0fe90ec61d88270825b0bb43fb938f0ff5013688792010195011e412812d009a011c5034411937e52ac4dc44078442089c026878a87bf0f7c1c644058bee3dea201c4d511510c76770831d20790a468ed829088030fb439e864487e70c7417581fd1ded0fb632680110c9d0b261648eab059637aa164c31d059237b21f5c18f04d906161cc818487c7163c61b43cf892e06fc24a933308ca121445443b993c200443264387872245b20e4c1c9100d02c63fb80b111a106463db89a70956158c0c8880513a90d6611b81a924fd0cf6465894f11710cd603483b886070c0c0fe835920790c0e81382c920510bfe9d182508193040406486510145064e3a185290f1905c601f817081bb19340088f168137037404d40af8ae6499202cc48d015d0046008805903264062008c0ff00b217c40089014859b08f44e040118c820b34892805900210b3602c86410c7e16ec51f401180220ba4776425984b23be417f907084b300441748f0080b317cc320821f00b1064e2f68193095e17c424a864107c5064e1668641066a18fc12c89b9060619cc5e98f15014e064c2b8837516120cf468993ad2b110cf631f82590c820cd40ca89b8860719042f885ed03fa40aa12cc2cd0f1218fc12c87d104b20b34320830306860cd43c482ed041d0c0e18182cd16b23c52181c259059a1e2432083350be619cc1788193070e0c0c14242f1879e2ed212cc2cd0c820cd42f985ed0bde065417889eb06f20964a55886106464d4a178c4ed0232048c430832305a90b363208343059a001439142cd8c820d0c19a84af0be217b416683eb1af10b3625785f10bda19042dd87b521c60b3493c805a859b0bc410f82cd0d7a4072178c2f10d7a40b419e8ee487d70f8c24a42cda05a0b3481b43e381f2016a178c3e3059a0bc477e43e3a0ea0cf478243e195d604ec66143d795462c446d98b28879714a45b743a998ae311a1d2c58d26ee204c8b34387a0b60912107cd79179a2c0c1078d0c870329242bc433b9a3e14a468c42df887e0cc2163d5651bdd0ade5dc85171775053e0a7824484c31c8c199856484bf0df45d441dfa84e248a0eed09f072d00260048005035a0dd40ee814903ae0494a0c92fd09da201c45986670ce219cc84f81cb11a21fdc05f8f7d04d1077609d81dd024a250a0eec13b001200140d681dd134652ac3788995041a072c4a841dd89da19cc3fd86670ce2267c05f90bb100e429c7be81b385be269a0d6c5830276261a0a6d3c11d2905260028149029a06261e48198829300140a48189035a20644d18e0d100e002485388b92796072c4c841ad829200140c494e5130e0db4a0c88071022072c84f88f50aca528419d4189921a250c425857109da0a3c15d86670ce219cc0d589472b721f6a0a6c14d031224344a1884b070e35920c4c1890cda268a0c4c25f0dee261a0b5c59b02d61c8a0a0c3412445049e0d68030823b044c9fc40e981d21252085c53509ea13c47e640b39eca13cc7a140618b720774255405980b247540c5861b24a1016e02d831d03fa3b6a02dcedf0022409a02cc05900b60bfc1748edb0be2018424187750796191404ec00d1001018602d82ff00b200c4771877505fe0ba476d88c71d8a17c44ff8ee50c1e193c322864d1dd218740ff84f11dae06cc034881d104e45cc20381de80b7016476e8011204a0cfc4718011204a231c12d88330eea169c3ea405980b23b7c17f903080b30bac18e8edc80af1ea443d4031812a3b540188757002a0b2c18e82ff00223f947f18fe11fbe186c389401580621d5c04a8ed502ce05947b98fa11fba015c7f080151fda1d743ad91bb1fca3fac443915307920b1c4178fd50ca60cc416d81ff23f1005602b80951daa3f740b38f73006200547f2845b0ebe0fb200ac0951daa3f740b38f73002a3fac1638752802b016402b8fe10062147c04a8ed502ca3e847ee91531faa18541c98887105e21fc88282fd02ce3dcc3ab8e611fbe0f24226832f1fc607fc0ef826323be3fa47fa80611e3a00547a34057812a3b540b28fa102ce3dcc0858fdd00ae3fb428282fd2879015e04a8ed51c82015c02c81671ee605947d08fdd00f6027478e802b006214a43ab875d0eb63f947f5844508920f241638fdf1fc60cc423981ff07521c9404240598062025476a805900b601747d08fd51fc23f748a98fe50eba0472018c0951daa00c40b28fa08063025476a81671ee63f740598189006102ce04a8ed502823f840598fdf024e3f9427584f11fda18643b682611fd6398443b88d907d61d4436695dd054a11c20c4c1411fc2049c7f291531faa185404a8ed500ba02cc7ef8011072621fc8828e6123ca3faa018c0951daa05047f081271fca454c7ea8615021601740598fdf0062004402b8e41013a3c7415b84771fce17b41c08155228606242758f47072621fc4408887220a1ffc3f98e612b9a02147f58fe903fe49a21c0c1411fc2049c7f291531faa185404a8ed500ba) (ReplayFast.packedGroup 6 0x2382054c9d90fea0bb43fb800517ee4594071881480930e540e88b47051a06ac1324011809200440a4404984e20124054821105da004410a8377029a06ea023c00513820b342764011800a011c13880a9009208440608119052e08541bb82d10dc603ac0f2811f000a02a402481e5008e09c410880c102320a5c10a837705a21b8c07589cf05da160c1ca94070c3a478c1cd81eb00220aa40e987c513620944115873f22a2271c09b91ef1dde2b6434a82771555011e1388047000a012405482150331011e054839b0092079430e80110552085c10a82ed000a1da43dd81270b0620642b28053139e0db404f813706c62fdc387830f06a6011a093c2ed024e22e4a7281d6824f02a43dd876f00920794093856302a712ac1068662824f02a40248211024e4dbc47d881502674c8c20b412785da277402480a9042a0f140cd80bb0aba203c0e882a7204102a6024861d04e2049c054815f03f24e640a981330c3a4e64add812882a71da442f40a9824e012430e9233241201e43b4850d015104a63ba8364824f09c402480050f8e09d494f8171024e012430e8275241201e49198271000a1f1c32385f11e9a01b417683c9203a278c2638e850a2227c489441278092187413a92b3253e09c4002914d02524aa41a9834507920b440e3406d8c9a0044322404985da065c1e48127009203cc32581d9039203e40a9820704b61eec3b78f5d057201b40c8800904d5081e093804901e6192c1bc81d903920204243820706a61eec3b7806105a604640048802840f049c02480f910a2121c01d80f30c9607640e4834705da1eec3b4807500c20a645c393f911f620544f9850d083107660e4804901f2049c138837907360c7c3b4927f2292121c12b41c9824e012407c8f1501fe054c002864d22fe191c22885c50c3207240908eef085a14fc2a58a21078e0f24249842915b10726093804901f23c540a986470c3203cc8bf800504920a1c17689f102b209ac33c851f0b71054e17681530442054c024821d043e00440938081039209c41bc80f903b201840048b65040d07261768359032e0de44c54153800a1f1c00880490122191430b83ed02a5049e02481c9024e0044048864507da185c090815382a60082124c7c702a724945104127824e01240e48e3f05da0014326808902a6056488f911d14421f1c1d0859527ee17bc0a4837705ad08f607c849882a701240e4864d08a2112c2298423024e00140a989e300123ee20a9cf0b1d0a142412441278092072471f823d052619342258271000a284401881530a3e049c761850c824f1f3c484812710750a4e008821f0122100211ec04903920bb400287c714420e9c1498011043e024478b83ed124a08f2149c1c904eb28840af80050f8e09241678eee847b0c3414e873084431eec0cb41c984e21da43ba876f0f76397c72d80491c7e02040e4815f24fe0c444d8813700a6081e13a82068393012403681bb80123eba036c2ed00da447416a81488297001408fc2ed0376160a054c2ed02b227c43ba8fae809309c40028049078202a40af8009023e052c3dd8564829701241e080a902be002408f814b05da1eec4a883c90ede0f1c0d6880f11a6157433984ed0232225c16983651e5a0a0a0d6c3750ef60a3c0e494a882970bb43dd857e823f057c1768005023e232c0a587f706f2439c32583fd01e212e20a5c2ed000a160c06885b2823f1e74002839927c651fc1188815103623ac4808723114e0ef2054c049023e1eec18f8769062204dc02980a90d76081c1e0830d024613b433381ad02964a2a0d6c22103560a340d6420785da22e440785190955014e176800500a6160a0d6c1230ae20aea08fc0490f760bb403083c9035a02a40d583c5023d02a61108e39015106b60308009040e06b40d582211c720f8a103c06105da2e1c40a820713aa51fc2b1420780c22e1c40a88fb05da27741cb916528fe041a0d6c57105da002419e81ad0b1e146420e84aa835b25444a7880e81530bb43d387d301521eda08fc9d50ac6269c4ec93cb1026229a054c0bb0f21018617680050b0606b4029c5650a32273a024c3c1023e0f2421580a900920dbc09b800504420bb40dc805302423c7c0af86fd00c204640dd887309da0e5433989d88377001410340dd8cce19740038f4880c3047c1e480490d76001414b83772a89012608f83c9085602a4110812102be01241bc81bb00c209247778e030c2e02d472140618792012408f815f000a01841768a27085602a409094f300220c2c1888e5d0dba495c4bb816b134210444304049823e057c0028061079210ac0548221024238f43c5840700920d941768005144e04dc3ac8eef02d654b406e829525ea12643ef4121800a1f1a08fc0050f8e00240a4811f024108be4df8b610e45048600281f11381047e1e4842b015208840dc82ed0242509c08f81d6824308f42768125122d047e1bb83c9085602a411081b90022047c339866f0cd21fec897839106ea1dec8b38873102a205c090811b11d6383c42990b5051a1aa4372883705ca08bc4ec411fa84e0f2421580a9044206e40029377275223a405390a705261a44521811f155603141c38942852713b41e495bc81530bb400287970f4e1d0ca5587c106ee02a41498009085e24b42f785ed28e219d41fd442f8e861e94176917f0186)) (q (ReplayFast.packedGroup 6 0x1208fc593000904263de8004820f131400240ff8b4a001207ec5a10009038e2b9800481bb07f482a40d58b4e001204ec09d11ad034e3be856b0b1a4c842e188fb100e212426e817881a30cc418440cf865e0c22064c3210009031e00285931dde4d8c21640c181f20014311857311f2299c0a140b9800a380c20140b5800a13242b987170286197c02c849681630c7416580d4815b065400240a9893e183c1ef409f87560ee2043c69d00eb4124030c6bf06d5014e00285730c2e47dc84686b2809300142b986170515011e495800480430a0c4af8288801f003c34640119f2613c47c3400f8bda17d43bb4009807a17ac1d64005802209c4004804705da0014007858311720ff4a488a12801f09c4008815f073a003c0048047000a008440c8565130e4f8c14781d329fd0086138801102be0e740078009008e0ce440781ad12a10046007800905da001400889d50ac6054c4e7401180220bb40028583001e0982008c00f05da2774008800905da22e400794a903ba201a008c00f0012011c1208011001e52a440390a7213e04ca008c8790416203a007c00502f61f44004817b000a0622004c271001e00240248047002200140108317052e0e6c8a88a110f8e1d8c39787391d160bfc9f08ff3068e03f4065402187920024056400f80120124023813700a60f245c388fb102a01840568021001e011c1be8005052e380c12f948b14a9018617683d128fe0f0a004c009026e01841d082ed008e04d401080490022001403a9315010e0f2404f955d0f6e1e5c3b08395170e19c440a93a9099a05fa04fc2ed02b216543c18021001e011c1be800501f24fe408e834702224e94170408785da002403a806100924c5409a80ff0792008402480112aba1edc3b089a10d9101d6004813700c20e841768047026a0084024837d00220c5c14b80871dde1d6404f80a301fa03fc1a38075274a070c133842d138e15ec50e84690dc6383c075881503060e5408495bc813f0a5c010804706fa001433380dd000e1a2c0118a2e810f1eb43d48bac801301841d080490022021c07e80f101f2002418b915114221ea47f980c8810f0f24023834700c20e8403a81c1010e008c14b8008810f011c03a81c307420df412e8237048e002203ac021008e0df4002825b140e28bc75340618f7600840238011000a280419180f91d4620ac9db4021801e0124023837d0022001405f802103724edc1388a010646021c75193c1144a21bc42f8061286e1eecaa6402184e2011c05f8347001e01241be82ed000a027c01480a901620c5c14b839b0dce1f1c03a93a515923bbc0108047017e004417684c70346028c8db8a16816302a41768121026a064c05880050c6208244e040b1802212c2054c09f026e011c05f8347064a02a40e580ad8092011c1768061170e23ec40a8269049606ca054c3250092011c1be82ed0f760a5c1cd93a3274a014c0d48b8711f6205442082690b6238ac2b18187020d027e02380a906a60d3411b80ad064a4e8c3dd89af013d02b602380a9046e0d34024800500120acc508831722a21f1c0f9873f04ce1a040e195b88153011c05f834706fa095c01d89b100130024894409f80921ad44f98121064a00247e2400f8092011c1be82ed001e005c00f816f046a010c01d80a91362055404f86b513e600247dd409f8152005c00f804706fa003c021803b02de08d44d88049016a431c0fa809f002200141d0892701e61eecaae874305461e5a054c047046a0df405a825d0cce05bc02482ed000a034c21c8f4902ea079c9bb40a581e6557204fc047000a02e40524049808e00fc002827111a61f1a023c005015207c405494270de609c4054804702be027c9bb88e9214e012447888cf09da04649d480a7295602c40568009002200142c6916703021e944d180c506462aac16283430d861a5425492a9050e08ec44b912528d64212058c0a905da0512056c09f05da03049d480ad01610306002822f14a502b6023827102be002404f9377019e23a44798391214e1f9c0c1812d1cee16344de40a9808e09c40af80a9013e0bb400289c11166166c1d289948153011c138815f0f7602b417680a90fed02b6004809f000a38ac4f78183102a206c475890126ee1c8c97b856481530bb40028583119616cc068857e813f001402383b105da027c2c1824514a61c8c0af83710b1a261c8b3881510125064486409f8ce60bb43fb912f008e0ec43ee815f0ff628ac3ed4047813e011c2dc800503be273a024c0110181011e056809f00220014023804901822702024c0470152027c1768673114e23c44678049116618c452f86c4809302a445388e9107e011c5a381af0362066c3398371015a00441ca81d1261613b434c869b0232031c02480c18c6212c2024c1ab015a027c52880c11329011e17680ad013e02a400280e3138222cc02387430232048c024882881c702a4056809f00220bb4002814b168e06ac19f80e30f4e02441148323144d038e33984ed0232229c474883f04e60014364804902d502b6510809f813e072c21c409f81520bb4002809f13aa273c3dd856306e619cc056409f8f7602a41b882ed000a027c2c1857f0ce615c45a381d509da06ac46581190246030445c409f81520dc497a809f0ae20b0c083409f800a01842b2805307360c7c09e809f0e76) (q (ReplayFast.packedGroup 6 0x8400783e703fe01f4096801f0082050c23281ff00e2041c07183e707d2012c8888ff301c203b2025c1ff00e24b62020c0210c52003c0ff807100fa04b400f92d8801f07fc010807d025a007c00786210c4a102431483d90246152c08381ed0b761264333846508da07fc1e481790082012c07d87711486016c0ba90e70262145c518896b1f1d016e5038241054a0c6c1be923b04ae23b411982ed04de002c28b805b12d63f2a025c3c90f921a2428b8529049901060ff81230a9611942dd810703da0f240bc8499070a012c04380fb0f321e4c197833105be0a5c020916905da09bc2f4802f00e9021e08383851b8e367404380f6809707fc091854b08ca16ec1e481790932199c3c4804b148505e60e5842d065d012e08381ed012a09043c483c908da1f2417680f303ae0a1c31c804b054a4e3418d83e500163ec2025c78900960a14383404b89da371c6538d2b1b3a0db484c400f804201f424c81ff025a007c0c78681001e012c09184670aa2041c0ff81ed24220f641e487c9032a0cba025c12308ce154408381ff222248cc7f981ed02f2012c0cac08f055d05e6777815f0f91003e09184650932041c07181ff03964844260828b02f248cc4be873b001d05e6091854b020e07b43ab855107b23eac0478107070a13ac09181ed08ce11b470181a501e644740ca83af1126441404a8e7302f240a20cac107070a11b404a8f4b1e2612948168f8f09c60f6a096c61b088a048c24c84651ab23d3203ec021003e01f407c810701c607b44fb83e708fe02dc076911125b101f60568021088a186c42880bf003e041c07181ff025a050c846865d0cb2191c0ca807d1fe610844e5419590a2109a096c44510a2041c0ff863d025a23740e29338825b041c31e85ef0bda111409a8e85025a21440ff8e3908ce102c05e832f02c3009c1578eb90f9214ac098412d88ce07fc888807d246625f405e8027055e3ae414e87c902c204c2076c12128e6102c15485c8803f07fc096885d017e07fc096885d00420f9c08380a50812103400f40a581c6050c34095ce803f07fc0968021033202941f48071222a0b640ff885d1406527c01d80ed003e136407e815481db041c176810101da42fc0ac818a825b07fc0108199014a041c09685bb081215140ca866726fe113c091855108ce07b4943812b296a0bb414c8117126e0bd40ac4195820e0652096c1ff0042041c0968199028617e40cac195093104b6071812c8333041c071861b088a17cc0a1812d88ca42349bf8144814b008408381ff033202fc052812d0dde111c7bc87170611066642e81bd03d90296010810703fe02fc074812d0d021c5c31480a5050d01c6038927a832f05b429b419581f207b2018c031296e3b620bed35d10c6427c0be858f28ee51a4a4484cf041e44b4668417188ae05c20c9c18b007254fa0c8c0d52031062681984f31f6d061e03480671f59060e2df947882f727e462b41738bda17c411e414b9a3e2b9c9528cbe827f14cc1e6410d9a462f045b08d1681df0dec10f914d04da0cc206ec0f901e612d2058c1ed0196054c01c821904a902be54783f6813f3bac0b38f948133145c0eb4093893e367a005c09307c2002c62b83511b71024e25f813d15c2315c0eb405b9ce643ec0db404b81c61884145402f815a15b402a872112d50086025802100b60114975802f00d90086025805b008a026404980d5009603e401088e70296096c1d98301067e2fba04cc05b0096011497540938396438c1fa407786ce0d3a037c3311bde0cba027c0ad0136368c5318b251a6202646e7402f80b609f402540218096016c13e805b0096011406a80210ef203e402791fd07ea4bac11185bb037e0c4c017404f8096016c3bc80f9008a038c06a83f525d616fc2dd81bf015e125c93c8fbf008e052470191a3014500be93c81488043016c025804500de024c02781e9034e04843bc80e301c203cc013802f09aa395c547846524f2011c1fa85bf00da09ec13f87a9004101b606a80a2809f016c02580d50ef203e4090804507ea4bac2dd81bf24f23952025c05b01aa013c08080dd009602b4077847f23fa21b41fa8ffd0b76032c164913702f6449420791e900f600bc27e836500da072c19882c7065d01b606a804f00b604040258ffd07ea485c87180a2809f013c03b90fd24ee0354058404f80b6035406585f105da01b41fa804f0eb203540b98301021a0d0c6cb406d80b6035406585f101e20bb48ab83f500da04fc02d85f107ea47f41768847013e14340b9833f026e47240eb81831b3608c46e241838eea16d4324870480db185c07180d500da060c0e5849708ca1aba0c1c1cb21b5052e8fe805a81bb038c929405b81ba035402d40dd81aa0c0c06a80dd0c36052a06ec06d01aa214406e418181aa40120bfc2451c1a2d3a0bdd12524f208920bcc6bf205905d61a083b681bb1dd406e40efa2ae0fbc3bc83f10b7603bc065417187e6096204fc11f0396027a02bc1210aa24ccc32f80570a1105ae80482011dc50556071816f21a1054e113806b04510536090956c81bb053417580dc829b415c174905c8297052c17581fd2049052e81882e9204d00161e78004815f02bc002414991520012046c08d000905168838004826b2394002413385560012096c6870009049e8d380048247443400241218b22) (ReplayFast.packedGroup 6 0x527c028801b10ba016c2aa811300a6249c039810080b74cfc00083f6809b0354026887d2025015606a8fb4809b0174026802080a726b4793404f810203540b880d502ca3f0406a924702ce3e5a026c7f123f1011e06a9030808b179c1d640319fe60354023804f008a00841f480e326fa035408092650346125c0df804d0256155c232803113ce0bcc12d82bf0d61013e0238ff301aa492c9be848f0202385c02695bb005e171c0008049815a0bb4494809b02f62dba023c0d500da19442028100808b03e4065404184720272018ca03293e217415a922b022e32b2013c6150c26404a00fc58d00ed005e01080910c8603540f68153019500466638d2915de28d4122400f83fe00040c185bf001e004419b806b0195004600781ff0002060c3c2803106620cbc17c829b05f6007c00881ef032e005c3e4802f04a60b0448891110195005e0f787850b9a171c37f828105220dfc150911101163dc40134011803e07fc000818300621e142e685c7246a07e400880170f9208fc140837f0826241200fc0010f0a007c91a80110f921bfc867401f9fee104c85f4011823e13ea007c00f000216fc0ff833707d2060caae832f06621e142e685c701c6004491a80c70f921a24140401186620df4065832f04662a241d1808b0ab203b4109400f800216fc0ff83370306217496c400180420004007810702e20fa406585f103fe00446ac878708ca010400f87750089007e0718121003e395c712807901c2009a022c0410002003c010810702e207fc06585f1002218dc00a885d1ab21e1c17680ad008a0d9407d876f02b24e6403c830512b20b5411d819703ed011606587692b3a1dbc09891e92b26454406d40418002003c010810702e207fc06585f1002218dc00a885d084d005605f80a4802300040ff8021020e003c76780cb02e217c490980ad008a0fa40208011065e0eec42e8015065a25e49c58297130a191c74185c50d7a05ac3e4920d0f320b7c02391690bd1011e1768049020203f409c921506be563c0234049a3ea04bc1af804785ea062a022c001001e008408380cb02e217c405681ff023e072c7678647002217140bc404183fe0cc4a5c8e38805300a4080402f823e559a008c001001e041c017901f1db2405c0089018805f0004007810703fe3b3a008c05d08da02a2000c2ed01e6035402380210112065c020800f005e11542368011014603f40008045009239b42a08a8f02261cc2024c46d001e03540208047004203cc008802f08aa000402280fd015a02240cb80490d7e15b402a90330a2e06340494049814639e481b8a8f09e613640898094808b25ac7af903707fe4102000c00f03fe03540108455014603f407980ad0112065c1f38e8f008211b43c181cb055a2a3cab080d1019e1364ac78113022a55bc1d395710046000403e838500c20622008c0ad03fe011c020800f005e107c35a81cb055a1ea43d78011008a456c0274011815a04dc7918011009234c42948d248093290453c83a903ae36e45368d9680230044056812503ae162403b81ce805f0084020804702e607fc13e80d501f212540a291710a9611946ac80490186014c007805b079205e490687c90d1200bc04d824d20a21d6c829405b83fe05cc06a827d01f205142a580c308ca35640208047092a45c402481430cce014c00780ad0712016c00687c927ea0d041db834b27260464276824514f236e202dc0ad0d1a0ab43c9802f049a41ac3ad906c809307fc23285570a9609f406a805302b21cc4088842d015a00bc3e48689258a407c9c882f52306290a023c1ff01aa003c023827d004205cc06180f9244a0512023c021015a03e400781ff01aa11541f38e8f0242010407980890092217402d80fb00de011c72a876b07b101be2a884d5037e159c06e405b801e07fc06a84551d1e0f9c07c80f30112012442e804100de154426a958f037e03741a2865d0286016c28680751816430448e80d080eb07fc1ec862b082a0b7a02dc62710de557c02d406f824207fc0a480471caa487c1ec40498242003405282dd0b8a0d74023870b0f91011692b806e8083010406a8021008a0c2407981ff001e010402480ad0042011414383e700e24f7407c82ed01aa49ac01c850d01920cbc07d808706820d3403a891b0cce002c7da80959f6e1afc7dd407581f6095c03a408781f60a1c0ff93dd222e01d652180a280e30a1c1d185e4808b02240cb80e1025601241f38045001e038c17180710242135405c934d008e16b486e407180920f9c06a80c103fe0124070812b05da01d40ac83a3010e3c8c03883e705c602b4007804101aa11b403e80110a2e075c04a88c10e421c1a04ac51f0a2e0e3c0e740878076527c9ce885c80fb03cc03e407581e60bb40568049001e01c404d83e705c607fc020826301aa11b403a83a304fe01f4a4f885d017e00347be80a50cce180c07b8087030e0e4c1ff8887105e025207bc00b1f69025673381e31ea5021e0058fb280eb0124007809b03fe03541f3804108da01d4141823310ba01f604a83851e960ffc8198203200501d606a80c080e301241f382e301aa038c30f814322561194792405b83fe0cc420d404b86ea0d9c12240498042003c06a84550083035413e8049008203cc14380650c3a0e8c23c40498bda45e2020c2e30091007e061850c801f)))) (q (q (ReplayFast.packedGroup 6 0x293400c828103da05c405e80f1014e04d42338e85015a0bb400d840b14463aa4007864712ae0584919801f065e0464ac0814110b20da200fc0ad0c8e0cbca38401b81aa008424c80f906ae05c200cc0d50042126407c81ed02e202f47bc846d015a04c43c580190036007c99c807b02520cc41b2401f8042102c75c85d6803704c406a8171015a0ca49198e392b7e027c45e85e31f2e3b2c5af8f8080330354010849901f207b405e8131026a156478580e3211a02b431d90f500320284195953e80330354010813102e24ce403d818a802b171c000809c8027174c276400b8d6a43941d1815a80130354004801b1dbd0026023801b0012002c176802b004203540488089011e11440798015131a259430e8fe304c6006400f8035002641f47b485eb00c6025c06c87fd0ffe441444083ad0a2e0d82009c035033603547ad802101aa018c04b80d90ffa1ffc88287d71102004c081836109d613cc0ab8fc8803f0354004800b0042024407980150c3a0064047801b005602244c68fe301f211440238f331e1a00f40318f37002621c48b9838d06c2184c1da91231e7100663b7914c802b03e406a8f2f01e6008400584510122011c00480d51eb6008406a8063002a0e341b0860f0c2a009c27590110ed2060c92b4015812e008406a887f110244143ff80d913524a048139043006e004e27080448017011c00482ed01aa008422a80cb01e603e4005901901aa3cbc06a903d004203543048e6b1eb63ed4031809700720e34802887f1102220c443881f0ffe228406c80131fc60e1401a85df11560cd40da81e10935004e06a8039200a0674010808901221f64501904323523e24272839f006613ac3f0810302ad002e06a80cb01f203cc010809108aa02b4004804702c6002c7f1819114063e22005c19102c6008402780911e7e06ac010806709e60d8406a800b070a49ac00a80131e5d005606a90428027008403384f306c2220c44c88810ffe035400a8f67210e025c3098012802b008403384f306c2220c44c88810ffe03543048f5b208a025c009c0d70d9d002e44288c501aa40f445f90428013064402380d50012032c016801300163f8c00a82ed015a03e400c8f3b0072042c286801f1a6a05ec6dd401f8b16007c1b3946907ae12a4714401f8b1603545758bbb07321aac34e85008033035400480cb01e602b41768015002600b4010809108aa0064011813700720a1c34a801f0b16440c4aa8a8c803f2a5c00f8b568047042c2868b3916f636cc5a8401981aa1ad4018892913522d146d98b36802b035400580090196148c06a8009019603e400980150ee202b490640158016006406a80210012115474785f7024e0034009802d003600ac00a80fd0ab608e4752401986920d6a00aca0701aa008422a85f7019602240488e8f0aa202b40798ec105ba04ac1508113021e3dec91d801500020ca42f480488017004c016802101aa0024065808901223a3c22a801b005600eca4f8a030fb217fc42e82b5024e003417680f90032199c011824f077e1f2418d802f0a92154408e80dd1c42042c150800b1ed648ac7e884e500022dba017c01b005603f40574019a93e0ad442e85ff057a035448d80cd0dc2097435a8251131e18ac00c8030802700b401080d50012032c04480911d1e115400d802b0f06072c156810906620cbc14b82ed005e0e9c07c801314061f6415e85ff10ba249c011891b03f6263c18a8eb90226016c530851f0795004e06a80090196006c015802108aa3a3c04881cb02120cc41978297005a00bc1d380f9023e1e0c044801306fa096cae8804303f6010408983148027035400480cb0042115404881cb02120cc419782ed005a00bc07c80ff055a012c8d886ab009a3dec06a8497244a0adc02880130a522a9a028c38b271229d2026c02107ce01340a78a2912660542026c0d5207d00b601080d50012032c0488455008e1dac93580ad065e0b6c17e802d0f5203cc023802101aa228c4d4861500d2078c4168885072613cc05984a91f9d00b601080910ed60cbc17b82ed05b649ac06a87c9001a21741c280f301ea462c45189a900d22a2c5a28b4328620132004c021005a1dd4047809101aa00247f185f3039a030c8bf800d015a0cbc01787c880130144010802d0eea0244004805305fa0cbc08493ee80a700b4028800900421144047804701aa409c822891309c613847c4920b20850026023802100a61dd422880d500121c5428680551226409a02ac0d50a5229e46178d308013014c023802108a2024406a800900aa1d9481384e12085015606a9044801301a40108615072621fc882845101aa0154004907e80ab01a40108615072621fc88284510122035491385d9204e00f41d64053808e0354278854109d60c1c06a82fd208901460c08021005a1dd40488089003600ac06a926b00ca00e4177861d12ca3d340af80ef0f921e0c01782532442013c0b18fb4809f03547c4404d8c2a0b9a016c01b01aa3b7a015c02101aa05bc0b6812b1bd5006e0b28055009e035404080cb0eea05c4023805d004200e400d802b1fc6519c4bc80850fde1fb440f917300420bb40ac84eb072602b42d4913a8057086c91e401b81aa00e404082db05ea0bf400d804d28ce00ac016821b23e23b1c7138053293d006e17e82f501aa00e42f881ff12f2) (ReplayFast.packedGroup 6 0x405682ed001a0ab40088ae915362bcc2bc8807213e001c55c8ad2800f0044056800501aa003c07d8021055a483433e800d0f020004333800705da0a44488801508121d2400c8a8c8023005c00880ad055a00042948d2c80331434048863b0161005e008800f01f60014341800d000202b49528017100e00641188333214a04dc062801b1982306c148829f0e9217a200dc00f01f600140068001015a15e4a538ba1170a2e4c0ed82908033003400080ad0a26346200bc399024202b417690a7213e38c49bc92d326464c8426980c50296306434a807080230ab407d800d0f12000405682ed026634a45778d3f0af2201c96a8d1e801f003400080ad055a003c5dd8d250af2201c84f8001015a0bb41c1400f8a3e0004056851701f634a2004c3f909420022005c38b0e42315c6dc400194f200041b382ed2712075a000c0ad001e006400d8db9002e0004a0481a10f91000600b801b001e006400883671b720014056800116ea002c3e4935d10c6429c00f8ceb052e1d1c7778319084a3a2c121401fa71e367200bc01b001e00646dc80050bea21bc00f802500021c245ba8771002d009607e80050cce001c05682ed01aa1e14269940914b60a6c0aa850b0f9202fc1be87550051007e00d800f003236e407e80050cce001c07180ad004202440478b750002502405081831b860cbc8ad401b8022006c43191748037006c00882ad000a1e4c00c852b01fa429c00f80050cfa1e043338007004203540128a8f09a600041f58b770812024431d80ca804b00944888ced271e367a012c02101aa00041f58de916ed006e156800d015a08b200cc2ed03ae003c05680191b720034156822c80330e2c010801903960ab43498ca71b8639444a981690a66029c6758e29122203140008aab16e9006600c802106ce04c41c580d50b1a161405589d71952313c676895301c23ae471480a702564d9200cc0051b3a367c341801e80230bb40eb400f85da075c1c587a30009002e1938016800b001400c80ad0016003c12280fb004d003e05682ed1c1a201c84f80270396145c1c1400b8042035400581bf01c6499400281250032003c1f480ad05da006c0e582ad055e091497e80111a3d006e01080d500164bb4071849708c206fc93280050ad6006400783e9015a0bb400d8579100e204484f88f5114e091407d802509762b9ca5090d715a61c540a340258a5234fa00dc00b000a006405682ed0036429c0128bc115e6348c00691650cae3df461140258032001406a800b25da006c84f80e3092e11842b580ad05da12ec5738a9b2942435c56987150049006e05688071c1a091400680fb0a5204ca005c0050ad6049400c80ad05da029c05f8177100e427c00d800b15362f041cc92d3176d002e1b8800f00320014092856b014e05dc40888f508fe02dc07c802107ce0fa407180ad01aa229c12280fb0016032c07680278a520d52005c00f01f2038c0108005024a03ec07e87810032006c2b580a702ee202c44d847f01e20f9c1f483dd08da1114004800b000e156cac78f3d1f3e145c1ff400b8ad6049405682ed0d7a002c13686e30a5213a468f8d3f15de14ec069400b815a0354098953f1f1e064c005832a803715ac0538177102223d405f80ad03960ab4122804b256213b43398bbe800b00640568005055a091400d80a7017e4ea43398bb88037008400782ed03ae02b400c8005023e34642c680d5055a09141f483e7039634a4a558c7501c6125c93281bf08c2119400d8c1b25ea45945dc8815276e20241e9817f0562000200dc0ad055a09142b8877b05da075c7be8bb9114e19cc47490a710b6459c6608267055e413c2778d24800b02b400c89d105da075c69680051772003405f82451a32083405d8c751efa306a002c0190042003c0568d2d05da075c1f380e301aa006c69286fb1a32440c8519321066604dc09d80c511f6306c66088eb114e09143c080fb004e125c0028aab00ae09b408280d0804f048401080f908fe01640f7807e80370bb40eb8019015a34b409e815c80330d9c010800f07ce0bb400c801b055a29e40eb935d10c6429c013802b1b3a0e2c2c289f5189a04dc8af8279029a050a015c021001e0bb400c80d500360ab453c836703ae4d7401388651012218c1c583e90396038c056877b295226ec59f819f014e017c93281bf17ae325c15783d2804f0bb40eb8a3d1b72017c6cb40258042003c1f480e301aa02fc046926501cd006e176801b004729e40eb401b8042003c176801900360d9c1f3838b18ae007c01280ab004633b2012c38b18ae16346cf40238042003c1f382ed0032006c00f838b18ae0d9c9ae8865004a048406a834f026e367c02f8dc70f02008c0a4850b0c4a11142058741016a028a011c021001e0fa406a81bf2b1e03e40c5401f86ce4d74431909f214e0e2c62b81210b1e26244aa94771c624de497b869509a6031461d807119b5006e1b380ad05da03540bd8b191b76163c4c49477045a311c67280bf29e203a200cc36727120262007c02101aa126407c817106ae02b407180d5211a008424c80f9149a0064140800f21ea1f240f6863b017a029c09a85591ef23c2c050814d034204dc371801b015a0bb409281d7003e0914a4c8bb8803f04fc03b401b815a0bb40758245040a0da2007c0e301aa4234010849901f2)) (q (ReplayFast.packedGroup 4 0x329c01f834701be020c0dc81c3245600141978a368017000c1c5836718ae00540058010802b000c1b3935d10c6427c1c5800118ae005400b94891ae1005e0008d84802b0034001838b18ae0074a9e8bea801f072c07d800307160d9c00080ad18ae003c52c817d1b09003e0e580fb06ce003c008c003000202b40be8d94801f000c1c58c57039603ec005c01d1b8d001e003800307160d9c9c48c57001e0034008801d001500460008d7c801f000c1b3935d10c6427c0009389001e522400e8d72801f000c1c580011b1229646e9400baa7a2fca003c2ad0006002c001838b06ce00049c48c5714b235f2002c121052e0df40568747074e29145d693a5046a385c701890a80070bb40eb8001024a02b40028ae50cd6000c122400585da008a001c00d0e3d000605682ed0002000c5748001015a001c122846f0009000e00080ad000e09141ba8571000a199c001879d09da22c409286fa8007000c00080ad000e0914002866709da004c09281cb1a51000e0018001015a001c122851f284e3492001c00f000202b40038245000a199c010937711e61f9c47490a7275213b401987070232029c1ba85711c1a046c68c858d22ca459c60d8003198234b47778eb9007e4c04072400f800202b40038245000a199c9bb88f30fce0bb47068ae8800f) (q (ReplayFast.packedGroup 3 0x1400080ad03960ab468a4003800e0014056800916c2000c0e582ad177e0914a138bb88007000c4d080ad001a091400081cb0d6e19ac60d803f0e0d00260038005015a072c156905e800f001400080ad000e003407d810d00160cec001858f0d3a4bdc8528463096623fc00487e48017000c00080ad1a1a343c1c082f0800f001400080ad048a001c68b86710025001e0018001015a06146868d0f25ee5084706400580060e2c1b38001000a1dec52c8a5d18ae218c0cf83d4800b002c15680030716000462b8d8300060d9c9ae886510120e2c62b80070016003ca9e871d13a61784053811901aa0ab400080ad17d2) (ReplayFast.packedGroup 0 0x3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33003 : (runProg 6 (evenMask 217) (s33003,get4 s33003 0) p33003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h56 h64 h72 h76 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33003 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R (R Z7568 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z992,Z4572,Z992,Z992⟩,⟨Z1787,(R Z5514 u106 106),Z1787,Z1787⟩,⟨Z2574,(R (R Z6054 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z141,Z3645,Z7770,Z141⟩,⟨Z1193,Z4724,Z1193,Z1193⟩,⟨Z1960,Z5608,Z1960,Z1960⟩,⟨Z2770,(R (R Z6488 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3885,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1401,Z5276,Z1401,Z1401⟩,⟨Z2232,(R Z5709 u103 103),Z2232,Z2232⟩,⟨Z2983,Z6848,Z2983,Z2983⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4378,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),Z5411,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),(R Z5799 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7216 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R (R (R Z7640 u24 24) u28 28) u88 88),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),(R (R Z4623 u103 103) u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1822,Z5540,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z6192 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R Z5215 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1984,(R Z5631 u103 103),Z1984,Z1984⟩,⟨(R u56 Z2797 56),Z6578,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4226 u106 106),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1448,(R Z5297 u106 106),Z1448,Z1448⟩,⟨(R u44 Z2253 44),(R Z5730 u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3016,Z6949,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4451,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),Z5443,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5823 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R Z3233 u64 64),(R (R Z7308 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R (R Z7663 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1095,(R Z4651 u106 106),Z1095,Z1095⟩,⟨(R u44 Z1838 44),(R Z5563 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2670,(R (R Z6354 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z292,Z3793,Z292,Z292⟩,⟨Z1346,Z5237,Z1346,Z1346⟩,⟨(R u56 Z2047 56),(R Z5656 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2852 56),Z6696,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z525,Z4265,Z525,Z525⟩,⟨(R u93 Z1484 93),Z5335,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z5752,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R (R Z7056 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z926,Z4506,Z926,Z926⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5463,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2509 113),(R Z5846 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3303 128),(R Z7345 u28 28),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R Z7703 u28 28),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),Z4676,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3858,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1376,Z5257,Z1376,Z1376⟩,⟨(R u44 Z2150 44),(R Z5685 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2942,(R (R Z6823 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z567 12),Z4334,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1500,Z5380,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z5773 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7116 u24 24) u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z960,Z4543,Z960,Z960⟩,⟨Z1735,(R Z5487 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R Z5988 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,(R (R Z7503 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3452,(R (R Z7573 u24 24) u88 88),(R u1 Z14 1)⟩,⟨(R (R Z1011 u24 24) u28 28),(R Z4592 u103 103),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6078,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3675,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1198 u88 88),Z4732,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1966,Z5615,Z1966,Z1966⟩,⟨Z2780,(R Z6526 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z415 1),Z3963,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1406,Z5282,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z5715,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2993 u106 106),Z6859,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 Z755 80),Z4403,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),(R Z5424 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z5806,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,(R (R Z7230 u24 24) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R (R Z7646 u24 24) u88 88),Z35⟩,⟨(R Z1041 u88 88),(R Z4630 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1826 44),(R Z5544 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),Z6212,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3741,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1317,Z5220,Z1317,Z1317⟩,⟨Z1996,(R Z5637 u106 106),Z1996,Z1996⟩,⟨Z2807,Z6594,Z2807,Z2807⟩⟩,⟨⟨(R u14 Z476 14),Z4235,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1460 u76 76),Z5302,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5735 u106 106),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3024,(R (R Z6959 u24 24) u88 88),Z3024,Z3024⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5448,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z5829 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3242 128),Z7314,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,(R (R Z7674 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R Z1117 u24 24),(R Z4656 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1850,(R Z5567 u106 106),Z1850,Z1850⟩,⟨(R Z2677 u120 120),Z6362,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z315,Z3823,Z315,Z315⟩,⟨Z1350,Z5241,Z1350,Z1350⟩,⟨(R u72 Z2071 72),Z5661,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z6752 u24 24) u88 88),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z551,(R Z4286 u106 106),Z551,Z551⟩,⟨(R u93 Z1488 93),Z5347,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5758,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,(R Z7084 u28 28),Z3045,Z3045⟩⟩,⟨⟨Z930,Z4513,Z930,Z930⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5471,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2513 113),Z5854,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z7354,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R Z7721 u28 28),(R u1 Z104 1)⟩,⟨Z1165,Z4690,Z1165,Z1165⟩,⟨(R u109 Z1917 109),(R Z5590 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2736 56),(R (R Z6462 u24 24) u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z340,Z3873,Z340,Z340⟩,⟨(R Z1383 u28 28),(R Z5261 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2161,(R Z5690 u106 106),Z2161,Z2161⟩,⟨Z2953,(R (R Z6827 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4342 u106 106),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1504 29),(R Z5391 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z5781,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3083 128),Z7149,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z969,Z4550,Z969,Z969⟩,⟨Z1751,(R Z5492 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z5996,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R (R Z7508 u24 24) u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7608,(R u65 Z21 65)⟩,⟨Z1019,Z4600,Z1019,Z1019⟩,⟨(R Z1813 u103 103),Z5529,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3689,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1266 29),(R Z5201 u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1971,Z5622,Z1971,Z1971⟩,⟨(R Z2784 u120 120),Z6540,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4202,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5286 u103 103),Z1410,Z1410⟩,⟨Z2241,Z5720,Z2241,Z2241⟩,⟨(R Z2997 u106 106),(R (R Z6905 u24 24) u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4420,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1565 29),Z5431,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z5814,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3183,(R (R Z7235 u24 24) u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R (R Z7652 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1065,(R Z4639 u103 103),Z1065,Z1065⟩,⟨Z1830,(R Z5551 u103 103),Z1830,Z1830⟩,⟨(R u56 Z2646 56),Z6238,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u14 Z267 14),Z3761,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1330 u28 28),(R Z5227 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2032,Z5644,Z2032,Z2032⟩,⟨(R Z2835 u120 120),Z6656,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4246,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1465 u76 76),Z5310,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u44 Z2263 44),Z5740,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3030,(R (R Z6977 u24 24) u88 88),Z3030,Z3030⟩⟩,⟨⟨Z896,Z4474,Z896,Z896⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R Z5836 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3263,(R (R Z7333 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R (R Z7682 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z1138,(R Z4666 u106 106),Z1138,Z1138⟩,⟨Z1860,Z5572,Z1860,Z1860⟩,⟨Z2681,(R Z6406 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z319,Z3830,Z319,Z319⟩,⟨Z1355,Z5246,Z1355,Z1355⟩,⟨Z2107,(R Z5672 u103 103),Z2107,Z2107⟩,⟨(R u49 Z2901 49),(R Z6768 u28 28),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z557,Z4302,Z557,Z557⟩,⟨(R u93 Z1492 93),Z5367,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z5762 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,Z7093,Z3049,Z3049⟩⟩,⟨⟨Z934,(R Z4525 u106 106),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5476,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z5861,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 (R Z3316 u120 120) 128),Z7374,(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7733,(R u65 Z118 65)⟩,⟨(R Z1171 u24 24),Z4700,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1936,Z5597,Z1936,Z1936⟩,⟨(R u56 Z2748 56),(R (R Z6472 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3877,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1390,Z5266,Z1390,Z1390⟩,⟨(R u44 Z2197 44),Z5695,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2963,(R Z6833 u28 28),Z2963,Z2963⟩⟩,⟨⟨(R u14 Z688 14),Z4350,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5398 u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5789 u103 103) u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u128 Z3091 128),Z7202,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z980,(R Z4558 u103 103),Z980,Z980⟩,⟨(R Z1760 u106 106),Z5497,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2551 113),Z6020,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,(R Z7513 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R (R (R Z7635 u24 24) u28 28) u88 88),(R u65 Z25 65)⟩,⟨Z1029,Z4612,Z1029,Z1029⟩,⟨Z1818,(R Z5534 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3706,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),Z5209,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R Z5626 u103 103),Z1975,Z1975⟩,⟨(R u56 Z2791 56),Z6556,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨Z1441,(R Z5292 u106 106),Z1441,Z1441⟩,⟨(R u44 Z2248 44),(R (R Z5725 u103 103) u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3006,Z6924,Z3006,Z3006⟩⟩,⟨⟨Z830,(R Z4443 u106 106),Z830,Z830⟩,⟨(R u29 Z1569 29),Z5437,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),(R (R Z5818 u103 103) u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3199 128),(R Z7243 u28 28),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R (R Z7657 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R Z4647 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5558,Z1834,Z1834⟩,⟨Z2663,(R Z6252 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z283,Z3765,Z283,Z283⟩,⟨Z1341,Z5232,Z1341,Z1341⟩,⟨(R u56 Z2038 56),Z5652,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2839 u103 103),Z6668,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z513 12),Z4251,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1474 29),Z5321,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z5745,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3034,Z7014,Z3034,Z3034⟩⟩,⟨⟨Z920,Z4494,Z920,Z920⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5457 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z5841 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3296 128),(R (R Z7338 u24 24) u88 88),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R Z7691 u28 28),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R Z4670 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,Z5578,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z6440,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3847,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1359,Z5252,Z1359,Z1359⟩,⟨(R Z2133 u106 106),Z5679,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2927 113),(R (R (R Z6818 u24 24) u28 28) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4322,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5375 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R Z5768 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R (R (R Z7107 u24 24) u28 28) u88 88),Z3054,Z3054⟩⟩,⟨⟨Z953,Z4534,Z953,Z953⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z5868,Z2522,Z2522⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7742,(R u65 Z128 65)⟩,⟨Z1186,Z4706,Z1186,Z1186⟩,⟨Z1945,Z5603,Z1945,Z1945⟩,⟨Z2752,(R (R Z6480 u24 24) u88 88),Z2752,Z2752⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3881,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1394,(R Z5270 u106 106),Z1394,Z1394⟩,⟨Z2205,Z5701,Z2205,Z2205⟩,⟨Z2970,Z6840,Z2970,Z2970⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4364,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5403,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5794 u103 103),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3105,Z7206,Z3105,Z3105⟩⟩,⟨⟨Z985,(R Z4562 u106 106),Z985,Z985⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6038,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,Z7529,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3433,(R (R Z7569 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z993,Z4580,Z993,Z993⟩,⟨Z1788,Z5515,Z1788,Z1788⟩,⟨Z2575,(R (R Z6056 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u12 Z161 12),Z3647,Z7774,(R u12 Z161 12)⟩,⟨(R Z1195 u88 88),Z4726,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,(R Z5609 u103 103),Z1962,Z1962⟩,⟨Z2777,(R Z6512 u28 28),Z2777,Z2777⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1402,(R Z5277 u103 103),Z1402,Z1402⟩,⟨Z2233,(R Z5710 u106 106),Z2233,Z2233⟩,⟨Z2985,Z6850,Z2985,Z2985⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4381,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1552 u78 78),Z5415,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2386 45),(R Z5800 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7227 u24 24) u28 28) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R (R (R Z7641 u24 24) u28 28) u88 88),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),(R (R Z4624 u103 103) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z1823 44),Z5541,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2614 113),Z6194,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z5216,Z1304,Z1304⟩,⟨Z1986,(R Z5632 u106 106),Z1986,Z1986⟩,⟨Z2801,Z6580,Z2801,Z2801⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4227 u106 106),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1450,Z5298,Z1450,Z1450⟩,⟨(R u44 Z2254 44),(R Z5731 u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3018,Z6950,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4452,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5445,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2476 80),(R Z5825 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3234 u64 64),(R Z7309 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R (R Z7664 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1101,(R Z4652 u106 106),Z1101,Z1101⟩,⟨Z1845,(R Z5564 u103 103),Z1845,Z1845⟩,⟨Z2674,(R (R Z6356 u24 24) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R Z298 u78 78),Z3794,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1347,Z5238,Z1347,Z1347⟩,⟨(R Z2052 u8 8),Z5657,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6704,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z531,Z4270,Z531,Z531⟩,⟨(R u93 Z1485 93),Z5337,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z5753 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z7060,Z3042,Z3042⟩⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨(R u80 Z1644 80),Z5464,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2510 113),(R Z5850 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3306 128),(R Z7348 u28 28),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R Z7706 u28 28),(R u1 Z101 1)⟩,⟨Z1148,Z4681,Z1148,Z1148⟩,⟨(R u45 Z1873 45),Z5587,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3861,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1380,Z5258,Z1380,Z1380⟩,⟨(R u44 Z2151 44),(R Z5686 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2946,(R (R Z6824 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4336,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1501 29),Z5381,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z5774,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3079 128),Z7132,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z962,Z4546,Z962,Z962⟩,⟨Z1736,(R Z5488 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z5990,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R (R Z7504 u24 24) u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R (R Z7574 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z4593 u106 106),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1800,(R Z5524 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z6094,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z177,Z3677,Z177,Z177⟩,⟨(R Z1199 u88 88),Z5194,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,Z5616,Z1967,Z1967⟩,⟨(R Z2781 u120 120),Z6534,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5283,Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z5716,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2994,Z6887,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z756 80),Z4404,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),Z5426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2396 45),Z5808,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3180 u64 64),(R (R Z7232 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R (R Z7647 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1042,(R Z4631 u103 103),Z1042,Z1042⟩,⟨(R u44 Z1827 44),Z5546,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2626,Z6216,Z2626,Z2626⟩⟩,⟨⟨(R u14 Z256 14),Z3756,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1327,Z5221,Z1327,Z1327⟩,⟨Z1998,Z5638,Z1998,Z1998⟩,⟨Z2828,Z6606,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z478 14),Z4236,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1462 u76 76),Z5304,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5736 u106 106),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3026,(R (R (R Z6971 u24 24) u28 28) u88 88),Z3026,Z3026⟩⟩,⟨⟨Z883,Z4467,Z883,Z883⟩,⟨(R u93 Z1594 93),Z5449,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),(R Z5830 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3243 128),Z7316,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R (R Z7675 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),(R Z4662 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,(R Z5569 u106 106),Z1854,Z1854⟩,⟨Z2678,Z6367,Z2678,Z2678⟩⟩,⟨⟨Z316,Z3826,Z316,Z316⟩,⟨Z1351,Z5242,Z1351,Z1351⟩,⟨(R u72 Z2074 72),(R Z5665 u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6753 u28 28),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z554,Z4293,Z554,Z554⟩,⟨(R u93 Z1489 93),Z5358,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5759,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,Z7085,Z3046,Z3046⟩⟩,⟨⟨Z931,Z4516,Z931,Z931⟩,⟨Z1659,Z5472,Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z5855,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3313 128),Z7358,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7727 u28 28),(R u65 Z115 65)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨(R Z1920 u103 103),(R Z5591 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,(R (R Z6463 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨Z343,Z3874,Z343,Z343⟩,⟨(R Z1384 u28 28),Z5262,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2189,(R Z5691 u106 106),Z2189,Z2189⟩,⟨Z2958,(R Z6829 u28 28),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4344 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5392 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5782,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 Z3085 128),(R (R Z7176 u24 24) u88 88),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z970,Z4551,Z970,Z970⟩,⟨Z1754,(R Z5493 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z5998,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3341,(R (R Z7509 u24 24) u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7610,(R u65 Z22 65)⟩,⟨Z1023,Z4602,Z1023,Z1023⟩,⟨(R Z1814 u103 103),Z5531,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3690,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1267 29),Z5203,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1972,Z5623,Z1972,Z1972⟩,⟨(R Z2786 u120 120),Z6546,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R Z5287 u103 103),Z1411,Z1411⟩,⟨(R u44 Z2243 44),Z5722,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z2998 u106 106),Z6907,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4422,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1566 29),Z5432,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z5815,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3195 128),(R (R Z7236 u24 24) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R (R Z7654 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R Z4640 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R Z5552 u106 106),Z1831,Z1831⟩,⟨(R u56 Z2647 56),(R (R Z6246 u24 24) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z270 u8 8),Z3762,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1333 u28 28),(R Z5228 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u56 Z2033 56),Z5645,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6660,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4247,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1468 29),Z5311,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z5741,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3031,Z6993,Z3031,Z3031⟩⟩,⟨⟨Z906,(R Z4486 u106 106),Z906,Z906⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5454,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2500 49),(R Z5837 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 Z3291 128),(R (R Z7334 u24 24) u88 88),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨Z87,Z3575,(R (R Z7683 u24 24) u88 88),Z87⟩,⟨Z1139,(R Z4667 u106 106),Z1139,Z1139⟩,⟨Z1863,Z5574,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6414,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,Z3842,Z320,Z320⟩,⟨Z1356,Z5247,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z5675,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),Z6771,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z558,Z4310,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5368,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z5763 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,(R (R Z7095 u24 24) u88 88),Z3050,Z3050⟩⟩,⟨⟨Z936,(R Z4526 u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5478,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z5862,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,Z7375,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7735,(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),Z4702,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,(R Z5600 u103 103),Z1937,Z1937⟩,⟨(R u56 Z2749 56),(R (R Z6474 u24 24) u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3878,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1391,Z5267,Z1391,Z1391⟩,⟨(R u44 Z2198 44),Z5696,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2964,(R Z6834 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R u14 Z689 14),Z4351,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u29 Z1509 29),(R Z5400 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R Z5790 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,(R (R Z7203 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z982,(R Z4559 u103 103),Z982,Z982⟩,⟨Z1761,Z5498,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6024,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R Z7516 u28 28),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R (R (R Z7637 u24 24) u28 28) u88 88),(R u65 Z26 65)⟩,⟨Z1030,Z4616,Z1030,Z1030⟩,⟨Z1819,(R Z5535 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5211,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,(R Z5627 u103 103),Z1976,Z1976⟩,⟨(R u56 Z2794 56),Z6560,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4220,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1443,(R Z5293 u106 106),Z1443,Z1443⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5726 u103 103),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3009,Z6946,Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R (R Z5820 u103 103) u106 106),Z2435,Z2435⟩,⟨Z3209,(R Z7244 u28 28),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R (R Z7658 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R Z4648 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),(R (R Z5559 u103 103) u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2664,Z6258,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z285 72),Z3767,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1342,Z5233,Z1342,Z1342⟩,⟨Z2041,Z5653,Z2041,Z2041⟩,⟨(R u56 Z2841 56),Z6676,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u12 Z518 12),Z4252,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1476 29),Z5322,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),Z5746,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,(R Z7042 u28 28),Z3035,Z3035⟩⟩,⟨⟨Z921,Z4495,Z921,Z921⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5458,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z5842 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3297 128),(R (R Z7339 u24 24) u88 88),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R Z7692 u28 28),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R Z4671 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1868 u108 108),Z5579,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),(R (R (R Z6450 u24 24) u28 28) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3848,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨(R u44 Z2139 44),(R (R Z5680 u103 103) u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2933 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z5376,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z5769 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u44 Z3055 44),(R (R Z7110 u24 24) u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z954,Z4535,Z954,Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z5964,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z7495,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7744,(R u65 Z129 65)⟩,⟨Z1187,Z4707,Z1187,Z1187⟩,⟨Z1948,Z5605,Z1948,Z1948⟩,⟨Z2754,(R (R Z6482 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z392 72),Z3882,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1395,Z5272,Z1395,Z1395⟩,⟨Z2209,Z5705,Z2209,Z2209⟩,⟨Z2973,Z6842,Z2973,Z2973⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4366,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5407,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R Z5795 u103 103),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7212,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z986,(R Z4564 u106 106),Z986,Z986⟩,⟨Z1770,Z5506,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6046,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3382,Z7533,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R (R Z7570 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z999,Z4584,Z999,Z999⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R Z6058 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3649,Z7782,(R Z164 u8 8)⟩,⟨(R Z1196 u88 88),Z4730,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1963,(R Z5610 u106 106),Z1963,Z1963⟩,⟨Z2778,(R Z6522 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),(R Z3942 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R Z5278 u106 106),Z1403,Z1403⟩,⟨Z2235,Z5712,Z2235,Z2235⟩,⟨Z2987,Z6851,Z2987,Z2987⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4392 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨(R u45 Z2393 45),(R Z5801 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7228 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R (R Z7643 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),(R Z4626 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1824,Z5542,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6196,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,Z3735,Z244,Z244⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨Z1987,(R Z5633 u106 106),Z1987,Z1987⟩,⟨Z2803,Z6584,Z2803,Z2803⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4228 u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1452,Z5300,Z1452,Z1452⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5732 u106 106),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3022,Z6956,Z3022,Z3022⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4458,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5446 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5826 u103 103),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R Z3235 u64 64),Z7310,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,(R (R Z7665 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1105,(R Z4654 u106 106),Z1105,Z1105⟩,⟨Z1847,(R Z5565 u103 103),Z1847,Z1847⟩,⟨(R Z2675 u120 120),(R Z6358 u28 28),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1348,(R Z5239 u103 103),Z1348,Z1348⟩,⟨Z2067,Z5658,Z2067,Z2067⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z6719 u24 24) u88 88),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z538,Z4278,Z538,Z538⟩,⟨(R u93 Z1486 93),Z5339,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R Z5754 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,Z7082,Z3043,Z3043⟩⟩,⟨⟨Z928,Z4511,Z928,Z928⟩,⟨(R u128 Z1645 128),(R Z5465 u103 103),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2511 113),(R Z5851 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3309 128),(R Z7349 u28 28),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R Z7707 u28 28),(R u1 Z102 1)⟩,⟨Z1160,Z4682,Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z5588,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R (R Z6458 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z332 72),Z3866,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1381 u28 28),Z5259,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 Z2152 44),(R Z5687 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2947,(R (R Z6825 u24 24) u88 88),Z2947,Z2947⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4338 u103 103),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1502 29),(R Z5383 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5776,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3080,Z7137,Z3080,Z3080⟩⟩,⟨⟨Z967,Z4547,Z967,Z967⟩,⟨Z1737,(R Z5489 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z5992,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3335,(R (R Z7506 u24 24) u88 88),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R Z7575 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z1017,(R Z4594 u106 106),Z1017,Z1017⟩,⟨Z1801,(R Z5525 u106 106),Z1801,Z1801⟩,⟨(R u49 Z2586 49),Z6106,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3680,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1254,Z5197,Z1254,Z1254⟩,⟨Z1968,(R Z5617 u103 103),Z1968,Z1968⟩,⟨(R Z2782 u120 120),Z6536,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5284,Z1408,Z1408⟩,⟨(R Z2239 u108 108),(R Z5717 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2995 u106 106),Z6893,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u80 Z758 80),Z4410,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1557 29),Z5429,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2397 45),Z5809,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3181 u64 64),(R (R Z7233 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R (R Z7648 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R Z4632 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5549,Z1828,Z1828⟩,⟨Z2628,Z6220,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z264 14),Z3758,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1328 u28 28),Z5225,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2001,Z5640,Z2001,Z2001⟩,⟨Z2831,Z6614,Z2831,Z2831⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4242,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1463 u76 76),Z5305,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5737 u106 106),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3028,(R (R Z6973 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨Z894,Z4468,Z894,Z894⟩,⟨(R u93 Z1595 93),Z5451,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),(R Z5831 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3245 128),(R (R Z7320 u24 24) u88 88),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R (R Z7678 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1127,(R Z4663 u106 106),Z1127,Z1127⟩,⟨Z1856,(R Z5570 u106 106),Z1856,Z1856⟩,⟨(R Z2679 u120 120),(R (R Z6402 u24 24) u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z317,Z3827,Z317,Z317⟩,⟨Z1353,Z5244,Z1353,Z1353⟩,⟨(R (R Z2077 u103 103) u120 120),Z5667,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2893,Z6756,Z2893,Z2893⟩⟩,⟨⟨Z555,Z4294,Z555,Z555⟩,⟨(R u93 Z1490 93),(R Z5365 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5760,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,Z7086,Z3047,Z3047⟩⟩,⟨⟨Z932,(R Z4522 u103 103),Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z5856,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7362,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7728 u28 28),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),Z4698,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨Z2743,(R (R Z6464 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R Z352 u103 103),Z3875,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1385 u28 28),Z5263,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u44 Z2191 44),(R Z5692 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2959,(R Z6830 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4346,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5394 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2337 45),Z5787,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3087,(R Z7177 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z971,Z4556,Z971,Z971⟩,⟨Z1757,Z5494,Z1757,Z1757⟩,⟨(R u113 Z2549 113),Z6006,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,(R (R Z7510 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R (R (R Z7633 u24 24) u28 28) u88 88),(R u65 Z23 65)⟩,⟨Z1024,Z4603,Z1024,Z1024⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3691,Z194,Z194⟩,⟨Z1278,Z5205,Z1278,Z1278⟩,⟨Z1973,Z5624,Z1973,Z1973⟩,⟨Z2787,Z6548,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5289 u103 103),Z1412,Z1412⟩,⟨(R u44 Z2245 44),Z5723,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2999,Z6909,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4426,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1567 29),Z5434,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z5816,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3197 128),(R Z7238 u28 28),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R (R Z7655 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R Z4642 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),Z5554,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2652,(R (R Z6248 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u72 Z276 72),Z3763,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1335,Z5229,Z1335,Z1335⟩,⟨Z2035,Z5646,Z2035,Z2035⟩,⟨(R (R Z2837 u103 103) u120 120),Z6664,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4248,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1469 29),Z5312,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z5742,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3032,Z7001,Z3032,Z3032⟩⟩,⟨⟨Z907,(R Z4487 u106 106),Z907,Z907⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5455,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2502 49),(R Z5838 u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u128 Z3293 128),(R (R Z7335 u24 24) u88 88),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R Z7688 u28 28),Z88⟩,⟨Z1140,(R Z4668 u106 106),Z1140,Z1140⟩,⟨(R Z1865 u108 108),Z5575,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2694 49),Z6426,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3843,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1357,Z5248,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z5677,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z559 u76 76),Z4313,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),Z5370,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z5766 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,Z7099,Z3051,Z3051⟩⟩,⟨⟨Z941,(R Z4527 u106 106),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5479,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z5866,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,(R (R Z7489 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7736,(R u65 Z126 65)⟩,⟨(R Z1173 u24 24),Z4703,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1940,(R Z5601 u106 106),Z1940,Z1940⟩,⟨(R u56 Z2750 56),(R (R Z6476 u24 24) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3879,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1392,Z5268,Z1392,Z1392⟩,⟨(R u44 Z2199 44),Z5699,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2965,(R Z6835 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4352,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5401 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2358 109),(R Z5791 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3096 128),(R Z7204 u28 28),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z983,(R Z4560 u103 103),Z983,Z983⟩,⟨(R Z1762 u106 106),Z5500,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2553 113),Z6030,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,Z7522,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R (R (R Z7638 u24 24) u28 28) u88 88),(R u65 Z27 65)⟩,⟨Z1031,Z4620,Z1031,Z1031⟩,⟨(R u44 Z1820 44),Z5536,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2605 113),(R Z6190 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5212,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1981,(R Z5629 u103 103),Z1981,Z1981⟩,⟨(R u56 Z2795 56),Z6570,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4224 u103 103),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1444,(R Z5295 u106 106),Z1444,Z1444⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5727 u103 103),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3011,(R (R Z6947 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4449,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5440,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5821 u103 103) u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,(R Z7245 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R (R Z7661 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),(R Z4649 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1836 44),(R Z5560 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z6270,Z2668,Z2668⟩⟩,⟨⟨(R u72 Z286 72),Z3771,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1344,Z5234,Z1344,Z1344⟩,⟨(R u56 Z2042 56),Z5654,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2843 56),Z6680,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u12 Z519 12),Z4254,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1477 29),Z5329,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5750,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,Z7048,Z3037,Z3037⟩⟩,⟨⟨Z923,Z4496,Z923,Z923⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5459,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z5844 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3300 128),(R (R Z7341 u24 24) u88 88),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R Z7697 u28 28),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R Z4672 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1869 u108 108),Z5580,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),(R (R (R Z6451 u24 24) u28 28) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3854,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1374,Z5255,Z1374,Z1374⟩,⟨(R u44 Z2140 44),(R Z5682 u103 103),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2934 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4329,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),Z5377,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z5771 u106 106),Z2329,Z2329⟩,⟨(R u44 Z3060 44),(R (R Z7112 u24 24) u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z955,Z4536,Z955,Z955⟩,⟨Z1712,(R Z5485 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R (R Z5982 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,(R (R (R Z7501 u24 24) u28 28) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,Z7745,(R u65 Z130 65)⟩,⟨Z1191,Z4708,Z1191,Z1191⟩,⟨Z1956,Z5606,Z1956,Z1956⟩,⟨Z2768,(R (R Z6484 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3883,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1396,Z5274,Z1396,Z1396⟩,⟨Z2229,Z5706,Z2229,Z2229⟩,⟨Z2976,Z6843,Z2976,Z2976⟩⟩,⟨⟨Z724,Z4370,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5409,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z5796 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7213,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z988,Z4569,Z988,Z988⟩,⟨Z1784,Z5508,Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z6048,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R (R Z7572 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z1005,Z4588,Z1005,Z1005⟩,⟨Z1791,Z5520,Z1791,Z1791⟩,⟨(R u49 Z2577 49),Z6066,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3651,Z7806,(R u72 Z173 72)⟩,⟨(R Z1197 u88 88),Z4731,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1964,Z5612,Z1964,Z1964⟩,⟨Z2779,(R Z6524 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z414 1),(R Z3946 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z5280,Z1404,Z1404⟩,⟨(R Z2236 u108 108),Z5714,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2990,Z6857,Z2990,Z2990⟩⟩,⟨⟨(R Z750 u13 13),Z4402,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1554 29),(R Z5423 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z5804,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7229 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7644 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),(R Z4628 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1825,(R Z5543 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6202,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨Z1316,Z5219,Z1316,Z1316⟩,⟨Z1993,(R Z5636 u106 106),Z1993,Z1993⟩,⟨Z2804,Z6586,Z2804,Z2804⟩⟩,⟨⟨(R u12 Z474 12),Z4230,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1454,Z5301,Z1454,Z1454⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5733 u106 106),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3023,Z6957,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4462,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5447 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5827 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3237,Z7311,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R (R Z7673 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1114,(R Z4655 u106 106),Z1114,Z1114⟩,⟨Z1848,(R Z5566 u106 106),Z1848,Z1848⟩,⟨(R Z2676 u120 120),(R Z6360 u28 28),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z314,Z3806,Z314,Z314⟩,⟨Z1349,(R Z5240 u106 106),Z1349,Z1349⟩,⟨(R u72 Z2069 72),Z5660,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6723,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z550,(R Z4282 u103 103),Z550,Z550⟩,⟨(R u93 Z1487 93),(R Z5345 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z5756,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R (R Z7083 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z929,Z4512,Z929,Z929⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5468,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2512 113),(R Z5852 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 (R Z3311 u120 120) 128),(R Z7351 u28 28),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R Z7720 u28 28),(R u1 Z103 1)⟩,⟨Z1161,Z4686,Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5589,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z6460 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z334 72),Z3868,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1382 u28 28),(R Z5260 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2156,(R Z5688 u106 106),Z2156,Z2156⟩,⟨Z2952,(R (R Z6826 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4340 u103 103),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5385,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2334 45),Z5780,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3082,Z7146,Z3082,Z3082⟩⟩,⟨⟨Z968,Z4548,Z968,Z968⟩,⟨Z1750,(R Z5491 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z5994,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R (R Z7507 u24 24) u88 88),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z7576 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z1018,(R Z4596 u106 106),Z1018,Z1018⟩,⟨(R Z1812 u103 103),Z5527,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6114,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3684,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),Z5198,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z5620,Z1969,Z1969⟩,⟨(R Z2783 u120 120),Z6538,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4200,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R Z5285 u103 103) u106 106),Z1409,Z1409⟩,⟨(R Z2240 u108 108),(R Z5718 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2996 u106 106),Z6903,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z776,Z4416,Z776,Z776⟩,⟨(R u29 Z1564 29),Z5430,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z5810,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3182 u64 64),(R (R Z7234 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R (R Z7649 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),(R Z4638 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1829 44),Z5550,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2645 56),Z6228,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u14 Z265 14),Z3759,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1329 u28 28),Z5226,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,⟨(R (R Z2834 u103 103) u120 120),Z6616,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4243,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1464 u76 76),Z5306,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5738,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3029,(R (R Z6974 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨Z895,Z4470,Z895,Z895⟩,⟨Z1604,Z5452,Z1604,Z1604⟩,⟨(R u49 Z2496 49),(R Z5835 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3246 128),(R (R (R Z7332 u24 24) u28 28) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R (R Z7680 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1128,(R Z4664 u106 106),Z1128,Z1128⟩,⟨Z1857,(R Z5571 u106 106),Z1857,Z1857⟩,⟨(R Z2680 u120 120),(R (R Z6404 u24 24) u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z318,Z3829,Z318,Z318⟩,⟨Z1354,Z5245,Z1354,Z1354⟩,⟨Z2083,Z5671,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R (R Z6767 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,Z4296,Z556,Z556⟩,⟨(R u93 Z1491 93),(R Z5366 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R Z5761 u103 103) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,Z7089,Z3048,Z3048⟩⟩,⟨⟨Z933,(R Z4523 u103 103),Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5474 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z5860,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 (R Z3315 u120 120) 128),Z7373,(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7730 u28 28),(R u65 Z117 65)⟩,⟨(R Z1170 u24 24),Z4699,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1934,Z5596,Z1934,Z1934⟩,⟨(R u56 Z2745 56),(R (R Z6470 u24 24) u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3876,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨(R u44 Z2192 44),Z5693,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2962,(R Z6831 u28 28),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4349,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5397 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5788,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u128 Z3089 128),Z7180,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z979,(R Z4557 u103 103),Z979,Z979⟩,⟨(R Z1759 u106 106),Z5496,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2550 113),Z6008,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,(R Z7512 u28 28),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R (R Z7634 u24 24) u28 28) u88 88),(R u65 Z24 65)⟩,⟨Z1025,Z4604,Z1025,Z1025⟩,⟨(R Z1817 u103 103),Z5533,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6134,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3704,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5207,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,(R (R Z5625 u103 103) u106 106),Z1974,Z1974⟩,⟨(R u56 Z2789 56),Z6552,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨Z1440,(R Z5291 u103 103),Z1440,Z1440⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5724,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3005,Z6918,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4442 u106 106),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1568 29),(R Z5435 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),(R (R Z5817 u103 103) u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3198 128),(R Z7240 u28 28),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R (R Z7656 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R Z4644 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),Z5556,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2662,(R Z6250 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z277 72),Z3764,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨(R u56 Z2036 56),Z5650,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6666,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨(R u29 Z1473 29),Z5313,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z5744,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3033,Z7013,Z3033,Z3033⟩⟩,⟨⟨Z908,Z4490,Z908,Z908⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5456 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2504 49),(R Z5840 u106 106),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R u128 Z3294 128),(R (R Z7337 u24 24) u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R Z7689 u28 28),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R Z4669 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u108 108),Z5576,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2705,Z6428,Z2705,Z2705⟩⟩,⟨⟨(R Z322 u8 8),Z3845,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z5678,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4318,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),Z5372,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5767 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,Z7103,Z3052,Z3052⟩⟩,⟨⟨Z943,(R Z4528 u106 106),Z943,Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5481 u103 103) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z5867,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,Z7491,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7737,(R u65 Z127 65)⟩,⟨Z1174,Z4704,Z1174,Z1174⟩,⟨Z1943,Z5602,Z1943,Z1943⟩,⟨Z2751,(R (R Z6478 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3880,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1393,(R Z5269 u103 103),Z1393,Z1393⟩,⟨Z2203,Z5700,Z2203,Z2203⟩,⟨Z2967,Z6839,Z2967,Z2967⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4358,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5402 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R Z5793 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3102 u108 108),Z7205,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z984,(R Z4561 u106 106),Z984,Z984⟩,⟨(R Z1763 u106 106),Z5501,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2554 113),Z6034,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,Z7525,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R (R (R Z7639 u24 24) u28 28) u88 88),(R u65 Z28 65)⟩,⟨Z1035,(R (R Z4622 u103 103) u106 106),Z1035,Z1035⟩,⟨Z1821,Z5537,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z6191 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z5213,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1983,(R Z5630 u103 103),Z1983,Z1983⟩,⟨(R u56 Z2796 56),Z6572,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4225 u106 106),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1446,(R Z5296 u106 106),Z1446,Z1446⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5729 u103 103),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3012,(R Z6948 u28 28),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5441,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2470 80),(R (R Z5822 u103 103) u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3232 u64 64),Z7260,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R (R Z7662 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z1091,(R Z4650 u106 106),Z1091,Z1091⟩,⟨Z1837,(R Z5561 u103 103),Z1837,Z1837⟩,⟨Z2669,Z6278,Z2669,Z2669⟩⟩,⟨⟨(R u72 Z289 72),Z3773,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1345,Z5236,Z1345,Z1345⟩,⟨(R u56 Z2044 56),(R Z5655 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2846 56),Z6692,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z522 12),Z4258,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5333 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2313 109),Z5751,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z7054,Z3038,Z3038⟩⟩,⟨⟨Z924,Z4502,Z924,Z924⟩,⟨(R u128 Z1639 128),Z5461,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2508 113),(R Z5845 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3302 128),(R Z7344 u28 28),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R Z7699 u28 28),(R u1 Z99 1)⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨(R Z1870 u108 108),Z5585,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),(R (R (R Z6452 u24 24) u28 28) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3855,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨Z2146,(R Z5684 u103 103),Z2146,Z2146⟩,⟨(R u113 Z2939 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z564,Z4332,Z564,Z564⟩,⟨(R u93 Z1499 93),Z5379,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R Z5772 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u44 Z3066 44),(R (R Z7114 u24 24) u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z959,Z4542,Z959,Z959⟩,⟨Z1734,(R Z5486 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2526 49),(R (R Z5984 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3326,(R (R Z7502 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z7746,Z139⟩,⟨Z1192,Z4722,Z1192,Z1192⟩,⟨Z1957,Z5607,Z1957,Z1957⟩,⟨Z2769,(R (R Z6486 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3884,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1400,Z5275,Z1400,Z1400⟩,⟨Z2230,Z5708,Z2230,Z2230⟩,⟨Z2979,Z6844,Z2979,Z2979⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4374,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5410,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),(R Z5797 u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7215 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z989,Z4570,Z989,Z989⟩,⟨Z1786,(R Z5513 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2558 113),Z6050,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3385,(R (R (R Z7567 u24 24) u28 28) u88 88),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33003 ok33003)

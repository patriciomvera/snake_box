import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s17543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805692481929244) (lf 57349) (lf 57349)) (node (lf 1062952877763674252) (lf 107761266884616) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 102762089264516544363790356) (lf 141304224555201)) (node (node (lf 5033517067) (lf 1008901980485697582) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 9002749776382260445198) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6241820701) (lf 3162439)) (node (node (lf 1237015) (lf 15033172046) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 108864805060676) (lf 4362592311) (lf 4362592311)) (lf 15906676901) (lf 1597464)) (node (node (lf 1400995) (lf 16846340214) (lf 1400995) (lf 1400995)) (lf 4899528713) (lf 17248936173) (lf 1335372))) (node (node (node (lf 1597587) (lf 8264925058224903012382) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 7305550241306580729868) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 65426915254343) (lf 3424531)) (node (node (lf 94567463469188) (lf 12080234548) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339772813337) (lf 8560172037099036901396) (lf 31339772813337) (lf 31339772813337)) (lf 778319) (lf 3490145)) (node (node (lf 7896026205551422750854) (lf 1130531058946473992) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 134154915053656) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577798375) (lf 819744752982736926)) (node (node (lf 10847144907794593103878) (lf 1130534359494672422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 128107668906183) (lf 68727329169461) (lf 15033983072))) (node (node (node (lf 13221601413) (lf 123155906297886) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 140746884644876) (lf 31339638464533) (lf 31339638464533)) (lf 48934106505241) (lf 3195173)) (node (node (lf 95668115988614) (lf 9298167919530025418806) (lf 95668115988614) (lf 95668115988614)) (node (lf 1548443) (lf 9076626829067826954262) (lf 1548443) (lf 1548443)) (lf 843877) (lf 3482023)) (node (node (lf 237595) (lf 1130534357884059662) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 1044925280483147812) (lf 1614019) (lf 1614019)) (lf 1908967) (lf 819750800632234030)) (node (node (lf 15637880997) (lf 1130522266879852612) (lf 15637880997) (lf 15637880997)) (lf 7315497029) (lf 135805995245751) (lf 954868679756480536))) (node (node (node (lf 13355786375) (lf 1008900880974053420) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 101164599672846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056413) (lf 3178809)) (node (node (lf 14161207443) (lf 963880277192065096) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 130853024677926) (lf 4094074909) (lf 4094074909)) (lf 1990819) (lf 3408255)) (node (node (lf 1302559) (lf 16845668388) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 9445840960107865620550) (lf 47834058006599) (lf 47834058006599)) (lf 15906726061) (lf 12215148598)) (node (node (lf 8633859947400709554314) (lf 5460875831733246869512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 794697) (lf 141304224719069) (lf 94568469331996)))) (node (node (node (node (lf 1138821) (lf 1008892084881031196) (lf 1138821) (lf 1138821)) (node (lf 26941189349415) (lf 130851011411976) (lf 26941189349415) (lf 26941189349415)) (lf 121510599237781) (lf 3195139)) (node (node (lf 11476787339) (lf 117659421818926) (lf 11476787339) (lf 11476787339)) (node (lf 135802505339063) (lf 7969885230639977381902) (lf 135802505339063) (lf 135802505339063)) (lf 15101305045) (lf 3424599)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309039) (lf 130855037943876) (lf 4228309039) (lf 4228309039)) (lf 9003074085041038983332) (lf 900827138327379996)) (node (node (lf 10773348923200854310916) (lf 1130504672546062372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5973286981) (lf 15973843176) (lf 117660831105102))) (node (node (node (lf 4630585349) (lf 819741998834958366) (lf 4630585349) (lf 4630585349)) (node (lf 4362477615) (lf 675616913140924428) (lf 4362477615) (lf 4362477615)) (lf 103367511432038939215151126) (lf 3490073)) (node (node (lf 1171471) (lf 8265006136212335362102) (lf 1171471) (lf 1171471)) (node (lf 106115288719541) (lf 118757322850326) (lf 106115288719541) (lf 106115288719541)) (lf 15101321375) (lf 3228003)) (node (node (lf 31337759301641) (lf 16845471756) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806492703664705601592) (lf 134156257230956) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040911047) (lf 10603487262)) (node (node (lf 12282290311) (lf 138003205521456) (lf 12282290311) (lf 12282290311)) (lf 119310502109321) (lf 139104664461493) (lf 16912769148))) (node (node (node (lf 1543577607) (lf 95669054717996) (lf 1543577607) (lf 1543577607)) (node (lf 93089501971846011145191444) (lf 972854491231944716) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12691760790363645214744) (lf 3162407)) (node (node (lf 3288457225) (lf 105558351380544) (lf 3288457225) (lf 3288457225)) (node (lf 2056383) (lf 11006246948) (lf 2056383) (lf 2056383)) (lf 106994141370981130044981282) (lf 3449251)) (node (node (lf 1302683) (lf 1130512368053829652) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 972878680487821360) (lf 1613893) (lf 1613893)) (lf 1908937) (lf 11678277678)) (node (node (lf 127555698213028) (lf 1130537660177088582) (lf 127555698213028) (lf 127555698213028)) (lf 6375989319) (lf 1112522164304265398) (lf 13422362648))) (node (node (node (lf 11208417415) (lf 116559775957036) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424645268) (lf 127552879132686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056415) (lf 3506491)) (node (node (lf 46732801155093) (lf 123158724870216) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 13153894448) (lf 8389107741) (lf 8389107741)) (lf 7047258181) (lf 3539327)) (node (node (lf 105014031999119) (lf 16845832248) (lf 105014031999119) (lf 105014031999119)) (lf 1035945575462789314) (lf 1135037413930598572) (lf 1008911880586788928)) (node (node (lf 26941055082509) (lf 7969633025762309292040) (lf 26941055082509) (lf 26941055082509)) (lf 16309199059) (lf 9335178535360133824700) (lf 6715425576528734748700)))) (node (node (node (node (lf 1138823) (lf 116558702215196) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 9445561702846107680776) (lf 61026049777679) (lf 61026049777679)) (lf 134704470204565) (lf 3514795)) (node (node (lf 3020136461) (lf 7822239241346715402292) (lf 3020136461) (lf 3020136461)) (node (lf 135801968320663) (lf 9932505108) (lf 135801968320663) (lf 135801968320663)) (lf 14832803997) (lf 3359067)) (node (node (lf 100615985488007) (lf 1130480481410842632) (lf 100615985488007) (lf 100615985488007)) (node (lf 516143) (lf 127556637229126) (lf 516143) (lf 516143)) (lf 7047274567) (lf 107212853329948)) (node (node (lf 15369347237) (lf 1130534359360454692) (lf 15369347237) (lf 15369347237)) (lf 48933166948361) (lf 7986913395) (lf 1597518))) (node (node (node (lf 4630683653) (lf 105563719991326) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 101164465455116) (lf 7717969971) (lf 7717969971)) (lf 135804653068487) (lf 3473693)) (node (node (lf 43433863536651) (lf 963870381587398710) (lf 43433863536651) (lf 43433863536651)) (node (lf 105565532897460) (lf 140747555733526) (lf 105565532897460) (lf 105565532897460)) (lf 141302345490649) (lf 3211625)) (node (node (lf 48929945329673) (lf 1130533258238197772) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197744825) (lf 135256305746036) (lf 141300197744825) (lf 141300197744825)) (lf 15503777959) (lf 783720904101576748)) (node (node (lf 8486322024707295297670) (lf 1130511270958104632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 972888033719779464) (lf 1135041812513849524) (lf 10469212184))) (node (node (node (lf 2617368583) (lf 8264961094718503436332) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573461) (lf 6051207674188580175886) (lf 134702322573461) (lf 134702322573461)) (lf 119311374647496) (lf 3375405)) (node (node (lf 106505) (lf 1008911876090347584) (lf 106505) (lf 106505)) (node (lf 2056347) (lf 127554355527716) (lf 2056347) (lf 2056347)) (lf 1876131) (lf 3391869)) (node (node (lf 10478020865789331144716) (lf 1130511268676403222) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 9445615772429915291704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726059) (lf 900818892459933748)) (node (node (lf 127555698196616) (lf 1130534363923857512) (lf 127555698196616) (lf 127555698196616)) (lf 61028197523471) (lf 2056435) (lf 14227767320))) (node (node (node (lf 1677795335) (lf 98967723868206) (lf 1677795335) (lf 1677795335)) (node (lf 65424767508519) (lf 140747018862606) (lf 65424767508519) (lf 65424767508519)) (lf 9224371956932425629850) (lf 3440961)) (node (node (lf 99516339626117) (lf 1008922871206674508) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980123837) (lf 15838576688) (lf 16980123837) (lf 16980123837)) (lf 7315693605) (lf 89620801110040)) (node (node (lf 999903581552459926) (lf 16845946950) (lf 999903581552459926) (lf 999903581552459926)) (lf 1035945575395639430) (lf 7449927759) (lf 109964249628744)) (node (node (lf 90671650296583557193433100) (lf 7305577260705321746440) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1744981) (lf 1720439936224313406) (lf 8264961085922410414108)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 8560181037701221892104) (lf 131403384938639) (lf 131403384938639)) (lf 9002984002601856041108) (lf 3293449)) (node (node (lf 95118293049483) (lf 105565196386356) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651826838) (lf 135249863294996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794719) (lf 3539291)) (node (node (lf 963857191810515078) (lf 1130493675550572552) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 135253218738246) (lf 12953575583) (lf 12953575583)) (lf 7449927719) (lf 1008895937198424092)) (node (node (lf 8412526040113556504708) (lf 1130512369261789222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7047028745) (lf 16577880243) (lf 1135023665269669972))) (node (node (node (lf 11074084997) (lf 10603823134) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 127552744914956) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061571222) (lf 3408159)) (node (node (lf 783713206178758790) (lf 12214452278) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11584834534455200006170) (lf 828744798566744086) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1153045214564942040) (lf 3244397)) (node (node (lf 10330573011789929414664) (lf 738668406630473742) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140750441922744) (lf 828752495148138532) (lf 140750441922744) (lf 140750441922744)) (lf 1621353597059760200) (lf 954857689941966892)) (node (node (lf 12416508041) (lf 1130534360702631992) (lf 12416508041) (lf 12416508041)) (lf 5302231115) (lf 7986798679) (lf 11677319192))) (node (node (node (lf 4765048839) (lf 8265006130714777223212) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 9076473702282449567758) (lf 134702591025301) (lf 134702591025301)) (lf 12765570287955020955674) (lf 3457327)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 140748495257636) (lf 4362575917) (lf 4362575917)) (lf 1990891) (lf 3506557)) (node (node (lf 846763051944411276) (lf 1130533258909286422) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 954873085387358340) (lf 9076770962947600744504) (lf 954873085387358340) (lf 954873085387358340)) (lf 13429720636300764741676) (lf 12080930868)) (node (node (lf 11611234443) (lf 1130537662861443182) (lf 11611234443) (lf 11611234443)) (lf 647241) (lf 14020102025498824769596) (lf 86871887822876))) (node (node (node (lf 13490004103) (lf 8265006131814288850990) (lf 13490004103) (lf 13490004103)) (node (lf 65424633159703) (lf 7305649321597894688782) (lf 65424633159703) (lf 65424633159703)) (lf 8389402717) (lf 3178821)) (node (node (lf 954848892909928580) (lf 1135030259721961548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 17180917808) (lf 12684992669) (lf 12684992669)) (lf 16443580645) (lf 13086851096)) (node (node (lf 319523) (lf 16846274670) (lf 319523) (lf 319523)) (lf 57729259987013) (lf 16040943791) (lf 13423370312)) (node (node (lf 130303739076749) (lf 7969669054559328321544) (lf 130303739076749) (lf 130303739076749)) (lf 64327403610181) (lf 8657838145) (lf 864776895597117468))))) (node (node (node (node (node (lf 548871) (lf 900805692616146972) (lf 548871) (lf 548871)) (node (lf 8707709974640019669132) (lf 108860778528776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 102762974726248130400632852) (lf 17248821441)) (node (node (lf 80396297311661228071944203) (lf 11677581358) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101717107957911) (lf 9076536752677232869390) (lf 101717107957911) (lf 101717107957911)) (lf 8389369933) (lf 3293511)) (node (node (lf 30238650343447) (lf 1135030259721961550) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592303) (lf 118760409858116) (lf 4362592303) (lf 4362592303)) (lf 16443547845) (lf 878288799225069596)) (node (node (lf 1466531) (lf 17181925504) (lf 1466531) (lf 1466531)) (lf 57730333745223) (lf 17248936169) (lf 622659))) (node (node (node (lf 7158066364012550996100) (lf 95668115193886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 7969633027961332547596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48934106488855) (lf 3522835)) (node (node (lf 94568470126730) (lf 116560312827956) (lf 94568470126730) (lf 94568470126730)) (node (lf 35737953558553) (lf 8560181044298291658772) (lf 35737953558553) (lf 35737953558553)) (lf 6375989279) (lf 3514795)) (node (node (lf 13745439023113) (lf 1130533257969762312) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 135254426697816) (lf 1581121) (lf 1581121)) (lf 15638257863) (lf 89620801486878)) (node (node (lf 10847144912192639614982) (lf 1130537658029604902) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 119310502125705) (lf 64328208916533) (lf 1135030262339436640))) (node (node (node (lf 11074183301) (lf 9298167906335885885470) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 738667307924226060) (lf 64325255864357) (lf 64325255864357)) (lf 53332287332377) (lf 3227941)) (node (node (lf 783713206178758790) (lf 138550679928886) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 8560172038198548529174) (lf 2056381) (lf 2056381)) (lf 876645) (lf 3277173)) (node (node (lf 253979) (lf 1130493676355878932) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 1107975676205858852) (lf 1630403) (lf 1630403)) (lf 15638257865) (lf 864786796906020910)) (node (node (lf 15637717129) (lf 1130534361507938372) (lf 15637717129) (lf 15637717129)) (lf 5167947789) (lf 135805928259798) (lf 1008911876090232856))) (node (node (node (lf 10134610055) (lf 11543347244) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 107761669537806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810587) (lf 3359035)) (node (node (lf 1220629) (lf 13422411848) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 135251071254566) (lf 8389107765) (lf 8389107765)) (lf 8929278100447367282850) (lf 3441023)) (node (node (lf 10551960965571011592206) (lf 16845684774) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 98531217785703672605851654) (lf 16980484325) (lf 13087719478)) (node (node (lf 1417261) (lf 5534662808028219293704) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 9445872513900345131196) (lf 7084333436405832597532)))) (node (node (node (node (lf 1204357) (lf 10469605404) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 134149546344456) (lf 26941189316623) (lf 26941189316623)) (lf 134704738771141) (lf 3219847)) (node (node (lf 13624270987) (lf 123156980039726) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 9076689875064563744782) (lf 101717107859607) (lf 101717107859607)) (lf 16980386013) (lf 3490135)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 135253084520516) (lf 4228309023) (lf 4228309023)) (lf 1892455) (lf 89620667269148)) (node (node (lf 10773348927598900822020) (lf 1130512369127571492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 7047028805) (lf 17181819116) (lf 123156241842254))) (node (node (node (lf 2483134469) (lf 8264961087021922041886) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 90169349013516) (lf 4362477613) (lf 4362477613)) (lf 135804250415303) (lf 3375389)) (node (node (lf 3154370575) (lf 105565330604086) (lf 3154370575) (lf 3154370575)) (node (lf 12416639157) (lf 130851950936086) (lf 12416639157) (lf 12416639157)) (lf 14967038111) (lf 3260771)) (node (node (lf 48929945346057) (lf 1130493675819008012) (lf 48929945346057) (lf 48929945346057)) (node (lf 11806492703664705601584) (lf 135255768875116) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16040911015) (lf 10940039198)) (node (node (lf 15503646887) (lf 138004279394352) (lf 15503646887) (lf 15503646887)) (lf 128106595131529) (lf 139104664330421) (lf 16913031292))) (node (node (node (lf 2617319431) (lf 8264952087519248678956) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 6051198666989325418510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123709622509781) (lf 3211559)) (node (node (lf 122889) (lf 1008911876090331200) (lf 122889) (lf 122889)) (node (lf 1466539) (lf 107763145932836) (lf 1466539) (lf 1466539)) (lf 1892581) (lf 3187075)) (node (node (lf 1269907) (lf 1130537656821645332) (lf 1269907) (lf 1269907)) (node (lf 55531042086981) (lf 972886377069330480) (lf 55531042086981) (lf 55531042086981)) (lf 7449976939) (lf 13087653934)) (node (node (lf 127554490237064) (lf 1130534362850115672) (lf 127554490237064) (lf 127554490237064)) (lf 7449731143) (lf 135805122822326) (lf 123151745384472))) (node (node (node (lf 13355901063) (lf 123156845821996) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 130851414065166) (lf 1499191) (lf 1499191)) (lf 1826971) (lf 3350935)) (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559221) (lf 13288128560) (lf 12953559221) (lf 12953559221)) (lf 7047258149) (lf 1335363)) (node (node (lf 122606218043535) (lf 13154607172) (lf 122606218043535) (lf 122606218043535)) (lf 963880284776317062) (lf 1957999) (lf 1008911876090257472)) (node (node (lf 59926672416805) (lf 81372987424776) (lf 59926672416805) (lf 59926672416805)) (lf 14430134419) (lf 1720445434319454270) (lf 7084360458003596869660)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (node (lf 91276186993368266130636814) (lf 7969876220142187741192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 9003002018649834406084) (lf 3547567)) (node (node (lf 5167620109) (lf 100067638165556) (lf 5167620109) (lf 5167620109)) (node (lf 7010591510958326464662) (lf 107762072190996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980353181) (lf 3391835)) (node (node (lf 118208171532423) (lf 1130481580922486792) (lf 118208171532423) (lf 118208171532423)) (node (lf 516127) (lf 129755660517446) (lf 516127) (lf 516127)) (lf 7047274535) (lf 954852741669879836)) (node (node (lf 12148056197) (lf 1130537657895387172) (lf 12148056197) (lf 12148056197)) (lf 57729259970569) (lf 16577896691) (lf 138551552344142))) (node (node (node (lf 4630814725) (lf 900806792127774750) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 107761535320076) (lf 12282405043) (lf 12282405043)) (lf 135804116066455) (lf 3490077)) (node (node (lf 43433863667727) (lf 1008906378532192310) (lf 43433863667727) (lf 43433863667727)) (node (lf 516157) (lf 738672805482364950) (lf 516157) (lf 516157)) (lf 141302345474265) (lf 3260777)) (node (node (lf 48932092846101) (lf 1130485979371716622) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115624304824) (lf 140753998184566) (lf 106115624304824) (lf 106115624304824)) (lf 1908841) (lf 900814494413422636)) (node (node (lf 12416508069) (lf 1130512370469748792) (lf 12416508069) (lf 12416508069)) (lf 1044945627757707400) (lf 1135041811574325428) (lf 1008893184392282136))) (node (node (node (lf 4764852231) (lf 100067101294636) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447573) (lf 675618012652552206) (lf 103916265447573) (lf 103916265447573)) (lf 123159866671304) (lf 3391789)) (node (node (lf 401421) (lf 12885540928) (lf 401421) (lf 401421)) (node (lf 9224227824150015983770) (lf 129753378816036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1990887) (lf 3416479)) (node (node (lf 10478164998020038606868) (lf 1130512368188047382) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377215173) (lf 7969885253729721565240) (lf 125908377215173) (lf 125908377215173)) (lf 1941613) (lf 98966985867316)) (node (node (lf 1400875) (lf 1130538761970434152) (lf 1400875) (lf 1400875)) (lf 5302231113) (lf 2056427) (lf 15033171992))) (node (node (node (lf 1677795333) (lf 819750794927980590) (lf 1677795333) (lf 1677795333)) (node (lf 65424767508503) (lf 6125057700878335901710) (lf 65424767508503) (lf 65424767508503)) (lf 1810525) (lf 3506497)) (node (node (lf 117108525670533) (lf 14227767372) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 15972810800) (lf 12685058221) (lf 12685058221)) (lf 7852564549) (lf 98966985670680)) (node (node (lf 999903581552459918) (lf 16846225512) (lf 999903581552459918) (lf 999903581552459918)) (lf 1646665) (lf 7449927727) (lf 109962102161480)) (node (node (lf 90673421238059478307651596) (lf 82472499068936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 64327403610195) (lf 2105473) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 8264916051025648255006) (lf 1335435) (lf 1335435)) (node (lf 855780147877691534) (lf 8560262102494514708488) (lf 855780147877691534) (lf 855780147877691534)) (lf 9003002017000365523092) (lf 3326217)) (node (node (lf 95118293049477) (lf 109963242962996) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 6125057704176870785044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6376054863) (lf 3318163)) (node (node (lf 963870386419851410) (lf 1130494775062216712) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 140750776959046) (lf 12819292335) (lf 12819292335)) (lf 7986798663) (lf 10940022812)) (node (node (lf 1368103) (lf 1130522264866586662) (lf 1368103) (lf 1368103)) (lf 57730333745161) (lf 9224480056519836713138) (lf 14362632278))) (node (node (node (lf 13221568645) (lf 1008893184392675358) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 129751768203276) (lf 16308953267) (lf 16308953267)) (lf 1777753) (lf 3440927)) (node (node (lf 86871016292486) (lf 116560447045686) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564861) (lf 972859988790083606) (lf 1564861) (lf 1564861)) (lf 140752589668572) (lf 3244399)) (node (node (lf 10330573028832560988180) (lf 1130493675953225742) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140750441906360) (lf 882795691481890852) (lf 140750441906360) (lf 140750441906360)) (lf 197919140266056) (lf 1008900885470511148)) (node (node (lf 15637880999) (lf 1130537659237564472) (lf 15637880999) (lf 15637880999)) (lf 5302214667) (lf 7986798647) (lf 864790088797028376))) (node (node (node (lf 9597689991) (lf 105564659515436) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 90169483231246) (lf 103915996881045) (lf 103915996881045)) (lf 1827037) (lf 3424565)) (node (node (lf 82814444134824463330082835) (lf 9298167925027583557696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362575901) (lf 11140464678) (lf 4362575901) (lf 4362575901)) (lf 1925315) (lf 3539325)) (node (node (lf 990878240020267148) (lf 1130534358420930582) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 8560262135479863541828) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13429788191944845393964) (lf 13087703092)) (node (node (lf 15772000427) (lf 1130538762373087342) (lf 15772000427) (lf 15772000427)) (lf 794703) (lf 14020102025498287898684) (lf 6420241642551826022428))) (node (node (node (lf 13490004101) (lf 105564793733166) (lf 13490004101) (lf 13490004101)) (node (lf 93694038668630720082395158) (lf 7969732108252646506510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510321693) (lf 3195205)) (node (node (lf 954862087519248530) (lf 16912449612) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091053) (lf 107764488110136) (lf 16980091053) (lf 16980091053)) (lf 15638241477) (lf 13086867480)) (node (node (lf 417827) (lf 16846323828) (lf 417827) (lf 417827)) (lf 40136939708425) (lf 16040911023) (lf 13086867532)) (node (node (lf 846771849111306380) (lf 8559964864919107715080) (lf 846771849111306380) (lf 846771849111306380)) (lf 48933972254741) (lf 70926889394241) (lf 7822284264148849655836))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85767142080540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 118756383326216) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 119311307530389) (lf 141304157438144)) (node (node (lf 9597722763) (lf 8265096203806836424750) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669491) (lf 891790796242944014) (lf 135802102669491) (lf 135802102669491)) (lf 6241755165) (lf 3342663)) (node (node (lf 47830836387863) (lf 16912449614) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592287) (lf 127556503011396) (lf 4362592287) (lf 4362592287)) (lf 16443547813) (lf 783715955829489692)) (node (node (lf 1351717) (lf 1130494776941264932) (lf 1351717) (lf 1351717)) (lf 48933166964745) (lf 17248919785) (lf 1597516))) (node (node (node (lf 1409359877) (lf 98966650126366) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622125) (lf 81373255860236) (lf 35737416622125) (lf 35737416622125)) (lf 65426915254295) (lf 3408153)) (node (node (lf 774704907278172292) (lf 123157382692916) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953542169) (lf 101165136543766) (lf 35737953542169) (lf 35737953542169)) (lf 778271) (lf 3539297)) (node (node (lf 31337759301653) (lf 1130534357481406472) (lf 31337759301653) (lf 31337759301653)) (node (lf 70922862534705) (lf 135255500439656) (lf 70922862534705) (lf 70922862534705)) (lf 15638257831) (lf 107212987531294)) (node (node (lf 12282355879) (lf 1130538757541249062) (lf 12282355879) (lf 12282355879)) (lf 128106595147913) (lf 13724904574675183108148) (lf 1135030264486920288))) (node (node (node (lf 13221666949) (lf 138549069316126) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 828739301008605196) (lf 64325255864341) (lf 64325255864341)) (lf 48933972287513) (lf 3260709)) (node (node (lf 3288457229) (lf 8265042170506912530496) (lf 3288457229) (lf 3288457229)) (node (lf 1564851) (lf 9445624760937472376854) (lf 1564851) (lf 1564851)) (lf 827427) (lf 3162487)) (node (node (lf 221203) (lf 1130494775867523092) (lf 221203) (lf 221203)) (node (lf 1663171) (lf 1153011673150652452) (lf 1663171) (lf 1663171)) (lf 1908965) (lf 900815593925050414)) (node (node (lf 15637880969) (lf 1130531063107223622) (lf 15637880969) (lf 15637880969)) (lf 59928551661581) (lf 135805928259766) (lf 12885426200))) (node (node (node (lf 11208351879) (lf 11543363628) (lf 11208351879) (lf 11208351879)) (node (lf 9002839869819446395028) (lf 108861181181966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827027) (lf 3391803)) (node (node (lf 29139004497941) (lf 1135017065582280776) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 140748629475366) (lf 4094009373) (lf 4094009373)) (lf 7315726437) (lf 3473791)) (node (node (lf 10551960982613777399830) (lf 1269808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 98531217821732469624815622) (lf 15906676909) (lf 105564055633984)) (node (node (lf 26941055131685) (lf 78074452492296) (lf 26941055131685) (lf 26941055131685)) (lf 5704933395) (lf 9445872513900345000124) (lf 8264925057125391384604)))) (node (node (node (node (lf 1335429) (lf 10469621788) (lf 1335429) (lf 1335429)) (node (lf 61026184060967) (lf 135249057988616) (lf 61026184060967) (lf 61026184060967)) (lf 119311307415701) (lf 3293443)) (node (node (lf 7453250302387237781643) (lf 9298167915131978907694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 9076770939857856561166) (lf 135802102669479) (lf 135802102669479)) (lf 15101304989) (lf 3178841)) (node (node (lf 100615985488019) (lf 138552827412566) (lf 100615985488019) (lf 100615985488019)) (node (lf 516151) (lf 140750642741316) (lf 516151) (lf 516151)) (lf 7449944167) (lf 107212853313564)) (node (node (lf 12148121765) (lf 1130531060825522212) (lf 12148121765) (lf 12148121765)) (lf 4899512329) (lf 17181819112) (lf 639011))) (node (node (node (lf 4630618117) (lf 100066161770526) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 91268860657676) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 3391773)) (node (node (lf 5301854223) (lf 900819986267308086) (lf 5301854223) (lf 5301854223)) (node (lf 12953526455) (lf 134150485868566) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 3309923)) (node (node (lf 48932092846103) (lf 137998104920076) (lf 48932092846103) (lf 48932092846103)) (node (lf 11806492703664705568816) (lf 135255903092846) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16577781959) (lf 13087522846)) (node (node (lf 100617059360903) (lf 138004547862576) (lf 100617059360903) (lf 100617059360903)) (lf 128107668906121) (lf 1135041812513980628) (lf 864776894657298456))) (node (node (node (lf 4764803079) (lf 98967589650476) (lf 4764803079) (lf 4764803079)) (node (lf 101716973740181) (lf 666610813397794830) (lf 101716973740181) (lf 101716973740181)) (lf 123709622509769) (lf 3309863)) (node (node (lf 401423) (lf 12885524544) (lf 401423) (lf 401423)) (node (lf 2056371) (lf 108862657576996) (lf 2056371) (lf 2056371)) (lf 1990885) (lf 3219847)) (node (node (lf 1269899) (lf 16845553686) (lf 1269899) (lf 1269899)) (node (lf 97926681115943860034904130) (lf 1108004263508508720) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7181262891) (lf 819754099167117364)) (node (node (lf 1044936279761125512) (lf 1130538760896692312) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 5302181903) (lf 1112522164304265398) (lf 622616))) (node (node (node (lf 13356032135) (lf 9298167914032467279916) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 134149948997646) (lf 31339772796967) (lf 31339772796967)) (lf 2056403) (lf 3375425)) (node (node (lf 99516339626131) (lf 116553870327884) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559213) (lf 14496235568) (lf 12953559213) (lf 12953559213)) (lf 7852630117) (lf 89620666875928)) (node (node (lf 855771350710796430) (lf 16845930564) (lf 855771350710796430) (lf 855771350710796430)) (lf 1035937878814244998) (lf 7449960527) (lf 12886237248)) (node (node (lf 59926672416781) (lf 666607514862911496) (lf 59926672416781) (lf 59926672416781)) (lf 16309182611) (lf 1720445434319323198) (lf 810733699934355484)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 8560172030501967134728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8117540287063797563540) (lf 3178761)) (node (node (lf 5167751181) (lf 9297978767246163886132) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651925158) (lf 118757188632596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1826911) (lf 3440987)) (node (node (lf 118209782210711) (lf 10402988040) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 130855172161606) (lf 12953575607) (lf 12953575607)) (lf 7986864231) (lf 954870333855924252)) (node (node (lf 15369412773) (lf 1130538757407031332) (lf 15369412773) (lf 15369412773)) (lf 7047159881) (lf 16443662547) (lf 14228414548))) (node (node (node (lf 9463472261) (lf 86866653708318) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 108861046964236) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571270) (lf 3522845)) (node (node (lf 96217938911371) (lf 12214435894) (lf 96217938911371) (lf 96217938911371)) (node (lf 516147) (lf 7305649325995941199894) (lf 516147) (lf 516147)) (lf 1153045214564942040) (lf 3309929)) (node (node (lf 48932092846089) (lf 10403037198) (lf 48932092846089) (lf 48932092846089)) (node (lf 1153027620231151800) (lf 747687701318516772) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 197919140266084) (lf 94568939356204)) (node (node (lf 11208532105) (lf 1130522266074546232) (lf 11208532105) (lf 11208532105)) (lf 1044953874296258696) (lf 2023543) (lf 10603446296))) (node (node (node (lf 2617434119) (lf 864785691555921964) (lf 2617434119) (lf 2617434119)) (node (lf 134702859493557) (lf 7305586271203111387150) (lf 134702859493557) (lf 134702859493557)) (lf 761931) (lf 3457325)) (node (node (lf 401417) (lf 116561118134336) (lf 401417) (lf 401417)) (node (lf 1548349) (lf 134151425392676) (lf 1548349) (lf 1548349)) (lf 1892547) (lf 3441021)) (node (node (lf 10478164998020038606860) (lf 1130522263792844822) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853765) (lf 9076689898154307928120) (lf 117111478853765) (lf 117111478853765)) (lf 68726792429645) (lf 98966985883700)) (node (node (lf 3154485291) (lf 1130534364192292972) (lf 3154485291) (lf 3154485291)) (lf 6510207053) (lf 2072701) (lf 1135030259721961496))) (node (node (node (lf 4899151881) (lf 8264961095818015064110) (lf 4899151881) (lf 4899151881)) (node (lf 30239992635415) (lf 738668407435853838) (lf 30239992635415) (lf 30239992635415)) (lf 6510321749) (lf 3522881)) (node (node (lf 117110136348821) (lf 14362001484) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 16375513136) (lf 12685058205) (lf 12685058205)) (lf 7852564517) (lf 100066497314840)) (node (node (lf 1335331) (lf 16846258284) (lf 1335331) (lf 1335331)) (lf 4899528773) (lf 7449731119) (lf 109964249645128)) (node (node (lf 103915460010125) (lf 675614714117668872) (lf 103915460010125) (lf 103915460010125)) (lf 64327135158341) (lf 8658067553) (lf 9297978754052024352796)))) (node (node (node (node (lf 1597579) (lf 94568603549726) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260774) (lf 5534662810227242549260) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9003002018649834291348) (lf 3457291)) (node (node (lf 774704907278172292) (lf 954862082686812212) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515577) (lf 738671705970737172) (lf 1515577) (lf 1515577)) (lf 778327) (lf 3375457)) (node (node (lf 963870385950048390) (lf 137997836484616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292319) (lf 127557845188696) (lf 12819292319) (lf 12819292319)) (lf 7986798631) (lf 13087506460)) (node (node (lf 10846928735012479320070) (lf 1130531060959739942) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 128106595147973) (lf 2007157) (lf 14362894422))) (node (node (node (lf 10000375941) (lf 10603839518) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 134149814779916) (lf 16308920467) (lf 16308920467)) (lf 48934106603545) (lf 3490079)) (node (node (lf 95667109314694) (lf 9298113876334496874550) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 7305739397988488773654) (lf 1548467) (lf 1548467)) (lf 140752589668568) (lf 3285391)) (node (node (lf 10330573028832560988168) (lf 1130494775464869902) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 891802890870849572) (lf 565315) (lf 565315)) (lf 197919140249672) (lf 11544059948)) (node (node (lf 15637733513) (lf 1130538758749208632) (lf 15637733513) (lf 15637733513)) (lf 128656485138570) (lf 7986667575) (lf 12080021528))) (node (node (node (lf 10134560903) (lf 900814488574951468) (lf 10134560903) (lf 10134560903)) (node (lf 134702322458773) (lf 91268994875406) (lf 134702322458773) (lf 134702322458773)) (lf 1810643) (lf 3408183)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 101166210285606) (lf 8389140541) (lf 8389140541)) (lf 1925283) (lf 3359103)) (node (node (lf 990895282651873428) (lf 1130537656955863062) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670170696942895236) (lf 8560262136579375169606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13429788191944442740780) (lf 864791194952532022)) (node (node (lf 11745452171) (lf 76974940848136) (lf 11745452171) (lf 11745452171)) (lf 630857) (lf 14020088509751603462204) (lf 7084324429206577840156))) (node (node (node (lf 109960357789828) (lf 1008901980485681198) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 8560027918612425900046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820749) (lf 3293509)) (node (node (lf 954862087049461892) (lf 14227767374) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091037) (lf 135252279214136) (lf 16980091037) (lf 16980091037)) (lf 16443613413) (lf 116559171977240)) (node (node (lf 1351843) (lf 16509747227) (lf 1351843) (lf 1351843)) (lf 5973286983) (lf 131407344877742) (lf 116561319460940)) (node (node (lf 1062952877763674276) (lf 9127198728) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 51132995510293) (lf 17249050849) (lf 8265006121918684200988))))) (node (node (node (node (node (lf 1106053) (lf 954848888547278876) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 127552476479496) (lf 1433647) (lf 1433647)) (lf 117112149942421) (lf 3187075)) (node (node (lf 11476770955) (lf 116559910174766) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091735) (lf 972855590743572494) (lf 105015777091735) (lf 105015777091735)) (lf 8389369885) (lf 3424597)) (node (node (lf 47832447000599) (lf 123159530176596) (lf 47832447000599) (lf 47832447000599)) (node (lf 532543) (lf 129755526299716) (lf 532543) (lf 532543)) (lf 15369543845) (lf 810737553593761820)) (node (node (lf 10773348927599370608674) (lf 137999715532836) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 57729259986953) (lf 140753462198504) (lf 138551552344140))) (node (node (node (lf 2483101701) (lf 819741998700740638) (lf 2483101701) (lf 2483101701)) (node (lf 3288719405) (lf 82472767504396) (lf 3288719405) (lf 3288719405)) (lf 65426780905495) (lf 3424537)) (node (node (lf 94568470126724) (lf 138550545711156) (lf 94568470126724) (lf 94568470126724)) (node (lf 1405154423445291032) (lf 108861718052886) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 15101321431) (lf 3162467)) (node (node (lf 48929945346069) (lf 10403020812) (lf 48929945346069) (lf 48929945346069)) (node (lf 11806208975238779568176) (lf 140753058660456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577847527) (lf 107212987547678)) (node (node (lf 15503581351) (lf 138001863180336) (lf 15503581351) (lf 15503581351)) (lf 128107668906181) (lf 139104664576181) (lf 16912449571))) (node (node (node (lf 13221798021) (lf 8264925065921484406828) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 891789696731316236) (lf 64324987297813) (lf 64324987297813)) (lf 53332287234073) (lf 3309861)) (node (node (lf 122893) (lf 109964048269376) (lf 122893) (lf 122893)) (node (lf 1564843) (lf 91270471270436) (lf 1564843) (lf 1564843)) (lf 942183) (lf 3252619)) (node (node (lf 1286299) (lf 1130504671472320532) (lf 1286299) (lf 1286299)) (node (lf 1728707) (lf 9076689887159191650340) (lf 1728707) (lf 1728707)) (lf 15638241481) (lf 1008901984982138926)) (node (node (lf 101166211170440) (lf 1130534361642156102) (lf 101166211170440) (lf 101166211170440)) (lf 5302214727) (lf 135805928128694) (lf 109956397858840))) (node (node (node (lf 13355835527) (lf 8265096202707324796972) (lf 13355835527) (lf 13355835527)) (node (lf 9002857884217955877012) (lf 118756785979406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3473723)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 12348489776) (lf 8389107757) (lf 8389107757)) (lf 7852597349) (lf 3506559)) (node (node (lf 10551960982613777399822) (lf 2056240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 127008023060679) (lf 16980484269) (lf 105564055650368)) (node (node (lf 33538393350181) (lf 6789041405042750504968) (lf 33538393350181) (lf 33538393350181)) (lf 14430150867) (lf 9445872513899808129212) (lf 95667980976156)))) (node (node (node (node (lf 1597573) (lf 8265096193911231774748) (lf 1597573) (lf 1597573)) (node (lf 61026184060943) (lf 828737101985349640) (lf 61026184060943) (lf 61026184060943)) (lf 134704738771093) (lf 3449251)) (node (node (lf 1155085) (lf 138550143057966) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 82473304375316) (lf 135802102669463) (lf 135802102669463)) (lf 16980353237) (lf 3277145)) (node (node (lf 118208171532435) (lf 138553498501216) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 118760544075846) (lf 4228243487) (lf 4228243487)) (lf 7986815079) (lf 89620667285532)) (node (node (lf 11611185285) (lf 1130533259848810532) (lf 11611185285) (lf 11611185285)) (lf 57730333745221) (lf 17181802728) (lf 639043))) (node (node (node (lf 2483200005) (lf 8265006123018195828766) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 9395634188) (lf 3691421747) (lf 3691421747)) (lf 135804116164807) (lf 3440925)) (node (node (lf 5301985295) (lf 109963377180726) (lf 5301985295) (lf 5301985295)) (node (lf 12953526453) (lf 135249997512726) (lf 12953526453) (lf 12953526453)) (lf 12987084341976450695256) (lf 3178857)) (node (node (lf 31337759285257) (lf 1130504670935449612) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664571351088) (lf 140753461313646) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16577781927) (lf 1134996726899245086)) (node (node (lf 127005875364007) (lf 138004682096688) (lf 127005875364007) (lf 127005875364007)) (lf 1044953874296258756) (lf 1135041812513980596) (lf 1008892084880637976))) (node (node (node (lf 1543626759) (lf 7822239236948668891180) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 82472901722126) (lf 99517816152213) (lf 99517816152213)) (lf 123709622493385) (lf 3326247)) (node (node (lf 3288440841) (lf 954868679756595264) (lf 3288440841) (lf 3288440841)) (node (lf 2056363) (lf 118758262374436) (lf 2056363) (lf 2056363)) (lf 1876163) (lf 3375485)) (node (node (lf 1286173) (lf 1130504671606538262) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1153049056546455600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040960235) (lf 864790095440904244)) (node (node (lf 127555698213000) (lf 1130533264412213352) (lf 127555698213000) (lf 127555698213000)) (lf 7449731087) (lf 2072827) (lf 639000))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 135249460641806) (lf 31339772698647) (lf 31339772698647)) (lf 2056395) (lf 3408193)) (node (node (lf 117108525670547) (lf 639052) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 15570108464) (lf 12953559197) (lf 12953559197)) (lf 7315693637) (lf 107212852920344)) (node (node (lf 999886538786652302) (lf 13288824902) (lf 999886538786652302) (lf 999886538786652302)) (lf 8486466154191170060422) (lf 7449960495) (lf 13087801408)) (node (node (lf 59926403915789) (lf 7231790284410349322248) (lf 59926403915789) (lf 59926403915789)) (lf 8929188018558074372242) (lf 1720445433782452286) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 9298167905236374257692) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 7969885227341442498568) (lf 96218744414351) (lf 96218744414351)) (lf 9003002018649834406036) (lf 3211529)) (node (node (lf 42334217805837) (lf 7822284277342989189172) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076626847213796245654) (lf 134150351650836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338127) (lf 3473755)) (node (node (lf 819742003734659206) (lf 16845438984) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 134153707094086) (lf 12953575599) (lf 12953575599)) (lf 7449927751) (lf 963877533110681628)) (node (node (lf 125906229502117) (lf 1130511269750145062) (lf 125906229502117) (lf 125906229502117)) (lf 5973286921) (lf 16577880275) (lf 14228676692))) (node (node (node (lf 10000343173) (lf 963857187447865374) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 118756651761676) (lf 16308936883) (lf 16308936883)) (lf 8191327264458147414166) (lf 3359007)) (node (node (lf 96217938911367) (lf 1008906378532208694) (lf 96217938911367) (lf 96217938911367)) (node (lf 516139) (lf 8560027923010472411158) (lf 516139) (lf 516139)) (lf 123709958095064) (lf 3342697)) (node (node (lf 10330428896601853558792) (lf 16845488142) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140750441922748) (lf 7305658340891777351716) (lf 140750441922748) (lf 140750441922748)) (lf 1621353597059760200) (lf 94568939372588)) (node (node (lf 15637733541) (lf 1130531062167699512) (lf 15637733541) (lf 15637733541)) (lf 1044953874296242312) (lf 7986896983) (lf 1008900880973791256))) (node (node (node (lf 4764917767) (lf 864785691690139692) (lf 4764917767) (lf 4764917767)) (node (lf 101716973625493) (lf 7969669057857863204878) (lf 101716973625493) (lf 101716973625493)) (lf 680011) (lf 3359023)) (node (node (lf 1225005487863463944) (lf 117660629778496) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4362575925) (lf 135250937036836) (lf 4362575925) (lf 4362575925)) (lf 1892515) (lf 3473789)) (node (node (lf 103914386137229) (lf 1130531059885998102) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276696404162) (lf 9445624779629170049080) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 68726792233005) (lf 954862087988478004)) (node (node (lf 11745468587) (lf 1130537662727225452) (lf 11745468587) (lf 11745468587)) (lf 647245) (lf 70926889558125) (lf 16912449560))) (node (node (node (lf 9740205143286557491204) (lf 100067235512366) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34638307581975) (lf 7231862345302922264590) (lf 34638307581975) (lf 34638307581975)) (lf 6510321741) (lf 3547567)) (node (node (lf 810733704834072708) (lf 15033172044) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091061) (lf 16509747248) (lf 16980091061) (lf 16980091061)) (lf 6778560549) (lf 105564055535640)) (node (node (lf 303139) (lf 15973179502) (lf 303139) (lf 303139)) (lf 48933166964805) (lf 13503516619794991923246) (lf 13423108168)) (node (node (lf 130304812884133) (lf 7231799291609604079624) (lf 130304812884133) (lf 130304812884133)) (lf 64327672078421) (lf 8658067521) (lf 864776895462899740)))) (node (node (node (node (lf 1335443) (lf 783713201815928862) (lf 1335443) (lf 1335443)) (node (lf 1071952929991475342) (lf 78074720927756) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1761367) (lf 3457297)) (node (node (lf 85771370446980) (lf 12080218164) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953558581) (lf 7305793440084505690132) (lf 35737953558581) (lf 35737953558581)) (lf 6376054815) (lf 3408225)) (node (node (lf 963870386419851398) (lf 1130512367248523272) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819226783) (lf 130856380121176) (lf 12819226783) (lf 12819226783)) (lf 6912794663) (lf 1135014318951071772)) (node (node (lf 10847144912193109418018) (lf 1130533259983028262) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 110514274869385) (lf 64329148440629) (lf 15033720928))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 135249326424076) (lf 1482805) (lf 1482805)) (lf 53332287348761) (lf 3178789)) (node (node (lf 95668115988618) (lf 123157516910646) (lf 95668115988618) (lf 95668115988618)) (node (lf 1548459) (lf 7969822184643240591382) (lf 1548459) (lf 1548459)) (lf 140752589652184) (lf 3342703)) (node (node (lf 10330573028832560971784) (lf 85221681004558) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 972867685371478052) (lf 581699) (lf 581699)) (lf 15638257865) (lf 13087637548)) (node (node (lf 12416491657) (lf 1130512371275055172) (lf 12416491657) (lf 12416491657)) (lf 5167996997) (lf 13798700558169410289718) (lf 12214255640))) (node (node (node (lf 11208302727) (lf 8265042159511796252716) (lf 11208302727) (lf 11208302727)) (node (lf 6936804533563976614036) (lf 9529851918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810635) (lf 3424567)) (node (node (lf 12013707411) (lf 13422395464) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 107763280150566) (lf 4094074925) (lf 4094074925)) (lf 1990851) (lf 3383707)) (node (node (lf 990895282651873420) (lf 1130538756467507222) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276495052932) (lf 9445705852119044259910) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16980484331) (lf 100066497511478)) (node (node (lf 15772016811) (lf 6789032397843495747592) (lf 15772016811) (lf 15772016811)) (lf 794701) (lf 141304224719085) (lf 8264916049926136627228))) (node (node (node (lf 1138699) (lf 963865983540903982) (lf 1138699) (lf 1138699)) (node (lf 93696104703966975552176150) (lf 8781388847497343172622) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8389369941) (lf 3342661)) (node (node (lf 954862087519248516) (lf 14362001486) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 140749837434936) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 1335320)) (node (node (lf 1368227) (lf 16510050422) (lf 1368227) (lf 1368227)) (lf 7047028807) (lf 16040960233) (lf 117660831105100)) (node (node (lf 1062944631225090188) (lf 101164197019656) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 64327135043605) (lf 17249050817) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p17543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eca639c529177d315e2878c6f186d308e1d1834308560a625ebc2c50576308a324c5110c922f5c1604bf789fe315a5c1c31b17051a0611f80fc8c9f19ac327464982f20cfc324868103460d94135841f02392f7e0bc8bdf041a2fda638c5270b852fe60bc820d17f12fc60188661173e2fc2637cbf50a7131a627482c097e30cf42748bf08b2b2e2c19343ef867e31a2070c59508e203841f74c6d80da2ec21a8c33d06a131ae273853898b305e40d1429182f2144c62c41b180d205fc14881b098d3108c1b24c3b82f230ea344c4590d121b2434a4c678a263112632c067176510c627382c0885f10c421743a180d60e82631c40508e131861a1806b08660dba363c52306db0d0c030836c8d771b1c35d46bf8aee193c33586be8cc71b7c33182b8988b05e46224c5f8b26170a365c26f188d1a3601b807c883b1a04365868d0891106620c845d0839314e02c8c5298bb0bb40fd435d86820d7262dc2bf0435131626284c118b309bc0d14c57868201041ad4c5584a609341694c538a36310c601c179180530b62a585588743148c1a183a11859314610380bc986b0cfc13c8c35188e310e6218682885f10bc23846c58d961b12601c51d1805313e19e802906a1313631686389897077c1694c49805230e2623c1790a3e068a622c20b0341146e19f851b08420d92611c31d18451ade35b864e854f09bc12282a71851310e34d864c9883149c2e684d989b215f261fc539187b2fbc3574c3b841a068261cc33d09e60fe41a84bbb80da2eea5f8c3fb06a1102e281840b17e119d61a08674986f09e461446b78cd61adc29a4c358a36109c1b24c338582013435a80770c331a6c30c42998a5a01841b74297852e0b1414c4c31806a172a617c5ad046e16c2614c179185130b6216836e9857001c08c4c298a2601540d1436986860da2134c06706d9099613482bd04c9309e244811f894e12da08dc11f0026046a36bc5a1102116ce244844f096d16c62d984cd0b61155e241809517c6155c0f986d70cab1b0432a4c2582b6037437242c18a2214e20b9c2c1057612a40b94c2384ce0ac2610c31b0525307e06e81188cb3196410a4b6f812a20220b8c14906322dbc0b88c1d81ba03f260dc58f1833153c2b44c17810a02e22e5c0850141171e2e78604897f171c26985ca836314bc0d844bd897e116c25e4c1584fa304e371865f8d92197a608c3410a060d7c248841102b907660fe820503b2027a0afc14702bd303e25484b6981b021404f4c0b829a051c04f4c09810a02ea603c24d01ed30165b780f6980709c40d14c01862e0cca5ffc51f06c70cfc1b146c3867e01641b246bd8d7a1b0a5fec23305a52fee0bf852b09c51b3602d8be88c831904366861697f314dc5fbc1a117eb03043574bf38d021b2c30a49bb8026006405d494b87320dfc48f4241937609044a546878d921a1a5f8c341075200ec1ae459789c617442cb8470869f0cf41a74bef8d961a020c4c17703112fb602e807c8b2b17442ca4beb867a13a41c5834e8b2b1654238466189d20e3c29c42a7854e1924365866097d3075c04480b897cf034c0668a1e97cb16ac2f240a781ba03e2051c0a30012029a5f0cbe1095d0c3e0a1830b02060592059c143061e02cc0b34bd986062f625f1c2e70aae176a5f0c32b06771a84351867281ff05240b840fb81f6002c07f433986760aec19c460b808a0d62304c0050c1618221b8c06b06e1189e364862686e30d0c219852d06e10d5e27d835697bf143429d4bc189d60622001c00300022f025eec23b05a52f6e119829497b30b741954bd78d961aba5eac32d101602543f04bd381ba04725e8c4ff06ad0e761ce8bc6979f14e45e6cbc90d612f2e283804706b52f263668640978f148c5df4bc581be0b4a5e1c04304ba03f2046c14d01192f062748539173e0d42347c6bd0d1d0dae1a1836a977f0d0c1b64bbd8a5214c410e4bbb86862eea49fcb9d127d2eee298836c977305fc0d84bb781ba045a319c48d0c6503ce07980ef00452ed62968bb386860dc25d8c3430a620dc25d7c17f0a6206c25d6c2ed06692eae1788336974f051c5d346b98d8e1ae25d4c5930b59179e2e785e68cf71b3433d46538da6194a345c6a30d15183e30786889737051c5cd4ba785de057a33ec67d0d36191a5d2c2ed04012e8e32d86c90c5d2e6e2498b9a974314e45cfc67b0d9a1ac25cec149029a02ea5cdc2fd02bd2e6632d86c90da92e5e0eb821c972b0cbc36c4b938a4e1712111c29b0596088a5c8c18103060b4a100c1d704012e3e03180ba971b2df41944b8b8cde18b6369862c9713063417981fa970f0d141a38470970b0f8c2144b8384662e060eb82f305a52dfe0a0848702a52df6368866e8dcb057c0ad82f501f91a9e24385d88ceb140c1ae40c18d96192205fc0bf00220302309c6130ce9181e30386a7099119662f786e50d82196244dc8af053e226a32bc6df0cad2dee06e802296f305240b94b7787ce105a0e6c19303991b4636986d096eb016c05d4b738cda18de36f863696e31b9c31ec6a30c791b7636f86dc96df0abc5b6c2eb06652dae17981fc96d30cac5b3c6dd0dbe19b2319c2f902bd184618182db0282089419580910ce60554197c6110c650cb6048809310c505760a3815c85670cbc159832c96cb050423d82db02a52d8e15183010659) (ReplayFast.packedGroup 6 0x1066032841895a3103c5e14acd8a262b1e2758536956f019c639483387fe20ca55ac5130a712ace177833294f7141c53d453d89ee14f254ec4ab16f12a6e0208358950713ac3e340478a0e011c1af4a7f89d614345e787c694fb037412b80fc94f7011c1ae4a79881a182a521c50d0796290a53bc4f70312078c2e54675808a19d253ac519187529461218a5094e713dc1a74a5189ea062a525c37f0a6d290e61f836292732e841a7451b80b6021428d47c7805607a40c446e580aa09bc62c46df885a323a350c531177d1a66244841508ca12da1fdc3fb06a11a0627b81890cfa0d4220ec05708461072333c4eb179d172601984eb0a6e1ac45e481890aa3078c618453d80660d440c583f10d01036628980d88533030428d8c4700320a6228dc51f00b2030462881a0883308642958bb88813144435886af0cf62fbc5f583d706c50ff62048c6287df13a45d088e080af015c1f740038006296a043c551010d078618a833483bf077c271416d88220d7a001c00302da06f4568416d87fa05b41b98a42810f021c0f043fd959a000c02f8bb087930c6419b43c7882603f2148c3c117d5081602a8290809f14a45d9400382da0dcc03c8003075a0e941d58543038a013c53980cd1669013e52d80cd167a2cfc59d8b39079a314c3e38c07040a2acc135811d0b9203742c986e508320fec09987d08007000c0274209891210520d1c0510dbd013e53e80cd1681000e0b6800306e6068c0278a7314ea29e402a85130d421a6429d8a7f15061abc0608c29034209ac1038c40809f013c1048b37079a2f02104c53d167a0f3434c8c07041208120d1c373073e0f1c5398a7700aa13a462b81a304122a0a1e3cac7009e14f459d84e918ae068c5a1820984d612fa001c00302d908160288b470dbe2d0a06ccbf518cd000e0e4807906e6000c102893914a229cc53a8a7902f2144c19f8bf10a761a8435886af0cf603045f78c4703422ffc1b2826b040e08241e383c917a6047452580d90a3629ec1d48a7711c200c4640860907fa0f8c04186668a3709ac53f851b18822a0a102c205166e290e1e68bde840b14f459e887f18f1000e03c807b06e60e8c1cf8a4314a229cc53d8a770a2613a41028a4b01ba2f4c13582ab034603f41f8800294872b1c29e8b3f14862cea29ec53d18cd290e289805109d2198410281a30d5e09ac0608c6715662f4c54e47c7879a21ca29ec0c10a79193e35782c0853309ac08e416d94b6193c0de8a430532193c3e3805f0d9205b456648e1805a2fe2456c59318e11f1e02f86c9156a014c1e68ab682db0f340b687c6906713cc1a8416d91c2041c08288ad02da20ca327c64f14b52a0608383648c9f323c14c8c830c9d0a6664a829914e6017c36481bd18690a665218c9514a22a6c14c8c8d1916321214ccc3514fa309414c851308162a0c540827909ce1adc6144c9785760a6a64ac0cd1591324e23384ba99230bbc0ae4ab797822ada43fcc3d0a7505b618e816c90e709bc603410b90fe042c4394a9b991e2a6a565cacd06ea2b2a29ec6af0a7714f4260853a82df12a40b74675882219d2647c06106d5323603086c0991700ec644c4fb06b5088e18d8222990f0b2c14d4a4397da00d45214c8594f20dd453b4c83879a2b32521ca5b019a031c5214bf597ea310a640cc4309d200c4358867b06a131fe273853498fb14441b14c6780a2319a63dc5130341310e2748536986b29f41bf8a7898671abc29a4c2594fa0e2c53b4c0797fe310c6234bf987862faa327ca5b159a2b1c56480530a3e082c3278bfe97cb13fc1ad4bdf80a62f06288836317de1abc29d4acf86360a5254dcacf06fa2b32372cbf1153a292c54d86df98f2147c105864e8da7180c19c46cb89522de20adc48d02b5193e342864f03411b26298836e8d83148c1b740e1970e0382356c38718651aae0a38c248d53051c37246a38a262fe2350c51317bd155e173855688630e0c218469b80963112262c05509891a6602c8c348d2f016436540df81be301a34ac177178119de2e78be482a705040a941678286059a0c3c177030d062e0bb818a82ab05040aa4151828205421a6c33d069905960a1816482c7050c0b1419d82f206721b2c33f06c906860bc81a0833f05e40cf40db8cee036a31ac6770c6919ae35186a08c531a8c314461b8cd6186a002c69b00091a0e34d868281071b04041461f8d82187a306c6c90c19196e364865a8c471b4c311461d8da61872332c6df0cc9132635684c88d271aac26446918d52132222cc69908b119a634a84588ccf1a5c22c46658d221162311c69308b10ae633482b88c43199c15c461d8cca0ae206dc62301b5183631080da8107187404140058c1a001263cc51f00b20f341b14c778a520da2607c48d181d309e2258c26988f0164623429986860a62134c34304d12ffe02c8bfe8167128c059460b8682182a5e8c34117a10d5e1a083568c67051c319459b8ba2166a0f0c18103c10ef61a283bc82b3051c0ac415b828e056a0ccc17d03310d661a0835886bf0d041af45e58b9e17922f1c5cf0bc50dbe1a1836e82df05240b7416d829205b22f4c5cf0bd11a9e17486a686b70d041ad4c618a5a31825d7c06d175d2f2e1a08bca97e3014c02c8a72840b0e3c5f841a38a2605e463781a283ff07fc15f8204977f0e7c5df4c7580c2)) (q (ReplayFast.packedGroup 6 0x19b4159432d81460cb4517455d85b60b643ef455b8b2a0542261c55d0986156a660c567198134be2da856b0be134b60c681fe9a03340465c4d2b920e18b46654d29812228ba693c2db19712e662508b989a4b17dc57c4d23815e24022abc5570dd134862f68d1f96e2059268cc62d0456346268ec22b10d5346e0c282649a3319bc1954235830608d268bcb9519793456162825e9a27174c0ed82d299d312946744d118b3a1a02687c84719221f92686c901015e222a685c4870bb5342636885da9a0f00fc2e54cfb890e0ba46728152816f02dc67d4cf38392017c0e84ce5972a1a9a640c0911922115c459c6550c61128e336863709451fc63f88cb911652f665bc808519c922de1818bd903aa320433640f181da03c401144a3905622dc2518cf29a0b16b41324cf3905633cc0b34d03917e0a8c3e94d0197160caa67fcb7302cd33f608780fe99f702d40114237846e166a314c6290ce533e642882a30f6d20262418487101108d611a802291e3120c23f88f099ef16741334cf582ba33bc0af41df9722077c1694cf3916e02b44154cf1845208ac4234875860621d2677c03d0141305e0af815d007a172a2ebc5d715e90ade11582b697cf2f9c51780c714bd2fa65f48c17171121d6180887499db03445174ceb8452222a674c0ab02cd203e4078cb911e1339e35c8642907720ec44080ad104120ee05580af1075339607f8b7900c602f2671c04106bd338600c811c98eb0edc63a83ae99bf02b425181668d27169435e869299bb08a45ec4cd589223352652c3011719155e3098328856f0b745f185570db60adc309832a96830bd45a04b4385e606345a14c91890e3242622c2f502b9065e17981970af3075c0fe44558af215ec271440986ea1022140c3790501088622a822097bf012c6524a4386fe290a525c51114950fbe1c583ee81b30e2c06c4659894219620b1c49f02c52dee1708b7a8d030bcc5ef460d80661a021fdc03107f505160288c4481b7051406d42a7828a1832092c125054d025e17280968bdb12942f64b3b861a2cea65ec2e9197929ce0198a72966b016459a42e388fe0b8a624c391189120ce018883299b7017460f4b4189222d02356c3190d95140e28086ac82db140c0b64c8589263212364c06d0d91025e242809699b32f2c5fb81fa99af057c08980a099ab05740af808501e5334e0d4805b039517b618985ec99a311fc07382e902a5333e0d28c209677127459d4ccd85b208ac1934ccb89023242139c4a50c6e1b740b282730bd932e62428cb8999317e424c84ae9703331c27185d1046e2e02663c1a70af62e5a662c49f020a05925d5c5ff1755330e254860309750cfe18d833e88b30ee423e845899830b2c15e8cbf831a07f265ec48702a932ee2108a569973024c0aa4cb7831a074215cc301044a075419382b904da084a356c03f03f20662140c02909d21ab428884e9058200a435886af0cf62fbc1a8843d195509fe14082b504fd31ee0258c7a98df19ec5e4853c82db01140b64c0b87561b1a5e9c05d17a520b60828107105924d60a5814d1269245611f85b0903f31bc0d0469b903e245465b869a927f00cc27b8188926b05f401f8022903f1a6c00380d5019624fa34dcc0b12690f4628f869a821708441e8810b103d32de00380350cf9322e1d58c8a996b12940b34cb3890e0ba42ed4b9d8bee176a4b2c12b0846079249ac67d12ca249c06280cf126a016c48a467d92ca249c0628b9c821300cc27b867d02112e765ce893499630de4634467d8cfa0d3a333c667150532be288837f07dd0efe02183be995b0a2c0e84cab809a0d92654c4270f39329e1238758994b04d403b4ca38bee229a650c04b14e9327e16d8c9d860a0ca25e7cbcf0d29326e5e486b10a69058e08281628cef123c17b8676812f025c0aa4563830205fc10d4113973600f4641410f821e044c01143bf84ba0efa2afc5630abe138a64cc5a70b52138a32cc1d5015e196264ac31d0956045407f4c119736124c17e815d007a0d7c60885630bd1196611383110aea1962648c2e501220552646c1a5043d321617e85e49853124c6144c838926320a22bc2d9044a32121dfc5050331088622b83bf0801087e11082c7043d32160ea81f299070bf40ae4c818cae084a63cc5f30671318e14e83328bcf0bc42f34c5785e2180419b46d588ba10e2201c4030da930fe18984a50bdd30ee1458069176d1f1e24487c6986b069410e4c2985fa179a5f1c48317c5309625384ba88071a1c2014c07835a30825fcc5650ac2138a5fac3070bd90b8e17185a10bb11a2e345842897630bec5d84bf3831a097a5f8c4ff06b92d1e1718b470bb12ec62458bb097d712340ae4bb18bfa2ec22efc18d17be177c0fe4bdf831a09825e0c2ed167d2efe07182649763159c2f34ba780d62eda5d0c52d06d12e662ba85ee96f703940a94b479732092a5a1c267059607f25a0c0f502b92cfe18b8336967b12346484b3b8b7a17b23e3c4a70f8d2ce624484b88f8f112c25c468b8d161b9a1b6c52d06d90eee316862486c70c541548b6c867f069410d4277891a2e9a13ac48d02bd079e035836a83cb012c1c2851f00ee2fcc1b2410989ee1f1a041c177067e185c30a8bc901822fbc0c48c4706c60d940f381e504ee09d408486210c120eec0414b3780c62dea59ac51f0341) (ReplayFast.packedGroup 6 0x3044574838b188631bc35845d783b2028a2c3c5871909157e2af886a8adf0764043817b0ade17562b98d308b4f144c27580271936062a2b9c3bf121d15be157808682f70abc0bd455f81222dba1dfc5f711b10cbe67c885885730b6419542518c76076e313813a835712742de8b3b087a0f8c083868a810f076404385f3111621ac32c890081af097c2828262810f0ae40ed80d7190a30a42e781d905ea051c0d58c831736044c4458251010e172c169831d1a06348c53041ab81ae0bd415c8339190a169c61484930b9e07640a38c831736044c66b83bf04a2021c008801b003a0b4c2af8321035634da184c31d05290ae644581d9067205ec0ed87d5121d076e19c88d882f733c42b78878826f18ec313813682a31b9c2f840d7902a035c17b817b03b20504184888b065e17cc2b785df05ca02440ea8151057208b42b985e90aa607cc32a81db060618822b9c1d505ca0504239861103b515be114822710b10cbe44580d705ee05ec33b85e30aa60cba184c0d705ee05ec2ff86770bc6154c184832f8bbe0b94048822703aa190c45981f2861321f41eb8880822b045465f40d7902a243c24380d706120764678817b0bbe32042eb86108613076467882db111a343c316866f111a07c618385f70655035e0a081d9047e07c446d887910b20ba40488c9117d2035a118c063022d07c6184890e82a30b94315865102a208c40f842b985ca0984131818501c60ae2184c88b05d605040bd82e90bbe024411381d5192218ac318865503e20614130822d0622198a15cc5eb02a108c60718d1a83b708b41198663061222a20bdc81502f616ac0ed823f1116177c686809105ca050448380d7199508565be832a8427210c3e1417b83b616740ec880f0baa18d404882e5028208fc06b8c91121d035e18881d5044e18ac318862d065e195c331861f0caa19bc10a821302f6035c0f981f10ae615bc02584f1004e062c31f80c118b208c415c876b0c0d18d60ec859d03b6175440780af11a2240c2fb86348bab21e444685f70ba9203e42c886d108e0b6c67883030bee0cac3e5cb7d0d4d076e3e581db06320bac2ff83348fcb01d442f47cb902a177c2ce83390be618d448741db8bbe076c2d58311108220546748d2b0c71190e1728ccb101d076e2ef85ab110a1f94665862b0c6e208418981da8c6b339464845eb916607c22efc1d910d5177631a85dc8bab22343f28ce51a1d16a631583110c6e33a20edc83b196907662f582f303b2124c0ed85670bd1130e04c8cf30045076e2f582f3031a076c1afc5670af1076e2f585a90b5607642b38d2d01360d7c0c685eb0ace17540f1823f03b62bc45648ae909e2061c32186b90782130a0edcceb0bd607640ed858784b2320a0edc5eb0ace076a0ecc5eb0ace07640c682f3168634f469641d98bd6159c179818d0af207620edc2f3031a07f416388c483b3177c66082ab10ea0a742f585a90b4e16ac0c682f31a5a07f40ec818103b6003c01a8c990a82072c5fd85870be6205416d87cb1a7f2e2c1944cc18bd606341798cc11a5a097c69ec03d03b10eee1dd813e9a73120469c47cb85b61f2c240880e8a7f14fc2c447cb85b6203c0a98cb901ce1f2a69dc48105b634e607381528bbf236417985eb055e177c1994d378392071c2a1807c8bbf0abc17982c5058e177c19c4d35920e039c40a4d2190821b6e252831304660a5465f860d8b6a040469045eb8bd61b6c306831711b134ce1748cb891d323a431d4be9815e234252dc2e916fd18362f588d9055e1b6c18a8d33175e0c6416382c505e6078c0c6868103fa097c27e816d067216140e8805f17d22ee4269883b0b5a29a45328a5b14c60fc41bf860c9a671b6c16382f3031a07f4692c1c90b0a0ce25f4c05b17d1347e18984a51a3e30fa65fc233052523a6313813c8db717ac47488d88bbb1b6c2ee48e9855e23a2609c09f03f52e1607f806316f1084656d8a5f04222bca5a7c20d16592d162d6826091f3017408b48f18a82138a474c5eb118b0bcc19988d8918300d403e427f982609fa046c2d308de0232421c0751189205e01a81fa8f5f00dc13245eb864617ac48741978aca065a2f5c5eb03ae0bcc0c681fd0aa61ebc16e8d03060e17dc194866f0da2176c24188f68fe3026c0fd46d9887a2e122f5c5eb121d09f6081827c8bd717dc42186050bee0c1c0c682dd0db2078c11f88171a061fc419483730a9219b436e8ceb168a2d3c275818717921ac429b850f0a1a17aa421c6db0c263374445481785560bcc0c6823304be03d4340859d11e217623f8cceb0db21f4c5a0845311d21fc4576480991d21fc622289068fab0b7418385f7065619b436e8b9912011e96252830e8db3349436c87a50f5f0c6c0eb82f3031a0aac0d281fd172e15fc0e447a5846608a4179888d0fca063415582dd04c2097c2ce80e316fe18d436d85f70d4d1b661798d3303ae1b643ea87a30f4a205c46088f905b60c040c68cb903fa18ac2b285610c6e1a6c5c0831f10851b6669981d705e61ebc2fb8cbf05ba154c40485db0db21b6c19786130fe22e7618082a306511ebe16e81d705e61ebc243818d171207f40478553197a18d436d8b9c9a6733ac692484390861294081816499ef038c67b427f820e16f413f4d258c0a34944874d318c0a2be257fc2dd0bb116563028afe8567))) (q (q (ReplayFast.packedGroup 6 0x70c357853b12e529de26585c294c3149c2be4a138ba617440be83410a0e138a1fcc4ed07f20f041a649fd840e15f24f4c5110a2626624efc1eb0311249e35b8c6680a30144105881e921700ec03e490385de056240fc513103d076e07381db1a7123c6254831901fd239e081830f05420942320c02909de0d422d2c1eb0c81131e26385a491b7016c03e46c38a3e1b0a46cc4650969197e18c865e91af12242258b7691a3296c626816485ef08bc17b44038a460da21f6c2e30b42100a188c311173108f611e83ec81070164041464980b2192214cc0630531232e0198a7691670b6c45948c5885a21822ecca130716286a172c2e70bb105561728154916f0b7468448b39a7e0552454cb9517c522361828cc490c301ac1b7476b8ed6218406a89e49117033406a89e8910b006400580a08fb705f43ed488181120b4a3f1c0f102b91f760fe803f013d1f6e0c081fc844f089c3ee82290fb5089e11582270fc50d7627d835c90fb16f446b4879860e085241dc315062e2eba417c9df01a6283a131c83b105d08d617a823504c609840be80f090b305f442c4875845608a4398486b89a213742b44861819a1daa42fc2db05ba206242cc17f038d214611288b6908f13fc6714267858a0aec13348439086031c06589dc9087287c06889e48ed71dac52f4841860a33fa41dc0d301aa2772417cced13f9111e221844711cd20ae04987dc9043083c1058ae09037134c26585ac902b05f40c18814842b0b7410a8afe902b13842688b44901f1b445f14249802233820ecc22f05c203943d281d90491196e174862d0da232f4685808f0cb5202608287fd84a2331213ec30b04f9190603b864103111fc603181188fcb108c542423195ba09e455240b9817208c23efc18f0fe115be2488414801300242b747d58012001c05d40b98032004c05c47d3891e104a32fc4ab19f9178618685e08bb70c446744137861a1294081813702c9165e16e85da85bf14b42cb427d8c76197c13e41d583aa0b7c30e427d845e0a8413e44d989a61362125c2a104951f0e004801901f9044e641811301f9183618d81a506261294667860d05290f2617783c88ac7006c00a85628f6f06440ff47b3832207223d1c54511e11b6e00d80150171196e2a981fe8cb32e8c5bd4657807a03da321c3130cb118c611d82948c43069418d8b968c230c1c31843ed87da166a2f5c0190016027a2f4c019013d17962d0847f01d22d1a2f0c49d0c21177616d8d008427084c5ca82e28baf0a9469f8b7a8abf05f40bf81c88abb18843d144a3806a027a17bc10705ed0ef618c82ed066d0d8e2a4858e82c702b40b1432f862a0ab419a43258a46138a0edc1db0c5d09ce174827285ef0c342de8c15167509ce31686d116fe0914353421385c21204075815283e30c0419441d98cb618ea0bdc4f90b5d05ae18b83348223121c17485dd1979023600d800d013d021e0ec808703e2173c17b817b04660c6c04681470926195a070c3470682104a046c17b0556076404381f102f6084c05185f3063608cc17b85cf0abe249c5c885eb05a6333c0d281dd052a348464a8111021a0ef4070826103261e8404640e18b9e16ac2f088ad01c205ac646421382f60aac0ec808703e2157c0518a410c0a0cbc517832511b105ee0bd81f11736021c0ec8605094617a20bdc2730946175c0ec817b0be6157c51788d90aba08ac3ef8861060e34fc65c417b84e6128c2eb80870c860c7c0a481f105ee173c0ec86770abe0cbc5178363144a095c126825905a6179422d8b7901fe085c053803713ba05ec2a4821284e70abc04381f105ee190c18f8c630bae07641394651917e16f448546438c8607c436d8b9b03b2157c51786511a3a216441787fd1152232c3d28c4d012d1b6e32184a303e2175c04381d90bd31b6c0898c8309260bdc573858704b217a42c085cb043e297c0dc876b819627f236dcd1d11b1195e16981dd19ad190e15786568c0b0c5c5d545df9812019c02d83b28bab004400380a08b2b12941898164877f0c4c65a43639a6a1f4a0f8c90f0bbe07c41df86050c862be20f8c2af0bbe0d8c11581f10ba90d8e0f888d107ae232a0f8c08703e20c7c5b641f1921e07c4155836303e207642ca881b105e08ac2ea4595810e0c6c0d285730db50d8e1b181f183e207642ca468b90121f4a331cb8b1999165643586430ba907c615781f08947340c46c432f814609ce2af8a3083e3195c0f8882b105e1ecc2fb82a30b2907c632b81d904e6214445482e7060e08ac25181f084e7195c2b981d9065e0b9c13987a50c7218dc368866d17c6190c0f888ca8c8708ac46c427386161f0c3288ae703e209cc336432f8616216419787b70c860b7432cc32916e61e9232bc08705d6300232ac59d177d084e109865104561f92328c7c304561eda321c5f710b118d610e821f03ba2dd205bc56b0152087a046c023016e077404641118222301a318c5570bdd18862fb87688ac702ec2b1461f80b630220d3c1a7043d18462de85f08bd7174c62545e3842e30822d3c111021a008a2b7c007017905ee5cd81d9047e157c5168a3913ba169c5154087810e15bc0ec817b0bc62e6c2af8a2e8bc7021c2b781d902f6178c05181130b96032c52f45e3810e15bc0ec817b13fa06e40df81c5006a2b6c5648aef0a26175c5a08c8301da) (ReplayFast.packedGroup 6 0xd141a38470895f12bc3d54945894e10d2238c14908e1250629a8aa88cc319845a5489b86322a7228bc3cb0a96145a35fc48b094e12d2238c4a908e1145e28b86be8fa70d041a387d28d6f2c0c587837b140912be257871c833b12bc0ce848d0e39067644d83431636067425786b709aa008400b834509be0d1c23884a70952170c08c8b3319522ac244dc4b30ef212bc35b819d1226226a0cec4b306860d0402a896d130625c44b0819d12f20f2c3c8419d8066160c2c08973033a25d249ec2cf00aa07f235bc1470e3912ce1a1893d0d6e12cc1ba896e8d6f0d0c1ba89708967250449e8345068e1adc25884b308e11ade1a186b6927b0d0c1a0896d161a2c044b5837d12262c0a35bc38906ea2c3a257c4af128a25041a183410b0616144a4838d0d6e0dd45898a0315d62c5427781c3159600cc0f5893d13bd25264a2834306822c045748b09160e0e041e585170a9628040de8adf0d7f016410686bf14e925161a18341128a2c041bf8b04928b0dd41c58b1092830d0c1a08b0d06ea2c6a49ecce718591b7e36f8a5a926708cc1798bf2915322a404b4917815a0efa457c31f01fd12be3bc84af115d244e25984b1170d22be44d8833115e231e3d0844f0f2d22be44d8833115e10ec17484870f3a0f8c3808d3901ce10063178687080122be22687a0895f1adc3c24497892e12ba44dc343068215241d7488b860e0ca224bc4970f2120ce3c283d50f211ade1e183c10d6d1b7e5ca8cb28d8b16740718cfa8d6f345c65945a589e21692330cb4d084e2aea2e6c0c117de2a0462c45c785de2cfa2dfc88b15d904261e18108805b13bc01645078a0e2c741bf8b0e8a6b14d45538425163114d62118421155d14be27889de8a0f0e541be8b108a0b122425b435180660d42237c41f053111b61d48bca88670ba45c68cb288570e7c64743a7874e2f2a20ec39f1795102e227804687f3083463d43c798722e7c33043c58a5615f2029c053079a31f20cec291173e31a2016c02d03390e3e096841c809b0134012812f00ed0dc62e8852f051a17121b2c52b0ba60f342be82191225097612e8502864b010c53e42d18ba20c9202ac05505a2245a192c52d0856170a16fc4e90726313a168c0d512cd09be29489c4841f226c463419f8ba617441a18324833b0f141a7419589ca14d2092c5f7118501560da81bf00aa0dcc0ca819d041e0db409282cd05920a4c234846d086e12fa092c3731846067c53d840b081a0dfc4d98999024a254a0cfc2cd05920a4c0cf837912a2265c4d8826f134e265c16785d105922e4c10e82951385067e4f4819e84e3103c2d6420f833a065402a8373037e06d413889e9041e0b440cfc9b31332254c4df819f04090b461bc896c824b2724092894884e3067402a837308d211b41388439191d09c60ce819500aa06fc0da8969130225344b1838b0a1e08144b680c108161abc63f897a833f03042748c32833b01541b9819d033e092621681e6833f01541b9819d18c201740ca81bf036a0924138899b0a2631cc0cf4271871e25b20cfc99b135226d44e689cb138209c410684e90d6e067a124c24900a90a561068876833b01540ce819484930dcc107c0390a0e0d6a0cec97106e60de45e5896c832b070c4b94055838606540ce8055138906760ca81c3150a03040da899d13562fbc02c8b35188e1b0c53a820704d60a5420f8c4113a101560e181b5037e06544d58343150a03044db899d00aa255c2e9846f05a211a4230817d0b7e274428c820d033e067413882df13a50676280858880ab174c02a86e504de29d4285819d13fa27420caca8517de03040df81b50ba60b2416689670a761ac433d8195052609242898c6706ca083c2e8846908da253c499895500b60dc44af83c712a610dc02c85cd14ea149c4ad43c78ba611bc168846908c205f41a1852d05be284c280850512a225641fc895c86e32554234846d0b6a09c46298439033e254c106804f12b50d96633851306ca253c499837112be09c4623819f12a608341d18ab712b50dc6611895300b22cd43618a75040e107c620895a86cb144c2e9820f80aa1b9461b81a114ea26e44de820714c106560da853b0d6219ec107850b0a2606544f4420f950a259c06085d1041e092462c826b052a0d9429684330b990d965f780c114ea316413581a1040e12fc2e9841f06ca171a14ac1bf12d22a140608c03130109260da8962832b0b3416481b5037e092414a83430072174c2e8846108da05f450984e3132e14140ca89a3106625145e980dd085a0f1a124c3430ba611bc168846908c205f42968c2305be284c4cd85010a0a265c4cf83f91345083e10783710491171e53089c6849306d4124420f836a083c124c97100b2258a107c1b5037e083c12489628b7f0b240df86df0686070c2e985d1058611a4230817d0a52138c280858f06660d9e25b85c6849325a41388980841f0b240da8a8512ce03042e982cf0492086c2df820f18ce08341b38940841f174c49e820f06ce26822dfc19f019a24f2124c1b5150a0304124819f12c509260da89670ba6081c12489a5041a276c1b3c5290af909260da8963036a06fc5428967041a081c16682c9052a017436288af0686174c2e8817d017a092420f83670b7e138c2be85910a0a2762457c1b5037e0b341648295115d1b7e1d186de950b)) (q (ReplayFast.packedGroup 6 0x15a20bbc055059e0b0c0fd8bf7127900c60cf89730062260c4b6858112f20a54286838b09d2174c2e78ac70d621abc5e4893f03c615a427e897b00662f240c5867b06a205dc19e85cf04e2167c472856d0c0d0a5602a896084df01540e5403192da067c02a82950062142413783c10716237a137c00f00aa0b3c16181fd0ba617444c681eb0782217439a83750b1209bc2714031833e0a5402a82cf058607f415c80310a1e144c1c583c110ba07ac4ca837113090ae602a82cf058607f40cf8343131900c61c584ef05720f0402a85cf0a6e24e435880310cf6250c1a6825907e216c215cc4ef006607ac5e7429580aa173c4c789cf006613dc1c582950572310c358867b17920d440c583f112290ae6287851316560dc44cf4295801e273c02a85d30ba214244eb82950a16144c271817f133d0a5602a898f09ee173c62186b104e223aa0cfc1bb033d09e60f6892a833f260c19d858304f2015416782c3059207142c2821d03fa0a54168892513960ae41cb8733033d0b4602a80d512362464491820d03d61cc40cf4295838a26a448e83970eee067a13cc2cf05920b4410e8967059a0b241d0829b12c60a5413c8980852b0e844a6427992f209e414a419f8a8a067a1a1c1eb0782218a19dc983001e25c402a85d3059e174416182c9038a160c2c285410a8a08740fe84e306760e043b987330e8a15d415c89ae8677246c48e89250a2e248a15cc055132207ac4ea42a98a42170a138c0330cf62f241a885a10315067602a85d10586173c16684f904e205ea090c03717d9042e152895681c333745b985da81871a6c5c140b385960afc12f40a5801e24d433e400b801630aa010c31116e202ca00ec427161d005e11582b8801f030c052800f12d21e82007c021002e003c00e80e1068a042c25380bb02321c2439386fb1762293c05080c7144d042e070848b0b9e1a6c5c340e18c0a029605287a10966038405287a10216051c4a4844d0242173c1a289130cc904864a4819d12260482085c0a50f42005c00e84af068a02ec1a140e18eea0f5c3b840a586761c74052843b0552038408542a9814a10ec20d810b01ea0aa220dc601014a133c26f843f0b5e1c444a884ab09b61d6c396863705ae19b464e40a581861dbc19d871d0e02051c05287ab0b9e0bf420d879708ea332434e86a50dba184c22182d705b21d6c39f847716c61d8c5c1874b06221e4223bc2290e9606341af44438e0202943d5841b0f2e11d466486a50c26173c19d871d028e0c1c24c8be1065208a4115871105461d2c39f8b830ec502961838499014a11e416e8cc917c21a94114822b0c261d2c39f87030c421d8a20dc33b0e3a0c1c38f87110eb60b5c19486730cd6332423b87848677030c0a787250b56125c34f862d0ede110c19d8b650e22038c20d45ab8876110c010800f12a61f4c2d580f6892f11ec24b433b88f6332419d87148e4b1c0439280e70f2d1c96300810b08f62d94316869f092d1c7e07a841a8e2f0b5c15283288e2b0b6c44543438e121e420cec0a5068606744b8897907961e4a090c19d02421e4a388c0c30e021dbc152875a8ddf118423484ba8ccb008400b81191562048437d87268c0b030c332460181861dba108c0a90421162e18b8b968423208410840c3818620cc3d044db8f22245c39644d586263312238c0bb043d110e4ae84ae824302941a18b1b07962cba085c70108861e5a061c0c30c0217cc23840c38186123400e800f013e122c0858017003a2f0405e8be68217029426d84cf0b15030e25d84a70e220d14061831518ad030e26a84df0b861bbc3028021002e048426a8bb9003a030c0528343155e2c645968a6f02162b8a388c7910e221c2638480a5068629941e78b148e23029466184db099e005c00e80c31782162a384c0a5079a0f2c535458b8ad2162a377c7630b7a1e72052c4db09aa20cc3d080a50dde180c4af46ef90661e8438486ef03390fb623f83e301d20fb2384c7090f551c3618e80fe8e1320cc3d080a5091a007437ccbb105fa33d2377c5f70edd19964a7876e814b20cc3d086650c06136c26a80a5178215f2052c6ef0cca136c267800f003a02942b488330f42180c19c858f038a098a377c8330f42199430184db09aa0bc44b5466590661e844a483430042005c33286ef0e1a121c24087870efa0d14225844f02321c9437c877f0ee204143bd8361154d1bbe33288330f4225241a18021002e120c242847d0e3e1c541a2844b089e046437787170e122a9c1b087108d131a2436c46658ede1c04419896f0f0a0b6c1ee8cb90c5618bc34386650ef108861f180e7044119960a087a1129210ec22688c70f3a039c24e83e304430884332496f8e1a0f5c388427184e2097a0f0c2eb03c125ae59f857c92d317e43b7495f8b8e15f24aec5f50f5506660cc81ca92b70c0c195495980aa0b3c16181fc81c312440704957911a2dcc64e47899a72039c1dd46fb8f12041437d48e78a9201f22f3c0e911cd15be68a8334887f1c0421f879c891f124c17e8c290ace335a1a3c5ff0683159c2f342a986820d1c2b741e18552078220dc341068e16ac247841a92ab0dec503495386820d1c247841492a3173c0a38493170d054e5c581528e070b745ce46ef8dde1c5c0828702929f17dc3d54949897a17cc2fe8471833a1eaa1a2c48b0b9e) (q (ReplayFast.packedGroup 6 0x1d1c057878a8683080c00a801b08f202f450f4203830205f417d856704050c2600d83090a12059a184c5ff05e2124c1a08cf484cb0c5c287425594ba29ac1068a5e84a711ec0aa821587b61cda05dc01b09161be405d417586360a6a05dc08d0bfa122c00a801b097612a405d411582ea1c6c12987a904aa0994267817d0612045437f82a30ec104560bf817d022a145c15d83070a420852219c4d1001a007c270817d01f2341208ac31d022909963d481750e361344006801f09c2099212ac7a902ea1c6c268800d003e138412a82658b5e03dc46b852b0966133c67d42558f52094c38d84cf0a49094e14e81750e361344006801f09c2133c132871b02ea133c37f829d060e1c54263866f0c5a1ea414e843319220bcc129825511ae1ce21bbc6d5096909962d780f711ae1154259879909020dda10ac48705b60cac13282148ac706040c1897712f20b4a292c2f30a2d115629284b319f50dc6155845484cb1674337837104c914862b188748a2f060c0be826184c21b1412f4309860e0b6c24385f7061110ce183843289bf0c043318c9088670b6c0c1817d090e17dc27c8cf706ed0c2627c865506ed05d638d82db09ae05d427085c309be0c1c26786eb0f521e6c24e83090dfe131c1b38715086613e433684ed0dba17bc5fa854b0b7216dc349430982fe0a74184829689bf1c6c267817d0f521e6c3b08b3b0b7a1b8426f862d19221cf2267c5f70f5112be33686370dba02da0f6c44d097907a60f48a3b03da12bc51542b5899e0ad42f2450b845e179227cc7cb0651131e16d8d3f1a7502de1df80b7187d12ce259850b0df912ce26384f90ead0756259874d0eba0a9437a416782ce0abc0b3800d002a145c473885883171ea42fa879e82cf062c0b383190e55059e0c58167062e1d220b3c16703160c543b0818b05fe1d640a181d482cf062c17f84a50c72059c18b84dd09ae05fc2be821083ab08bc0ea873c893316f43cd418b8932173c43584990e7a003400d80a10315145e157855e893300340c080150306006c29082f10932145c169456f8a6a1982295c7a90a4b1d642d087948a431a6c5c882ef001a006c04e82eb09a2007c270817d180a16bc23c8a25147a329c51540bb81762f9a28bc09d0cf9143e0c0818305da1a6c169450b8de603ac376450985da00340c0817d0036304a27cc0e50e250c260bf8015003e060c08c83090239017e02f86b689ef12a400a801b02de03fc18f80bc89cb0be405044e382fe060c56744df893a17dc5fa865b0dc1136e18385f7099f0b8c5be8716898f039c074870684a3127c082825089870b842eb44b389660a8414f86f689671bcc151874e895f07ac5174499828e173c17e8b90892f125c0068015093201f442c44998a92157a24bc00d0036125c15680a10e7a1db41158a2e892f1cf424b873d09ba13440be856903d1125e0488095011e125a0f7c17f0302157c2bf821c83d307b456981e915e107b60f781ed1591125e5cd870a88f31c6c048873c88ef1db42fd87a888eb148c6324455834a2f6a221c011000e027a21fc485012622ca20dc31f0d95102606e815c87a70c7c1b2439185de123413a839102b90f165bc8b8505990e4647883510d59055616d80911a3205521bbc2db02a61c521b8c0e30c5a296a09fc13f0c520ca2070c5f701c10d9e18382d7090e17dc2eb41898d621abc5e480c10312000462c436589521b2c00780fe84a30c14128816486a3021401e800e869b2de415d815e8483048c120434580ce0daa007c00f166d0d0e007865e8677003c3f14235801e08d2078c00f01e10cce00785a6859f003c26141df801e077a166c00f19a90ae60078b80852b003c5fc4247801e1152087c00f021d03ce00780f2848b003c2714023801e008a107c2eb0add067627384c718d505ee2878c7e82ef147c02c8409158d017e02f8a0306ee280202fc391070a2c02018c19d0062017c122817b0a66083c4608176841f083c123417782ee259a122c24502f5091e2e983c4841f083c018c17b0a6600c402a81d0841f00c40bd8bbb00aa0b0c16482cd00be0914199868d04be017c03e81a5007600d410789b1136632bc497424597760dfc4b84241804e012403b419d82f614cc0188055039105ee4b9817b0062151400780550ba6174442c84e30a4a071a0bdc9730062260c02a82c305920b34199817b04c20674122417b92e6260c018817a847f0a8c321417b82f6003c2e885d30f461d443a983d30ea905ee1618055059e174423085cf047e05ec12080370b0a07f41238011002633d407b42478d1a0902122c46908c20d9a120c055048226244c98245128509061208243048e251a0c5c0550316261c49681ef135909e643f86c2806300c44b34271901e19ba137c4871165067e5418bcd159905de14a897912e629fc4944031806205dc485817700b6033449b41778062067c02a826f04e205dc15c898d131e24644c5839909ca292c2c486af03962fbc029827912750ae602a82b9129613ac0e5853b0d621abc5e48bef0d2a0004013891f148631f41b2892485a3144456342b981aa2482138c05504e22fdc15c891901a224aa15cc1e901aa2442138c0d504e109e62e9852b043215f2138c055123207ac491426f833e2eec137418b80aa062c13c898e831707ac0f4893082ef05dc2e985cf09fe) (ReplayFast.packedGroup 6 0x2c64288802502121abc5f7805700a62abc537814515c605fc1a88af70cce28fa084c02b15ae13ac013837300d20b0458c402b804a00ac013837300d22c6428881c1141a0ea45918109155e015c34186b518d504260e08a0d021206d4571410983822834013802501ba042459884e700ba0dcc0348649163104262088bc280d307045068c0b073e009c592404981922bda015c16d1661009e01280450cea2cc4273804900d200ac5068bcb15ae009c5288bc90d6204245f88b2b032a2cb41cc82c1163201b4639410997962b5c02480250cea2cc40158a0d004e29445e486b10c8a1af412183f1081a06741cd8b22805701a401580c5836a2b5a015c0c5164601a402480250cea2cc42738211004a19d4598824314a2061c0158a3f17ee042457b421197921ac4218825e818b29e40124083828a2b5a034c049053a14cc5e581c88093009433a8b3109ce2bf40248ad702fa29ec1f8840d037e06cc5918af7141a2b8c1cd804b156a1a8c35786b3165a03043478c67019e29bc51f8ab706a2084429a844880932bf4012814515c629e40dc8a0d004e2bdc0628025164601a455780490256033c2d2808280d3037461d806905160474255860b080e2eec21a40c5818a06e4506838704bd03160a28ae2804b009457b404780a629ba017cbbb15c500960128b25005e2b5c0f282411632011c20f80c516460e0c0da827915c5031606281e4808f079402380c5805e11b456b4047805e2b5c062804682d302f40b48880818b00940f2824116320314537802f15ae06fc1f88b2516460e0c2888afd071e14ec55786af036a0a64571424183ca00bc20e8ad683cb0354506402f818a29bc0128b25153200bc0f28241165609543588bc915061a5451f81e30082172a12aca0d164a099412a8b1884cb01645718b250a620ae413285310432153c2be4241941a01645718b25005e06142978647179218643588255163214c415c8ac7048214345578b2d195a106215cc37304d109561c382d083cb01645718b2503ca2f2435882b904aa2c6215cc0650d41079654186950aa228fa062c025164a079456b84eb018a0324506839f1632014c61e8a4a84cb2cb42868ac684ab13ac52540c583ca2b5c0128b25153200bc02c8ae3018a28fc12a825f97762c6212ac51109d62fdc5958c9b0a5d07960648a0d036a03245068025164a2b8c633864d0d0610740298b18804b2bdc01280cd14dd0096012805b141a070606a8af6836f070457e402584a62b5c01283a7164500961ce8b1904a62b5c6458a0d036e2b8c54c8131004a25940f28385155e107c025807705321852129c14515c6068e57b80d5037a28320a2c05915ed04260f58b2a80b303545068059163204245858c0b164a144c2758145124e29ba0a2c0d5141a016458c8109161600ec1cf826909960d6a084c0cd14de03545068059163205145968ab706e60e940848b25147e144c2e44145819a29bc06a8a0d00b22c6428c8145021228fc01a85c9164a0e94129414580b22c6406a8a0d00c20dcc1c58bc71649020e51f8bf71655016604180590702283202cc08300b20dd4585405999160162041c0d50346283202ccb250106147c333805881072c9428f8373070e0de45068b0b00b200ec03e8a8300b618fc53780c1028901665928a3f00b20dcc1c38379070628345858b23006a01f422185d51536124417c840d02b9016651f84eb0a3e01644be8255141a009c12f80c107a231ec5378207010a02f40318aaf0b9a020c03b425f89d61abc29b425589d6193c060851b18ce29ba0d1c51f034629bc12a8b2509d6292c33386af0a3628fa12ac1a314de095451f80350a3618fc4658b0b07562fdc59581c509e214bc0f58afd005e061c54c82430cea2cc212ac10919162c2a129c6c717da2c640e28aaf15fa1a5c439864b0cf60f5c5394211826204ac54c8351155d0836003836a8417075c19f410b85ae042a101c2a105ed0656286819482d70bb40b5405386fe014a0f7c09b059d065e0cb82b883bf0bd419d41d98bee21e20c1c2a103b103d611d859a813f0bec04f40b78b0a0cc42af408d8e7a023407a82ed0fb61d240bf80b706321b6c0c185810422080a0c1cae5041629c207ac08d0eda08a43a440b78d362e440bf8963130608342c08562811b02343b6873d02fe162c132830912b1023639e817f011a0a740ef809d0e360be43ed85530f52095436786370dba03d405b81ef0de103d614e82a5030605f43ac881501ea097a0efc08d001a06040be801b029e077c1798c1283bf1d6415286fe811b077c0a7800d030205f400d808d0576304a046c1df029e05fc0c0821d02fa02340ff858101a629020efc4d709a205fc0c084e103061c6c0a382f90fb6094c10e81df061316044c14253813a1c6c17c87db0aa60c6c18f830904a60b743d443098de21cbc39187210e06120c45b866e84a705fc12941ef863e07ba12ac59709061e02129c4af193908561088254840729ac1068a5c8177143c0b3409d813a0bf4249801b19ea027e2b387da813b0c2405d800d02fa006c04f8203013a094c23c8a2f042a08ac3b283d50ecd094e006801b013a1da438c873b045634a2101c2fb06bd027e006801b013e0c2405d8203092e0d0422a847b015e1d0c3828741060217e4129447b8ece1cdc387875f060211ec2fc815488ab))))) (q (q (q (ReplayFast.packedGroup 6 0x15842bc4157860e05520a2c8ff07ae23d2097c48d04ea057401e831d00fe0214365403f805200fa094c315055a2aca08fc27d061d0476179818d0466098208ac18d0cb5043e337870282130c1c16c8311044a2da207cc23305561832079c6030b8d02de18180b6801b0c64255800d113503c6255889b06322e6c641800d801a03fa028c2ef0632014206ec5fd0ced015e17c86330132057404d805681b7122c2fe84b8817b09ac05e40d9897e0002064c0e9027d031610683588183120407384011a7502f625f85bd000102ee3c183d70f1d02e6254848d097502de11485dc816315cc2fc85730bea237201fc1d7057a08e40fe8201007e005204fc2dd194a2bfa04ec09d05420a8c44c409d8f7a0a7c3e2408d914a241c2d0890e810700f42f480f880ff12a402180fe80ef10942108abc80d30be40af4059957a2b042108abe801b00341a84057801a0f4a029c00d06c9014600683c4809b00341c8404b801a0d0a024c00d03bd011e00680f080870034199402f801a07ba016c00d059900ae00681968053003414a4025801a091a011c00d021d007e00680f280370034122401580460036024809d001a005402684ad005234c200ac015009a1db200ac04d095a00a4025400d803e01240bf800d002a05f43cf848d095200ac0ae80250036072c03e800f008e0aac016401b8092013404e801f0086051c00a801b0a9207140188b91063e02f43b5402b8092007c17a84a9001a00540158157008e01f4131402582fe00540be81c9038e1524346401f813a0124026801f16821ea4395802f0556010c3b686ff004a1d8200fc049009a010c3d4801f0e561db418386ff0bda1ba430987170eb1007e024804d003e09ac26884e10b5e010c028876d060e0b7402b832b15f20164029873c80b305fc56d851d02fa2b2427a804903c60be40c487db02f616145774057811a0b9c2da822500a60ca414e84e30e91014e33786d117c61e02028c4dd09a205f457a8ad5011a07ac0f185691651007e3b084d709c21714000817f002a007c0ea8117056208c2026c4d7001a007c2708167013e014415682af0b8a01342f987610002062c59e80fd0f8e1262028c16705da1f6c0bf817d1a4901360b381e3011a0bb43ed896715f202dc05d404982fe05f4026816705da078c3ed8049011a259c57c80bb066216140e4404982ce0bb4024808f013e17cc197833706321ea438d8cbd0c561bfc3b0872b0c6e1e92026c04d0eda027408a404d8eda02740148d31009708ac0464049830205f462e8166808f003400f85b301f9010e267876c8073122422784b4805f1344006801509c2006c2d68235086500b600a801f023a13da015c48d001a006c0ae84e502b500a623b855c804f06442bc402585ba08fa007c44d023d00060078b25004a2c2c1c58af703ca00045958af7004e2b8c02c8ad7001e2c94289802516160fbc06c8a3f14de07e46184001801e2c940138ae30a262bdc0128b0b09d214dc02886b114de19ec02d802d147e0214148800118a2207a013c00f164a009c014851116320e8c5918025161613a429d86b10cf62f241fd88e1153228fc0da802a805300a401380251616003c59284e90a6e24e43578bef07820fbc5958a3f005e0e8c58c805314de172461881f915ad00be0128b0b001e2c9401484e90a6e0fbc51f86b10cf62f2459183c707f62cc454c804300572b5c49f81e3006a221429e4029804a2c2c01980c4804f00ac57b86af018200a458c8027141a003c59280c914de2adc1348b2d0a620fe45714029804a2c2c0138a0d001e2c941408cb116461ac433d82df07e200a2015c0251616003c59284e9058214e458c800f164a144c01740298a221abc5f78cab083e1142013caf700522c640138ae3036a2b5c0078b25004a2c2c65886b10d5e2f245f78a83127e28fc0f18c31008d00a60178027828a2b5c01c800f164a144c0128b0b09d214dc35780c1037e2bf41028bed155d003e0078a0d0346009c571400f83462b8c04181b703462b8c0258025161600a44be825315ae00ac007864b0c9a19ec30c868317be01dc591812f02522a6455780dd07422b4458c8b310d862ffc279849b069e313c1dc847d07ea1a22015c025071a2c2a007c1a315c6012c0128b0b0052003c33c867f17de186c5ef8077164604a40248aaf07422c6423786c2801f094c56b81a315c6012c0128b0b0052003c58c802b155e0e845918c491662010c26084ef034201345954043804a2c2c1a783fb07820f0c54c8b2b04ba28fa015c1a315c6009458580290dca131428c834f165a15fc1e08b2a801f094c56b81a315c60094585802912fe260434b8b35188e2abc103826b001e1a1430d8bdf00562c8c54c804301ba2b4459884f3189e0fc407e824f04b6015c024c04914dd015e03181690171003e0d18ae3188e09b459a869704a62b5c3618bff001e2cac2bf8b2d19422bda007c49b00960094585802902f225f42778641069e0f8c23e83b9001e19a430b860f17be10a2026c1a315c615fc5a78af6801f0ee424d8aaf02fa0094585833d12fa0f8c1a5847d0cd2183c21483fb15320134021860900fe02c40078a6e809b0f9406d845880570dec0264025838228340128b25005606f4571402b804a2c940e08a0d004f070c041402580562b5c0e08a0d004e0ea4591837300d2) (ReplayFast.packedGroup 6 0x22616d81a280a30c1c140404d87ce0fac07e404b890e130a01ac43d0069011e24e826517e9010e252831311d2059201ac2a501d20942011c603167d003605884ab00a2226c177800d006a012c042817102b1003617780b11136008c60b84610956014418c8b8501e201340ce8043001a033c0a3804701123152021c0b11136008c48185cb00820c6425580ff033a02d4021842d009a01442298549076502d618c80b1095603fc028889b064a341c481404381620674255805101e2013402182af048e152403f82251641010e0ce82ef0162226c0118c1708e6118422e8c95009a0abc1a0830d079217cc0ce829d063202c425580ff0202014444d80f1192a0134177814700fe072c0cd81b1042e0b4c116827b0cba1b4417182e5035d008e0588319095603fc0118262806b00dc01a8902807f010c1eb803e816304a402682b8811f13ec27f858e811b127c082816880ff07040464043838223da01fc1c11201009e1da840b0765006e05a807e8023009c34d81d71712188410581a50636331c01f8025003608ec0c4809b05da00442c081f70afe02c405a81cb19a6023c55b818f0ffe0dbc021418f956e02940c7804319460982021cb2716360dfc021408f83960dcc03d807f011d063e072807d006e28940698a9081630c6c013869b03ae188401f8025031200440fb857f0b020bb410581a50396334c05887d500f902c60e58373011e12f41d183a90162034c51c8a33145a28d40198a2a81632bac56d8ae9159200cc577408f8162010e56c8b2714822be40cf8ae48023009c047820b0c42009c01f8025063608ec0218011003202d40d2824102323082021c02703fe063c310803f004a08ec10581a504de010c610426f804e023e0ff81bf04c5010e0218b8e807f15943db402784160214047814705f20d7c013803e83eb0214251408f86ca07d4176820b010a023c0d284a30396071c2a4829d04de098613088cc84df09bc1b8c37110060f5c400437187ba0f64402426f84de24141eb88fa84df0c1c2fb826e86df17dc40c4365841602140eb87dd06bf159434d803e82a318f42528150803717442e9801a819f070404685b1019d0d66030836e86a302fc5f342b983820ae21a7cc0d17110d2e2468c4485cf019c027401d8a6a007400042e38382212c43682e310cd033e5058af5019e28f216fc2e705be0e641c68b5a81a3283c0688a448687033406a89e6805f00bc2c44341838222fa19ec5f7167502be0578024810f070404341fd815629b20d7c1c1121d00fe0eb831b031200940eb831b03122e5c0d7803f005207f219dc82b10a90cce17b881280bb017408c424381d6090c198c0e501d21fea085c10b107d05ae2bf816a844b0894345432f81c62342195c4fd0b5d025e04b88c8864f14b463241dd915223320a6c14d03b90c3e4dd87f086170e045ae419383261eba184c5430a8e006a0d8cbaf03610c0e01088d285f716f444941138032044a17bc5bd0fe50606276818085e7222405e887685cf0b7c2ec42bd857a325a16fc389072a0e5c50a42d1952a2a3c09589ea859f01141ad42cd80d60462160c3130c6e1b741df8595015204046468d2f00ab0c6c02a42b9897e194400042b78b7a1efa15ac5f70fad0a8630183bc853f0ab436942998912105a14ac553030d0a46243815485172f441ab858e8503155c5fa40eb8f5a1f0407587ba84fb041c082882684f322142ea811884db09b43f680e9100d09b607280e711390996371860f0db1088615282d7064d050631581410c5d025e04b87f882831a1c0a0822083bb077412d426187ae234a0a5c14b01f9097e43e88aa84bb21ec18888d2834f15ec0d3425b86362ff202ac1a5190e0cfa01fc055007d095608088d08127025404987e0836306c421a416b8b0a05aa129c2a50569081e170820680ff0c7403f40bd883e02f2127c43d07d9092e18d8370848f0abc2d841f985b613e2017c1f9005d025e04b8856848b0a8c429424381ce225a01dc03b039500fe0eb803e8483170431841ad979633640fe40ab8156220c0568822814b1f341eb87ce807f06b401f80a505a500fe11d81af007d08e60c78816816706340598b88846b00ec01b8414836306c421b423181d22a5a0fdc6cd03f5089622383e10f9108463de81b7836e1f5a0a5c14b178908365f38443118102be2a287b2815702bc055883c840f08bc072824a840b2d9c66e42018452256a0dec1bd108907be01d8be483d707ac0f7837912a907be5888393140507ae5808b05070e2802031c063176d079617c815c813b079404e88aa83cb02743df82a51125078e15188b883bf230c15187d68343226446e85a111a9026e17c814705a6344c0eb857c80d3068403440238132026c01141d583ae0be43ef41a1813206820e0c3db07be23ba0dec83f0b4220920dbc5a10fa106d6150850a82ef004c00380fc803f077400f4175835e05d2019c03302ed068e15280e50ab5068604d801482ff0c6c61a4005800a05fa0cec3191565065e2d48d32832b11fc2cb40bb8a9614542c885550aee1aec05d418b894218420c4c5d117b9061e0c68b6a80af123402b41818ab21ae405dc0bb0d2105fe05d84c8800b02ec002417d8bee0ada0bdc2f9025d05ae0b581bb0b1505e6176832e82db0c2c081816981ce23420b3c2f5025d00ae179802b031a)) (q (ReplayFast.packedGroup 6 0xdae377803e869b141401f4341967a00fa196c8f1007d0b7e356803e85a7330c01f427584ea00fa13bc277007d0b0e365803e82df05bc01f42b78da600fa0adc15b007d0a06613803e84ff16cc01f427d894e00fa11ec4b1007d086e225803e83ab113c01f41cd889a00fa0e4c489007d071e2fe803e835b12a401f41918c0600fa0afc4bd007d034625d803e815f12dc01f409d891a00fa03ec48b007d018e16f82b7160101664a2803e80af16f44614053839a0802018c03f006217cc377404d814a09fc07982b1009a073c2a4803f01e609ec026805904fe027415882d300fa073c0e3805704fa018c5d38bcb043e160c029407d85f217cc03e4059807e0be4246815d007e09fc07982b1013a013402b8059089e05dc0688c09050101f60eb81ad06d6018609b82d080b309fc07982b1013a013417c81d7035a0dba026c03f009a09fc079805703aa01642268079089e0eb415881c903220b4c03087c308e1018613d85b104fe0b4c07e84bf047a009202cc03f03aa013417c81d7091a236c03e821f0436057401f82c50026075413f80f301fa112c202840f056212fc2cd80ae809b00fc026805705f212340af861f043e013c13f80f300c215e40df805880c300fc2c084bc809f01840274059813a0162026c03f04fe0b0c24684a705a600dc02684370872003c1b642d3807e0be45f542c3807e0be402b848d081223e202cc145023612fc02c427f802209ee5d8803e81e703cc01f41db84fe17820c0c1cb175e0562098c6c1000e3222097c1db0149007e2488341067e007c0ae410d8262032c06a8a4c81d709ec4fa4089958a10945b0405396ae0b4c5a84009807e0c74029812f192a0afc0a289050012069400d80eb15d608ec2a4807b004e072a029c7d700a6229c437881901220222029c18111b9002601f84a9063a03fc08686cb17b200240298c0e830300341968818811b16440c0408b86260232029c27505860aec254848d069a056c0a4805301161aa208cc4430bd604621baca0105c62c02173c58d05ce07aa1b9c3cf079629921b7c9ff06062bea1b5ca1106062d421b2c3031585079e5d08c7703ce088a168c2d11199094612887fe86c317dc3ff435f86be2c141208b1086bf0bcc1708b0085a70b4c50843439082327a0c0c6a7196632440c0414b83ae0c6c5c1814a86830aec62d4089860e022215ac2b50f890cee11581d8866301d411d8a16864b033416bc2d7064a10942138a88864b32ec52a42d795162a342118a588193160c10f4005800a06f203bc2d70191016602c807716a6109c5ac4077884601da13ec27d13fd01fe226807e862f14a44304311854e2352186c39f0d31047e590811f15590c2e5248a290846291a09bc3dd026d0c161ec813686070e3409b42f3871604da172c441026d0b8e1c0813685c30dfc09b42df86fa04da169c37b026d09061ba813683470e6409b40eb977a090206ec1a301d500ce1bf80328037006c20d408781ba021a0a0c47d02810b462fb88fa859f17dc48242cb991e100c12142c189f60b3a15cca870fca294a15bc389026d0a9e2228136803b00744a042a583ae0bb418b82d280eb01d409b406d8a6201b42538bb285030d0c573427d81aa2d240958ab884f703344f140d181a20354417427190c608ac466426f83d62adc2c6426593da03344f04215842a0bca130c507026d094607388d480bf0ec402f813684870b7c1db8136848331b4632821a84770d8409b422d845a0daa117c583009e0562116c04f0a7e2eca112cb7b01ca0eea0acc3b502b204da0f5c3b303d604da108c3cd1629081e2f58656829b05343e1411d85560472102c48102a906de25282c0831f117446c4173894e0dda05ac0b50149050e5108a1d0846288a09bc8df07ae238a08fc423162d03a62fb820506210206183818e80ff17f435f4073891a056c0ae88c100b605ca038c005037a080403f800d042203ec038823b102101c600680e904490016100807f000a084410b85a100e220641708d390c5618dc10340718c0605842468b3d04ee171c48280bf015600f460e8a4f020a0f64486800f11d5001610081b703420c141008005121217dc38b866d0c6e08b2002c1a104020a9418282d7028616842cf85a301d21e9c2528241118608bc3d285e7020604dc08f86390c760fcc1fb82a700e201cc2dd861d0c4602042a68004848308042d081a10486223c1528305048218dc3368ccd002221ba121c3050452088433686370483337c482423b92121f44100807f029e121c0728b7b01f618ac31b8367034208940de8313045b337c47e42258542028c5ea8a24842f23cc1eb88fc8417028c5124207922e2412100c8a107ae227a0ffc01110e107de32c82068117022c1fe41698596178a0b2c82d056d05660b2815902d2285a0cfc19f1099041e08281071051033e067827d1161073636b8818838303ec1fe8b388363133453b41af81ce228a049c093067602443fb41a384860cc43f5419f81ca03a4408419d81aa2a420c9c1930399063e16c85f704e20ca20a9c2db02a608020c4c2ab126505c6418830310f505a60b2837f143505960ac839506fa28620acc399072e0c2a094c0e70dbd048e1d18c8e81e32c7c504812b155501de03b8b54819f09f40818836816b0b4405a812302622aa205aca05024e27ca058c45f1925) (ReplayFast.packedGroup 6 0x17400c815a819f004447a40a1819e087a027ca5f01420f340278aea819f31b4061c373042229aa05dc81901ce2422059c0b3001902e6074800c80431ed401087b881670f5c16840a194be0f3c579401580f601e400a40959186223c06188a6811f31b40368438806f1f5c0ef8036811b10bc5da408b807a05340a58cee81070c14006405b8476003201dc0ad037900de48487891031009e1688083011a15ac2f9858f006e00ec052808b0336009c0e8829d055a106445a82df03b6016c0a2408b814a072c0e781850a020abc1568c190a06227c45a82a104ee20e40c1880a804f009c28081b310762eb460c40838a9200ea02dc843014a02540e6836d0106110c2f585bf021a0994093826d01d6078408b4037807617cc097803680b301640a2805d017500de168869b0be602342c7808b00b613f460c8037185e16b42e882a509b100de01b82d10be6163c046808b00b613f460c836d028a05e4008408b8b6a00de168808d0ad60b4401b82df014a17cc47d8839062612942f880d30dc2022c0a2862d10160db466888f280b70b4401b82df007602942f988fb10720c4c252808b1016016c1b681d5028a063c082832f0531022e16f809501e605141a080ab020a336c527405b807623cc41c84a5062623ec05285f300b6202c0e6817301ce095202dc8fb101623cc41c808b11e900de01d85f3006e07540af403785a217cc02d803706720abc07d80fd017226ea02dc2d1068207d401d85f306c6154c02d80a1037e023c47d880b00e22f54088408f85da0a840fd405b855e02cc06b403b85a217cc01d827d012a0db404780cf00b607d433e828b014a0adc0e282af06d602c40e0808d04da2adc17940cf811e0b44067803a81af0bac19a82c5041e035c0e18c1b0119033e04a820c811f17cc01d836d05a2025405280a1055e03ec136808f00ea0992047c2d1014a00ec04a85f306da0284157826d01f6023c2a0828b019e0c0c54940cf81f627bc120826913e1023e16885f300760db4145808d03d6090c1378529118a0b7c1b2833905a202941568839020622d201dc2d10be600ec047808d019e07ac5e581cb03a21dac1568418819f0b442f9808f0b1e00ec0f7835e811f17cc047845102bd023e04781c5014331e4168408f85a20724169876b04c602143ea816b014100ee01d84030d9202940468529062e0d6419681cf06ca0ab4067403b8d922f2c04781310075043608685be828f09240d141438ffe23740d08cfa811302245af410f991e0982025c0ab05ad00462de88b4801b00440c888d30be6071c482800d101a121c183815510ca1f3c02588a1023a22e408a810e8243038c09f407380e600dc09088db02dd0506153890910d20c440be88f281df0b9419880ee825f0eb40af4107848a216a069c31302a21352065c06d176601ac14d40c79086031c1cf80d3019a050a063c843073e0c2c06382b881770c942b740b793f2032c52b4097907a0f5c41c405780ae097c2f6405780ae327c19e87f280af12fc02b8000811b06442c6407f800a07f2028c2e1055100e616e8307031612842b683290ae201443ec87290cde07e421f862d0da20232015c4bf0a4e170c2cc82928047052418f802a8023004401180bb0072234c41e832d06320ce40af8101066e0a7421d82d5025d00e601180110072232441a88ed03920b4a01cc137004620f40d6803911f900fe21e81408023029405d83070646008c00688ef026e20f40d68039007e23f407784c7016e08140f18011110500fe006827b00fe00fc0a2843b093a041c46488cf0282025a083c49d11de23f40a08d268047003440688ef020e008c09b807f028a234c693862b0c6e135405240238176008c083c0a5020e05141b68905094a23bc47e8d33032e05b43158883036e22e2083c0a50626331431c862d120a34cc47740bb801a2032011c161001a01f41a382f100460d42006c00d013a003c09b88ee812b02740c8836e801b029404a800d05de064415b833702be0a7417f8315087620f40a2800d020e0d0407187fc812b234c0a2849d014a051c18382e3020a223431c86370c7a194c368866d0dce23bc3c680bb120a173c0e3827b05fa30a44328553012a08ac16c8ccd08ae07cc11081e31106074c12d88a085c705141718905038e02e441e42e3907a23bc0be80bd10ca05ec45c40bb890617dc070859715fe347c05d8bf485c30fa42c9829883470b8417181a316210dd6174878882b70794050815a808b06b43864041808201140ad416b817e05ac3ea80f3181905ae05f816b17490d961bb81a306c90d1e1a380a285c3281c1708a0286b70dd4181824114050bce1ad82e105e62a7a1adcaa304822a82167c4d51061078e0f188d2821321dc4298109117103be16788d2811f023c1ad406983ca03bc034437793ee0bcc4fd421597ae03fa094c7e7111e04a4443420591fa2194406820511a5036e10f827d0429018e0318b0304822c3a01fc0db007d0c36186803e80ff01fc01f4209841200fa0bdc17b007d01b6036803e85330a6401f418f831e00fa0e0c1c1007d05ce0b9803e80e701cc01f436f984a00fa0b3c167007d008e011803e83db07b401f40b1816200fa1a5c34b007d006e00d803e804f009c01f429f853e00fa150c2a1007d02e605c803e801f003c01f4039807200fa1b6c7c7007d))) (q (q (ReplayFast.packedGroup 6 0x4c40882310fdd004e54b81f7035d0046003801111ba1f1400987ff017a0ba40a2828111aa094469c862b0c6e1b743d28831119a04dc0f685f31152097442d80230285004e00180110f8a001c46e809d01a217cc0098899168223540d58145001f003c0414013840606d40a2828111a9004605280030546004c140830104d6001c008809d01a202bc00785f3087601d400c890905ba04fc11f80e3107e0d2c03982b113fd00660018075013a02bc21d80d10be60a8c1808077000601d404e80af087603442f98007026e23ec44f82dd02420d2a008c2a300260a04180801103da17cc00c800d098e0f5c405401180260a04003801108e6018403a800710be0a8c180826b03e219bc3688019054e131c03b8037027e202c3f7809f0b2e038c040859d0aa62d0c3f04019902210fc4794011800601d4003885f0546004c140826b01a202bc2f9843b03e200dc33780111022137c1b38869022a228a008c003015e10ec03a82a3000e217c06885f303e219c4313813d0206040433786d1060204fc0718013050209ac01b847f098e06d457f87d90fde16741ff80ff115e099c008822714f62ba2009c0bd0289004600180ff058e0aec162816f031a0d3c340823904c600f410a4007800601f40e380d0800709f40a2827d001a000c06c83d70021000e14f8007001a02b400180a504fa05140038105149e09f40d6876b01a62f9c2f5805c8017216c43780e11091000e0d680bf00260864001800b0031004e009800304fa06b418782970033003413e801907ae033a00cc001002709f400184bf035a0c3c05f8019063605a4009821c803309f425f81ad034a02fa009c1ad017e09f425f831b043200aa005c27d035a32340bf830f02d1001e0d68096800709f40a281ad053a001c001800b002610ec11e8019107e0f8c05287d91062030416d83490f1201bc2a482e70ed50066009843b0006001c14e827d028a00640528313020a331440480430c6e094406a82b280330c4c05e843b053a029466288090c6e19b412885f7199a02ec13d88530556067a009c1ad0006057c0e3800d0be60a740098845007220c2009c019035a000c0af81c7000e004c40d800d0be60a7413e8145020a058c05686370c7a19b4373805705560014536830f155900660d6800302be00342f9829d092a1ed43e287b1015a0d0a009c00b0a92004c13e8c7518ca10ac3b54013835a000c0af85f3000e0a7413e8145092a00340e3802d003a12fc0d88ba90556047c0de803b03420d0c029400b84fa001c228800b00c60d5c130400b84fa004a001c27d000e000c228800b00270314165400b84fa114400c805f02b201041ae4003800e000c0e385870226123a001c0070016152400980030b02003413e80c3014201b406d82ab003d000e003800b0a92004c006827d02be1dac0dc83a3075206fc001804f019a29745348a650066298a009c1ad08b626ec3ea86a9108e177a005c0070026116c13e81ad00161aac08d82ab183a079406b401f8b6206b403f40138026001c13e8145035a119400f82ab06c608f42a4858900420afc19f84d918e20af4047804a804309f40d6846b08d2116c0ae827502ee022c1168054803f004c13e8465097e0ac41a582f504b20934076825704ea08dc00f827d097e06b42328363047a15242c4822d00b208ba00fc1ad08d601e42ea85790642344c1848181047a163a009c007035a116c05f89bb0faa1aa460480850b9601940ad804d05f2095c2bc400784fa051422d8007002606e4010800d0a9201e40df8025045a162402880d300d22d04158801f186207a41eb8862803f09f40d6801f00ab1364638804a80a3001c0108549004a004c13e8079045a0ebc2c4845b08ca08d40a281ad005a007425f88ad05560a6407b82071376031a016c27d035a0c3c08c8be6804b0084003800d002609f40d68465004a0c3c66d8209073e057c2c080c2804b001c0108079001a004c0dc827d028a06b40af81c70b02009400e80c3097e0a2431a80be804b09f422d846508560c345d9841309a609641954021800e004c13e8019838a043a009c00704fa08f40ea8123038a0d7c0f7858e800f001c0ea8082800f001c028801904fa06b40ac824300da057c2f9801306aa0d4c05a80010822009415e8021017e019c6328175005a037a010c00104fa05140d680210156299c2128a4e804b0a7413e82b1019e097c5a08307087e0cca010c06d08ca088c07a802480270564036827d028a06b41a2801305ca000453380ab03ce059405b401382b209f41b4834502be17cc0d6800d034e0082003c051003209f4235846908ce116c23284bf03620a34144828502b2023429683270026001c62f80a505320aac07b846900aa026c0cc4055801a03c41e78a4f14ce04ac4f24051803209f40a2805508ea007413e805508ea017c02885490581015613e8055001a15245d0815f0b06030a02ac01904fa05140d68055056206ec2a08549010e016c1b4806b01120324025405584fa051400c827d035a15042a4805506d2012a00cc27d035a002c08d828705060a3c00c80cb01d2017c2a48c8881d30754644835a819709f429180ca80d709f40a280ef0569006600c81d5028d00660d6827d061e002c22d815900d60b3460f801902b6046442140d784fa06b413c40d384fa06b422d800b19b6) (ReplayFast.packedGroup 5 0x244105400d81f603742d881a1152d0026001843b090e004400280011156072413f821b01a201d40a285f3001a226411280e504e6189431c813900120b3a006c003039203442f98001000a002e08e81dd10b500060018011000e0adc0c8829f053a0abc068836b02be02c42318473013a10ec0e080a500021fd400988948003000c0c880d1014a00040a281ed00ea0adc0e4815f0876027423982af053a0a7c008800b044a0dc2005c7e906ea2242000c00303220344052836b08c602c415b82af013a07040af843b08e60a7414f841f097e000417b801305f500260808044800b00640528005001e006c04e880b07ae0032002c01b003a0c8c0a28009001600141b087d9003e03843f780f90fcd0016001800b0012001c0a2801d013a034405785f308a20054002801f104a005c0708022803f094c08540179146213423f833a802b007419182ab05ea0d2c13a80ed002e0054042876b001a013c1eb8270802b0074155834b01da152404e8015009206a40e740178a920082005c003003a00241838007028a006c19188191212211404e84d5020a00d406880af0c6e229c2f984510cda0aac17a834b01f2347c2a4801704ea03b4005856b005d002600d801d000e007c40c817b02ce0024437401f803a006c0228101063a0b0c0548145042e17dc18e847f09b6011c2da801f0fde0aac119824b17b61f9c0cd822910a2076468887e0803f059c10040098456002200dc323000e02cc001814f000e006c01280a504fe007c16485d112b2259c01485530452331c0944025803600c400fc01d003e047405c802306ce0292011c00703fd007e00f8307003a004400387d70986229c0c4809501c6054a00fc007090a121c47d401b8106000c13f8007060e006c484829110d1006e1838549014a007400380e7090234ec263815302aa130c315829d10de21244268cfb034a06dc2ce81930036207200ec0030022001c00e808304fe1fcc092801f004612040ab8852804722f4427848702ad007e0018083014a09fc00880071176039c2408153118621dc10986df03ae0a54449401d8006004404e80af003a073409b88b4803b000c00e829d0022001c461809d0f7e0c8c00c88bb09b6224c1a580ed05ea09d405784510a92007c08380218132005465b401f800e0044461817d116900760018011000e230c04e87bf003222ec26d88930696038c18382dd015e10ec06885f3065204fc337867100ea1b4431381cd032a04ec0a28553020220b407f88af058e061c0844019800609fc041401381ca06741124011800600440c880d1014a0adc00381c9048e0dac231809d055e02c40e0847300e2)) (q (ReplayFast.packedGroup 2 0x2372004c003000e00440028001115600240af834d0be6003408e82ab0146024c5188a37025a04cc0a08135144e004c4ee807b014d00260028001001209440038011000a0004455800914b6002c2f9802700c207b446a8145093a00fa005c007000a0004005800c8027001c0088005000222ac006818910b6) (q (ReplayFast.packedGroup 1 0x235400388dd014a002404e80d10be60514127889902ce0aac11988310c1a05c2005c009013a003a004c00500021f1400280010ffe00240008005000e) (ReplayFast.packedGroup 0 0x32001400080111156002c00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17543 : (runProg 6 (evenMask 217) (s17543,get4 s17543 0) p17543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h40 h60 h63 h76 h80 h84 h88 h102 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s17543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5148 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),(R (R Z6783 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2158,Z3306⟩,⟨⟨(R u1 Z213 1),(R Z5561 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1385,Z7092,Z1385,Z1385⟩,(R u45 Z2336 45),Z3642⟩,⟨⟨Z512,(R (R (R Z5829 u60 60) u103 103) u124 124),Z512,Z512⟩,⟨(R u29 Z1554 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2555 113),(R (R (R Z4112 u60 60) u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6344 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u40 Z1825 40),(R u120 Z2868 120),(R (R (R Z4610 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5230,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),Z6892,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2197,Z3405⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1416,Z7251,Z1416,Z1416⟩,(R u63 (R u45 Z2396 45) 63),Z3762⟩,⟨⟨Z564,Z6008,Z564,Z564⟩,⟨(R Z1604 u127 127),(R (R Z7471 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2603 113),Z4206⟩,⟨⟨(R Z959 u20 20),Z6436,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1852,Z2965,(R (R Z4700 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5304 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,(R (R Z6945 u16 16) u80 80),Z1321,Z1321⟩,Z2251,Z3489⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5700,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1487 93),Z7351,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2490 49),Z3830⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6156,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7506 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 (R u84 Z2661 84) 120),Z4374⟩,⟨⟨(R u84 Z1030 84),Z6544,(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u40 Z1936 40),Z3041,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5476 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,(R (R Z7071 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2316 109),Z3581⟩,⟨⟨(R u65 Z447 65),(R Z5762 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1506 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2519 113),Z3882⟩,⟨⟨Z724,(R (R Z6296 u16 16) u80 80),Z724,Z724⟩,⟨Z1770,Z7796,Z1770,Z1770⟩,(R u120 Z2764 120),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z1091,Z6731,Z1091,Z1091⟩,(R u40 (R u8 Z2048 8) 40),Z3196,(R (R Z5099 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5160 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1149,(R (R Z6789 u16 16) u80 80),Z1149,Z1149⟩,Z2175,Z3319⟩,⟨⟨(R u65 Z232 65),(R (R Z5574 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,Z7138,Z1393,Z1393⟩,(R u109 Z2356 109),Z3719⟩,⟨⟨Z528,(R (R Z5850 u60 60) u124 124),Z528,Z528⟩,⟨(R u29 Z1564 29),(R (R Z7449 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2574,Z4152⟩,⟨⟨(R Z906 u20 20),Z6360,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u40 Z1829 40),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5250 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1209 8),(R Z6920 u88 88),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2212,Z3437⟩,⟨⟨Z300,Z5658,Z300,Z300⟩,⟨Z1440,(R (R Z7300 u16 16) u80 80),Z1440,Z1440⟩,(R u109 Z2412 109),Z3769⟩,⟨⟨Z573,(R (R Z6044 u16 16) u80 80),Z573,Z573⟩,⟨(R Z1629 u16 16),(R (R Z7480 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2613 113),(R (R Z4241 u60 60) u124 124)⟩,⟨⟨(R u84 Z970 84),(R Z6468 u88 88),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1859,Z2990,(R (R Z4722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5428 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1328,(R Z6975 u88 88),Z1328,Z1328⟩,(R Z2266 u60 60),Z3498⟩,⟨⟨(R u8 Z359 8),(R (R Z5717 u102 102) u103 103),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1492 93),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2505 49),Z3861⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6200,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,(R Z7636 u88 88),Z1712,Z1712⟩,(R u120 (R u84 Z2673 84) 120),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z6592,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,(R u40 Z1982 40),(R Z3049 u124 124),(R (R (R Z5018 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5491 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1359,(R (R Z7076 u16 16) u80 80),Z1359,Z1359⟩,(R u109 Z2320 109),Z3595⟩,⟨⟨Z475,(R (R Z5780 u60 60) u124 124),Z475,Z475⟩,⟨(R u29 Z1510 29),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2525 49),Z3886⟩,⟨⟨Z767,(R (R Z6308 u16 16) u80 80),Z767,Z767⟩,(R Z1812 u103 103),(R Z2785 u102 102),Z4534⟩,⟨⟨Z1107,Z6741,Z1107,Z1107⟩,(R u109 Z2115 109),Z3209,Z5115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5175 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z6838,Z1167,Z1167⟩,Z2182,Z3337⟩,⟨⟨(R u8 Z261 8),Z5591,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1406,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1406,Z1406⟩,(R u109 Z2362 109),Z3733⟩,⟨⟨Z555,Z5956,Z555,Z555⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7455 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2578 49),(R Z4160 u103 103)⟩,⟨⟨(R u84 Z922 84),Z6388,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1833,(R u49 Z2895 49),(R (R (R Z4640 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5265 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1267 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2232,Z3455⟩,⟨⟨Z316,(R Z5674 u102 102),Z316,Z316⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z7306 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,Z2467,Z3794⟩,⟨⟨Z580,Z6084,Z580,Z580⟩,⟨Z1639,(R (R Z7486 u16 16) u80 80),Z1639,Z1639⟩,(R u113 Z2617 113),Z4314⟩,⟨⟨Z988,Z6496,Z988,Z988⟩,(R Z1866 u104 104),(R Z2995 u124 124),(R (R (R Z4918 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5449,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1343,Z7054,Z1343,Z1343⟩,(R (R Z2292 u76 76) u124 124),Z3527⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R Z5727 u103 103),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u93 Z1498 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2510 113),Z3874⟩,⟨⟨(R Z692 u16 16),Z6256,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1736,Z7696,Z1736,Z1736⟩,(R u113 Z2714 113),Z4430⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z6660,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z1996,(R u109 (R u93 Z3150 93) 109),(R (R (R Z5039 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5518 u60 60) u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1369,(R (R Z7081 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2328 109),Z3616⟩,⟨⟨Z502,(R Z5797 u102 102),Z502,Z502⟩,⟨(R u93 Z1530 93),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2529 49),(R Z4054 u76 76)⟩,⟨⟨(R Z773 u80 80),(R (R Z6316 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1817 u103 103),(R u63 Z2804 63),(R Z4556 u102 102)⟩,⟨⟨Z1116,Z6755,Z1116,Z1116⟩,Z2136,(R u63 (R Z3237 u61 61) 63),Z5133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5190 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,Z6850,Z1193,Z1193⟩,Z2186,Z3357⟩,⟨⟨Z281,(R (R Z5605 u60 60) u124 124),Z281,Z281⟩,⟨Z1411,(R (R Z7200 u16 16) u80 80),Z1411,Z1411⟩,(R u63 (R u45 Z2385 45) 63),Z3741⟩,⟨⟨(R Z560 u76 76),Z5976,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1582 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2588 49),Z4170⟩,⟨⟨Z934,Z6416,Z934,Z934⟩,(R u40 Z1837 40),(R u113 Z2934 113),Z4666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2238,Z3462⟩,⟨⟨(R Z347 u72 72),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7332 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R Z2484 u80 80),Z3813⟩,⟨⟨(R Z587 u16 16),Z6113,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7501 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R (R Z2652 u20 20) u60 60),Z4342⟩,⟨⟨(R u84 Z1023 84),Z6520,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u45 Z1873 45),(R u63 Z3016 63),(R (R (R Z4976 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5459,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z7066,Z1349,Z1349⟩,(R (R u45 Z2312 45) u61 61),Z3540⟩,⟨⟨Z406,(R (R Z5744 u60 60) u124 124),Z406,Z406⟩,⟨(R u29 Z1502 29),(R (R Z7410 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2515 113),Z3878⟩,⟨⟨(R Z718 u80 80),Z6276,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1760 u102 102),Z7716,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2757 u56 56),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R u93 Z1076 93),Z6692,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u40 (R u8 Z2037 8) 40),(R Z3181 u61 61),(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5537,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1380,Z7086,Z1380,Z1380⟩,(R u45 Z2332 45),Z3632⟩,⟨⟨(R Z507 u76 76),(R Z5809 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1534 93),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2550 113),(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6336 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1821,(R u120 Z2817 120),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z1140,Z6772,Z1140,Z1140⟩,Z2150,(R u63 Z3274 63),(R Z5140 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5149 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1146,(R (R Z6784 u16 16) u80 80),Z1146,Z1146⟩,Z2159,(R u120 Z3310 120)⟩,⟨⟨Z218,(R (R (R Z5563 u60 60) u103 103) u124 124),Z218,Z218⟩,⟨Z1389,Z7093,Z1389,Z1389⟩,(R u45 Z2337 45),Z3649⟩,⟨⟨Z518,(R Z5830 u103 103),Z518,Z518⟩,⟨(R u29 Z1555 29),(R (R Z7446 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2556 113),Z4124⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6348 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1826,(R u120 Z2871 120),(R (R (R Z4611 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5232 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,Z6894,Z1200,Z1200⟩,Z2198,Z3410⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5635 u60 60) u124 124),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1419,Z7259,Z1419,Z1419⟩,(R u45 Z2397 45),Z3763⟩,⟨⟨Z567,Z6012,Z567,Z567⟩,⟨Z1606,(R (R Z7472 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2604 113),(R Z4218 u102 102)⟩,⟨⟨(R Z960 u20 20),Z6440,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1853,Z2966,Z4702⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5305,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,(R Z6947 u88 88),Z1322,Z1322⟩,Z2255,Z3491⟩,⟨⟨(R Z352 u103 103),(R (R Z5705 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),Z7356,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2491 49),Z3847⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6180,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7510 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u84 Z2664 84),Z4378⟩,⟨⟨(R u84 Z1031 84),Z6556,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u40 Z1937 40),(R (R Z3046 u124 124) u127 127),(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,(R (R Z7072 u16 16) u80 80),Z1356,Z1356⟩,(R u109 Z2317 109),Z3589⟩,⟨⟨Z459,(R (R (R Z5765 u60 60) u103 103) u124 124),Z459,Z459⟩,⟨(R u29 Z1507 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2521 113),Z3883⟩,⟨⟨(R Z746 u16 16),(R (R Z6300 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1788,(R u120 Z2771 120),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z1095,Z6732,Z1095,Z1095⟩,(R u45 Z2084 45),Z3206,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,(R (R Z6790 u16 16) u80 80),Z1154,Z1154⟩,Z2176,Z3320⟩,⟨⟨(R u65 Z233 65),(R (R Z5578 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,Z7143,Z1394,Z1394⟩,(R u109 Z2358 109),Z3722⟩,⟨⟨Z531,(R (R Z5854 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1565 29),(R (R Z7451 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2575,(R Z4154 u102 102)⟩,⟨⟨(R Z907 u20 20),Z6368,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u40 Z1830 40),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z4630 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5253,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1215 8),(R (R Z6932 u16 16) u80 80),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2223,Z3451⟩,⟨⟨(R u8 Z308 8),(R (R Z5660 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u84 Z1441 84),(R (R Z7303 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2421 109),Z3771⟩,⟨⟨Z574,Z6048,Z574,Z574⟩,⟨(R Z1630 u16 16),(R (R Z7481 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2614 113),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u84 Z971 84),(R Z6472 u88 88),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1860,Z2991,(R (R Z4724 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5438,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,Z7039,Z1330,Z1330⟩,Z2269,Z3500⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z5720 u102 102),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u93 Z1493 93),(R (R Z7401 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2506 113),Z3866⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6224,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1729,(R Z7653 u88 88),Z1729,Z1729⟩,(R u49 Z2682 49),(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z6640,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,(R u40 Z1983 40),(R (R Z3050 u124 124) u127 127),(R (R Z5024 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5500 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,(R (R Z7078 u16 16) u80 80),Z1360,Z1360⟩,(R u109 Z2321 109),Z3613⟩,⟨⟨Z478,(R (R Z5786 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1527 93),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2526 49),(R (R Z3963 u60 60) u124 124)⟩,⟨⟨Z768,(R (R Z6310 u16 16) u80 80),Z768,Z768⟩,(R Z1813 u103 103),Z2787,Z4535⟩,⟨⟨Z1108,(R (R Z6749 u16 16) u80 80),Z1108,Z1108⟩,(R u109 Z2122 109),(R u63 (R Z3233 u61 61) 63),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5180 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,Z6841,Z1169,Z1169⟩,Z2183,Z3339⟩,⟨⟨(R u8 Z262 8),(R (R Z5595 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1407,(R (R Z7192 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2365 109),Z3735⟩,⟨⟨Z556,Z5960,Z556,Z556⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7456 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2579 49),Z4162⟩,⟨⟨(R u84 Z923 84),Z6392,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1834,(R u113 Z2921 113),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5269 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2235,Z3456⟩,⟨⟨Z320,(R Z5675 u102 102),Z320,Z320⟩,⟨(R u29 Z1468 29),(R Z7308 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2473,Z3797⟩,⟨⟨Z581,Z6108,Z581,Z581⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7488 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2628,Z4330⟩,⟨⟨(R u84 Z1017 84),Z6500,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z1867 u104 104),(R Z2998 u124 124),(R Z4932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5451 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1345,(R Z7056 u88 88),Z1345,Z1345⟩,(R (R Z2294 u76 76) u124 124),Z3528⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u93 Z1499 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2512 113),Z3875⟩,⟨⟨(R Z694 u16 16),Z6260,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1752,Z7698,Z1752,Z1752⟩,Z2734,(R Z4434 u102 102)⟩,⟨⟨Z1042,Z6668,Z1042,Z1042⟩,(R u40 Z2031 40),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5048 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5524 u103 103),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1370,Z7082,Z1370,Z1370⟩,Z2329,Z3618⟩,⟨⟨Z503,(R (R (R Z5799 u60 60) u102 102) u124 124),Z503,Z503⟩,⟨(R u93 Z1531 93),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2530 49),(R Z4070 u76 76)⟩,⟨⟨(R Z774 u80 80),(R (R Z6328 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1818,(R u63 Z2805 63),(R Z4558 u103 103)⟩,⟨⟨Z1119,(R (R Z6764 u16 16) u80 80),Z1119,Z1119⟩,Z2139,Z3264,(R (R Z5135 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5217,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1195 u88 88),Z6863,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2187,Z3359⟩,⟨⟨Z290,(R (R Z5614 u60 60) u124 124),Z290,Z290⟩,⟨Z1412,Z7202,Z1412,Z1412⟩,(R u45 Z2393 45),Z3756⟩,⟨⟨(R Z561 u76 76),Z5980,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z7460 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2589 49),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z936,Z6424,Z936,Z936⟩,Z1838,Z2942,(R (R Z4682 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5287 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2242,Z3463⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5690 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R Z7336 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2485 u80 80) u104 104),Z3821⟩,⟨⟨(R Z588 u16 16),Z6116,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7502 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z4350⟩,⟨⟨(R u84 Z1024 84),Z6524,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u45 Z1886 45),(R u63 Z3017 63),(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5461 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,(R (R Z7068 u16 16) u80 80),Z1350,Z1350⟩,(R u109 Z2313 109),Z3566⟩,⟨⟨Z429,Z5745,Z429,Z429⟩,⟨(R u29 Z1503 29),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2516 113),Z3879⟩,⟨⟨(R Z719 u80 80),Z6280,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1761 u102 102),Z7748,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2758 u56 56),(R (R Z4460 u60 60) u124 124)⟩,⟨⟨(R u93 Z1077 93),Z6696,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u40 (R u8 Z2039 8) 40),(R Z3182 u61 61),Z5088⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5539 u60 60) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1381,Z7088,Z1381,Z1381⟩,(R u45 Z2333 45),Z3633⟩,⟨⟨(R Z508 u76 76),(R (R (R Z5814 u60 60) u102 102) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2551 113),(R (R Z4092 u76 76) u103 103)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6340 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1822,(R u120 Z2820 120),(R (R Z4592 u102 102) u103 103)⟩,⟨⟨(R Z1142 u88 88),Z6773,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2151,Z3280,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5157 u102 102) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R (R Z6786 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2166,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u65 Z221 65),Z5567,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1390,(R Z7109 u88 88),Z1390,Z1390⟩,(R u45 Z2338 45),Z3651⟩,⟨⟨Z519,(R (R (R Z5835 u60 60) u103 103) u124 124),Z519,Z519⟩,⟨(R u29 Z1556 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2557 113),Z4134⟩,⟨⟨Z883,Z6352,Z883,Z883⟩,Z1827,(R u120 Z2877 120),(R (R (R Z4612 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5244 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1203,(R (R Z6902 u16 16) u80 80),Z1203,Z1203⟩,Z2199,Z3433⟩,⟨⟨(R Z298 u102 102),(R (R Z5644 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1425,(R (R Z7296 u16 16) u80 80),Z1425,Z1425⟩,(R u63 (R u45 Z2398 45) 63),Z3764⟩,⟨⟨Z568,Z6016,Z568,Z568⟩,⟨Z1624,(R (R Z7477 u16 16) u80 80),Z1624,Z1624⟩,(R u113 Z2605 113),(R Z4220 u102 102)⟩,⟨⟨(R u84 Z967 84),Z6444,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1854,(R Z2970 u60 60),Z4704⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5310 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1323,(R Z6971 u88 88),Z1323,Z1323⟩,Z2257,Z3493⟩,⟨⟨(R u8 Z356 8),Z5712,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1489 93),Z7369,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2494 49),Z3850⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6184,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7511 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 (R u84 Z2667 84) 120),Z4382⟩,⟨⟨(R u84 Z1035 84),Z6580,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1943,(R (R Z3047 u124 124) u127 127),(R (R (R Z5009 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1357,(R (R Z7073 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2318 109),Z3591⟩,⟨⟨Z471,(R Z5766 u103 103),Z471,Z471⟩,⟨(R u29 Z1508 29),(R (R Z7422 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2523 49),Z3884⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1789,(R u120 Z2773 120),(R Z4518 u102 102)⟩,⟨⟨Z1096,(R (R Z6733 u16 16) u80 80),Z1096,Z1096⟩,(R u45 Z2090 45),Z3207,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1155,(R (R Z6791 u16 16) u80 80),Z1155,Z1155⟩,Z2177,Z3325⟩,⟨⟨Z244,Z5579,Z244,Z244⟩,⟨Z1395,Z7156,Z1395,Z1395⟩,(R u109 Z2359 109),Z3725⟩,⟨⟨Z550,(R (R Z5860 u60 60) u124 124),Z550,Z550⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7452 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2576 49),(R Z4156 u102 102)⟩,⟨⟨(R u84 Z920 84),Z6380,(R u84 Z920 84),(R u84 Z920 84)⟩,(R u40 Z1831 40),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R (R Z4637 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5255 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R (R Z6933 u16 16) u80 80),Z1254,Z1254⟩,Z2224,Z3452⟩,⟨⟨(R u8 Z309 8),(R Z5664 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u84 Z1444 84),(R (R Z7304 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2435,Z3773⟩,⟨⟨Z575,(R Z6056 u88 88),Z575,Z575⟩,⟨(R Z1631 u16 16),(R (R Z7484 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2615 113),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z979,(R Z6476 u88 88),Z979,Z979⟩,Z1864,(R Z2993 u124 124),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5440 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1336,(R Z7041 u88 88),Z1336,Z1336⟩,Z2273,Z3505⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u93 Z1495 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1733,(R Z7671 u88 88),Z1733,Z1733⟩,(R u49 Z2700 49),Z4422⟩,⟨⟨(R u84 Z1039 84),Z6648,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u40 Z1984 40),(R Z3051 u127 127),(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5501,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,(R (R Z7079 u16 16) u80 80),Z1362,Z1362⟩,(R u109 Z2323 109),Z3614⟩,⟨⟨Z491,(R (R Z5789 u102 102) u103 103),Z491,Z491⟩,⟨(R u93 Z1528 93),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2527 49),(R Z4050 u76 76)⟩,⟨⟨(R Z771 u80 80),(R (R Z6312 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1814 u103 103),(R u63 Z2801 63),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z1111,(R Z6752 u88 88),Z1111,Z1111⟩,(R u109 Z2128 109),(R u63 (R Z3234 u61 61) 63),(R Z5118 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5184 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,Z6842,Z1172,Z1172⟩,Z2184,Z3351⟩,⟨⟨(R u8 Z263 8),Z5596,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1408,(R (R Z7195 u16 16) u80 80),Z1408,Z1408⟩,Z2382,Z3737⟩,⟨⟨Z557,(R (R Z5970 u16 16) u80 80),Z557,Z557⟩,⟨(R u93 Z1580 93),(R (R Z7457 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2586 49),Z4164⟩,⟨⟨(R u84 Z924 84),Z6396,(R u84 Z924 84),(R u84 Z924 84)⟩,(R u40 Z1835 40),(R u113 Z2927 113),(R (R Z4662 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5277 u102 102) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2236,Z3458⟩,⟨⟨Z340,(R (R (R Z5677 u60 60) u102 102) u124 124),Z340,Z340⟩,⟨(R u29 Z1473 29),Z7311,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2482 u104 104),Z3799⟩,⟨⟨Z585,(R (R Z6110 u16 16) u80 80),Z585,Z585⟩,⟨(R Z1654 u88 88),(R Z7489 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4334 u102 102)⟩,⟨⟨(R u84 Z1018 84),Z6508,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R Z1869 u104 104),Z2999,(R (R (R Z4934 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5455 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1346,Z7059,Z1346,Z1346⟩,(R u45 Z2299 45),Z3531⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (R Z5735 u60 60) u124 124),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1500,(R (R Z7408 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2513 113),Z3876⟩,⟨⟨(R Z695 u16 16),Z6268,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1753,Z7703,Z1753,Z1753⟩,Z2751,(R Z4438 u103 103)⟩,⟨⟨(R u29 Z1044 29),Z6676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u40 Z2032 40),Z3158,(R Z5049 u76 76)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5527,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1374,(R Z7083 u88 88),Z1374,Z1374⟩,(R u45 Z2330 45),Z3619⟩,⟨⟨Z504,(R (R (R Z5804 u60 60) u102 102) u124 124),Z504,Z504⟩,⟨(R u93 Z1532 93),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2531 49),(R Z4074 u76 76)⟩,⟨⟨Z830,(R (R Z6332 u16 16) u80 80),Z830,Z830⟩,(R u40 Z1819 40),(R u63 Z2807 63),(R Z4560 u103 103)⟩,⟨⟨Z1138,(R Z6767 u88 88),Z1138,Z1138⟩,Z2144,(R u63 Z3267 63),Z5136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5219 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1196 u88 88),Z6885,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2188,Z3366⟩,⟨⟨(R Z294 u72 72),(R Z5618 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1413,(R Z7203 u88 88),Z1413,Z1413⟩,(R u63 (R u45 Z2394 45) 63),Z3758⟩,⟨⟨(R Z562 u76 76),(R Z5984 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2590 49),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R Z957 u20 20),Z6428,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1847,Z2946,(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),(R (R Z6943 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2246,Z3465⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5691,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),Z7344,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2486 u80 80) u104 104),Z3823⟩,⟨⟨(R Z590 u16 16),Z6120,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7503 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u84 Z1025 84),Z6528,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R (R Z1920 u102 102) u103 103),(R u63 Z3018 63),(R (R (R Z4988 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5464 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1353,(R (R Z7069 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2314 109),Z3574⟩,⟨⟨(R u65 Z434 65),(R (R Z5750 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1504 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2517 113),Z3880⟩,⟨⟨(R Z720 u80 80),Z6284,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1762,Z7776,Z1762,Z1762⟩,(R Z2760 u56 56),Z4470⟩,⟨⟨(R u93 Z1082 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u40 (R u8 Z2043 8) 40),(R Z3183 u61 61),Z5091⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5554 u102 102),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1383,Z7089,Z1383,Z1383⟩,(R u45 Z2334 45),Z3639⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1536 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2553 113),(R Z4094 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6341 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u40 Z1823 40),(R (R Z2839 u103 103) u127 127),(R Z4596 u102 102)⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2154,(R u120 Z3304 120),Z5143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5158 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z6787 u16 16) u80 80),Z1148,Z1148⟩,Z2171,Z3318⟩,⟨⟨(R u65 Z226 65),(R (R Z5569 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,(R Z7111 u88 88),Z1392,Z1392⟩,(R u45 Z2339 45),Z3710⟩,⟨⟨Z522,(R (R Z5844 u60 60) u124 124),Z522,Z522⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7448 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2558 113),Z4138⟩,⟨⟨(R Z905 u20 20),(R Z6356 u88 88),(R Z905 u20 20),(R Z905 u20 20)⟩,Z1828,(R u120 (R Z2888 u88 88) 120),(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5249 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1204 8),(R (R Z6917 u16 16) u80 80),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2209,Z3434⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5650 u60 60) u124 124),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7298 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2409 109),Z3765⟩,⟨⟨Z569,(R (R Z6042 u16 16) u80 80),Z569,Z569⟩,⟨(R Z1627 u16 16),(R (R Z7478 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2612 113),(R Z4224 u103 103)⟩,⟨⟨(R u84 Z969 84),(R Z6456 u88 88),(R u84 Z969 84),(R u84 Z969 84)⟩,Z1858,Z2979,(R (R Z4721 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5426,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R Z6973 u88 88),Z1327,Z1327⟩,Z2260,Z3495⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z5714 u60 60) u124 124),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u93 Z1490 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2496 49),Z3854⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6192,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u84 Z2670 84),Z4402⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z6588,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,(R u40 Z1978 40),(R (R Z3048 u124 124) u127 127),(R (R Z5013 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1358,(R (R Z7075 u16 16) u80 80),Z1358,Z1358⟩,(R u109 Z2319 109),Z3594⟩,⟨⟨Z472,(R (R Z5771 u60 60) u124 124),Z472,Z472⟩,⟨(R u29 Z1509 29),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2524 49),Z3885⟩,⟨⟨(R Z748 u16 16),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1799,(R u120 Z2775 120),(R Z4522 u103 103)⟩,⟨⟨Z1106,Z6737,Z1106,Z1106⟩,(R u109 Z2110 109),Z3208,(R (R Z5112 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5173,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,(R Z6818 u88 88),Z1158,Z1158⟩,Z2178,Z3333⟩,⟨⟨Z247,(R (R Z5584 u60 60) u124 124),Z247,Z247⟩,⟨Z1396,(R (R Z7173 u16 16) u80 80),Z1396,Z1396⟩,(R u109 Z2361 109),Z3729⟩,⟨⟨Z551,(R (R Z5866 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1567 29),(R (R Z7454 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2577 49),(R Z4158 u103 103)⟩,⟨⟨(R u84 Z921 84),Z6384,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1832,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R (R Z4639 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5263,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2229,Z3454⟩,⟨⟨(R u8 Z310 8),(R (R Z5669 u60 60) u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u84 Z1450 84),(R (R Z7305 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R Z2458 u16 16),Z3793⟩,⟨⟨Z579,Z6060,Z579,Z579⟩,⟨(R Z1632 u16 16),(R (R Z7485 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2616 113),Z4246⟩,⟨⟨Z980,(R Z6480 u88 88),Z980,Z980⟩,(R Z1865 u104 104),(R Z2994 u124 124),(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5447,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,(R (R Z7053 u16 16) u80 80),Z1341,Z1341⟩,Z2279,Z3506⟩,⟨⟨(R u8 Z365 8),(R Z5725 u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1497 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2509 113),Z3873⟩,⟨⟨Z671,Z6252,Z671,Z671⟩,⟨Z1735,(R Z7677 u88 88),Z1735,Z1735⟩,(R u113 Z2708 113),Z4426⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z6656,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,(R u40 Z1987 40),(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5506 u60 60) u124 124),Z141,Z141⟩,⟨Z1368,(R (R Z7080 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2325 109),Z3615⟩,⟨⟨Z492,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z492,Z492⟩,⟨(R u93 Z1529 93),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2528 49),(R Z4052 u76 76)⟩,⟨⟨(R Z772 u80 80),(R (R Z6314 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1815,(R u63 Z2802 63),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z1114,Z6754,Z1114,Z1114⟩,Z2133,(R u63 (R Z3235 u61 61) 63),(R (R Z5124 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5185,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,Z6849,Z1186,Z1186⟩,Z2185,Z3352⟩,⟨⟨Z267,Z5601,Z267,Z267⟩,⟨Z1410,(R (R Z7199 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2384 45),Z3738⟩,⟨⟨(R Z559 u76 76),(R (R Z5972 u16 16) u80 80),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z7458 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2587 49),Z4168⟩,⟨⟨Z927,Z6412,Z927,Z927⟩,(R u40 Z1836 40),(R u113 Z2933 113),(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5279 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2237,Z3460⟩,⟨⟨Z343,(R Z5682 u103 103),Z343,Z343⟩,⟨(R u29 Z1474 29),Z7314,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2483 u80 80) u104 104),Z3800⟩,⟨⟨(R Z586 u16 16),(R (R Z6112 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7492,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2651 u20 20) u56 56),(R Z4338 u103 103)⟩,⟨⟨(R u84 Z1019 84),Z6512,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R Z1870 u104 104),(R u63 Z3011 63),(R Z4961 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5456 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1347,Z7061,Z1347,Z1347⟩,(R u45 Z2306 45),Z3536⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5740 u60 60) u124 124),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2514 113),Z3877⟩,⟨⟨Z714,Z6272,Z714,Z714⟩,⟨(R Z1759 u102 102),Z7704,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2754,Z4442⟩,⟨⟨(R u93 Z1070 93),Z6680,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u40 (R u8 Z2034 8) 40),Z3169,(R (R (R Z5054 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5529 u60 60) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1377,Z7085,Z1377,Z1377⟩,(R u45 Z2331 45),Z3620⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5808 u60 60) u102 102) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1533 93),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2532 49),(R Z4078 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6334 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1820,(R Z2810 u56 56),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z1139,Z6769,Z1139,Z1139⟩,Z2148,(R u63 Z3268 63),(R Z5139 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5227 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1197 u88 88),(R (R Z6886 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2189,Z3395⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z5622 u60 60) u102 102) u124 124),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1414,Z7248,Z1414,Z1414⟩,(R u45 Z2395 45),Z3759⟩,⟨⟨(R Z563 u76 76),Z5996,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1593 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2591 49),Z4184⟩,⟨⟨(R Z958 u20 20),Z6432,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1848,Z2956,(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5295 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R (R Z6944 u16 16) u80 80),Z1307,Z1307⟩,Z2249,Z3488⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5699 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),Z7346,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2487 u80 80) u104 104),Z3825⟩,⟨⟨(R Z591 u16 16),(R Z6122 u88 88),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7505 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2660 120),(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R u84 Z1029 84),Z6536,(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u40 Z1925 40),(R Z3023 u60 60),(R (R (R Z4999 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5468,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1354,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1354,Z1354⟩,(R u109 Z2315 109),Z3575⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1505 29),(R (R Z7413 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2518 113),Z3881⟩,⟨⟨(R Z721 u80 80),Z6288,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u102 102),Z7781,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u120 Z2762 120),(R Z4482 u103 103)⟩,⟨⟨(R u93 Z1083 93),Z6720,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u40 (R u8 Z2045 8) 40),Z3195,Z5097⟩⟩,⟨⟨⟨Z194,(R Z5560 u103 103),Z194,Z194⟩,⟨Z1384,Z7091,Z1384,Z1384⟩,(R u45 Z2335 45),Z3641⟩,⟨⟨(R Z511 u76 76),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1553,(R (R Z7443 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2554 113),(R (R (R Z4110 u60 60) u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6342 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u40 Z1824 40),(R u120 Z2867 120),(R Z4600 u102 102)⟩,⟨⟨(R Z1144 u88 88),(R (R Z6782 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2156,(R u120 Z3305 120),(R (R Z5145 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17543 ok17543)

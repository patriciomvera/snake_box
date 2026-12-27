import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s32037 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 98966650126366) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 9371909865326282195008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735783) (lf 738665111048454152) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9597722763) (lf 819750793317302307) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 7896071247040891846696) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510288983) (lf 972862740790706184) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421719) (lf 675618014800035854) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1220629) (lf 1135039055815114819) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 9371954890327439704108) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457315920) (lf 140747891458070) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3416479) (lf 1071939182068809750) (lf 3416479) (lf 3416479))) (node (node (lf 10671546511) (lf 8265006121918684200988) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 7896107282434980642868) (lf 8523341879) (lf 8523341879)) (node (lf 13282160193960349040712) (lf 17181139014) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3547567) (lf 5369282608) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 810737553593761820) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 9298023791147809767454) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192781) (lf 131954818023496) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 140746615554056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537246859) (lf 963869282075697204) (lf 10537246859) (lf 10537246859)) (node (lf 35737416622121) (lf 131952670539816) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810587) (lf 85221546786828) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 140747018387470) (lf 2056435) (lf 2056435))) (node (node (lf 5838725143) (lf 8855148809891132719132) (lf 5838725143) (lf 5838725143)) (node (lf 499739) (lf 7527091332868290822190) (lf 499739) (lf 499739)) (node (lf 1892581) (lf 140754334023716) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 7969741127546529169444) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 8855446047466539712540) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 9371954894725486215220) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1049465172316979368) (lf 1130538760896692312) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359063) (lf 140753058463792) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1220741) (lf 864777994370547742) (lf 1220741) (lf 1220741)) (node (lf 15772016811) (lf 8855446048566051340318) (lf 15772016811) (lf 15772016811)) (node (lf 2007251) (lf 139651667968076) (lf 2007251) (lf 2007251)) (node (lf 132507124990184) (lf 1153049057083326472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 25840603750407) (lf 1144014369366499382) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282388627) (lf 98967589650476) (lf 12282388627) (lf 12282388627)) (node (lf 6241755165) (lf 85221681004558) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544365527102) (lf 738671708118220820) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551422750854) (lf 7527046286976412385308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 8265060175009817395246) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 140754334040102) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 1098968476817080356) (lf 3178789) (lf 3178789))) (node (node (lf 125905424130181) (lf 92369580261406) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687883271) (lf 8265060179407863906358) (lf 56630687883271) (lf 56630687883271)) (node (lf 59930162339885) (lf 140754334695542) (lf 59930162339885) (lf 59930162339885)) (node (lf 3514795) (lf 140751984590918) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 1008898681950502947) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 94569274638376) (lf 130304812884133) (lf 130304812884133)) (node (lf 65427317907527) (lf 9372081019704308629600) (lf 65427317907527) (lf 65427317907527)) (node (lf 1675407238955302964) (lf 76971183046668) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 96217938911367) (lf 963882476215304259) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319574692) (lf 7527172396562072010796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8523603999) (lf 1062934734143586324) (lf 8523603999) (lf 8523603999)) (node (lf 141304358772929) (lf 738672805482364950) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1269907) (lf 7379508363183486566428) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 139649654702126) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 138005219033136) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 91264834207782) (lf 3506479) (lf 3506479))) (node (node (lf 100617059377319) (lf 6715398556030482104350) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 7527172407557188288576) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127393965) (lf 7969660047360073564168) (lf 139104127393965) (lf 139104127393965)) (node (lf 3482023) (lf 140753326932048) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 2751782921) (lf 7379517371482252951582) (lf 2751782921) (lf 2751782921)) (node (lf 14832738445) (lf 9298239982621621616704) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735727) (lf 747672309632122888) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13624270987) (lf 900815587818102830) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 7896107275837910876200) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101272279) (lf 1062934733338279944) (lf 15101272279) (lf 15101272279)) (node (lf 140204310323383) (lf 738668409583337486) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 138550008840236) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17248821469) (lf 137999715532836) (lf 17248821469) (lf 17248821469)) (node (lf 3514795) (lf 1098960780235767830) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 7896107269240841109532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 8265060178308352278580) (lf 12953575607) (lf 12953575607)) (node (lf 13282160193960348811304) (lf 138003205521488) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260743) (lf 17180442672) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 900805692213190684) (lf 1409392645) (lf 1409392645)) (node (lf 92919873962120) (lf 109961766567966) (lf 92919873962120) (lf 92919873962120)) (node (lf 1513271053890756684) (lf 8265105227498765598796) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856716849) (lf 1062924286098456584) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537246853) (lf 12080144436) (lf 10537246853) (lf 10537246853)) (node (lf 62125695672361) (lf 6641611587432091074604) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826971) (lf 85221547048972) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 1153049057485979662) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100615985488019) (lf 6346436651858344083484) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007679) (lf 9297978763947629002798) (lf 1007679) (lf 1007679)) (node (lf 1925351) (lf 137999849930790) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 9002758795676143108132) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 138548935098396) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 138550545711156) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1130534363923857512) (lf 16040960235) (lf 16040960235)) (node (lf 3539287) (lf 140753461166128) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1543577607) (lf 1008893184392585246) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416805) (lf 131951999451166) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482329) (lf 9371954913417183887446) (lf 16443482329) (lf 16443482329)) (node (lf 7986913395) (lf 666609716033650700) (lf 7986913395) (lf 7986913395))) (node (node (lf 1215997190170861574) (lf 1008911876090257472) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3557187605) (lf 7527091331768779194412) (lf 3557187605) (lf 3557187605)) (node (lf 16980386013) (lf 1044920335231418382) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953151) (lf 972858889278455828) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 188425) (lf 9371720694350722990108) (lf 188425) (lf 188425)) (node (lf 2056347) (lf 8265105211006091182126) (lf 2056347) (lf 2056347)) (node (lf 1908965) (lf 16844980272) (lf 1908965) (lf 1908965)) (node (lf 3309861) (lf 1044925280483409956) (lf 3309861) (lf 3309861))) (node (node (lf 125906229436549) (lf 6641602572536254922782) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 8855401025763917086774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873069) (lf 5460875831733246869512) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309923) (lf 140753998102598) (lf 3309923) (lf 3309923)))) (node (node (node (lf 747680011046158471) (lf 810742501865848876) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1062944631225090188) (lf 7379481348182792060968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 698134917183275016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 1062926485121712140) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722761) (lf 1144026463994478659) (lf 9597722761) (lf 9597722761)) (node (lf 1098981675319459988) (lf 7896125292435443646508) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827031) (lf 1130494776001740822) (lf 1827031) (lf 1827031)) (node (lf 1157564759124345056) (lf 8560027923010472411158) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10478020865789331144716) (lf 98966515908636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 16844980294) (lf 7986798663) (lf 7986798663)) (node (lf 3326257) (lf 140748628820006) (lf 3326257) (lf 3326257))) (node (node (lf 127005875314855) (lf 8264925058224903012382) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906121) (lf 109964048269376) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298240007368015970476) (lf 1153002877594271752) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3277173) (lf 9076861052532334362712) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 100066161770526) (lf 26940786647049) (lf 26940786647049)) (node (lf 15973728458) (lf 9372081002112122585152) (lf 15973728458) (lf 15973728458)) (node (lf 16040943791) (lf 8707610875103090622472) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 11678277678) (lf 24740957888523) (lf 24740957888523)) (node (lf 855780147877691534) (lf 112161460944936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159866687688) (lf 140747891343368) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365750) (lf 8781388847497343172622) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10537312389) (lf 6420178592157042720796) (lf 10537312389) (lf 10537312389)) (node (lf 532535) (lf 7527082325669036064814) (lf 532535) (lf 532535)) (node (lf 942181) (lf 1044925283906158628) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8781623039076013375510) (lf 3178761) (lf 3178761))) (node (node (lf 15101075615) (lf 112160655638556) (lf 15101075615) (lf 15101075615)) (node (lf 12819292335) (lf 8265105214304626065460) (lf 12819292335) (lf 12819292335)) (node (lf 128108608430249) (lf 134150821412944) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457357) (lf 130849266335792) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 1008892084880957468) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 112160789856286) (lf 127554691580040) (lf 127554691580040)) (node (lf 1761491) (lf 9371909871923351961676) (lf 1761491) (lf 1761491)) (node (lf 62129454063665) (lf 972852292208951304) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758603405) (lf 1144013269854871604) (lf 13758603405) (lf 13758603405)) (node (lf 11216124835161333661736) (lf 95669054717996) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2056395) (lf 1130531059214909452) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 675621313334919188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171532423) (lf 8855193845887406506012) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 7896071250339426730030) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1044926383417786406) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 972867685371478052) (lf 3490077) (lf 3490077))) (node (node (lf 29140078338053) (lf 6420223629252828135454) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758963845) (lf 7896071254737473241142) (lf 13758963845) (lf 13758963845)) (node (lf 16040943787) (lf 1130538761970434152) (lf 16040943787) (lf 16040943787)) (node (lf 3490139) (lf 127550328799302) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617368583) (lf 1144003926154002462) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 139648580960286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 2007261) (lf 138552827412566) (lf 2007261) (lf 2007261)) (node (lf 16577880275) (lf 738667307924226060) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 12885450816) (lf 11745222791) (lf 11745222791)) (node (lf 7852171285) (lf 9297978762848117375020) (lf 7852171285) (lf 7852171285)) (node (lf 16980353229) (lf 738675560972320788) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 1044916484390387732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5972860937) (lf 7527055294175667142684) (lf 5972860937) (lf 5972860937)) (node (lf 4362575917) (lf 9371909855430677545006) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 138004279394352) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 1107975676206120996) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 7527046288075924013086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 8855446061760190873654) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823949) (lf 7969633025762309292040) (lf 132507057823949) (lf 132507057823949)) (node (lf 3228009) (lf 1098997064119550032) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740205152082650513412) (lf 918828892922937388) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 9297942731852075089960) (lf 1433647) (lf 1433647)) (node (lf 1108007568621101266) (lf 747682759421771784) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135041812513980596) (lf 140746884251660) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9530605704) (lf 1135024762163740739) (lf 9530605704) (lf 9530605704)) (node (lf 7986405399) (lf 9298077842039919706156) (lf 7986405399) (lf 7986405399)) (node (lf 1826975) (lf 137998776188950) (lf 1826975) (lf 1826975)) (node (lf 1157563658807279808) (lf 8781397859094644441110) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85837127663780156267462668) (lf 7527091322972686172188) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 7379562419573154644020) (lf 12684992669) (lf 12684992669)) (node (lf 16577798375) (lf 138004279394374) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 972868784883367974) (lf 3506491) (lf 3506491))) (node (node (lf 8486322024707362447522) (lf 9371729702649489375262) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 8855355995265201438784) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 675614715594063880) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277175) (lf 9076870070726705397868) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204363) (lf 783712100156727324) (lf 1204363) (lf 1204363)) (node (lf 3288670217) (lf 7896071241543333707806) (lf 3288670217) (lf 3288670217)) (node (lf 15973728398) (lf 117661166649416) (lf 15973728398) (lf 15973728398)) (node (lf 17114718383) (lf 1153012773199069192) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217674757) (lf 864790095440904244) (lf 42334217674757) (lf 42334217674757)) (node (lf 1071961176664227982) (lf 9298122875837170237480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608356753915930) (lf 738675560435449868) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 78070694674446) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 7379409283991684235292) (lf 1237015) (lf 1237015)) (node (lf 434217) (lf 98967723868206) (lf 434217) (lf 434217)) (node (lf 876611) (lf 1130533259848810532) (lf 876611) (lf 876611)) (node (lf 3326217) (lf 9003083047152732979222) (lf 3326217) (lf 3326217))) (node (node (lf 123158188507292) (lf 8855401011470265925660) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325167) (lf 9371909858729212428340) (lf 17114325167) (lf 17114325167)) (node (lf 132506789159081) (lf 17181925456) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244369) (lf 1108004263508508720) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 1134992876326379548) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 8855401012569777553438) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 8707836055084459556872) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 112711552966797) (lf 918834384642531382) (lf 112711552966797) (lf 112711552966797)) (node (lf 92487031301390908245950482) (lf 7084360466799689891884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321741) (lf 1130534357749841932) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 1153003977911222292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963857191810515078) (lf 6420241642551826022428) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564843) (lf 9298023799943902789678) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 1071947981182058534) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 90165322760228) (lf 3440927) (lf 3440927))) (node (node (lf 99517413531813) (lf 7527028273677414498334) (lf 99517413531813) (lf 99517413531813)) (node (lf 1876173) (lf 9298023804341949300790) (lf 1876173) (lf 1876173)) (node (lf 68727060930637) (lf 1130538762238869612) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408225) (lf 17180524614) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 810740302842593320) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 7084324435803647606824) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 8560027917512914272268) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1433743) (lf 963880277192015907) (lf 1433743) (lf 1433743)) (node (lf 134702322573461) (lf 8265006130714777223212) (lf 134702322573461) (lf 134702322573461)) (node (lf 8523620447) (lf 85222083837972) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002337) (lf 8781623037976501747732) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 237595) (lf 95667980976156) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 9371954891426951331886) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 138004682096688) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 8781695104366632828964) (lf 3457325) (lf 3457325))) (node (node (lf 88858040197222780681601030) (lf 94568603549726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 131953610063926) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057627309) (lf 6124985639985762959368) (lf 132507057627309) (lf 132507057627309)) (node (lf 3285391) (lf 1071984262045827152) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490004101) (lf 1080958479508570156) (lf 13490004101) (lf 13490004101)) (node (lf 26941189316623) (lf 9371756729744811786280) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568621101206) (lf 85221278531592) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69826975162423) (lf 9076861010750892507148) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 9371909854331165917228) (lf 135801968418967) (lf 135801968418967)) (node (lf 12986944728738600517712) (lf 1062934734277804054) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3219847) (lf 1107967979624464406) (lf 3219847) (lf 3219847))) (node (node (lf 10551816850382935736334) (lf 9297978754052024352796) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 8855301945472603127860) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 138004682096710) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 8781623047872106397734) (lf 3408193) (lf 3408193))) (node (node (lf 1384489) (lf 7527082316872943042590) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 8781325793804024987656) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 9297969747952281223198) (lf 3288670247) (lf 3288670247)) (node (lf 15906480331) (lf 123158187999296) (lf 15906480331) (lf 15906480331)) (node (lf 16175194343) (lf 7969732104954111623176) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 819750800632234030) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 8265006128515753967656) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401673) (lf 1130522262853320712) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 6125057700878335901710) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1946329107) (lf 16912769148) (lf 1946329107) (lf 1946329107)) (node (lf 1107989974220161190) (lf 131952938975276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401323098192) (lf 140754333909014) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3449251) (lf 140747555258390) (lf 3449251) (lf 3449251))) (node (node (lf 12819095703) (lf 105563585773596) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 109963242962996) (lf 4228243487) (lf 4228243487)) (node (lf 13282160193960349040680) (lf 17180876870) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162439) (lf 118753161953328) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 819740898585133084) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 9371810767442782191646) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192777) (lf 9372026963314640552008) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 74772159971336) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988683) (lf 1008905283517022260) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688745) (lf 138549740404776) (lf 62125695688745) (lf 62125695688745)) (node (lf 1827027) (lf 137998104920076) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 972855590743834638) (lf 2056427) (lf 2056427))) (node (node (lf 5838921751) (lf 86871887822876) (lf 5838921751) (lf 5838921751)) (node (lf 1007677) (lf 7896026214343152943150) (lf 1007677) (lf 1007677)) (node (lf 1925349) (lf 91269867372582) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535))) (node (node (lf 417827) (lf 123155772080156) (lf 417827) (lf 417827)) (node (lf 17248559295) (lf 131953475846196) (lf 17248559295) (lf 17248559295)) (node (lf 1080992019110232232) (lf 140754334449752) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408215) (lf 1071986461069115440) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1351813) (lf 900806791725080606) (lf 1351813) (lf 1351813)) (node (lf 8633859947400709554314) (lf 123155906297886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728661) (lf 9372081008709192351820) (lf 1728661) (lf 1728661)) (node (lf 140753663541484) (lf 9076861008551869251592) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9961448981879698046982) (lf 918839882200670272) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 9297969755648862617644) (lf 16308953267) (lf 16308953267)) (node (lf 8389369885) (lf 85221681184782) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 8560027921910960783380) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1543675913) (lf 7895981168451274506268) (lf 1543675913) (lf 1543675913)) (node (lf 2056371) (lf 112161863598126) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 10402447408) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 1107975676206039076) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499013) (lf 9297915704756752678942) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 8855355989767643299894) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68726792233005) (lf 630578719320277000) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539297) (lf 140753058463814) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134610055) (lf 1080956280485314600) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 9297933724652820332584) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 138554572243056) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549875) (lf 972854491231944716) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671480967) (lf 13690830883) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319574676) (lf 7896107278036934131756) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101321431) (lf 1130537656821645332) (lf 15101321431) (lf 15101321431)) (node (lf 141304224686305) (lf 738672806958759958) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1269899) (lf 7527082315773431414812) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 9372080992216517935150) (lf 12953559221) (lf 12953559221)) (node (lf 7986864231) (lf 17181138992) (lf 7986864231) (lf 7986864231)) (node (lf 3178801) (lf 972868784883105830) (lf 3178801) (lf 3178801))) (node (node (lf 96218610196615) (lf 7084333437505344225310) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638143177) (lf 7896107289032050409536) (lf 15638143177) (lf 15638143177)) (node (lf 9298240007368016167116) (lf 8707529810309797806088) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178869) (lf 140753461166160) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 7527091324072197799966) (lf 7046766631) (lf 7046766631)) (node (lf 15906480269) (lf 9372026958916594040896) (lf 15906480269) (lf 15906480269)) (node (lf 16175194287) (lf 747672310303211528) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 918829986596020270) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 8855337967672552390696) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564384969) (lf 1071941932593037320) (lf 14564384969) (lf 14564384969)) (node (lf 140204310192311) (lf 7969732108252646506510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10537312403) (lf 1144052852273938499) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 139649520484396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821465) (lf 90170355925028) (lf 17248821465) (lf 17248821465)) (node (lf 3547567) (lf 1107967979624726550) (lf 3547567) (lf 3547567))) (node (node (lf 1302685) (lf 109961632350236) (lf 1302685) (lf 1302685)) (node (lf 12953575599) (lf 8855355988668131672116) (lf 12953575599) (lf 12953575599)) (node (lf 13282160193960214593576) (lf 127553751547984) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3293511) (lf 118753162035248) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 900805692213452828) (lf 2483134469) (lf 2483134469)) (node (lf 127554691580068) (lf 7896125284738862252062) (lf 127554691580068) (lf 127554691580068)) (node (lf 1513271053890756680) (lf 8855401037858544992332) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695761) (lf 1071931485487415304) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988677) (lf 1135006073083625524) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446957) (lf 6715398563727063498796) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728715) (lf 137998105182220) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 9076861011850404134926) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118208171532435) (lf 6715371533333206204444) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558540946620442) (lf 9371765740242601426990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990887) (lf 91269867634726) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 1153012775078117412) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 139648446742556) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 139650057355316) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 1099005862830047336) (lf 15906726091) (lf 15906726091)) (node (lf 3277145) (lf 140753863868464) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617319431) (lf 1080950779504255006) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 9298239963929923944478) (lf 59926672416781) (lf 59926672416781)) (node (lf 2007257) (lf 131955757547606) (lf 2007257) (lf 2007257)) (node (lf 7986896979) (lf 6124994649384040972300) (lf 7986896979) (lf 7986896979))) (node (node (lf 10671480971) (lf 1080969474624847936) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412517) (lf 7896026213243641315372) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810637) (lf 1130531059349127182) (lf 1810637) (lf 1810637)) (node (lf 141304358887647) (lf 140747420860436) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5972877321) (lf 6641611578635998052380) (lf 5972877321) (lf 5972877321)) (node (lf 9224227824150015983770) (lf 8855401021365870575662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241445) (lf 118757658394672) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 1062939679261327396) (lf 3162407) (lf 3162407))) (node (node (lf 8412526040113757855906) (lf 6715389548831227346974) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 117659958689846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639757) (lf 6124958618387998687240) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342691) (lf 1044953867785797712) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 864785697394393132) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 7895990182247599030312) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804250415255) (lf 698136016694919176) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 140746884169740) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171597) (lf 1080981565829988419) (lf 1171597) (lf 1171597)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 17114587351) (lf 85222217875478) (lf 17114587351) (lf 17114587351)) (node (lf 1157564759124345024) (lf 1153011674626949142) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10478164980977407000588) (lf 9297969746852769595420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 100067638165556) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 118757658394694) (lf 7986798631) (lf 7986798631)) (node (lf 3162419) (lf 91264834388006) (lf 3162419) (lf 3162419))) (node (node (lf 100617059360903) (lf 8855220868584682405918) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557845983368) (lf 9371846814931498893376) (lf 127557845983368) (lf 127557845983368)) (node (lf 9298226494919463764140) (lf 6051207670890045292552) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162487) (lf 8781713156148537688168) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1138823) (lf 98966985793588) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 9297978755151535980574) (lf 57727649128485) (lf 57727649128485)) (node (lf 14899822734) (lf 112163608428616) (lf 14899822734) (lf 14899822734)) (node (lf 17114718439) (lf 8781397851398063046664) (lf 17114718439) (lf 17114718439))) (node (node (lf 42333143932939) (lf 11677491246) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 8265105207707556298792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778333) (lf 140754333794312) (lf 778333) (lf 778333)) (node (lf 1144050111280234678) (lf 9076536752677232869390) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12147990677) (lf 6641539521041959993372) (lf 12147990677) (lf 12147990677)) (node (lf 450601) (lf 7896017207143898185774) (lf 450601) (lf 450601)) (node (lf 827459) (lf 1044925281758674980) (lf 827459) (lf 827459)) (node (lf 3211529) (lf 1153040261929697302) (lf 3211529) (lf 3211529))) (node (node (lf 1581213) (lf 9298077833243826683932) (lf 1581213) (lf 1581213)) (node (lf 12819292319) (lf 8855401024664405458996) (lf 12819292319) (lf 12819292319)) (node (lf 132506789388489) (lf 138005084799056) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490125) (lf 17180524592) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 1080949679992627228) (lf 10000343173) (lf 10000343173)) (node (lf 127554691563656) (lf 9298077834343338311710) (lf 127554691563656) (lf 127554691563656)) (node (lf 1990867) (lf 8855446073854818779212) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 1044909887320621064) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758734477) (lf 864791188308672547) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 9297942734051098345516) (lf 1466419) (lf 1466419)) (node (lf 1663131) (lf 1062934733606715404) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131196) (lf 7969669061156398088212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782210711) (lf 92369446043676) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 8265006131814288850990) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 1130531060959739942) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 1044925280483147812) (lf 3522845) (lf 3522845))) (node (node (lf 88253503491431971867082756) (lf 6641584558137745408030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1876169) (lf 8265006136212335362102) (lf 1876169) (lf 1876169)) (node (lf 9224444023324234301610) (lf 140754334580840) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539291) (lf 129749620490310) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764852231) (lf 1144001175226966046) (lf 4764852231) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 9372080983420424912926) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1810581) (lf 139652339056726) (lf 1810581) (lf 1810581)) (node (lf 16577880243) (lf 738667309400621068) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171591) (lf 1135012670153392192) (lf 1171591) (lf 1171591)) (node (lf 64324987297813) (lf 9371765739143089799212) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832738461) (lf 1130493676355878932) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 1107966880113098772) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 729109) (lf 7895990175650529263644) (lf 729109) (lf 729109)) (node (lf 4362575901) (lf 8855446057362144362542) (lf 4362575901) (lf 4362575901)) (node (lf 2007269) (lf 129752774836272) (lf 2007269) (lf 2007269)) (node (lf 3326247) (lf 140748494864420) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 7895981169550786134046) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823917) (lf 8707502788712033533960) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309929) (lf 1108004263508508752) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11342520455) (lf 918828887084392492) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349415) (lf 9371729708147047514152) (lf 26941189349415) (lf 26941189349415)) (node (lf 999917878962176150) (lf 1130494775062216712) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2023543) (lf 8560262104693537964044) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1144031961552699427) (lf 1204243) (lf 1204243)) (node (lf 65424633258007) (lf 8855401020266358947884) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587295) (lf 137998776270870) (lf 17114587295) (lf 17114587295)) (node (lf 3162371) (lf 82468070096918) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 7896026204447548293148) (lf 10537312397) (lf 10537312397)) (node (lf 16980091053) (lf 7527136372163099492404) (lf 16980091053) (lf 16980091053)) (node (lf 15638257831) (lf 129752774836294) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 1044926379995037734) (lf 3522875) (lf 3522875))) (node (node (lf 8486285992611741450374) (lf 6715425577628246376478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 112163071557696) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 675614716265152520) (lf 69826438324271) (lf 69826438324271)) (node (lf 3342711) (lf 9076897092324469669996) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1335435) (lf 783715955829489692) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 8265006123018195828766) (lf 7046832169) (lf 7046832169)) (node (lf 130856783528078) (lf 9298122893429356281928) (lf 130856783528078) (lf 130856783528078)) (node (lf 9372026984762366017710) (lf 74772159791112) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 42334217805837) (lf 900818892459933748) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 123156577386536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827037) (lf 1130493675819008012) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 972855590743572494) (lf 1040507) (lf 1040507))) (node (node (lf 2080563219) (lf 7526983236581629083676) (lf 2080563219) (lf 2080563219)) (node (lf 532521) (lf 9297969756748374245422) (lf 532521) (lf 532521)) (node (lf 942147) (lf 1071946881670430756) (lf 942147) (lf 942147)) (node (lf 3178765) (lf 747687701318516772) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 117658213859356) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 8855446060660679245876) (lf 17114325151) (lf 17114325151)) (node (lf 1080992019110461640) (lf 1130531064315183192) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293521) (lf 140751984590896) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074117765) (lf 1144000075715338268) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 117658348077086) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 131955086458956) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 8781623031379431981064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7527046286980775231620) (lf 12215148598) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 7527082324569524437036) (lf 12282405043) (lf 12282405043)) (node (lf 8389402717) (lf 1098963530625744908) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 6125057704176870785044) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851410) (lf 6641602571436743295004) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564827) (lf 9371810776238875213870) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 1130534359494672422) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 972867685371658276) (lf 3473695) (lf 3473695))) (node (node (lf 95119098552453) (lf 7895963155152276619294) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679493) (lf 7896107283534492270646) (lf 1679493) (lf 1679493)) (node (lf 68727060930605) (lf 1108016360619688046) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440993) (lf 1044953867785797702) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79187223900077411688054791) (lf 864783498371137576) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 130303739125925) (lf 7379472340983537303592) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426915254343) (lf 9372026976508780085344) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329300533) (lf 1153011673955860492) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 96217938911371) (lf 13423108168) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460757) (lf 8855301941074556616748) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510338079) (lf 85222083919892) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002305) (lf 1153049057888632852) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 253979) (lf 9297942725255005323292) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 131953073193006) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 134150821412912) (lf 7449944167) (lf 7449944167)) (node (lf 3506477) (lf 9076843009546522525732) (lf 3506477) (lf 3506477))) (node (node (lf 88859811084653856798556166) (lf 9297933719155262193694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 138550679928886) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127590605) (lf 666607514862911496) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342703) (lf 140753058463824) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13490266249) (lf 11544059948) (lf 13490266249) (lf 13490266249)) (node (lf 61026184060967) (lf 7379517376979811090472) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108007568553951382) (lf 137997836664840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975031351) (lf 6051198666989325418510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8855446056262632734764) (lf 105015642742935) (lf 105015642742935)) (node (lf 12986944728738600517712) (lf 1071941933532561430) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 140747555078166) (lf 3227907) (lf 3227907))) (node (node (lf 10551960965571011592206) (lf 9371765730346996776988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 105565196386356) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365787996326) (lf 134150821412934) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473729) (lf 1153040263003439142) (lf 3473729) (lf 3473729))) (node (node (lf 26940786663461) (lf 7896017198347805163550) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 8855401031261475225664) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735787) (lf 1153003977105915912) (lf 140203907735787) (lf 140203907735787)) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 26940786663433) (lf 9371756724247253647390) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 9371954901322555981888) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 8560027915313891016712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13624254603) (lf 864786796906020910) (lf 13624254603) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 8855301938875533361192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510288969) (lf 1044920334828765192) (lf 6510288969) (lf 6510288969)) (node (lf 135805995245751) (lf 738668407435853838) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1946329093) (lf 16912449603) (lf 1946329093) (lf 1946329093)) (node (lf 1107989974220161174) (lf 9298239971626505338924) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321433) (lf 747687708499165220) (lf 15101321433) (lf 15101321433)) (node (lf 3457285) (lf 972859988790345750) (lf 3457285) (lf 3457285))) (node (node (lf 14966579351) (lf 9298023790048298139676) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 9371846808334429126708) (lf 8523341871) (lf 8523341871)) (node (lf 108807456308923179341512744) (lf 17181925446) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 129749620408368) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 864780749122306076) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 7896107270340352737310) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513262256791060552) (lf 138551887888456) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856913489) (lf 972852292208869384) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472331) (lf 12080021539) (lf 13758472331) (lf 13758472331)) (node (lf 62126769446959) (lf 139649252048936) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827019) (lf 85221546967052) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 1071934784022380558) (lf 2072701) (lf 2072701))) (node (node (lf 47832447049751) (lf 9297870667660967264284) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 8855256906177794457646) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 137999849750566) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 8707610890496253411364) (lf 3244303) (lf 3244303))) (node (node (lf 1351843) (lf 9371954881531346681884) (lf 1351843) (lf 1351843)) (node (lf 17248559293) (lf 9298239976024551850036) (lf 17248559293) (lf 17248559293)) (node (lf 1080992018976014504) (lf 1130533264412213352) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424599) (lf 1108015258624950320) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 918821190502998046) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9298167906335885885470) (lf 1417261) (lf 1417261)) (node (lf 16443400341) (lf 8855446079352376918102) (lf 16443400341) (lf 16443400341)) (node (lf 140753663541480) (lf 1153056753664835592) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1215988393071165446) (lf 963875879145439267) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16308920467) (lf 9371756731943835041836) (lf 16308920467) (lf 16308920467)) (node (lf 1843421) (lf 137998239318030) (lf 1843421) (lf 1843421)) (node (lf 141304358953199) (lf 747678907372978196) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 188437) (lf 94568469331996) (lf 188437) (lf 188437)) (node (lf 1400987) (lf 9298077843139431333934) (lf 1400987) (lf 1400987)) (node (lf 15906709733) (lf 16844898352) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 140748494782500) (lf 3227941) (lf 3227941))) (node (node (lf 125906229502117) (lf 9371702681051725103134) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 112162400469046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091627) (lf 630578719991365640) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 1108015258624950342) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 6715398561528040243240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151174) (lf 139654083887216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 140746883989516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 13690830915) (lf 11745222791) (lf 11745222791)) (node (lf 1098977826827436180) (lf 8855337969871575646252) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843423) (lf 140754333892628) (lf 1843423) (lf 1843423)) (node (lf 141304224686273) (lf 738672807629848598) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1286173) (lf 8264952078723155656732) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 7084369478396991160372) (lf 12953559213) (lf 12953559213)) (node (lf 7449927751) (lf 17181925424) (lf 7449927751) (lf 7449927751)) (node (lf 3211569) (lf 1044926379994775590) (lf 3211569) (lf 3211569))) (node (node (lf 127005338443943) (lf 7527055295275178770462) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270217) (lf 8265042170506912530496) (lf 14564270217) (lf 14564270217)) (node (lf 9298240007368016167084) (lf 8781316786604770230280) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195253) (lf 140753998102608) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 8264961087021922041886) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 138551351017536) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718443) (lf 7969741112153366380552) (lf 17114718443) (lf 17114718443))) (node (node (lf 7453250302387237781643) (lf 1008901984982138926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 109962437656616) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709622509769) (lf 1130534357481406472) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925139) (lf 6198817663272125448220) (lf 12147925139) (lf 12147925139)) (node (lf 4362526773) (lf 9372080991117006307372) (lf 4362526773) (lf 4362526773)) (node (lf 1153045214564942040) (lf 137999715713060) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3358983) (lf 140747555340310) (lf 3358983) (lf 3358983))) (node (node (lf 1581215) (lf 7896125283639350624284) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 112162266251316) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404873) (lf 138004279394384) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342663) (lf 127550328799280) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 918820090991370268) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 8265060166213724373022) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7718232147) (lf 117661435084876) (lf 7718232147) (lf 7718232147)) (node (lf 62129722695729) (lf 1098953083654291464) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758472325) (lf 1135006070465912884) (lf 13758472325) (lf 13758472325)) (node (lf 62126769446953) (lf 7895990184446622285868) (lf 62126769446953) (lf 62126769446953)) (node (lf 2056403) (lf 972862741059141644) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 1153052356020912142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782145171) (lf 7895963154052764991516) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 7379562416274619760686) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 137999850012710) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 90164651491364) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 9372080982320913285148) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 9372080995515052818484) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 1130537662458789992) (lf 15906726059) (lf 15906726059)) (node (lf 3359067) (lf 140753998102576) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 10940039198) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 9372026940224896368670) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777813) (lf 9298239994716249522262) (lf 1777813) (lf 1777813)) (node (lf 16577896691) (lf 675616915288408076) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 12885426211) (lf 11745222795) (lf 11745222795)) (node (lf 3557072917) (lf 8264961094718503436332) (lf 3557072917) (lf 3557072917)) (node (lf 2072797) (lf 1062934733740933134) (lf 2072797) (lf 2072797)) (node (lf 9445881521099734106334) (lf 81369229738004) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 729111) (lf 6715398554930970476572) (lf 729111) (lf 729111)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 138003205521456) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 1071946878650286116) (lf 3211559) (lf 3211559))) (node (node (lf 8412490009117514285188) (lf 7084324430306089467934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 9298122883533751631926) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 639585918575034376) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178857) (lf 1062968266563715152) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4899020807) (lf 900814494413422636) (lf 4899020807) (lf 4899020807)) (node (lf 8707709974640019669132) (lf 8264925063722461151272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804116164759) (lf 738675560167014408) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549813) (lf 972854491232206860) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171593) (lf 14362001443) (lf 1171593) (lf 1171593)) (node (lf 3691307031) (lf 8855355984270085161004) (lf 3691307031) (lf 3691307031)) (node (lf 14967038111) (lf 137998776008726) (lf 14967038111) (lf 14967038111)) (node (lf 1157564759124213952) (lf 747680004737122326) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10478164998020038606868) (lf 9371756723147742019612) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 9297978767246163886132) (lf 12685058205) (lf 12685058205)) (node (lf 6912794663) (lf 138003205521478) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 972868784883286054) (lf 3359035) (lf 3359035))) (node (node (lf 127005875364007) (lf 95668115193886) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 7896125303430559924288) (lf 1663051) (lf 1663051)) (node (lf 9298240007367613317292) (lf 6124994647185017716744) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211639) (lf 9076861061328427384936) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1204359) (lf 711654507528044572) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 7379562407478526738462) (lf 2751766537) (lf 2751766537)) (node (lf 15973564558) (lf 9298077857433082495048) (lf 15973564558) (lf 15973564558)) (node (lf 140203773452463) (lf 9002758780282980319240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 24740957888517) (lf 1135002774548742190) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071952929991475342) (lf 8855401018067335692328) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939)) (node (lf 1144050110474928310) (lf 747675608838094862) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12147925125) (lf 6715326497336932417564) (lf 12147925125) (lf 12147925125)) (node (lf 4362510377) (lf 8264952088618760306734) (lf 4362510377) (lf 4362510377)) (node (lf 942183) (lf 1130531060825522212) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 1153049058022850582) (lf 3227913) (lf 3227913))) (node (node (lf 1843357) (lf 9371864809538799108124) (lf 1843357) (lf 1843357)) (node (lf 17114325175) (lf 117659824472116) (lf 17114325175) (lf 17114325175)) (node (lf 132506789388457) (lf 138005219033168) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178833) (lf 1062968266563715120) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 9371864810638310735902) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 123158993305676) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 140746615816200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95118293049477) (lf 864791194952532022) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 9371729710346070769708) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956932425629850) (lf 1130533258238197772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345000124) (lf 8707538824106122330132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782145159) (lf 9297915703657241051164) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 8855301942174068244526) (lf 2056381) (lf 2056381)) (node (lf 1089999768121016482) (lf 1062940781927301158) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3359007) (lf 1098968476816900132) (lf 3359007) (lf 3359007))) (node (node (lf 88255274378863047984037892) (lf 6715371534432717832222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646725) (lf 8855301946572114755638) (lf 1646725) (lf 1646725)) (node (lf 1941613) (lf 1130534364192292972) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 134148203872326) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 774711505823563816) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 6420241649148895789096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 2007189) (lf 9372081014206750490710) (lf 2007189) (lf 2007189)) (node (lf 9224480056519836713138) (lf 738667310071709708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745353871) (lf 1135012667535679552) (lf 11745353871) (lf 11745353871)) (node (lf 99517816152213) (lf 7527136367765052981292) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353181) (lf 85222083657748) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 140747421122580) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 729097) (lf 8264925057125391384604) (lf 729097) (lf 729097)) (node (lf 8389140541) (lf 123156980039726) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 138004547862576) (lf 16443547813) (lf 16443547813)) (node (lf 3375405) (lf 8560262117887677497380) (lf 3375405) (lf 3375405))) (node (node (lf 30239724216359) (lf 8264916051025648255006) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 9298167919530025418806) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091597) (lf 8781289765007005958152) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342697) (lf 140751984590928) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13490004103) (lf 963864884028997667) (lf 13490004103) (lf 13490004103)) (node (lf 26941189349391) (lf 8264952085320225423400) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061571222) (lf 85221278351368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 8707836057283482812428) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675923) (lf 1144031961552699459) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 1044920335768289302) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 82468741185558) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 8264961085922410414108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 7896071253637961613364) (lf 16980091037) (lf 16980091037)) (node (lf 16577847527) (lf 138004547862598) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 1071947978161913894) (lf 3350935) (lf 3350935))) (node (node (lf 8486322021408760414342) (lf 7084360459103108497438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1925323) (lf 9298077853035035983936) (lf 1925323) (lf 1925323)) (node (lf 69826438291503) (lf 7969669054559328321544) (lf 69826438291503) (lf 69826438291503)) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 783712101566103580) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 8855301933377975222302) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395977) (lf 9371909869724328706120) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 972852292208689160) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997285959254020) (lf 918833285130780707) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 9298167911833444024360) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810635) (lf 747682759690207244) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 140747018207246) (lf 2072827) (lf 2072827))) (node (node (lf 2080563207) (lf 7895918118056491204636) (lf 2080563207) (lf 2080563207)) (node (lf 516157) (lf 9371756733043346669614) (lf 516157) (lf 516157)) (node (lf 548899) (lf 1098968479434702884) (lf 548899) (lf 548899)) (node (lf 3195149) (lf 747687702794911780) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 9298122869240100470812) (lf 303139) (lf 303139)) (node (lf 9371810785588483047582) (lf 123157382692916) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1080992019110461608) (lf 1130533263338471512) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342673) (lf 1062977062656868400) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155205) (lf 810734797835231262) (lf 1155205) (lf 1155205)) (node (lf 15772000427) (lf 9298122870339612098590) (lf 15772000427) (lf 15772000427)) (node (lf 1777875) (lf 9298239989218691383372) (lf 1777875) (lf 1777875)) (node (lf 1153054011731837160) (lf 9076770936559321677832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 6510321693) (lf 1107970729880502284) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529118) (lf 738671705970737172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 963870385950048390) (lf 6715389547731715719196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 109962840309806) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 1107976778201088038) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 1044925280483328036) (lf 3490079) (lf 3490079))) (node (node (lf 99517145063557) (lf 8264898036627138740254) (lf 99517145063557) (lf 99517145063557)) (node (lf 1876101) (lf 109963377180726) (lf 1876101) (lf 1876101)) (node (lf 62129722466349) (lf 1130538762373087342) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473761) (lf 1062968266563715142) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 900812295390167080) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 7527046293573482151976) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106488855) (lf 138553498501216) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955417652) (lf 7969741114352389636108) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 10671480971) (lf 13422362691) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523604055) (lf 137998642053140) (lf 8523604055) (lf 8523604055)) (node (lf 141304358904033) (lf 9076861015148939018260) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1286299) (lf 9371729701549977747484) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 9372026949020989390894) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 138005084799024) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 1153049058962374692) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120682653817520134) (lf 9371720695450234617886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 139650191573046) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127590573) (lf 666607516339306504) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375473) (lf 1071986461069115472) (lf 3375473) (lf 3375473)))) (node (node (node (lf 900812293645844612) (lf 11543273516) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637904994319) (lf 100066832859176) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777753) (lf 85221278613512) (lf 1777753) (lf 1777753)) (node (lf 13798732086116386390102) (lf 666610815545278478) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161207443) (lf 1135030259721961507) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 123156845821996) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457348696) (lf 1130534358420930582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 82468741365782) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777399830) (lf 7527136358968959959068) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 9298023803242437673012) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 135250333057094) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 9076861025044543668262) (lf 3506497) (lf 3506497))) (node (node (lf 2751782949) (lf 8264952079822667284510) (lf 2751782949) (lf 2751782949)) (node (lf 59928820162573) (lf 117660629778496) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 6125057697579801018376) (lf 16175194347) (lf 16175194347)) (lf 3391869))))) (node (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 57727649128487) (lf 7084369466302363254814) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611405) (lf 131954281152576) (lf 15906611405) (lf 15906611405)) (node (lf 17114734831) (lf 747672308155727880) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 864786790463569966) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 105564391079976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1549291054346977352) (lf 1130531058946473992) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204310323415) (lf 738668408912248846) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3557007381) (lf 17046986878) (lf 3557007381) (lf 3557007381)) (node (lf 1107986125593821334) (lf 9372026947921477763116) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821471) (lf 90170355744804) (lf 17248821471) (lf 17248821471)) (node (lf 3482023) (lf 1044917583902015510) (lf 3482023) (lf 3482023))) (node (node (lf 12819095695) (lf 9371810766343270563868) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 7896125296833490157620) (lf 8523341855) (lf 8523341855)) (node (lf 13282128667113555558440) (lf 118757658394704) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227975) (lf 135247849635888) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 864776894858919964) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 8855337962174994251806) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513271052884082760) (lf 139651399532616) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856913457) (lf 1044909887320539144) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479093899) (lf 12080930868) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416605737) (lf 9372080988917983051816) (lf 35737416605737) (lf 35737416605737)) (node (lf 2056415) (lf 137998105100300) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347548) (lf 140747018469390) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517546408279781031942) (lf 9371657643955939688476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516123) (lf 100067235512366) (lf 516123) (lf 516123)) (node (lf 1876131) (lf 91269867552806) (lf 1876131) (lf 1876131)) (node (lf 3326231) (lf 8781397866791225835556) (lf 3326231) (lf 3326231))) (node (node (lf 1368227) (lf 131951865233436) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 9372026952319524274228) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449976939) (lf 1071984265065775208) (lf 7449976939) (lf 7449976939)) (node (lf 3490135) (lf 140753326932016) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006706695) (lf 963857187447791646) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 9371954882630858309662) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810649) (lf 123159664394326) (lf 1810649) (lf 1810649)) (node (lf 140753663525096) (lf 6051171644292049518604) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1215997189164187654) (lf 963875879145463872) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1482805) (lf 7084369473998944649260) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 137998239399950) (lf 15101305037) (lf 15101305037)) (node (lf 141304358953183) (lf 81369229557780) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 5972877333) (lf 9297933718055750565916) (lf 5972877333) (lf 5972877333)) (node (lf 2056363) (lf 9371864819434403758126) (lf 2056363) (lf 2056363)) (node (lf 16443580645) (lf 10402529328) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 972867685371740196) (lf 3260709) (lf 3260709))) (node (node (lf 125905692565637) (lf 6420241643651337650206) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736542807803314182) (lf 8265105215404137693238) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057873101) (lf 7969624018563054534664) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260771) (lf 140753326932038) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208417415) (lf 11274838056) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674276) (lf 7084333443002902364200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103366625961301253300994070) (lf 139654889193596) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662517) (lf 972854491232124940) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745353871) (lf 1135019264605519939) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 109962706092076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114603743) (lf 747682760361295894) (lf 17114603743) (lf 17114603743)) (node (lf 141304224555201) (lf 7969732112650693017622) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 33537050976269) (lf 8855247889082935050268) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 7527091336166825705524) (lf 12953559197) (lf 12953559197)) (node (lf 7449927719) (lf 10402529350) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 1107976775717486630) (lf 3244337) (lf 3244337))) (node (node (lf 100616656707719) (lf 7895990176750040891422) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638012041) (lf 8855337980866691924032) (lf 15638012041) (lf 15638012041)) (node (lf 8855504637150434525356) (lf 9076464691784659927048) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3228021) (lf 8707908156658962727000) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 8855256897381701435422) (lf 3288670245) (lf 3288670245)) (node (lf 16040681615) (lf 139650862661696) (lf 16040681615) (lf 16040681615)) (node (lf 140203773485231) (lf 8560036922513145774088) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 1080959579020197934) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 7896125290236420390952) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101272265) (lf 1130538755527983112) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365782) (lf 8707601871202370748430) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 99516339626117) (lf 6346391615862070296604) (lf 99516339626117) (lf 99516339626117)) (node (lf 450613) (lf 7084360467899201519662) (lf 450613) (lf 450613)) (node (lf 843877) (lf 1044925280483049499) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 8707836062781040951318) (lf 3383707) (lf 3383707))) (node (node (lf 1843359) (lf 8855355975473992138780) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 9298077846437966217268) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404841) (lf 138004682096720) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391821) (lf 129749620490288) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9592469058911473827845) (lf 963856087936163868) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 1044928033423917192) (lf 8855355976573503766558) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12470512451469747699730) (lf 9298122895628379537484) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 62129722499121) (lf 140746615734280) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11611119757) (lf 1144013269854748707) (lf 11611119757) (lf 11611119757)) (node (lf 11216124826914795126824) (lf 8264925065921484406828) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1728667) (lf 1044920335097200652) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 675621311187435540) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488007) (lf 8264898035527627112476) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 7527136368864564609070) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 972868789379727398) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 90165322580004) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 6346436652957855711262) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679561) (lf 7527136373262611120182) (lf 1679561) (lf 1679561)) (node (lf 16040943819) (lf 1108013062084804712) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 118753162035270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543626759) (lf 10603749406) (lf 1543626759) (lf 1543626759)) (node (lf 90671650296583557193433100) (lf 138549069316126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16443449493) (lf 9372026971011221946454) (lf 16443449493) (lf 16443449493)) (node (lf 16443662547) (lf 6125057699778824273932) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171595) (lf 12886237248) (lf 1171595) (lf 1171595)) (node (lf 7852171301) (lf 100067101294636) (lf 7852171301) (lf 7852171301)) (node (lf 1810589) (lf 140754333843470) (lf 1810589) (lf 1810589)) (node (lf 9445881521099734106302) (lf 972858889278717972) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 172041) (lf 7084333436405832597532) (lf 172041) (lf 172041)) (node (lf 4362575925) (lf 9298122879135705120814) (lf 4362575925) (lf 4362575925)) (node (lf 1941733) (lf 127553751547952) (lf 1941733) (lf 1941733)) (node (lf 3227943) (lf 1098968476817162276) (lf 3227943) (lf 3227943))) (node (node (lf 8412526037914533249156) (lf 7379472335485979164702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852103) (lf 9371909859828724056118) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104396091621) (lf 639585919246123016) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211625) (lf 1071975465952673872) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4899282953) (lf 900814488306475052) (lf 4899282953) (lf 4899282953)) (node (lf 1062952877763625100) (lf 95668786282536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804653068439) (lf 1130493675550572552) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547829) (lf 1062926485121794060) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155209) (lf 14362001475) (lf 1155209) (lf 1155209)) (node (lf 7986405415) (lf 112161729380396) (lf 7986405415) (lf 7986405415)) (node (lf 2089183) (lf 85222218055702) (lf 2089183) (lf 2089183)) (node (lf 1157564758318907584) (lf 747680006213517334) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10478164998020038606860) (lf 7084369465202851627036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 9371765743541136310324) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 127553751547974) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 140748629000230) (lf 3391803) (lf 3391803))) (node (node (lf 6715398561535624495238) (lf 9297942726354516951070) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679563) (lf 8265060184905422045248) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 675614714117668872) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 1153051262549065832) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 774704902311346204) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 7527136360068471586846) (lf 7046766629) (lf 7046766629)) (node (lf 130856783528078) (lf 8855401035659521736776) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 9076545756577952743432) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143932933) (lf 819754099167117364) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260750) (lf 117659019165736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778315) (lf 698140415009931276) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 1153012773601722382) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810733704834072708) (lf 7084261378811794538524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532533) (lf 8855247898978539700270) (lf 532533) (lf 532533)) (node (lf 843843) (lf 1062939682415673380) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 9076861016248450646038) (lf 3293449) (lf 3293449))) (node (node (lf 1843393) (lf 8265105201110486532124) (lf 1843393) (lf 1843393)) (node (lf 12819226783) (lf 9298122882434240004148) (lf 12819226783) (lf 12819226783)) (node (lf 128108474212521) (lf 17181139024) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211601) (lf 1071975465952673840) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122437) (lf 10469531676) (lf 1122437) (lf 1122437)) (node (lf 3154485291) (lf 8265105202209998159902) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 9298167931624653324364) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 8560262102494514708488) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112710479093893) (lf 864791188510081078) (lf 112710479093893) (lf 112710479093893)) (node (lf 7717953587) (lf 6715425585324827770924) (lf 7717953587) (lf 7717953587)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8781325800401094754324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 819742003734659206) (lf 9371702679952213475356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564851) (lf 105564793733166) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 1130533259983028262) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 140748494602276) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414891845003001860) (lf 7379454321087469649950) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576581) (lf 105565330604086) (lf 15369576581) (lf 15369576581)) (node (lf 68726792478797) (lf 1108015261108060268) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375457) (lf 135247849717830) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 783718705078321192) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 6641602578033813061672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1098999269854691476) (lf 131956428636256) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007157) (lf 7969732107153134878732) (lf 2007157) (lf 2007157))) (node (node (lf 1302671) (lf 1144019866924638272) (lf 1302671) (lf 1302671)) (node (lf 134702322573477) (lf 7896071249239915102252) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510338135) (lf 137998641790996) (lf 6510338135) (lf 6510338135)) (node (lf 141304359002353) (lf 8707836061681529323540) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1261056275651919880) (lf 8855220867485170778140) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4094074925) (lf 9298167915131978907694) (lf 4094074925) (lf 4094074925)) (node (lf 1876133) (lf 130852286480432) (lf 1876133) (lf 1876133)) (node (lf 3391789) (lf 8707836070477622345764) (lf 3391789) (lf 3391789))) (node (node (lf 56628003266567) (lf 8855211861385427648542) (lf 56628003266567) (lf 56628003266567)) (node (lf 48933166964745) (lf 9371954895824997842998) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091565) (lf 5534689829625983565832) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162479) (lf 1062977062656868432) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11342520453) (lf 1008900880973791267) (lf 11342520453) (lf 11342520453)) (node (lf 61026184060971) (lf 98967321215016) (lf 61026184060971) (lf 61026184060971)) (node (lf 1108004270019068054) (lf 137997836484616) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975162455) (lf 1153049057351761932) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 9298122878036193493036) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018385) (lf 1130531059885998102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195139) (lf 972859988790083606) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 130852286480454) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 140748629082150) (lf 3375425) (lf 3375425))) (node (node (lf 8486322024707295297670) (lf 7379508364282998194206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663115) (lf 9371864829330008408128) (lf 1663115) (lf 1663115)) (node (lf 110621361578709332567834670) (lf 8707538817509052563464) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3187075)))) (node (node (node (node (lf 729663413244969092) (lf 810733698323603484) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7046766601) (lf 105563719991326) (lf 7046766601) (lf 7046766601)) (node (lf 62127843418185) (lf 123158724870216) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 1044909887320358920) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121270128132100) (lf 918833285130903604) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695688749) (lf 9371954888128416448552) (lf 62125695688749) (lf 62125695688749)) (node (lf 2056413) (lf 1130494775330652172) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 78070694854670) (lf 2089211) (lf 2089211))) (node (node (lf 3691241495) (lf 8264852999531353325596) (lf 3691241495) (lf 3691241495)) (node (lf 499755) (lf 7084369475098456277038) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 1130537657895387172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 747687703466000420) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 9371909845535072895004) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 9298167918430513791028) (lf 1581121) (lf 1581121)) (node (lf 8855486620552901755048) (lf 1130534362850115672) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195219) (lf 1071984262045827120) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11074183301) (lf 810737553727979550) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 16443449555) (lf 138552156323916) (lf 16443449555) (lf 16443449555)) (node (lf 1153054011731837160) (lf 1153040260990173192) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 25840603750411) (lf 1135007169977540662) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308936883) (lf 8855247897879028072492) (lf 16308936883) (lf 16308936883)) (node (lf 8389369933) (lf 1130538755796418572) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 738671707447132180) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963870386419851398) (lf 7084324429206577840156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466539) (lf 7896125293534955274286) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 1130538757541249062) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 1062939679261245476) (lf 3522847) (lf 3522847))) (node (node (lf 125906229469349) (lf 8855193846986918133790) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358017413252) (lf 7896125297933001785398) (lf 125358017413252) (lf 125358017413252)) (node (lf 68726792429645) (lf 140754334679156) (lf 68726792429645) (lf 68726792429645)) (node (lf 3490145) (lf 1071975465952673862) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 918826688061136936) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 7895981175048344272936) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426915254295) (lf 139653010145376) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675403390463279156) (lf 76970511958028) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 11745222795) (lf 1144024264971190339) (lf 11745222795) (lf 11745222795)) (node (lf 846776247694688404) (lf 9298023798844391161900) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6376054815) (lf 1130531059751780372) (lf 6376054815) (lf 6376054815)) (node (lf 141304358904001) (lf 6125057705276382412822) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1302683) (lf 7084360458003596869660) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 138550143057966) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 135250333057072) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 9076861023945032040484) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120685952352403462) (lf 6641611579735509680158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 9372080996614564446262) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307497500845) (lf 666607517010395144) (lf 130307497500845) (lf 130307497500845)) (node (lf 3457393) (lf 1108015258624950352) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1006739467) (lf 810743593928343587) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 9371765736944066543656) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348809) (lf 137997836746760) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 6051207674188580175886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9298167914032467279916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348688) (lf 1130538756467507222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 972859988790263830) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399822) (lf 7896071240443822080028) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 9371810779537410097204) (lf 4228309023) (lf 4228309023)) (node (lf 62129453998121) (lf 138005219033158) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 1153052357631524902) (lf 3522881) (lf 3522881))) (node (node (lf 22542605918217) (lf 8855247890182446678046) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285802504266) (lf 9298122889031309770816) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507192090799) (lf 738665108900970504) (lf 132507192090799) (lf 132507192090799)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p32037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c28a4d1450def15b402c819f075209e403f81db01861d343a981770ff21dd437b878d0792116486c81391d8203cc014800aa28f3c7c0768f2f1d12080c13c8a7b14d2436c1c8833f052145160768e88a147428c3a5514386620a42894c573044a0f9c894514185e219fa89fc2ed03b944d601e9134a27b447c889856aa2770fbc20b456b833e15aa89cc52d003d44de1d482f521fe1f6c889d1130f1544d620583be8813102420284b4a26713a425a51318aca0f1a897c4ef0da942f6287909e83ef42f40fb512d834e07d2895c67f0fd71f8c3fb87eaa25315242d05123803202ea85ec2191e5d15ae2b590bc83ef07dc78f8f392252448c23c512788b20bac09e41f788f23d242b981f70a8a449a894c56d213d449e84c91258c763d4a890c72d0e6d4456120834a9e9b067c2b582f503b907de7a58f3908f207dc7a447db833e15b40ee41f7a24607dc7a885f78ad2427a0fbd1211e3e013489180710e321dd43ed91150ae6069c17f846b03ee1a4c13886bb1e5e3d4c3628f4d0b4e188c2b285f6a2430134891912100e1448e0129118a2431c643ba878d2171447e1d4856908b60f2288ec43108f5446e2858490a2331134760511782460f2288ac1491dc9444e3da8750a223142c7a9510f8aea1b14865910d8a5e186a885c587221342443e6510784f6076a882c7190eea1e341e3447982aa3d1a1e2c3a9078911de23b84a308f1440e2188474a20319342a98534a1e70bd487950ff8ad2118c1e44185830a436238bc7b50e2d0c2602f807c860f0c1c19b8308a1fb151c2d0508b833a422a879c19f21e542960cf82ef0416077485285888187067c13c81db018643ee3a790f98fde1c9287bc00f001a04da87ac00d027143ce2b0805503b90ba60de811505cb0ba419782e4a1e3056c34d84d9070e1afc800817ca1df13a423850ed89de181c3665037873240da875d0eb16fa0d7c55c50eb86aa0d3c1a88ac2827f127c24d83950da104ee09f801502750c5618a90e6a1d30dec26d907aa1cf0c6c5bd45ed87de104a2f4c0f7022d148e2f685230bd1439640087598fc21d62871c55f0b0d43862ab81d0a1bf110c25a50dd8c9a154c33850db87220c0286cc0f70271435e29085230c354036144869b20191f563ba87d4a1ab153c81550d38fee1e0c1e350d18abe15847b541b5833a00ac12681b48d2b044c17146938d2614ac34a461f9f1e3e4430f8f8c8ffb0cac3fe87faa19f069c866c57903ed20461c590428ee7204419587810ee5432e2ba86c50d214326348868f05fe11ca863c4330ca943163c290c38ff21f92860c1a90476007a85fc6c50c35427e026909ea17b0bbc0ee50bb802e14d285cc56d078f0ea41e350b7875201641e450b58fb21fa2859c2bb069542c60d385770a6942be3bf8710a15b139420950ab80e21d0e3a187f90e2542a63e887678fde1d9a853c58503b642963bf87cc8f371ed43cd50a38fee1d8a850d0910f29427e1d483c700e21e0c3fb8710a13b0f7c1e88c7aa13708e41484ce3859a338a84cc3e30b35425e2b7859c8ffb20243b647018ffa1c0484ac7b909f9424e1d483c2a1231fdc3c1508f833a06d2353c6990d4d193e350864ea11b1c7c3a2464f8c9e12d2845c2cd0a7a00b40db50898cda1ad2843c4f307361b4a83dd07b09f9421634f84eb0d161b42841c15b06fe047c0be506386f2418a840c6690cc614d283fc35f0b861aaa83ec4ff20f70e843df87c10ef941e61c786d2a0ef11a483ac7030e711ade26886b6a0e71a7435a86b70c9a153429a46f980161be437b507189fe1b043facfff0f6d1ca63fa8728a0df0e6436a506d8c4e156c2c444518a7a06d2220c44108a212d2835c5470b3941a6161834aa0cf132c206506585760c0a831c3550741418600c81388f4f05743d3505f81ee04f236ac69f0da941760d28043003d416e26584b48faf1fdc3eb5059a0aa1f3a82bc55700860efa82ac7f90e8502360b1808c8f571f643d547a7896a0cd40ba47358f4e1cd2829c1bb003d40fe81f8734a0a317bc14b470f8e6a1c3c3db84fea09f15442f3504d8d3e07dc2bb85790da9412e2bc81f4a093069c0fb504781f604da822c0f7026d410e11c8296a083039c14b503f90121eda81ec1110216007a81dc52f0ce140e681784fea06f1a7c27786190da51c7e3f7871ea06b1b6c61f50338d3a1ada3d0c8090f4140c639687b88eaf1ffc3ab502fa00e1ee23d3c8090ff51e963e087a68e071c0c3d2502d86ca4082367c69f0d9d40ae2d485e48fbb1f74319502984720a4a2d2c5710b35168e2d185210b49201e38488028fbf023c2da90208fbb201c40487dc8e0f1c1c3ef501786ba405a813cfff0ff54096185833f0535408e0d481ab0695408611c826aa03f0fcc25a501d8d3a0dcc2f086b88f8b1a643e2501b8ef21cb63ff872ca03306e41b58264a02f130c2dd86aaa02b0aec809c23906d60d2a808c159098605b2807d0070ef11f1626186a88eff1fdc3a5470b8e161dfa37ac6f50f8a147a806c6c1101a1d7e3f0875e8ebb20243ae500b81ee007a804c43108ad401e3ff87fca00b1ddc801c8090e694006407873d8f821cf27ffc809100d3ff6047826a9ff70dac1334ff987421cc640388090eed1c2638487309fef056425e835302d9140e0ad84db06f605f2280c503092614027fac3f50821) (ReplayFast.packedGroup 6 0x41fe7a8856d04f2080c83cc78d0ea6076a838d0711e66080c79150718416086c78d504d8aee07ca3f8c49b0fe1405e79686311e79202627285ec8fff0bac09d47f99d860f4475f47f787b60f3c79e47f1893a104a3f7c57921911f862b090a483ef15840fb47d98aea437a3e5c3e30ec51f2602c91488f8f069c82647c187aa458a3dfc059226d1ed61d490fe8f6701648a84315873e0c52228c19d08a11ec634c907e8f5f1a7484447ad8a9242620b6c15902d905e60ad817882ff056c0bf46ad8d321ab20d9c19d036506de0ce81b682df05640b7417182b205c20b4c15902d105ae0ac816a82fb056c0be417b82b605ea0efc19f03bd07660cf81d887930ea41e441db833e076a361c69b0d851afe34d86be8d7b1a6c35e47818d32405a354c6990d510f2e1d483ca8d571a6435546c18d361b0239fc7810e7d1cce3c087328e1b1f0438647938f821efa3bac7c10f251bfe3ba86fe8ed31dd43b447198eea1c6237ec7b50df91e2e3da878a8e431ed4390402f8fc200ba3c8c7e10f211c163ff87048df71ffc37d478f8ffe1e3a3b5c8090ed5016e404805a8f3f1f643f847998fde1e62217c7f9085d1c763fc871c85731fdc15c46f38fee1bca28fc7cb0a3d1dc63e4851e8edf1f1c28f44998f6612623b5c7ad09311c363d884988e0b1ebc24c442f8f3e10ba195c77106551bee3b7832a85731dac15c405b8e1a016a017c705005d002e37d800a8de71bcc00546fd8dfa002a37fc6ff001514be29785e4a097014c89847db80b21f6a80ec1a521c1405635090c6836b15040da4f538d3e43b27a8c05921711ade34e86b69e9f085c8454f478d3e41e207fc16101fd19563508654848706a412146cd8d3e1b32368c69f0da11b4e34f86d283e7069c0f941f1834e07c20bac15d02e907460d281d0839f06940e741cb834a072a0e6c1a5039907be0d381ee8b671a8c2d946b58d3a1ad2359c69d0d651ac634e86b08313057c0c446b98d3a1ae23e2c3610f893ce6033904a9e5f13bc8384f1f872a4212772c69f210d3b06268901c8fd3014c02c8e8288f30cfc19c8302806311e479c803100a645121e1c55f0752442c1e14783886211c2392c6490cbd0b66065801e84df0b641a5426984d20cc413741f7840e429a0eec5a90bc500c63f48f4703ee11e439280311e5e081c0ee8ee500be3ce42af87e91e8e0f5407b91270fee1f348b741dd80623ce43f48f4707aa1c940a381dd1d8214ec8b0474b8a9e44d20eec19f0abe0ea487187cd0fee1d2c3c1911703b938061c890148fd31c940e9803108f215f411591771c011c9678f83cd00623ce42af83d51e8e113476081451dca112c7a782d122d60ea47a9850b092211642358f510c92197c39287e89e3f3c7c8889118a2f703b420a51199d823ce488c8f47029a3b9407b917b0f161ed43e98f2f22fa00c2888cf2f02a63d1c8b58031043644448bf516ba2d600c28bfc0311e72157c1d4847921c61f343fb8783079211641f284908fcb1f3c3fc87e50cbd1d4e3ba8752a27f082c89f5127833e0ea43a5878303ba449c1e4517d843645ba8bdc47900c200c41ea855f07520f2488f84591ea20bfc09e517987de10328b4c57522d1429e0cf827b0c4e429a8bbc03707ca0c2233ec5110cf9412e0d382ff209545d68848584a2e712ac23d517187de10428b7d16322c145761d4915ca1bf4434347445388a6437a8b6c19f03b944fe0cf8561227d45ae29d916aa20b157c882516b88963d3a8b4c6c50d1d433603381a705fe43328b3c55f078d45960b98116a2c714ec871516188aa3d3a8afc0df003d457622e83c8a20f067c883515b810a12d28acc5ab096945561d780baa27b1abc2f147d58e321f542c251258faa1c62838c61920dd3d2e26584569e9301041df845308313a2626c90709c033b94226913c88330fbc25a4415882a129420c4763806e01f2392c7d90f120f2a0fad0a3055d00c679c872503ea3c7c7a38f491e5e080c2b68059075200c42b88f5108b615ac3a987750f1a0f2a018c1f51e3e3d1c01883d71c023d242a483cd1e5e080c2b68059033e166c8928e8904f2076c3a587f70ec63d2a892c0311e8e0f5c89247258e4a3ce2894c03300f939560c081388e4b07d48aa8e011e3e3cbc101856d00b2067c8948e8904f2076c3a787ef0e4a031c03f8e54a2534554892c0ed1c013d2e30e8f49224a0abc7a5824b1ca907d689481f51e8d44a60188f4907ae44a470041f59e9215247a4857300620f340fa85a08edb20243b6832a83eb08948aa8e00806300c40fa8f489cab03bc72a515789ca14328a3c64d0d1d07d623c805f1dca07d4030805f07d201cc78f8ee505da451a23cce0122aa11e28a4c45d22911c9e3ba8726a2ab053c88c51538a8a16a431a85e6a2930ea4104856d2292454617687daa27b051476046f780b244f20fbc1531d8107d60a68f4681870d94132403183ee38047a48f39018600c41f48f47029a3b940778e5501da3cbc74486f700fe014c0d3857303ea07cc17f82711ea2453c88f403180fa00cc0188ec11caa051477280ed1e5e3a2489486f79e3e080c37b40c3844a3c7c0618f2ea293444c1e440c383f2030c77280ef22923952061c56d00b20ea417687db0ea603bc07687751caa3a243c6807f018604841e4514f818e43e43c3514d8ae216728a5c4ab094a)) (q (ReplayFast.packedGroup 6 0x3a1c74280f307ce3a32079c3cd01e6081c3fc40f38c6218bc3148e8d1d1e3cd474840c982ce0f9c0b383cd0b1600c40648f1b1e4603cc03f80ef1c9d03ce029855f0c620f1c3c3909121f21e643e680c7084e391c2c0827f07f23c9429b853b1e4e3cac2d48f290c6e44f2064c16707ce059c1e6858b1ea21e343a9878721f215b402980f304f203240ef87ff023e421a079c167079a162c79980f3210e0f347a8878d0ea6014c89f40f39ea21e140cf80530752017c0778f431ca205dc03f90d902723af407986f88fff1ffc064458b8b163c727a4c48118952a562408a948b1700c40b383e7079a162a7a0c4f503311ffe0bb87ff03bd3cd62b785450c6a16722c5cf411e5a162c79e4ee387ca3cea770c39506953aee3f891569cf71cb47fb4e478a7218ac2c04bbb8ed61caa53dc07b02cd1fe63d985888b17343c318877f0b151fa61e3862522e91ece3e690911ea111862d4910082cf00c40b387b308c201843f48e7f14f601f401987f894f73a1c02b81f9044a3a34742855f0c6216243e690910792117473d8e8a8fd311840308ebb08c201843b1803102ce1ecc23087e9009e07e453d8bbb00ee03bc7238491031e30640908a289c8f05347aa86311c8d2eee0a68bba9dbf043407f4bbb9e663cc42af83c721221f342258f35151314ec2c34a7b9e7a405c0fc807701de394c863842714131e643e88588936f19348b447e980c21d8c771805303f24422230c4611d0a26dc7438e8302ce39fc3d980311ea21e1c3cc8a8914f62eec3f4842705d6048c1568a09031a2f8a5ddc3f921092a260fc911088c3059c2308edf029a2eec7904461951200c40b387b3136e11847a887870f3210542b78549210a167c1fc861d084d2a260b38ee30f6611847a48a7a88c307e45448ee1222205342308bbba2363caa544cee31e3a3cb413c804f03f20bb40ec874f21f2031c03f80ef1ca528265048a25023e2eea504c123024228224dbc7b302ce429c73f8e831d1a3a141038e8721922a244db845d031e124474550c9a14e3a0c3d98e8d1d0a00c410386310ac201dc7438f510f0e42443cc87cd2191429e3d981670456429c84350c9884e16141fc9112a14f41c453dca7b20f226de5448121136d29ee544812314f541e62788eeb872606223fbc27903b51ece0b387b31cfe1fdc73dc44d0ff3051473d47b38f6601843fc8ebb844a1d8a3fcc7f702ce00c43fc90788f671fdc0b3911b1dd61ecc22681451d751ece3fb911b0f663cda005c00b018d1ece10187b2a10b00dc414c549077d1ece88d81671dd6013c7a2856d0f661d443c583cb1e6e0484414507f80fe41fa3fcc44d028a1fe283fc27921091fde01887f720fe3a2c1e78e868fef00dc030807d044a1fda83fc03102ce43fc86490a7009e41fc1e78f210ada1ecc41487510f1604841e5507f829a3cea770c0531dbe41fc77051138a6e0efa884cee91dc2157c31883c722121622843cedf00a23b8c7748ee1040e421a888c2ed0fc9442e31c859aa1ff3cc41e78f2ca1f715c48a3400ba1f2002a876c3bf21c3154c22b458b8f9a16262c5850f0b11437e2a79178a1933d241e78f3104063c8285cc4f30311429e77383cf1dc542261f9808c9a1b342c68684b4a0f33ba41e88ee2a04b0e448124167806e059a3f4c7e91d061f947a8856d0f0e1e343cc8753084e0a8c0ef4f499e3a080c7964f4380a63d443c390f9018a032403f82791ca13d0679e8f1d040e3cb2761d00302f93afe1fc84269a270fdc20b4d0f80a209e42b081da8f3710ac3cd87d291b3157c31883c7214210aa414c05104f2076c87d80c88fcb3d44391d1130fb506161888b6882cf017c03e805f0fca059c11280ef030a10542b790a6830b429439180f721b206140af841309620fdc00f85271e911c8e0fc87232112054c230c7e91d163cc48438f20869b014c843427da0f23d420b3c05f0456069c7a18ebf00be00c40fc87e501de105411587f11e8242e486483a902323ccc7468d0f1a263d6c72c8ec300a615a403f8029078e1e1c3c690f9018e031413a827d02ee04e407986ff03462364230817d0e6e1bec1a6816702ea20a2864ce470c62446c79b4e478abe16243e687d121221e641e3842700a60fe472383fd21323a3a7a0cf3d202e394c86384270f321f442258f410a76162a863c3f907fa3cfc84cc54f077d1be601486f89d7f1f940fc805f0456069c7a1841500623afc84c90b985fe433430c8692a133426485c8f5502a63b0a85cc55f0c6216243e69091078e424c0298e8b08b63a4a84ccf3102a63af275fcf3b02a63afa3f2c7e5082a15bc84c90a7892214142f687ad0b2a0efa852c4a30956104a7aec39106051c8e7968e871e3a3afc729819f04f20144014807f018e1c8c87c874f03b2076c1758517027a03cc37c47e580be08ac0d387e51e8703dc0c2841307ee007a3f2d09900621f941e884910a163d723f2d099006208ac0778f3d202e3afc22582e51e820b443f2850b1e891f9629d841503f200c4852860b219a3d0c2ae86490fca160a852c4150aee1fc45cd841d17160fbc2f6840d09de13c42d4813b03c2186a84cc0310fee10543f8856f0a920efc1f780ef081a18d42cd508b9e5a086c79e40a18142007a844c7e91d7a39ec75d90879ea215b413c9078a10b031c87d81da8fef1fdc79d83d11ea9) (ReplayFast.packedGroup 6 0x1aaa8bbc29f2191414605e90508ec31cf43b0475b86620cb419781e105261b1418141718eb61c240b85175846e0a7c12a516f86ea40ca3d8c4bf0f6145b630580d9082d45ae1fb80cf0119458e0f590daa2c31a0c34485c98ba6172429a515d86fa1afa3d2c7a508d145460dc82bd05bd431e1b990c6a27b02ac89e514f8472036430c8399052d45260dc82dea28b15cc2cd513f8be21b0289ec0a3003d44de0dc8228a26b0aec1715133894a1032898c70d100544a63398119060d449e0f38300a237403c355511988ae12ac20647758eea0ffa863c4c9218d445e2bb81f0a2273ffc3605111858210d407f50c78dc6431a885c551039d44261b084c30b6a1aaa883c1b905c143fe2188472a1fb195c17150e580ca007a864c5f10fb9431e2eb9032a153036440847dd8fba1b02853c5bb0f024394128508b870e1afc843d00102fd41fe083816ca02f0cfc1334401892e100221fc43f0969402e33d86be9fe70b2c12b47a58f4a203a3bac77510053fc61328fed847a178a7f4c041213137b608c86730609072e0f0829080ab152c0e540498092015402c80571bd901560248e0900aa37c2024c049009601347774fdf841e0f0a76ec5471db93f16031900a9f4b42ac1e1428f80ca0a3a7bec02721563d6276ec56f0c72167273fc0651cfd03ce0798edc9ebf0b340d94f5b807e155416e81ce81e711340794f598a7a0f0a3eac55f07b2009c29e87d49eab090c1a548d98b62090a2adc53d0ab6189c46c83c281e703cc7f447d58faa01c23f4c55b0fd13b8e1118ee29e9f159c8834e43859e390a7a2c5470b35390e2a181b681e703cc0aa8e429e871594011909e9e7b0aec8234f3587e216ca78bc2bb06093b7676e80f3029e390a755d0af03b536e62b2909e8ec7019c77145858c620f442c2471b8de61c6c04f434d80a241fa079c0f31efa0d342b68fc4869b0d346dc43c38056091c847434d869a0f0c7af85430ec50f0e1e18fed1f4a03cc7be8203069a089c7a18f17060e0bb453e4db987863fb47d280f31efa080c7558f17060e0bb46dc874d20aa3cd47af822714f93cd67d280f31efa080c1a6844b089a3fcc76e82d11e693aae7d280f31efa080c7e2805901da3aac3fb874d20aa3cf27a1c3e9006a089c1844f3d87863fb47d280f31efa080c1a6844b089a45dc7f98edd044e0b447af8f35805a06da6dcc05505da45b21e1c3c31f891d8e2258ff287873cd41a6844b1fe614ec0798f7d0ac23e9410183c30b0d03ce1a683e5069a1d8c1108f5f01e60b3c1668ff3089e3b72079c34d01e6113476e40f3869a1d8c1108f5f1f4a03cc7f6821b08963fcc29e8f4f0e8e415485a87cf1fbe18c42c185150cbd36de2aa81ce8ec701843b140f381e601841a68fa51b7236dc1f482251cf215cc8948f5f21fa3b741078ff305a629da079c34d089603cc1a68f3b889a0b9279ac3d11fbd3a2e74587ce81e7018401a822101e601f275fc2bb07220c12728c2af21521622534c03500f928261b5902087871f343bf8d0f14110d361e18f5f1fd23f147288fed07aa03bc53481f904423df4504834d1f4929a675f83c31ebe00d479a81cf06d629a279ac3c30aae3d7a534cebf20423fa47e28e511fda0f5407983c31ebe00d47d28f251efa29a45044f2580c201f2534c20704f229a2728cfc51fd239441e78fde9ca328241e18f5f044e152c0798fc501de394273cc227006a01847714e519f4a39e403f8e511fe215bc2d04ebf81e63f141e18f5f006a3fa47d280ed1d563f7c02983cf1d7e3fb41138f1d8a96073275fc55f0c620f1c3c387991d7e415a079c0f31f8928260768eaa81e70f347d283e71fda3f7c318855f01da3aac02983c70f161f4c07948d9a0aa1f3c2c243c381da3f7c7d28f1d1e2e083c7558fe911b23f141e7834d1efa28241f383c294133e94107805f006e01f411283c389023fb429e83c291b323640298fc491b323645048f251fd928267f48fa507b618c4504842a9e531f4c2c44f25a10a132c1f780ef08193c8e218913291b33e941e683e71f8a23647f64f1d829a3fa278dc4cb22f11ece3d985849dd315bc8854ee38ae6152c89681f3039e38040e64e938aae073a748c33904d53a3e2ab81cc9d1b13a489d4e8ba0aa06da106c561041a076a13ec56d00b209ec13e428f851e3a1e2bb90489d0b03dc16c90d89cff0a3c8264a7b87260c123cdc05722b9059e0bb819881931e6c0648e7f02ce0534745416787ca059a064c16707ce1e6c0648a7b1e723a4c743816707ca3a2c22d8e851d1a086c54b479b8f360f9c0b3479b82ce0f943cd419f84ba16b40cf4e8387f2178a72cc389074d393e27e87050f711e6e3cd8053019201840b383cd1c9e3d54799807b01de396403f8e511eb215dc0f9912d04e2031c87c8787078a447c22e8f5b05fe3ba2728c053209609fc8a74e4f8f36059c0298031019201841e6855f078e1e1c84890f90f9a10542bb807b01de07cc13880c700fe394431880f29c8f0aec16f4a958af207ca3cdc1670f3611f477147ff88aa0b823fcc2c320291e6e0b383cd00623cf479d9017211616243e88f450f32109c03d80ef0f36394c1fe8f3f0c6e10523cdc589152a1e6a37cc2410a69162e25484b30825160629485e28a6f13c40c441df8b62067e041824281e7086c2c440c981923a0c018816714f6))) (q (q (ReplayFast.packedGroup 6 0x156e0b0816320ba024440987ad043a15f425984a9094212bc6868f7d0ab6012c0238d771a4e330c1198e7e8fab05840b1905d0fa91eb601187ac8fab3264652804d0fa907de02c81f69043084c7ac481398d202440e0834502c20ccc0b1905d04ca31b412382130ab6322c2d488130c6e3242409c54f02c2058c2f38c7d0c622b9443c855d8762007a1e4c0410bd1066e0cd85770aea34f20cdcdbb0af234e20a0c5a9216102460cd8ce10122353c0cd83c90aba06940d38d071a4614f410b85610b0e1f340a08d428abb00dc0b08163003d0f261ed8d46878715742c3419b8122353c0cd83c3043e31d401a82171a0d0f0e0488d4f03360f0c01b8c7507be351a1e1c19b006e02446a7819b102600846a58c7507920f0c03848138a7a010c68343c38e26415401080430786341a1e4c04d1a85066e6a5816102c6066c00f43c3836e11342258cd505a6356a0cdc1a51a0e0ccc1a0844d089633541738d5b05a6229a048c16102c62bb400f83c31a960ccc1a281a504ca32846a381a51a0e00ac0d38d23066605741a0844d19aa112c6ad82e70a860b4c41088690122066c0fe88588337204c0ae8821034e348c0d28d07033607e46a981b718ea1d240768cc10206014437e43c399420694683802b15da44e40e083c903f20f0c1e683e71a8631d402681410e2201c21e1c54507850f266a183c9079e351a1e4ccdb18ea069468381a71a4607f41f3885c8283069c69180590ada0694683816102be1dfc848879b079233ac22c814105d607f43ed4cdb99420694683802b034e348c5769139038207fc0258cdb079a01c438890911ea2350a89cc16102c644e282cc5290bd533860aa8c7495db07042a28043006e01046838c75042a2bb41f18ce107870f0c2cd4d539a8615b41e9909e99c3335463a815f0ab215cc6918d430096050c6758ce108b243dc17587db1a2f1d443c583ca99c305840af813899b715142cf83c38c76358a0e0c1c107862bb402180411942354c683824d19aa0ccc1a2826b096612841a0840d1a8e0ff42258d5b05ce0b4c55d4aed8082335401b8c7502a2352a570c0bd0b151eb610e91c287870f0c0e08037008232240a78ce08787070401b8aed03820f0c57087ac990301fc04f4ae19902092c199834504d612cc250840d18fa0ff41da8ae1079e31e2576c333068a09ac0e08f1d07861eb412584b3094200dc2068c7d0c5e0ff457691c719b62b8463c83d1190a18e46484cdb8a820f8c6428c790426157c2c2905903691eb601b8c6887870f0c65283c3038208643d683d319511eb6010804d00e21c4c82a91c91932150468b908f19310f0e3d691cb0f5a12cc250840d07860704199834504d6359c1258d9107be35ba3d6c4b3094210341e1824b03820ccc1a2826b0f5a336c1e98d91876a2b8266dc04d02c2058c6c5862d043a1f5482e80308f5b01341fe8d8b008618b410e87d500610f0e1258f1d03820084199834504d612cc0ae84a1068246fc0d6819d0a8208441e18741239a10343d683a9009a3e941e98d9100820b9c66d82d312762aec04981030de51eb68e6856f0f5a18e46c051cb87fa359a3d6c7ad094212bc8e551cd842215041e187450e3e092c01091cd013e000c7d283cd0a8e3ba46cb83d31b01473602083fd0896336c0a88d86a397010422b51bf838205840b1905d237d471e021803718d933660a78cd8a38b136c18f51bf829e010466850d38ae607ca851c27b0ace012c15790a303b53c7625984a90821345e68b91bf1965345e123824b1a2d0706199834504d612cc25081c11aa632848e4840d1a0e093443883fd1a8d34d60b08163238d070669a8333068a09ac8e284b3094210340e081f921a632740fd820719323c7465750d382c2058c125887107fa417469581fb006107060b081630382092c43883fd20ba34ac6b3801f006215b402c8527036a0efc3a083cd21a507060b08163195218bc8e48c990492007c29985270a5a14c442a8879077e01ec0e051c982c2058c82e51c7834a007a438c16102c621c400f4d739ae607ec1088c709ae734141028c6c9a6b0ccc1a2826b238a05840b18d35003e069468b81fb1ae615b465981a51a2e091c42a802b0a4e471c1df83cd213e01ec64451c78966128420651c582c2058c0d3801ea387157c84f51c182aa32b28dfc249193146f6090817a8f5f13341b787aea377026c0b741c18b3208b40d2801f038214d22e8c5c70ba214d28dcc6a3236f16bc25a51b58352069c14851b3897a41fa8d8c12b0262007a8d7c4d90d36056425e8704a35b08fc14b51ab8b9e171429a51a98cca19ac29a51a789ae136460051a5a06213fa8d1d03f0a0102de05b8174a34312ac2528474863f05fc12cd03f09f9094e12c831f04a5467e7ff9003070e46040bf85ef017a106a8b9c4e922e6106a8cec43109d2122c87784730ce60464878438d871a0e6c377519b83c20a528ccc0d3082944c634c9130a32f0dd435a516f89aa45ba14cc619052b0a6419c8294a32b03643058296a3171b74304918aa26344c4355519397060c345de5191872207848c7c479052546362a581d0a3170e64369510d899244328c4c1ad04a107c62bc81f081ff10e407f518786d240ca8c2c06503dd460e2f89181870e1384360517f87ee023287ec10121f9443637390328a5714ac886517d897e) (ReplayFast.packedGroup 6 0x114603082250f95109e26583ef1e450f1602f905e8763017464c40478166178a012c3b1004a1ed4438404581de08a2012c1c1008e00941e68460804b1ed46368427004a02446b383c5008a005c0e080470a8a329401180710e221dfc2c580651a4e3d3c6bb85a90c6a15bc2f184510a690f161fc8091008a0094213804718da0704652802300e21c4438a877f0f320f142b7858b00ca018c6938cef1b0215847a68d7c878b322c6bb4025878a008c01287b5192a11348e043c58f6a0f12228c4510b520ccc2508ce10d8a41ca1e2c091008e156c2c5806300ca013463680710e224244213804d0f5a0f14673845d07c634ba2adc047038211862ad8f1c88a312cc25484610c35109e0238c6d0382350c22884270f7e355c3da80910b0a17da3dfc1c1084e350c2288c6d1b71109e011842719411ed625984a90e2703ac20945f78bee357a2c2c56f1ac6158625984a919b21186072841288a30f4c6a3420d81d602420cdc0d90521011e0e0820d008e0f343a54047808e083463681c102c205740b1803d08161d2c05d824504c6344401384511a62069c00f8d6f008a01940338071199233d4389871120aa4244847904b0f6a150c6d38daf03361182228c02700d6012c038871320aa423c2a18dab08960faa023c20d00d607043df80470042009c012840b02ba058c05d826319a21d2c22683ea808f011c2b08d66808f00f463684510e2601c4026804701d6330a228d05500d631b40e084b302ba12a425084af02c6102c3a580bb07d6112c122826308a2343468e804d0abe14ec03891250b091efe63681c102ba058c6a1804d084e01c438990550f7e102c01e80ba8f7f31b40e0824504c61144683442782ba058c213456198da470a213c021004e341c20582630175083663680910b1601942138ccd041a32746938f431a71083663680910b1601942138ccd0f7e083401180251942329465b8c9503ee14ec22a8cba841b1584048804518da01c4388877f041a216413d909f1a8521660488063029233ea3dfc091008a353c6578d311b4e008c42c44278122162c0328ccd084e353c6b78caf1a621e6e01187ac884f162c666809100c6011463684270ea21c5c3c58071004600946528c97192a11342af879b1959109e636858b10d2333465e81c10b5202440318065008a005c19984a119aa157c84f83c700461e1c2a78ca119521efc3cc86310aea33648398e83084d3356636858b197a0704048806300ca349c67790f31afa15d466c8d80997b034404847bf995e325c64e8cbd07b21efa434c0910b16018c66a802310d13356048858b00ca070431b8d8119b6353c66a87ad1a613386254833b068212bc32a86af0da1336e2af83d918da427a66cc5a90d8a18dc30d446188c236aa666cccd07b233561e98d8a999b35bc1ef8d66996740e43554c6d838207e46368c75076221c46598219029233aa659c3b103f231b463a88710122019c10482191a4531d601d8cb298db0ec46668c75041e31b2666c2150432341a0ffcd731a46341c0ff8c74998315cc2ce4cb38aa2098c0e64c9981d202422aec16102c61572644c16102c614c400f4c6b81de0242570c05d0825296e855908e838312cc2548413038203ac65941c198d632245708ccd011e07040318a5a98d72b84666808f18d53246270817e98d701740e04c69807e34d2576c4c306c21aaa572c3d31e85296e0a48cf890e3024457080d318d507d613d81f51e9d1f56125862d055d1f261eb87c88abb149c00f409181220ec625984a9043b03b42094091876231f46b3804d0aba0244654821d15da12cc254841108261f543d68d2b1cfe21c40fc8ae500611f56048821d15da07041e6855a8f5b15b43d6455d82c2058c82e87d487630ec41fc8091043a2bb40e084b3068a058419984a902c641741328c90876305840b1855d076241746364871844639fa436c71d013d167e06c80f0876312cc254841106660d140d682650122070410e8aed0a8a18d42b7915307620ebc114859e8ab715142ad455d8382024410e8aed0a8a15741e683d310da35dc2adc6350ab521b625984a90bde10422aec091043a2bb42ae8ca5043205840b1886d20ba3262436c04d038215140488345066606b4013826500e21c4438a90910f32322c65b863522a60ec47a88c9c8abb31a40488cc104220ccc1a281ad04ca15744368d9110e121b61998345035a099404881c1043a2bb42a2816102c60eec00f81a70a6221b42cc85e514b608440118d271b02012c3578fa50a8635ea52dc21100460134572455d82c2058c42a8a5d0aba296a660c091043a2bb40e084b3068a0ccc25484a1095e47241328d0d0432013401185451e8601c468d87110c6a454c8488cc0991718a42134c6998d21c448488091048e09140e0821d15da151410c8c8b1e86472468d863522a633061d88f511a090ec62b7816102c6069c00f83b10b3532468a984109917091c0b0816320ba342a634c091048e31a40268d0b1a6a00fc66c4c698122008c10c807095db32bc6428d8b1ade01341e9802302c2058c82e8d1104222b9685e8fa490f3088c2ce48698292325a42ec4e12115216603890af1e9d204e81d85e48fab009c0118c988f5b086484f455b8ade166a10ec21d0ab631f41e88c788ab708741ef83d91acd08760488813043a156c65486310fa9)) (q (ReplayFast.packedGroup 6 0xb9246cc297052215dc8964087810e236205bc4d306da02da928c5990c89465e218845709161d2a3aec4390969043e1b6810f232d1cc6398828586a20e820bcd0030eba05e4142811903a60c02927c66d0d2937b6270838720063ffc6f6455585be1554171524d8ce611ea925c3930605449e1c991269aef0aec6bb5249a00634d2128c2e1069606b411a8250a48f0b842a89016a48b08ac11980612091490e34e8426a4831b943d7523fa19e095291ec5b51e3548ee1be83a0a473018c09b5237821a0b8a91ac573209148ce2768188a01f403c1d04289870a17c4144523189e244ea917c68b1e2d48b6384880ea4570e3c36f83a6849f433c1275229842e3d92356c7330d59489e1c18385148d48961c792249eab12c404483f51ea9489636f9124a3ef15bc8fb5223887211ca64ec4df19394866306921885af0cfc16b8266a383470460142dd86d60b741318174a4431b6c3d7521f86262f4a90ec5770c35486e27786d30da218346c852198c2646a290bc36b0cd61774359521589c20e1c15d8303241a4586339811922c1484e2f79180a4230d84808520f8b923e967d28534a2bf0e1c270915f230147861c391e0a41b0aec1804dbb80be36ea7a7c3611e9d17de1b084c30bed439687287148d5b2014356520b9ffe3342904c0e30a6d481e900821b190d481631c8414a4071cdc0be520198ee087c6a851ff80be04da8fec58f0a6947ee692820918ed47e684b859d23ef15c436a51f589d210428f9c2df23e30cfc1324f4d89d23d328f7c5ef082947b62b88690824b137c1c38cd1024a457a8f5d1cf00be04f28f4c5750a561a428f3c6730d8547968c0880f0e7a47628f0c239052240a405e85ef23c232428f1c1c50f95161e1e685869d0f018474351e1a0024602893c12f224d3d7e1cc8f5e89bb137469c4d6f89a635ba8efc3972025352e2e98d4aa1730dac0dc82bb217136ae2678daaa3bb13a41ca868b2385476e1ca9124a3b3138484151d7897e0ff435551d580ce45ca8e9c4d322f1474685284729e9f40443e281011e9d44662659118a0bb13cc1cd905ca39f0af407b82dea39b0cfc17351cb86aa1aa28e3c68b0da9470e30386d4a3830c6c54d51bf8bde1b0a136c36b04da0b7a8dec1b904d13d7e30a860f1ebd3d367a68472a3770fd430685b2a32f06f416f517d8b6a1abc1289077835a0b8282ed07720ba36ba8bbc6af05c944963039124997b13bc89d46b78baa1ada19bc337067e32f2853c609214d458666d915fa00205f26f6ccdb1bda05f289fc1ab1ef944e60f69028a0a346048288c90a267126c899500b8c32402a897c6a3047a0d2a7acc5ef0c8102e605c8f58a24b13bc36942d98cae34ba071c0e305b144360dc85b50cae1f2a883c4c30d5543f6159876c81cb03948af50f382c20af480940e189860d84872816c81b7038406d40b7821e02da872c8070f89433e3ac872ea173044c16f50af80ce07ca855c109021e007a853c4ef22e1422e1888bd2a10b406c1d0507f86f6326480283a08d2b0db434a507986d60cfc16a8264a0ef43343e38065080d417e1ca912ea0bb0a3c3e380670311412e19f8331068a1be281dc33f06620b8206dc0db003d40e65e381211419407615f8654a02f0b84171803f03991dee383877a95d716ec575500b8732039c8214fa587ea16ca7bec2bd003d3d7e1b5901320460afc29a4f5989a605d27a7c65705cd36463448d909e9b12ac2084f4387321a7c34486830df3408c37c834a9e3b181c277839522c21b52116c1b904593a3e15f834a9d1309b41734e838696408c11e85349cab019c3e346518ca214d26ddc05d080d36e604382429b5f13cc1cd86d49b57044c0ba4da78c2a14d26c8c6830a6935f605c8f1a9af7183c79a4d7787260d2a6b9c12509be05f26b7c36b022602e40ba4d638b7245f26afc1bf046509b619f826c9ab716b41a54d578bfa180c29a4a7b857629ea6a9c1b90465353e27484169a970dac0e2823904cd17fe2ff86050a69351e1c291769a870d848534d3d8d363a223f4c3d10fd11d8e11187629a730e1489f43c38a760f0a69ac4df237934c61ac907e9a5f0dac883402d805a3d7a695c0631ca91fde02887f6885f0eb421742b983460ae2693c35d19d5336e2708cda99a30e046684d2389ca44ea68ec4e519411c561b087149a37131c8bc4d1180be4362687c2071a1d33262788cc89a1b010c7474d0b86d24432682c4d5232d33ee1f3908499f3010c80e4cf5870e400c7ff84e119b605f4339811908e933be25c842109fd33ae26091ba99cf04440ba4ce189c21fec40290031ffe1c2c0bf918104fe418a66dc3870d7d33661b084c30e5a401c0b690fd0f8933560f090da99a313748054ccd89c2400c7ff817d05e21afa664c39701ce0622661c4d909f932f615e885899771b7c7a34cb781ae1052657c6f1206d32b608f85029953135c25e84fc994b04cc83c4ca1898e143264ed07702f9326626f812102f9325e26d869b09fe3a243db85ef2006204405e817e992b13f4645c7f50d7d072e1c881ca8fbb0df42f882a50fb921c6279839b0da121a63038ee490b30a4c14b808121c91f2e1b5901705c11efe1b581b9202e441a38ac4c302dd17de0b78733100a1aaa2c2c4890a19158603290ce8ab71c3c0bf4407873642e2201c403080e12d2230c54d0281) (ReplayFast.packedGroup 6 0x3b3a9a4c1a904cd48ee1aa923aa68f26443d889a8a68b1ec44ad534387de4bd42064e6f8492091c737534182923bda99fce1b04123d8299ec1491e094cee2a3854b05c14ce6802828494e729cc97689c485af0dac16b533786de46a435c52f589364bd264ac4d91929383e10d82190406383a99ac36d227e0b8c17081a521553c867908e0d03f6380a790c211040a3c82924c4db238a13f41c3837f0f6e49245e75333a19a11c2998c383261108be0d281a7045d4b961b592e4a6230694988470fa0ae0b920bdc4db0e1e05ea997d27f01754cb63038414a5ff181c97f8414a65702b400f532985760e541804edf857a3b7a49ac4bb097a24d2993c5270a6217aa82cc52120b1096626d825902f54c961bd83a0a64700dc1df53218cde0b8298fc4bb097a12e44c9531d8cce405298dc481090a306298cc10d003d112633382e2887f112421f52378cce48da741c36b1d054c5e5f98add1a4e260a98acbb71ae62ff2989c0d703314c460d38228a61f1cb4693530d87062cba985cfaf1f960f647184f7d86d6096c0e18f7ca56f0e5434192b6a5ff035c27a92ff0dbe06624a3c35306a20d544a3503fa07e05f2984c4db04b205f2770c69f05763b82983c48515193d969838f65043e381a983c2090416387a982c06300ca4832981c4bb097228ca97fc60725fe1052980c4bb23954bfe1b680eb1b554bf625d84b917e94bee8019082a5f3408c7becf7d06954bde13f82791ef13e5e1418f969afb17646be52f5893a1042807c355201e472a979c38306fe2c7a978ce63049a3cc2977c4db06f6156a976c38323894bae26d837b063d3b2670e814f1d914ba677b8e1d02863b22232c4d708c94b9e2408bfca5cb06e48e750519ffe400c11c839120a14b861f780b320cd4b7620b84b50866184280dcd2720360a12946c37d06f6291a675c09b0b7a33aa808c38319312f46033847296a70da41d3481390264a324d0c4cd21021ad230bc1ed0c2e0a52409c813206e06340c98b9d071e0e9c1b2836913424a8c78f8b5525ba31741c192e1134526864d08a4116a60c3c1c1901117a1441e1b0872d200e1c54883808f25754b862618d310e56400c64c8c46a0233c7c72c8c4506d232648909010a5bf34e48138d6299cf064c4d248139026316e9518b9c902739641c4832f06620da41b38365031a316c0cd8813174225944fe8b9f19ce2af2409cc5b25ba204c96f92e115f9204e5aa8c5d15fa16ec11b8813059e350c4d1419b83c2066a971d0270d554b8614f8b5912aa339e6f68ce6a5bf2d5c14f8afea5bb247c4ea92dd1489316e62d89a114822e6c8088ded0e554b7626192810f014a369468a9aa4cf0d9c1d35039a4ce40e296dc4d520e540ae2a2902aa5b3078423c81caa5af18ac7c952d589d61b4a328c65109694b4e19686b4a5a305640ad891e99cf1fec3c040b986e202e205ac4cf06e202d467352cf80ce411a94ac3912529204e7d588131f4d4b361418f68a5534aa45ce4cf589d233d2965c15d084d4b261aa86aaa48b133c79146fb846e0d5c37d51618a4215449224c5987ea179a619d0071ac52bee1c881e1070e138466a916106052bae5758c3715fe16f462c4aeb95f616e45754afb98662bea963c37306954b1607e84b4a3fb16548fe52c38aa2178a960c39509de4ae430686d4a57f17342ee8d90a57b1cb469852bb8b6a09a295cc4ef0a6a364430986d4a5270e2c1b29292a56f0b0c18152b583c20e448f052b383c20e44814443b887619528dac39701ce46d2958d0031ffe4142957c34120294ab61b285d70dca1334819501186b2404462c52ab834a069c1155011820e4042954c3171805471e1ca91c6a2eb13442ea9178a19f1b5c4344ceba2ea433c67552a783c2409292cc1e103960a5419f9258a54b0e440f092a50e7a203c66d91810ce617bc8c752a5870e1384648817d017a0464943c1cb067e33528cdc60b233548f61b09286851b023c91e4087851a021a951c30f17a5204e2a68812a52f154494b52a183d60a4294fc2c106954a76133929b80764a662a581cea52f00d40e75295a0063ffc6f6833f20a14a4e11c87df10161cdc82852918a9609a2947c6210d5505e61c18178a51b0c645ce528b88624a2a3efc36109861cb480387dea0a30e1c828528b8ce611d26b9c37f1ae51f7e38a87df0d554a26396816c9d27010c74952878e5a401c80882d10f894a161c583a6a507151c338528190061c2469846ad89860d8435687149b6f09ac133803b1b6d49fe01d803905bd49f662f867b188d19868ec865da242349a288c6610a2219726d3c60f1b4d49ee1b792470d7149e61b791a924ef0b8c01f82e0a4eb1b6c81b527389c20e1c0be527186de19b4937c4cd0d7132461c38c90a117422c601526d8c1644ea619c5c3186549ae1f78619082d49a62a5854705c9474627491d0a4cf048c08f8a36a4cb17bc05e82948393072417252598d8a49628bfc23f22fd498e0d481a70525458e0f5916300c60a52930c3f51e45497e27586d4a10f46041c384e1210d497616f85550399496e0f28294a22b1a8c88a525985160c0a308c6110c2e14d292bc0f705c5179629485e485e73ffc909869b06fe056c8018fff19220bcc05e876d046a0a5a92ac12f0252007a929c06705210bce1c084e119b60bcc0be4e8f8d423a3a896c0390076)))) (q (q (q (ReplayFast.packedGroup 6 0x3e9627190fe991713646454f97823e0dfc9844f7d898a12248044f55898613e481787c49e7b153c2f186a322b13cd6908912102f93c86698912119313a161558284866f0afc30883369af70d5415585bb22360a126afc3690dca1ada670c5cb1e6932ce2ed86690d71325e36d8f1e8ee71a6c11b87731a712a9e1c28c9494ff09046bd4a7386b246ca21dc0df22fd0b16162843a938b0d1401285b5066609aa49bc027006124d61c38c9690b3498c42c45fd86aa44c22e3c4e1233d0af60318e84851f12ec65941f387022c7a056c21303f63dca043c087037a021c90392ff09ea1bb404380ad0c72354c1b58637269217f4301860b0bde4bfc0c6828f01664c7c0f980d307460af47078935138a29fc49b84fd20ca1edc3dc86731ffe4dd435e8aa6857b18e46a986030c1618dc85791171e2e0af48e883eb136e415c3e542bd8bfa180c15e90bb038a19bc3e542bd8cce11349ae41f3814602ac0c68d5306d607cc70782bd260e44f489f83b3246e14d215ec5ef1aa607cc70780b3263e028c055836b074644f489f8a7f20ca483415e812d0d1d0a3e0c68d5301e202f473f8e0f126a29ca056c087015a06f60578daa815b021c05684f50dca4e1407581bc815b02b497f85c6837b4c4c07840ad882a03ac04381bd0c764d0c1b5826b067e09a482b81bd0b1a021c0e1836b0c764d240568415019e034c00f828f241d0af6832920d0c9a495a147c36b246d06f620a80eb010e033c069836b269e06f404383a30c8216d4012913f06d64d4c97c8f7d2076115416f41bd810e0dac0e18265067e045416f40ad8a8e478a043c2bd0c6e49c415e863925fe13d405682311abe06f4670808701ae13d40cc828f01a617f41b1838901d6024474790b08fdf1fbc23841bda5fe13d40de8ce183261bb2117c37919c106f615e80f1015a18e411981bd1abe08bc97f84f50dda182c0ef836307463c8405d85ed09524da2790c16326d102b627a92ff015a1bb26adc4d9222613f249ac47d07d64c1a056c363057a18e4056893501a6033c9aa4935815a0e8c0c98363057a03c430581df007a455400d81631d1e0ecc6ab40ad8326063415e860b0c724bfc05680bd1cfe383c983893494ff27144e0938d09fa29fc97d87b6815b0af430580f103be0e8c0c683631ab6029405685ed094e12a4274834b25f20aec88b813b00d1356e15e860b01e2077c1d18193031a0d8c301863925fe13d498f938903e6383c98389c509fa1ee43968d5b214a1fc4047936d020205ac4994d5b892213a420984b309620fdc74792f9204644b46ab45c789ea1bb218fc0b11b550af620a80d7057a13d499342bda6a60af42da80250c76105406780d301b206343728363202e4bfc0c983a3063e171c6dc85eb87764be218fd35307d602f498f85eb0462383c983831e8bd741642da802503e641246af82bb1ab617aa2c9c48115e90af620a92f5057a03ac8bc42bd8c820d8c15e85990b1a164c6868fa50ffd0af620a80eb082a034c06c818d06c6405c04883a3057a13a47a684111e7a3d5215ec6e526a60e8c1b1841501a6024432080d9031a405c97f82bd0b1e3c8482b82289e43088c82482bb06960b8416f90fb26f10af698d80bd06c6434c15e8a730a9234341df80411e424ba215ecd2b01ee003c15e925c9ec74bdc7cb8f62a02f13d420a9017248e492406b9326a49318ec6af85b5004a033c06983630dca08bc9a99355092213a421390592491491e98c9017082a033c06992ff09ea491a993c0eb1b560662923c63b0dda0dbc2ea86af248e4d543878115227d4c6680b85b5004a18ec20a80cf01a613d41b186e5263129ce0c98935926a0c7e4e28a7313820e1c18f5319a6a64d449aa849109d2109c7fa93270bd6007c3379269822a1c3a80bd2ff09ea4d343208415019e034c27a90170b1e4c442cc8595092213a4924cff5082214d41f786670e1e0ba498c5017882a03ac320841501a64d0c048935306c60e8c81181930dca036406990d3019e035c05e92ff09ea4d449c99351263e11f400f811524d23e942d090170916195c87d938120ca13f492487b913b21cb480393470f8a349c51953938b1a15c4248906509d204dc88e539186ba05ba896c66f22594e3e9168ff6938b136426d89c4a71b270427e87f5230148561968304926f24dc90a890c927f1ec449f538b8bb24b829c4c013001a02ea9c3cd27158d4e1690285d70c814e0e4b8812512354e0626c84db09ae28fa3ffc7ff05bd4dfe22582e2a6fb201c3d8537b86f632629bcc33908f23c5c9bbc06721b14dd63968715011e0dac135833f19b13ff666c8715067e3ff29b9d3110b414dc625384b1082d11ce2748472a6df40fc27f4fa583563e929b6c4570cde4dae01e83bea6d33a3c6ab5367890a309a7d2c33f057e3e929aec36b26921f2c17181c526b9483e29a823d241d4d96255849d08ad4d8e1b786b89917322c27f5113a2261eda9b0c4d922b94d7e1fb8412a6bb0afc6ab535b80961f829acc4d906fa41f29a4c1a526914d5e26a86b8a6ab0fac226844b076a44fc171520186fa34f27b2cf6524014d4e25384b108214d4600782bd021a49726d5c36d1b554d3e0d281a904c94d3693886ec9dbf10d476f531d857e4c726bbc15f1aed481e2eb92709ecb08649034e0f9c1e3d929a5c35302dd050e7188f050286) (ReplayFast.packedGroup 6 0x15c42b98471060605340a98cf302aa33741e28c7e8097000c04f8d8900ae012c7ad815319b9012e00191130ab201746c9804b1b422a22025c00300ba444c02b8e93058e027c6c48d930a76012c6c787cf2186197c3248d950af235a469681f71a91012e2bb85751ad244b40c08d948007015c02184b1094e000c04e83e500950276889809d0aea4d4a04ec057094e12b4102809d08e22a5a04ec09d26a5064610d8d5c813b0274889805d0aee086c0c88d4c840b027413e821b040909f62bd80570a72155c02e86a1034a2a342b583af04fa0f0c6ab8d3e8af7015c04e85391b3a353480b86310ad62a846cf86371b4515ae2f7917f00050f0e6ba845b01e509f66bc8dbd08b6367a102cd451ac2116c6a641919a8a34948b38d608303192488f90c50cbd0276001809d07ce35441f28d9b1ae2444c2ab805d0d461a840c0856b1a65060610186f704fa36c42ba8da8813b000c02b80430962129c025cae100f9000e0c88c7b032214e402b8d0d048a444c2ab805d0d461a84025857321623d946ba8d711a8a35e46748c75194e41b472880230f9e1f443e9827f0e3a1d9c38b8cc5056201c40a4839f02aa000c6788d851ada0274285818103eb05940cc404b8322015c6868245222608146b88d451a5215bc10c804b03ea35e2102c1910a72444c2ac805d00ae35d463a8ca71a8a34a401186311d56012c3f0827b1afe15d46bc41918d461a842ab856b222606441028c770fd218a4643856f191908160c8853900ba015c10286310c520f0c6da8d3b236631d43cd8c9e8787444c02e80570ade36946998c750f3632c2102c5392226156402b805d1aaa31d46518023040a427484f42058ade15ea0c8c5392226015c0c883c3040a35546a88c750ade328c2bdcd5923f62b92102c05d222606441e185390ab2015c2bd856f0aea36946998c75040a323c84f457b8af608643d9457b8a72155c02b8d0d00ba1a8c35081a5040a09f46da8da90b42415c2ec8a8a8787320c643419180ba0f0c0c88c7718e63234103827c832315f4889857b0a72015c02e869f009a42743d9871100e2008c64f8c7503223552388c711210a1f2264fcca304fa32e23d9c53900ae34dc69d8c7515ca327a1e1c57d0a72444c02b805d0aea1ecc026909d078634dc63a8c8f00e21c5c79443c38afa427402691130aea14e402e91050786013402e8cbf20b144162be805d00ae323c63a87e101e532fe02e9104991f01740118cbe8f67444c2ba805d18e6323c02c87e08a73444c2ac805d0962129c89891e323da321c63b862b0a7231ec208857718e6081c3d951ed80ae34342da8347066a09ac25884a701d2104a8f1cc832225459e10586f6a26316d48b39130997f32c464f935b197d459e8898c8322cd46ce6ac82051a75459e2ab86a1034a355c3205131813e01ac88991672366320c89851b38c5e18846a8856f1ab1459e04f806b0afa18ac898c3eb00ba015c7b28a8aa13b01ac7b2501784363532755c20500963aac82c4da1843635226aec20b1a4933fe25884a719fd34fe351869d258533fe73f8412990715bc9a94a698c724d4a2d0caa10b1a14d22b5d0b126a5064613e8db480bb0f3482b805d0322015c01f854b039a02cc0c88057079a29a42d1405d83220f3402b83350686168c534929b05c606441e680570a9616842b785710ae6017419e834308960c0c2b58cff18fe0f3c6414cff87a60f5c6c44a6980ae3434258849f0bb210320c8ca6900ba321c0c88d7094d301743f3d09d18fe0f646b4405d8fce017425384b108251f9e1e6805714d1027e02b83351d260d0c67e40078cbe1f8c3f386f50e3e001c04f405780ae1a8c25886a1094e155c858841099fb11349bf4ce98c6218946ac4cd788d6335a34bc6a10d3e15e417f869699af1a8434f85790d1d1fa63188c7e878733a4889804b1a8a0f0c66b8d5c878714ec1e18d610aea35643f48d4899af11542258cd702a23532674c04b0f9a42448b38d448f931c44848901708b21a4a0c8c3d31b19015e02b821d0461015e3e48057066a129c19e8343095a444c2c785710b2215bc1818ce9032211c48d983a719db2ef41888be88323064434f8bbd184e306433d8dc083231a7434f86e90dd6064409d4ce986860cf41818ce90ad715ac6bf4ce987ae0f4c6cc91b31b111f263e4821d190e444c6398c77068e0cf41a185710ade0c0c6478293226232325e7c46b0d1d1f2610e857d0461015e1a1833d060208740fc84a7095a08c48cf91130ab2163c2b7847b00ae323c69f8cff1afe1f246d091b31b81015e024833d06860c0402b856b868e0cf41498d451a5244c46bc4057868e0cf4149869f00ae33a469d82f108c62c9c5e785f11791015e2b582ef0ea21e2c02b8cfd164e09ec67651b38d3a1a7c28586e8a33f1a8434f91eca2ff03b49b851598622301a8aacb0316b60a74603513185de09ec593421d8962129c10e512d9a5a01646b451138d461a840d285570a69423e124908e9caf092472b505b8aa63df21e5c4210b720a3a02bc05708c60f2a7efc5f11a793d7e1bd84db20f91d2634f8f5e8e430fbc82d45158a2a1fda0fac62903e9143e01582471902444c390850f0e923f7a889c7f719021c7c3a750b783fa3da2842c2eb0efe1f6a82cc04b040a01c280bc56d216d40268428ff68feb136c27f87f519b5)) (q (ReplayFast.packedGroup 6 0x1b4a130c6130c1a14d212dc25b04c20d2a1e4c4c50a1a128c1e484568ca715c4329853485db0bc41768f668f4f3be41778eec8e9b4294877474b8cda465c93847478aea40cc2d490728e8b0d54156932489f7138427d47258e561fec38fc71515da023c2da8d1a89f70e1c8018fff19221b0405e85ef1a450cf62718782843b136c81f84fa839f13bc1fa860d082d064601a81ce8057064438f802b01da1f9a0c8c71f043a00ac2be8003068e0cf4115829103221fbc2be8a6904f21fda0c8c02b043a0644537471f843a00ac2be8003045600ac10e819115191a5e25d84d91ca10876015857d000608741198cff26a512b654a830503dd127e07b9164859f200c3848a72836f06dc1678abb0b722afa167c5c30b762e2a0dbcb8f158616f45d2402b805608740db4267a62247f20dbc1b70a92000c35186a1059e14d42b982670452168a133c58f04cd0b3e29693728367000c0d98d1f05a2334a0d9c2cf19c500b600186971a12328c1268d54805706dc001833506861d343a5822b14ae00ac16f80ef19be000c68a8d51041e0d1c2588335094e127c34e869f095a32c413287a7048e00b45618ac512761d1c0a98145098642d46cd8cf70a16335c55e8db109b213f43dc90070f8a150c392402b94ae1d340018d151aa2083c0018d1501da03bc6658cb11b1a012c01582471b4a06cc3a2871f19020fe47f4474b800634546a8820f066a0d0c52b87ff0e95295e0018d15059e0b346d6845519bd1d360018d151aa2083c19a83430466324c1708dad059e1d2e6a880031a2a1d3452b8249048e1d2a649c0030d420cd434e834308aa154c16f86708e9732c43a58da4979f063c5144a699aa235241e88d448fef331c1e88cc48fdf34cc69483d11a591a5e00187ef0d2e34623f7c249048e32d23a6c003068e0cd4132874b1b251a5e1258c9a84cf29a42d141b78d2e36cc0db82671926000c6908d850a7a085401383d921c62ef41878e8a8d2f099c649869702aa368a34bc1b70d2e467c6e046979b3206dc00186a30d420cd41a18db505c22dac45382ef0fee35020dbcd85036e069c35186a1199e000c690853d04ce324c1ec8215004e438c0aa814f0f9e368c67290551c86113c6df41b785d6000c690826719260854013833d0d3e0d0c6a08303060236143ed874d20aa390c0aa8dbf1b461a5c23581b721f614f46d9426784ce1fbc6cc8d6508a21a8419e869f06860c0c1808571179d36d600186a1066a1a741a18db49b33000c69086a10d3a0b1c16792831b7d35963f78267000634846b2820f066a1a8434e83431b3236d66da92829b33467c6e08003066a0d0c1708a77044a35041778b6a8fdf099c3f786978006348416782cd0d2e36fa3f7c267089636cc6c28003066a0d0c1708b8307a2366234bc44f19c9099e1338d410d42129c34f84ad0fde368c6c28f5120a61a5c6e0845b1831414e6d1814d1a053d460d386a30d420f54667cdb30fef15cc2a4853484cf35946d182670ea21e2c6c28f51079e3662133c0031a42083c6c2856d0fee03b4667408184d6099c0409052a23f08e40e583910696335401280630b6a47241335113872208e415d8e0121e6058c4e2927f003e4c149505105871e497a129c33f06620b7a0d7c1af04a502a6052932a814302a405050f594ee0c5c54350c58aa2050284ec00f21e9426e0808ff6a11f08e4820508d857637b2842d2070ddd39ee73d87b8a0830e5c820507186aa43a2836d2eb21d209fc6ad505989e63aca80bc3871fbf326424091a29f330e2478b4f8f89b234e27c2c3851fbd35d61c78d749d3b3a749668fa89f070e2c8144f65815e0992794c11f0fa13ace36d8f469d570e1c64c4e1f9e66085470f4e75a0e2083c0fe92288ee70e143b94937926e427a72fc0d90829396e12682471f1d394638086aa9b270d1c6c94dbd82b20caa6dac44f05bd36a61b18e589b43092472d4d9f870234f263bcc7714e5367697191809b2b0dec7424d938006099a6c7c3871ab535fe8d28d269af30d74125816e99d70d746754d7586d21b6c1d34d71829e3aca6b6c3551ac533ce25e8cf29ad30a9477d4d6186c60e9a6aec4bd06a63d7a619cc330ef135661cf81989a9b1204090930899730e6465c4d43854e0a1269fd2ff224934ee98787b89a6f1b5c8ed4d25866248aa679c4fb19e340c453943c589de0f12674c3730bae1aca66ec6db102532fe37285d7230d32e63048296994f08dc14f8d42993f134c0588174991f0dd40ba4c8d86c644d2643c36f05c5320e15d8389060131de818850098eb0e146ad4ae586fa32520e7c227039d2b8626484e70db214320fbc1f71f052a2e7c28f2d049a397a544c38b213515062a0908e94b70e5492c485b81de09a2403c2471ce91fa61b1922a8fc3036496c47d189b60dfc9b747c98372473480c45398a7248423d9c2bb06d645223cdd37d1a4d168680385a115d91c7615290628e2f130c3ba8aec8e230d8c37bc2bb19b1176605e8d348b4316d49ba457b82a648422b5c3610ab31cb480391d70e2914e64038aec878b181c20843c38cae09f608080e0840b023c2fb41f79f32118c77b41818b5216b414b409f8a4214a42f3409d809a009c52d405da622216a02bc35f0b7612ec355404b848e00ac1fe81b5211a3202001c003013e362488984a7067a0d0c256804b1b1a) (ReplayFast.packedGroup 6 0x3a402e85d704e6186c1d1889101d609de3da8ead04f23dfa02ec3650352069413280af00b903a60d481ab0d3e0e3c1a5405d920606a40d2836504ca023c9a485b50bee20d2023c855035206940238ffb1a42233a023c01710aa06a40d2805d008e0cb413280e901de09dc15282a12622218a13bc88f055a4c4442b40e983520694132808f0b6a175c0d481a510d620d42fb8902808f16d401281a9035609cc074804684e71a749634047808e0dac69040e98b6a06a40d285d710d620d438980e9112a22342fb8aed011e200c132870906d6206c45340e98bae06940d4886b12060de441a835302b216d40d381a50d322bb43fd88030e12338490888a705920b343b6827304ee3cac31b8f2680bb16d400b885501d2023c02e88d30bee02bc412405d910a175c46582a301de0172074c5b510aa06a40d2826506e60dc41b588d3104a20fc44c4017802e21540d381a9034a233c1b28d331511005e42a8d19034a06a48da839f034e005c00e81ab25564c4403d802b116a225c0e58cdf21b603a41d88139086209a4237840319f522d60d5836b223e22d2699c0eb04c921ae1b88f6490ab1cc442a801b063621aa177cc9104fe4602023c5310a4e06a40d28265008e4d22079c2ef01e534b62eb93489a5313648d24d2386a64022441c1a71ed23bec7d68e9d05ea220a32dc353098205b232cc5f122bd147e32d86590a3d348618b88a69a3f1cb43dc8c9a8e271c4c3988d1986362192389c7130a4e004400e85331a32240c67088349a37195c4554d198ce2045c7be4ce186d63462389cce1031e007400b8139073e346c38988969a37007400b8139034e4ca445a4d198356069468ac2e107860b7a67fc18f0271338629685330d1e22d40d38ce1060d338e2738ce299ef16d49704ce589ce462a0b3c39f02cd338e36e8ca099af136c841484d82be2132483cc9124ca460247cc4fb0eed236e06b8ca48b0b138c2c248bb897613f2455c1011ef90a0e141827f1ec121ee26c86c0903729cc40d484d8d3e0e6c81147318e624c4403d88da8e63006c43d931101da03bc95581a7035206ac39888cf109a063c0c1829111560c0c45a48ab8a5a149c1e6859b034e0694448829d10a223e42428f311cc63a6c1268f630c6a3e52428c46b0921213608c9311002e03b40d381a9003a06ac09c8137039622ac18186730d16214442688bb120d22ae1ca884d11560a7444848ab920e0ddc45548bb89c249cc39e880f237e1052398c7311176233a647c4d5191d22ee0d3830711691cc698880ed034e06a40d586731176072c18087130d160ddc1c988cf120e213439888909177233c45ac311117522ae99c92728e630a743988cda912f335c44b831711691ff626d87a786be0f2a176c2ed0f4d006e0d2801b065a1ff40d582df02020b8432b88ab0226240c07088349137149c98892ab0a5a226a455c7fd034a006c19681ab0cda0b82451c1a7034a42dc79b489b80f6166a3fec01b071222ec18788a68f6b17bc74e827f04f63a5a380c2370ff907fe21e84088367123c8ab401b803607fc00e80110326045c29385330d3a19c40d988a683ff006c19a81ab034a1ffa00dc1ff0f6a004400d8017035206ac1b4834b012202ec6af84a1004a16d435c852d0e020ebc7a24701835206ac0ff83690696005c04881a501de08cc10b886483ff07fc43d43678d82188427f41ff83fe0d9c0d48017035631ac1a54367874a07fc1b380ef034a1c046d08e650e030694126824b1e6d07fe0ff931110ca0d8c38041ff874e06a40d583a5069606940d381ff19c50d9e012902306c60d9c380c319114d0d9e671886506ce0d8c41a89030e0220fe261928115d91c06455807b031a065c261889b107e228c24284db0e022bb2671c1a7034a08a44324ce1834e005c00e81ab0272492c09e4cdf834e06ac7ae471f8e5a401c38f485186f60df44284cd7861e0c4444c47b582ba1a741ba90228e2714b40d3853303560c0418383950d1d16ce3bb84931d8512ce3458f2e894b0cb4180449d8b8a1274369849b094a40cc19885b2893b0cb419c9033093a16ca253c6870fed0cde30486d485ab0784832403b807612a425987131389087e10f8df3029e3ac210fc1450292377a06fc29702820a4201dc0df043e0e2c1b183a700760b54131917685ab49c401dc0df0716129c8098363204608e416a8ffb038a00ec19b42d581be02cc10f80df04c60b942a682d50716178c075818085ab037c1c5823906c63a3c25390231a9617fc075881081bf129c700838b202608e41b1901904ca070c16a913f01be236216ac363047209941c584a71412154474790230c2220440328f82843f08e425383630716087c83c89c50695087e1c58239043e3fec1b184a705aa1ed41a5421f8072129c1c590f3047221641b185b50b520094747854f01d6335a10bccdf1c3e085c10f8dfe99bf083c10d82191c09129e1b1838b074e065c2534cd7a1620a42253c4b1094e1a7434f916d0dd1334e27485ec999f0de414e901a999709046704cc78b863202662d1d1082a04642f7915e996b120427e4cb18e8e1b4200ac019002a4cd2651c6870d0214d264dc4811951324e30c841499030d5488d83a094d308e45344a958472410c534c291204243141324a57a006140a3fbc4eb0d991fbe26491568fcf139c26486d10e8e))) (q (q (ReplayFast.packedGroup 6 0xd5434c83ad07560a94422871c90cf0dec6bd81b30bfa16e44374845a01e1ddc3bc86570ed61cb426f816d115623822fec37b1af6056c1d683ab0bfa320427082a5108a219c474886f9116453c43948678756107c38b48459112237c8a7886e90870eac4218845102a107c72841b3836610e60c7884e876f11cc7a691d1086e10e42e883b701c5020e18d8311062e219c42788371152020c45e46e19b4e1e8c23341b38dc2123c57081b28dcf046487f41b392121b840d986e711a239e447281b30dc21b8c761c4fb0eee23fc6ca887d1d67178497041b38dc213240d94ead9932238273cc48f1cf23a6e47784e1070e1a6c0908e97032a130441b4e9782b60eb41d584990e7e05f2370c6e1120539e62708387198b331405e817f10ba1cf4339880f242622c68a591f48dc3241437088b11a83138448448b18dc222c473c48d791d223846a0915c91631a640ad83ad0756130c1b0876b0e0a1cac3fd8737242234c435490830cae22c40a288c1a4e605f41bd88d6916304040a292731162323446046e18d32056c1d683ab1cf2130c370837b1d2e1dac382872b0e6e48440a2817c9d2f123c26f831111de22f4745c4310d1643ba370c6e111a139e60ca88369cdf43844534e658b6a40b2731c37b0a36145c405873719b645040be4e1f89c2387a6b5c3a9107620bc34f84311ad611c425a83b307ea229a730c4c3097e20b272dc5b915d939462dc87169c8701ec6a94e1f8d320eb41d584990e1a17f4385880f2476188c3604dfd817a33126edc3ad075204842334dc186c642ca6dfc4ef238536d6333804481b7036c0c440839b56044c15d836d021e0b7c0018d77010636d43988ede9b6b0aec0879127003d36ce1c881e105260cfc57d4315862a43d26d8d0031ffe0bba6aec2a51ab9321e15d8c869b5b175c36b916e9b4f0eac1d687049b4b0d841474da3861e0c445bd4d9189921ae2658ce6f19613616266881a9aaf109c67d4d1f8c0e175c32143b1871e0da426883b0841338841048f689a33054c6ed4ca3840638221b3c77d0f261ddc7ff837d09b212ec1b38d48952b0e6481449a181aa0a522c1c5b91b090766272917080a309e402881d88a7b088468f42138a7a084c2c1401180222a52467c0111a310ec600883b08fcf00443f3481b8022206a412c011104903a600880e884c3004413048a78022328a3a3c0110e8d0176008805c91470044889408180220202050c011014102a600880a8913700447e2489180222242447c011266d19460088650910700444d04865802242aa42dc01125b5215600892dc909b004495f473180224952389c011111d1a4600892c08c23004430846718022369a2ffc011243117460088d568b930044904453580222152072c01101c9038e00880e281b7004406d453380223642298c0111e3914b600885c88a4f00442ff42d3802246c215ec011235506ae00885d0835300448d441a7802240f20d2c0112279061e00882bc8307004488040c380224202023c01120e501160088534803f004400f401b84b6073200bc5b51eb100462968527034e00440d28e7503f2005c2ce863b002206a40d2831b0632233c4538ffb0035005e00881a7034a005c101820f1e550076101820f1bf9005e4518011808a226c389801710ca1cc4298852d035214cc0d5819902be46d41698011008e0dcc139884d0726060c0c3861b0d22220a008c01705a600447658da3034a3cdc29385330ce2030c45340118022226c00e8da3022d0b4e389889b03320b4c0af871310ca1cc40d481ab008e0e3413942d38e261bc44328731034e069411582290c76216a061c2d31f55011643281a7034a0114061489b90ca1cc40d481a510d51c4e43287310e26011c44d4713832e1c4c4674da390ca06a43989019034e0694022401790ca1cc412280169b430e148064d9ba5fe21a2061c1a9034a030c00d4713832a1c4a254c4b90fa10a2611b828886770cec25486d29b3302c48e94d9389ea1bc26c2c4bf19013596262848f0a1932f63038cbc9a8b3ffc80184e11a8a05f26aac36b1dc1354608c924c9a9312ec6404d45a252336a23ac431091211d26a0c4e3251534ce1cb82728d9b445c0f886cc85f70bec17b834a8017013c03f800a81ff0b0407f472188661c82696c65721c934861ba93569a3f00d479245b386f63a142d98d7a9a33058489e89c49a13347c5394ce18e56337e0a2816c952b0e4411c829103d61a741b98a95227a058494f4a9586e61a741c88239138a41a454a4cb386a641ea658ce5b1cc1096e001825a8e9713343a54c6f82be477a0cdc39103351d8e00187629513000c7714585898a1612481c4c50365127636b849c8ca706ac32948d38c6a40aa19ec48906790cde1cc8336802b003c00a48cb8712419224fc039093d22d62688cb2868f0ce41a34899800639e20c8c54b03210cd619a8d92912f000c637489580063422448cd57241d223e1ca92b8911b15148b04885802249e2431c2bf246d215e1c4926690ab0e5490d4347868e412a41ac58b084d20962758ca30da1206e27587e786d20e3c1d846b785861952237c431091611ca1d8c6db19623aca166c69d25950b26274926c85431b5c35b40e99e5e18646658d9080bb1b643f3404786e634b200bc8550a6214b40d381a90356069400b804706ca4d2413285b5004a) (ReplayFast.packedGroup 6 0xeac8d787b90d360564727847d1016326c4778321102a001425e83ad07561a6c0ac84d91c9e20ac399831d02a605b2168c80b0641001e1688d79000d20de0a98ff690670da4441482f899a030c358482b800a205425e8159075a0eac34d84d9093120762188cf490371a7442f4817800a05641d683ab10e51fce36b92d3224916ae21b901c86771a7c369833b065a011c25a85ab20651ea61b98687114e06a42ee81c51d1112762fd849c8eeb035c20347278d160cda38cc2a519011b4627786d0800b001440a46e19ffe0c822e4c371015e05d20c4c4ed05a60622002c005106d140e8d08d4e86431b0435f85ef0ce622c2041c6c50e8d00160028083064e0c8424288dd233a205a193c48111dd0c862678481120a2424477874b103622a418b88d081d30e6c2e44083800a205c25d869902b6136c6d38737103a0534281400581d21b843d48815000a064c04142cd886220ba041c69b09761f9c45584bb075a0eac34d84d91c9e0c8427e87b9200e1aa41938c950a36145c2898317062244ac32f40058f52205437080e9000a23c41ba882b108e020c4708193193e231c08983171141049e32b8c8c81071a6c25c87e6800b00140c986e0800b24143d488150dc203a40418833059a13641d58005024e12e427c87b90f1e0ffc2da84551a4100160808005024f1d2c18b889e80130574791919907ee069a002c4b9083a136434d87750a36002400280010a2e13f457287bb06220c6c394867f0fe61c643938071024e055a419c7a9102a1a6c37088391066230a41cc69d25961b82041c6e106ea1ea440a869b010620cc64f88c281071b8434e815d084e205404184b911c9020e3d488150d361f9c041483389721f9c4554831884e0ebc01547a98f522052417c48b21dd209e345847a8e97044c3a58c8e8f531b843d48827120a2424370881709aa0574275869d0862206c4688311117a1a2c417811908f520be1bd93090972109c472482d8916452a415c18b0dc1209e07488ee9047135444347a9902a1ea440b481d8326234240bc18b109d1b4636886d50c0e1bc240ac1b311f51f9e1d683ab02b6136c72746e1836620c437084bb10721a7425c882d01d2217c417476b81b220d2370c1b310621f9c26c869b075a0eac3b586e1031a209a3b5c1b310621f9c26c88410ed62052370c6e110291f9e074882f036620c41d683a9075620ec2758849102a056c26d8817104e1f9c40e88390db6360c727481d907603a441784eb102e209c3f381b31062212440a84db10451f9e0d98831096e12ec3f38838902f06cc418883b10922054074882f102e20cc3d488390dae4494303832d093a129c44147a989b61ea240bc83b109220541bd81b31062136c41585010f6e1f0c801870b02fe02f44248815036620c46ca881706f6136c34f80e9105e453c40e82a507420c8c3ba84b9106a20b2415c83b10922054074882f09d606cc4188421084620b44158cd3017a4bac25b848b1ad521260c688270ed703a441780d7194a1daa420c69b0ee9208e34c87748f53056c1d583ad0d3212ec38287b911751dd61d683ab0dc3056c72740e981d2048437081230232208a370c18b01d2064c0908083108103a642486e101d21dd40c5819310811dd642480e901051b8607488690106209a1d8c4cd0fcd03a61d483ad09ae119c3d4873f02b61dd40be8d7324e60ca437084b9097603a441d8827105a20e427783b081d305f41c180e903262302074c19301d1221e27787e681d3235445b888711860dd445a80e8909306cc41881b3109206cc3ba8193119121260c588489157062c4204823902a208c445c4f101ae3baa444c6d9206d06ce0cb81b311a121f61f8804490e748442618bba90d3063440a46e1875a0ea43704843a3ee166a3f5d0070e5a484468d87c48e4b1b8c3d7447589c611d22fec4fb0e4910e647c8d94836710e40d988dd11ca17f4484869f0fd6063c5708ce3109e241447f819506f6210c41b84c31af621a443e45fd8bfa1fae0d988dd031e142c4278585108517f621c88e5036623740c7884f032a20dc42187eb09c624142fe8ec290df19b4760484391de210c3ba4869884e02cc4e248678056217e213883501a608323f5c4e109861faa2fec8e5120a1b8c65044398bfa23fc42f84390dba139c30392f50a19217e2fe88ff10be131421c86e322ad1fae1aa83ab075a1a6c0ad870d10061aa41be87050e6e146c2898c99062e398c3f5865e90bf063c484890510be1384427485f897e213c34d83ad0756056c3868705101e1cdc429d1811922212e2f78845817a1052421c48311dd10e62448439108623d423e8775031e214a421c48908fa23bc3ba88430a1621a442748438bfa11f424488eb031e1dd442544398872122474d45fd887217f423e84890eea23ba2fec43902ee0fe40ca85fc8eeb137c6ed907526f51dae18888228bfb17f43ba8837120a2b846a0876b0d3624223b5c4c106a60dec0ad83ad07561dac6708e968eeb17f4473882d06a61dd42708ae111d11dd61bd877507421ddc8018fff06f605f408c8ae111ae11647564775854a222c15682ab10be21cc1b9877511d24ad418888b88eeb0e6402e45fd8366210c730835503660eac2fe882b105a358c2dc841f0ee917f61bd815b036617f42dc88451c3e23a2422c86706f606cc2fe85b902b6)) (q (ReplayFast.packedGroup 6 0x3d82744c4eb238d39fe1f58e798a92425a731c5712295387e2c58e4f1c3d394631d858f1ca209aa730c05f21fd39562758e55121708c48fb890a9ca30cfc11e83050d0a011246bc4e9238e1a2c46b82609c9f13a43f88415214a11ec2ff868d1a29387e2748415214a443c23d40ff825a03fa6d3c4e9082a104c8a583f51b4d387644685a90bc61b6c30d490b8462242c1144dfd846208a42a58ee89bb72f6c7cb8a4e9b4f15d485f4da3a1ba115a6c1c477086e432a5e8c4eb17a21f1a6b5d29d04d5346e99f82191a3535062a68d329a333b240aa8d188b0314842c04d3b9c3a05346f7461f9a76187a0c0c38b04720d948168ce10302178a69dcd391fae189c7ee4d398c4618b47ec4d339fe209a20f8c1b9207640620f7d185222e07bc0f891d49a37080c7054d15a372186a67ac56f0829338e1018e1899c309ac2a8826499bf12ec25c8b4485f704b486082fa999b3b94438868104c11d2627585cd0bba1d24453906e997b021c01b80dc995348b49b04ca18ae20faa640c8a70fed306e34583068e4f13ac3934bbb820e277a485c54b0b35165611c8d32876f165432040dd89d20edc16980dd26bd242601b9098920b0dcc26684e9238e183430980c30d721fe445b475d82c21d72003d1f5000e0faa040c33f010124061358269007e430247fc063208923ee30392f48ab7136c2ad4827a14a11ea2ffc4eb104d16ae26a83710bfe184c69088b7010616aa447c4eb22e6106c340868707ea22dc44748f98e922162477c8ef1b462eda477cda311dd23d609a812d003d23c60dc8ffa91df0c5c5b548eb86222f6a474c311164d0c2e73f830a91cf0df466687b690bb37f442e430b85760c2a472c68d0d0a42ea0f9c38503e5238609882d32182023206dc39701b5237e188831716dd237685288dc8cab10dc32a48dd88e611ec23e867315c9235e21b90ee91ab0c5c5d548d1858209ca464c48b0641231e18b8a009187341469085d70ddd230688b81f1220922fe13282690a8a3fb245eca73172922ee1fa80c291730b0400f48b78bba173402248b1897241f2297c5250a5d1dc64cc805712851bf637e8770915b12ec27f902f0f6122ae3968ffc915316e42dd8ae891430c5c5ca489f8a7e1dbe32f90b50edd1c86350906880171a8439040018002002a28fc0010a3d1bfe00086fe8de70004379477180021dc23b7c0010edd1bd600086f48dfb000437e489386222f2a421cfcb1f9a1514421487386222c8a09ed0f31c0204f2434caf50f3630b2427c3af09224d92424c35b0795211e5c98a73133120ee25e899c907302f465e46a7a042099453482c304b505ce81d82530cae05cc95d86a690570ebc60d4817823219cc7cc8b12902b4a543db44938926125c93885b507fd1f9e1b581b9057634523d0c3c305c11cfe1be82a51ff234e200bc4bb0d2e005c6ad4367854a0d9c38e471b854a0de483e470d99d2175c90b86650ba222442c6863c8da70d846d293590d63188c900451d809e02fc28dc72d200e146205ccec108aa02e228cc00106c2130c908816f1ac603d4014871a8a2f1c54146c28d15d9144e15d8afa89331754938446589861cac3fd8d7915d90eb61b3923a875719cc7cc43a99a7633ba194c3391bd90c9e39b880b19b649cc0d9c67302323e62002c3892119000624c8815064e21240d98001000a205425e8159075a0ea41d588d1093223bc26b8ca91c9e0ca43db86990f42241423290cf0ce623fc79782a51125126600088d109320c4445e449991b606ca194c00506a6205425e8159075a0eac727832920f50cee39587b70ff61c548eb84fe86470e5434586d0836700140d98001800206344274001800a205425e84db06460cec00087e709fa1a6419487b70f724c24801872d023220ec46a81211a62420c47888ad117e0f163458f98800f152413040018646000434c890480030c8c002815907560eb440a84bd09b61c3440180070002195c3e28904800f205426d83230202205c4824001800a205425e84db07560eb40ac84990e7e0c8c000835306b20d8446a88ad191a420c45f4001800200140ac83ab075a205425e84db0e1a200c2da8aed06462412000c005102a12f426d83ab075a056424c873302de023c23e93651b4e1ee4386880306760c8c833800115da239c67783c5120100060028815097a136c1d583ad02b21264399816f1b4e1ee427f832307fa239c00088c3000e0dfc45c8c8d14e6227a003c005102a12f426d83ab075a056424c873302da051c74b4001800a05641d583ad102a12f426d870d10061f146d387b909fe1264399816f07fa05b4385851d0a36000428b85130a32001c992433b8646205426d882b000a12f40ac83ad0756242c34c8361102e12643868da70fce040439988030f7211f40b787c50d5613fc04791d70cae16d488c88e88647205426d8005097a0cec3f384fd06520c8c3dc93090e5a337a19dc8390862133423e8847109213ac358854f0da621a43fb84a7067521a63a384708da713ac19683330da646e441246b189d610c4266869d0d6240cc334832d066620948db86d2909320ac48448479076211a0d9c16503660662423c82b11a21b6c4844841872a48ba41dc177000a05940d98d58907320e41938814907323bc0028815097a1f9c1948d4c8a0711f4281482b902a136400284bd075a) (q (ReplayFast.packedGroup 6 0x136427f87c30e163f6490085ef09521ea4420884525dd21061de88c70f97481c4ec47a9862e3e1427a86ef0f5e2e8a2d5c63706f212a41de84f50b561bb452884db09fe1edc3e190030e16420c0be8fd9063605340a28bdd11aa2c2c5528fd51daa0aec2278d2e8b570ef4254863706f21ea452884db09fe1edc3e190030e16420c0be8fd9063604645ee88d5161616ac55247a989ea1bbc3d788d48c6f1ea431b477b837a066231bc88f070612a42ad80bd196e303a301c6031106030c31b8d208da3174420a45ff82ba3eaa07fc58b1c9d028607f80a08b57175c15d88f103720ce411e87cb060a1a340d444a989521dec26d837b0b5617fc66f84ff0f6e400c0be8119195a0c5c5938841163117fe2d58f8309521dec2d584db09fe1edc8018cad0bfe4bbc30388448bff13fc3e1870b09ea1bc478f8bd90e3a2f6a2d5c5ab168616ac3bd84a906221b441bd84db15de2f147ec8777200610c40be81190bfd1b4625485ab0622216c5e245ab89521dec26d84b909fe1edc8018cad0b561b4436b8f1f164d1b462d5877b09b612e427f87b7200612a4656837b02fa04643e1870b11d23334345839516b60c5c6ca86d0999b2aac7428b2491d316ac254877b09b612e427f87b7200632b442d8b268b570ef427a84a709521dec26d84b909fe1f0c3858fd906f60c5c3db9003195a05f408c85ab159e1a2c1ca86d19e2e2b022d5c77b095212e4977837b09b613fc18b87b7200632b40be8119017a216c5ec8d5d12ee16ac5b540f581ea00022d5c5ab0da11dee1de8a31077a27b425483bd0ef623a425c8ccd13b2278c5274ccd8636293c4e08ac70a0211f42428a291887166403d83ea958f0d543dc900725921aa488688c693c70de47ee48e986f229241528a4f0b7235223bdc4a9077a23a43bd87f789ea129e303849d0dae1fdc25392d48ef713ac45991c70bde29244ec8fd90ef618ca474c4a9077a216c459c311142112a627583bd09524bf445989e309b613fc3db900321062c7c78f91c70c0e364a459c4a909ea0c8c25492fd111e0e0c26d8f7f09fe02f406080bf0f6e400c0be88e9158e4cb44594ac789b64bf427f87b7200623a43dc9007210624165dc87b1158d23a68418bae9167091497e84db09fe1ee43db900321062ee44598bb50a3621244b781bd16c9223e1de8a1e89532cdc25491dd180e223c1de84a9143e13ac8e38bf309b617bc67787bd0e0e18cc56e488f8952216e3458904894f129c196885b033112a61de8a1f176e2fcc08f84a88f5312e45f946d189aa223a1dec6d101ae329447486d1077a33343d4818b01ae12ec80e89ad93562c2c3cd8c408f5333341de86d101ae1ea40c5931f203a2c346218ccf135933361de80d7194a1b443d4818b128e22c46bf90130ef2401c6668fc49aff062c61f89a9199e2c22666c0571ac62bba1dec6d101ae1ea47f483bd203a035c470cca50d670c445ee43bd8f52035c1cd86b311c213d445886f1077a3332368c6d1166d261697e8bf51822261456f84d91afd32f67538f7704f23e4a368c7a925fa035c3688c0f070a32de8f78d3c8da3035c3d484ed02be13d41cd84070da211b445886f117e6303460387f10b723cf47f048b18c0e32da3d4cffd01ae062c65e83790f52408c81489ab128a264426c8351053a22c2814c4bd203a31046678b0aa047035c0c587a9197a408c4d5899109724072811c4bd062e408c80e92071755408e25e831709ea1bbc3d78ba31f0a2eaa80ed1ef24011ea63d48ffd81ae32944748cbc8f5332f4867815f01ae062c65284070f5210c475683ed07ee0b4c7fe89451fb21de44d389910f1e16f425c83fe9ffb133418b8ffd0202404c3be87930a0211f42428457076a19b45c150139fb2403e1888ace9ffb0de469182a51f89179e26a86ef22de179c6824cbd997a035c65288ee997b062c8078ffd202611f42428cbd17d1404e7f885009ffb3ff4806500f81ae32944778ffd240e403627a90098dde1eba7fecb37219e1ea40c58bf31306301c6758adc9ff3349c6988ab89fe31ee439693169fdb4e1c4b747a981ae329447780d70d660e6c47081150d660e6c06b88e10386073c13682e50f521abc4384fe983164c7a7eec29d0b8635227ecc379053a0a127e2c31117b124fe49f89848d670e6c05580a301d60622335c36f0cd61aca319c5bd0c6532f665e87ae9f5b06941354633853e18ca06ec3b501b93eae8b78d0509aa179e2a68f370bcd3e0e25d84b9187d3dfe2ad92ef25e53da64328c8e9ecf412430184149ecb13a47b1d33308e53d7613d8f769157401c45548e586ca0aec6e0912f218204d44728f1699c70d841e54209841208646714f59817a04640bd46cd89d63c7c36640ad815a00c27a8c1ef09d2471c2bb90af1dc522ae88488aa98eb17c463a4f378d464982485c4eb1215345627491c7256e0982412c58b09d210543f890a51a2917ee2fd88249d3b18b47f0427784ee3a72795cbab18ee26aa793c4851679186e0a48e34840316a42b786350c3502b605682009e4b15341734f1d94ee29cc4994825871e2092100cf6104023e32775d11d08e2046423e821c9dcb420c5934ee389d61b1423d4ec980c6411a761c1531bbd3ab634e8eac9d831a2c4654ead899a3c8a74dc9b119ae2992470c537025606241fb88e09d2f1514948420b8416) (ReplayFast.packedGroup 6 0x27ac1918c7724e6336c0d98b16808f00241b4817b0dca12a423e84cd086240cc87785c50e8e011c2c686448953002425c80dd02f634e495681930952136427e87b70f720c8439688c9070a347a464c4d909fa1edc7ff88c889532d8425c86e506d212a45284d39831a002268fc9c71a4e24422e3c9dd1a4e249a190cfff200613a42e392730642336a666c4d909fe1edc80184e90b8e1fd49398321895635420bdc0dd001206340bd8d1f0842333423e83210e19347e26c818d097213fc3db847b164b2c944f64321817a0c841c2838713d50c8623e84d90642203c39e8c911491333621084d9031a12e427e87b71ffe11ec4f58cb7870a23225d5c4b909b213fc3dc872d16563e144e383a912212cae4eb8d2712412c967c28a4882f7002406e817b164a365c3f8847d0e1a13342188f3701da43bc65088328fe3122c7ea44a9870612a48e280bd0fe105ee06e817b164b10846324ab596ba27c455a895d09b60ea20bdc009031a037425c846f091604646d380bd02f62942578c63712ba36a463b8b1c905b3f3c7c5827f1d4518de5958f9713e116ae7c88f7504f23a92191c9eb1f2e2c9206ecd8500132bc441680dd0c6e0c8c2d58009116231045188bab17cf12ec61f48f1862e3f644784bab968641b41aa8c3e95e318dc1918c41105a18dc474d19d146122c62428c128647002427a8323116123760a28e7a9163037431b874c8d9b3d44366401b8aa2006a31bc3f90c6d17ee36f85fa8ba718bc69c43b78ba60eda451c36b22a10a2614f8288862b0e7c18a46d187123702287c6d71a3d129e17b92ce839708e40e542d587220b521dec36b114507ee0fd850e8013037431b882d0f960ef400484f5094e28c46098b43188212144588603132119a633186690da122c625e835320d920b631b80dd01ae32943a64825862e258a1dec3bd0c6e00243d6cc13084630ea004c6370f5a13d400484a71462467462040098d3a20b40ae84d506ea10c42458009248a43bc2ba840f01062092416c7ad1e811f2e1bc837b13c91eb606e86370f5a433c0c58c41132212f446e47ad81ae2f9c245870c8e9b0c445e2470d882a20942ba874c8c6f12e41de841d01ba13d445886370e1a28a459e87ad184a278c1888ae7177a0c8c6138133045e15ac964898b0b6a2bc23d6ca2909ea129c61381330e5a20b4301883713151c3631b88b1077a037438687ad0f9646746338b6113c62c2c18d8317154a23a45d547cb8f961eb425c8a5113da293c26c89e313b232dc23e8321101615ac49181bd118d32de6618841863621023e5c37906f627b23d6c4e923ba1eb2386c0dd116213d431b84a70f9646745b0870d0c0626aa386c317199e2eac585831b0e1a2a9403d80868f9727b43e5860312451f2e18b8ccf0f96280242dc37906fa0dec4f84637877a108420e8c2101ba0ef421088b109ea18dc524831117b20c8c42d463791620ef421080dd196e292431b885ba33a319231bc4b910b6269c0ae831117b21a2c78f863708fa452c756485b96b6333c581831110b62f6265bc37906f627aa045c08b04852f860758f6891c3033c06981a691630ef420e80dd17c222c406b88e1194a32b61888bbc91c312e406b88dd11c12f9e27480d70826101c1fb83b505a52f861de842101ba035c6528fc4968f046423748dd89d2035c20988dd07ee0b4c03c803d01e12bc605788fba0ae09a2478cb8f037a2bc2474c5991c85220e1aa8353132516ae1bc837d168d140e1aa80168267136c40587370f72336c8c09273192213f433985ef023202f428140dd97e60ef406e841d17d1037609980dd143e467460740dd826613a406e83bd09ea0c8c2d587ad8c0e23ec20a91f51fea12ac3d6413383162fcc27a8133033111ee1c3847a8f5b13a4237848b00c64114737847083e728847cb8bb88267037427a83bd0fee22c437684e9086211bc245813308e219cc3d684f7181e07cc35f8983181a15ac40547ad89d2035c20983f7214a0f347e091d11eca0b4c7bd802100f238fc3d68f9a8ab3041c79a418986c215643dc40dd81ba06247a0860386ea13540ae8f370c06002626a869d082a00240758c8e905b0e144168d5a904f13a4413482d90964712254d1c5261202f408c84a888f713a48018fff02fe05f405e8119082a42942f791e708f503765f983bd031210745f4848b01b906260c483bd105a220c50b8bf717e2108c8ce8be091071fdc1de40ff823202f407f482d89da1fdc5f8842317c2035c4128415082615d441647f78842301a0c4c1890fee0ef42d5c5ab180d18de98491c5023202f470f4189a19e0ef41cd84eb0b562fc420e8be701ae104c1fb83b5031116ae2108bf2895313a420a90a50e8e11ea1dec4a90b56220c47483bd0c6e23c418b8b431632136c0de8b5f115a2ac2563c5b9259123c666f89e513e227bc26c84ff115a1ee44e39007015e4b2418b85b513be0c6c8de89b08c6f337c4f684db06f613fc3db87b920061cb40be863712b123a644185ab062e2c643a583bd1e81223e3e286490e2a2bb404b80930b6e16fc37e48838b562cda31bc1451fed16ae31b85ab097612e461f84b9097a26443a587a9862e2e322d5c637077a16ac26c84ff0f6e1f0c801870b1fb20c6c3d4888325de49cc05e811909d22372441c4d909fe27645278841958e27023d4c6370b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48342568061010d02b62d585010f72401c004818d071200d436f80470972189c31986b50f621ed432b89d906ca29440158aa7070a356c33982c3026a04b446781a5015a129c17d8655225e01dc0dd8267046502b623c826b0c7602b4076823085870c14183833f05820b0c0f481e7082118ce396818d0dbe0d8c31986698b8e249c4558a528c670e2425c8aa7070a356c33985ef11963c5c0f3812d09d2021c03b80ed1a26007a313c009006a16ac25c93310232189c36f8f2b00120e9402380350b5612e499881190c4e0e0c2ad85010f6e056c7ff87930f720e2434d91811bda35142f7828105660b0416181e903ce0cac31983b70a5a069472886408c67401c396863313521ec41ad893a8c67349c1b083591585189e1c4836305764834043853d0ffd16ae004818d006a1b7c0c98b6113da14043dc87b700120e240238ded057615fe4ac81b3087e158682b9106887f31dc58d44118a5a3eb20d9c5010f721cb40d94035801200d40c684b9087e11f447284eb1e3e1b9c208443f8012158427580351e8e17bc1c78193087e011c0c683a70a021ee4803836306ca18cc2e245618012011c01a8193031a158421f84b90afe0e0c998855b023202f47c9827f1fc647a4413457f8a021ee4803872d097217147cb83630b9e25344558b288ac314043dc900709722c944938a531cb62932223c067026d10fe28087b90e5a1edc00483891e3e396442b8da9065e0d940c683091bda3caa184cbab0b8d00d602384b9001213d4374803508fa0c242d193071d16230421f8119031a104221fc4eb22061b142234309806a011c1844411890a28a43e88bbc861313d423e80091e4e0c2427a86e90d8a13ac23e8782861310c4374838f1d122f4448580ed050716ac056c2831d3209ec74a40358012064c004818d082210fc023800909ea1ba42188561118215fc27a86e90d8a168c21884eb0c4e02b468d803506123b8a313c4310a021ee480384b90e8e113a2bfc5a30a021edc80184b906463a6c2bf8f8d0c1b080c7b9456189ea1ba436285ef0a021ee4803838f0ac2171436685010f72401c25c830708f20c0c08c8135025a0cbc9988669089e06941328d1b252e09aa2b0c38f0ac111ae2bb90ae889f270c4868e5b137d104627a80470dd2002421f8e891182168c28087b90e5a10442238f1c8823183427a80470dd200241c784eb0daa4664227846b1fea104476f88a707ee19bc934801e839319bc08a81c88c1b13d402386e9001210fc74488c10b4614043db9003088e3a6a2bfc57f1679111e73a8e0f006a466403e443f8012063400484310a021ee480384f5008e1ba4275802b097210fc2e286270f8e17bc36287470cd210c4275860d081e034c1068447096918361c784311dc6184c275841307ee183470e8e5501de23ea3dac7c50d521c1e1ad89128c1b04d409681a50c1a007a319c669097214043de87071f2e2f643198ace8c4f10c43da460d80ee03c221fc009086213d402386e9071e13ac01583630c4e1f1c3068ee3087e01cc07680770b16104c1fb801f25f24b9412146278c4e002421884f5008e1ba43dac38f09d61ed422747bb837206948de8d4103e1189e00484f5008e1ba41c78363086214043dd872909d600ac31387c70c1a3b8c08c843f00d601cc076807702ae162c209810107ee007c97c88a3048510fe3e3838f06c613ac4858e55094e019c0968833081e033c106801f087e0ba2419c41301e20fdc0d2932e8f8f0e3c2758e8923321f1c8bd890a8c4f002421884f5008e1ba41c784eb09723e2c31387b58d8a11c2313c4eb1d123f3c19186230c4e210a35aca0318ee2492334c5010f7a1c1c3dc872d165618cc4e48c77121d198e2dc85bd13b5173e4a68d27155517164ac8c771636396c58b45619d823c5c30990ae889f3e2c2758e890daa3f3c416827b0ac23dc20d9cc771a4e2aa206ec4b9070a356c2f7887f1f26466413d90491eed011e00481b30dca0da434e804708fa133481986b50b6a17142e786631066009479185d11cc61912023c0090366011c06e844f083a2cf40c98c27031a1b9425c84d9070a13f46ad87b90bde1cb432186450bae171441985730f6a02f48e289cf1a4e2462227c0090326113c00481b301ba14043dc872d0dca0da425c818d099a4ab481986b50b8a173c331804513d6171c1c1855b017a19a24f5c4b9070a356c43fc5ef0c8a46647c9858f21a63d72227c009032600240d980dd0dca12e40c68af10a02113c3db4819903231dc43f444f831a1b941b48fd5099a490435a844f1daa0c845dd89108367011c06e84b9001206cc10e88e5831a4d9c23e84d909fe1edc40e8f271f0a121451341b3808e06cc10ec41d084230820d9c4b90366136427e87b70012063410e83211491087625c818d1f0a27b425c8ccc838f069445b826b04d208f486081c7008906ce004819301ba011c0d98009031a087434e84b90c6e2ad44ae838918ee2c74938866d191a16d42ee810d022a009447248c9924e31dc502474787063baa295c97b1a4e2b4a10ec00901ba011c0d9818d09721d1c86b852b14a23e5c1c1821d02322f7479592710282320a3a3c18d097246643a38383108a47123a3c5010f721cb42e38927119e31dc7568a0507ee19b4387810d0953045400f41b3883a1084611417b8a021edc7ff900312ae) (ReplayFast.packedGroup 6 0x1e6c1b083cb1605060635284b901b2060404783ff1356269c491842112690ffe2fb85b914924a4c63243b780120ece06c860b08290c8e1c58239232905ee5ee817b16150b46693809b247d06ce1af85c30d32349c04d872b0e5e1ab43b687591fe505ee32e9082811713347568f370115011e47488b0802f34c455d4009802e2d0c00b817b05a212dc0048047110e06ca023c4bd008e0022168c2d1002e00240c68a3085a3002400b82d102f630ec1c184db031a13a4191847d188222c434f838f08620ec42378471187e046434586810d0e05f45e28737061e401c5c6805715de0edc0698ec9119e0ecc74143b789d210c42388681082a0ecc1304323802e0b4461d8f970646002400b817b188240d478f8bc48647136c27e87b926624bb406080bf200e1cb402b8009002e238c28c819313210bee8ce87ac85a3005c5a18009244a005c0bd8c408507467460a417b8012005c0bd819304cf12f44c841b383264c7a0bdc18d146205ec8ce88b082f704cc0ad838509b21a6c22c8f9725da32546ad9309017a158c2f7811b1a9e0fb4382864b085e1fb433f40ad962234c44a840478326265200bc017084202b45ad80ad001206cc00480ad002e011c0c689ed16be12e4099856b03262562056c0ad002e1084023800918c606340c9842114920e0c10e84db0842099c4d340ad802e011c004841d015a05ec9128c6682f70634527919d184902b60bd818d032602b4141426788de15ac08c9202815b13dc20e82670ad61cdc9128a51015a309a141c4b904ce15ac3dc84fd09b648945284267a44a26aa0bdc19302f6063423e838509b2099c491856b05a1099e20e8267233a262a133c4b90ad604ca0bdc4d9097213f43dc856b031a12e426c84fd0f6e11ec491417796be1ec455840ff94a61ec44ee40358c66293a00bc009032600d400b80470012063452484b9149e248c2dc8e5b1b4a200424b879107fd037635a82c31ac62922043cb1714e6255a01ac0870972136c27f87b72006005c01a817b08fa12e406e868b1e3e369c7ac847681bb12e426d84ff0f6e400c5b08c9101fe49ca01ac0870972136c27f87b9200e1edc8018017008e002401a8193010312e425384db02ee420c1918e5b129900d604384b909b613fc3dc9007002e00d40238009010213ac7448f1f01ba046409a812d04b202f42c5841307ee007c03c80f103260e940d281df1dc2171206ec68b1f32064c2e2408189ea1ba45b081931b520202043c0dd0069005e01a80470012099c00b808684cf00240238035002e12e41338283031a29442758cbb076617ea141c47d09b20e1427f86e10f6d099e00481930012011c01a801704ce0bec14187f085f7005c28087b9200e0634464861b0cd1099e01a84d90a021edc7ff8cb6802f037400b81b3a44a2d8200bc01708fa12e426d84ff103a1eda0bdc4db1dc9005e06e801716c2064c36f8f1f076d005e06e84b90c4e12e426d84ff0f6e3ffc66d8673200649cc08c8c91017a0e1c06e87b91f32064c3968959087e0d8438a81b3220e005c047819101e1037625c84db09fe1edc80180ad87062d1c0be40818972136c27f87b9200e05dc0bd8081087e256a040ce5b1092252a01ac0090102099c00484b9006a020426d84ff0f6e489405640818102002401a804705f603740c6819313da0ede1db8363031a12e425385ab24562bc21dbc411076e021a208c19312b2186c0d943b782ee12e4208863681bb0bec0408009006a011c1db80dd0afe0d8c0c6922b14a115fe1db80dd0a021ee4803857f0326186c0c686698d6a18ce3d889d88c370d94915457f831a29421dbc4b90706156c05e9331108a32f4743861a85f714043dc8081001200d40238da9032615fc0c9818d1b523c7c25c82fb0d6a294416183851ab61a5c2f785b50c850bee78f81931b523cac28087b71b623e4a040c0350972002436f808126ce136427f87b7015a099e0c682fa815b4d9c23e881c810302b40048035008e099c0408087831a27b2040c009032600240238035015a02041338087050706341b185010f721cb436f8668810f1b7c795408184ce12e41c28d5b0bde021c0c98080810f021c8cc80ed1ece0a0a040c081031a1ad2040c4b9070a356c2f78aa70ce614043dc90070e5a1ec40c683a50f6a0b0c4ec86570d2e005c8cc85b50c660edc2c7889120920b1432a8081050518ce78e81ef050603b468d42678dbe12e40bb82670c6e12e41338627894e064c2d5c5010f6e400c9398c91009e12e41c38d5b192a158c3dc90070e5a3e5c08d8881111e2532208c1930821129e7cb8b28882314043db900324e6324402784b9070e356c64a85630f72401c39689591032046c447843e84cf14043dc86df0972099c0c983a51e5610447cb8bde882312e4208872d11563e5c29544119f2e25ea133c4b90706156c4258d5a815b002401a86df09720634056847d1e4e4d9c26c8385191613fc33987b704ce0bee2428a2884cf400c939811908ed02b600481930b5614043dc872d0012063401a86df008e02b413382fb06c619a425c83851ab617bc8bd808685f714043dc9007031a1b7c25c86b50f622764528818d05860d9455383851ab619cc2f79199002e18ec6b590d308f10b0e1b0870684cf02b42d58009006a1b7c25c93310232099c795850106421eda133c3890576)) (q (ReplayFast.packedGroup 6 0x11962328a508ac7158c340cc9b0f6e400c7ff8cd11d5628422b1cbcb147631448419003067500be25c8009005e1a0431385628d0312e40938c9b0f721cb46938181262e1c44584412790d23142017c009005e049c313c18d1305049e0938605831a303a093c4d90972062427f86050f720c741c2872d200e05b45af8b371a621f1408081271631062625c818d25ce30340c484fc8c0b13641c9815f09ea13fc69e87b90bde1cb4698818d0dda30345bd91070576096c321402f8972002401785638ac6267c4ae82fb124d158e49184cf870e35344cd402f80124e0401784cf14a1147e45587b8899f00249c0802f097211965b08c5305f70e0c6a642cb91563152017c4b9005e0b2c64d8a3a85971ee43968d31023b293c2d08a00805f0bec25c83871a9a1a6c0ac8b4d17fa23b4628828306760d8440587370f720c9c66d918124e605fc27e8b95117a158c2f9811b023a02fc140814b028e1cbc399876d01c22014165851f23ae00bc37f42fb89720e1c6a684ff0f720a0e39688bd0b4231420bac77708ca0a12088c3170d01011e11f8331099e05d431380d1034d002617d818b0d5a04443a682fb008e002427a82830d72179a141c6ad05f6011c08884f50d721bc478f8c4106fa1b3457786050dc230f4519842305051b8625d8d7b18751816088804709ea1bc478f8c410c0a0022366c00902ba12cc0018e010b511ae617d811100120b743938c4115de1ab41be82fb0222002451880a10eee0c5c1428b8d054e144c548460589b2181440a8a308d5b011c0888bf28bf712f426d837b0bf613f446e93088d4f34c45b9468186222d9a33fc4bd1f2d0bee0048111008e0bec06a8ca50cd31d345f943b78e9a2eba17dcf41008f06340888047001215fc6204047832604440238a31076e044417d4047808e28c2332c9d106ba1992023c04713222f1425e8f28808f0e1c4c884bd008e1fd49848c770ce604647cc8b8c8ccb05b4080866d1919192e48d8d3113f1186e4c88d311719005e00b89408c0b2f9c27f43258b7a0aac192412b8b7a3022088c12b02220024098c0d5192504ae1db811100120e5c06a9233026204ac0c5818d194a1814325861b08423f12325c00902220e5c06a8ca5031a48cc09581310c95181625c864b0fee1812325c239034a236480c88ee8c6701ec078461ba01e1acc25c84d909fe1ee43968d27062225da302cc0f1a524c5a192c35120360c9416846038c0a496a10ec9d70b86292a0bdc39121650446088817b043a22ca259c23910d505ee0bd821d0972002430d84210966180a30dc00907662922301c4ff09b22942296c9af05aa18ca16ec39102ba0dc411c80af20423384390852d0a4e44e20bdc7b9200e087430d817b001213d416e86030bcd18ce18b89c885bb192c01a411182f6087450f40e58222042c072421d82f6136c1db821d05ba33bc250d15917b10b761db861b043a136c3db900321062f643e1870b0f72401c0bd84b90c662b1c6ca831705ba2b443a58ab685bb1ee480384db0f6e400c8418bd909722b1c00484f506e208e4057886b2042000c5ed84d50cca128416e88c28ccb0c5c26d900321062daa319c4db0f6e400c841817b176e08761db80090c660872325c0d90cb90876259821c8c6713d4004817b0c360edc32585e709b60dec3db900302fe02f432e87b9200e13d43788f1f014218ca32ec39102ba0dc411c80af0d4e410a325c61b0c9605ec1db865c813306bc04c80008cbb002427a85e782ba036425980110bcd09ce1c8815d0472004413980b5019a034445c45a986e208e405780b510d64084670910b0bc616a4959464b876e186c0bd84f50de23c7c10e87b7181e028400446378d3a05741ba839105760d2c11f911503da07ac0d48865226918ce63387b11615189e1c88295235a07ac0d340a18722133c8018fff2562241c198823f03d6069c05081748c3705ec7a0460b927a1ec44bc45fb906e1cac0a68a568b57349c581457f8c32397a250c373073208e4879857f094200944e285b501563fec35c8859038a1994338457f873208e43a48a091ff602ac0e288f8843b136c10e8cef18c915663dc872d13b2349c491452b81b2466a28cd0f509ef0c64873417b832605ea24bcd311a4e2b0a23dc7b70f72400c39690830a5506066988d27158105ee0c08009076e05ec491847b149e49d4528447b89b2125c23d84a78972292450884211b3e17bc854449789b211f6238847b94920ea44ec447794960ea44ed447188f6293a0bdc3b7030205ec23884771352325c4d544778972269c4bb84211e5111c60bd84db076e002410e87b72006420c94a897682f70edc0c0800908e211dc24b847d09b636140bd449789b611f464b8b0b0752319223ec4db16120ea46314477801211dc23e84b9092e047c3e884211b0a319224bcd7517b911f6004914f18cd11de23b847b81b2004223bc4b318cd11c626d838b097208743db87b920063ffc958872d210649cc66d82391a62349c08c867315823e64567421d89b612e427f919d043910fe3729284885f34c469389c8883b1b946d4433b86c212e419d44139a62349c562437f823e0dfc2ac44118f6e1ee4801872d210634c45b7418180120edc0c0914f0822269c49187fd128910463cd83ff09b627620c0c3b7001206044d684d907fe269c3d3894487ff) (ReplayFast.packedGroup 6 0x293a00ac36b06aa4c0435586570b6a44d400a826b12020ce423c80671e2d129e25c8cc30f721cb418d84a706d626a455183531fee05bc0dc8101011e47ca253c2bb19861ee48038ae50ce60dac1be835526021aac32b85b51a5e49dc1709375121a057c1c98a7b0a060b763b1906482e7224c0b984b906360b7418a87b9094e330a16ec2dd169905ce25c831b02e6129c0de8314894f0df426c839f10161b042f78a9709ea1bb4928931a82e7330c3dc9007062a02bc25381b9203205cc62844a786fa2a641aa818b20da26ea18ad0070e5a0aec1b5831503720b8416f865702024c047fb899c862b0dac54c88ab12590c260178009094e0c5c4508309097212041be8ae50cf6356c2f78cc30f861c2c1be84b917462dac2108f851d0a0c6c58c8ac1256629da184c4b909022b9433d841d0972330c3dc872d16d628041848181031625a2184ca010726330c3dc872d15ca19cc1b985d709f225a41a9816f062a023c18444a7805e12e400488a109020c5c57286770cea107425385370316280a29bc4b919861ee480383550d2e1aa42db85bf0cbe1f8c37a818b107913e60c58a00896306840d18dbd103d129e25c848119860c5c3dc8ae50cee19d426c8969175222941a9856b1eaa1a5c2db85bf0edd106e0c58a3c85370c5c5c9413d84720a6c20d8067096204f223ec3fd1b8d11ee33d87a488e32c147c28ab288cb3e64465909d00ce436492e44138cda321a184c26b04d20cfc11d81bb0e620c120d7caad1a4e254a017c309005e02660c98c0e805f0c240178009082602640c584d90972119421080ff0902107427c8a0724161eda07fca191e522ec204cc413061200bc004818b0972119407f809882370aa40d740998842136425c8a19118a0e1c3fa8cef1f0a156c69e86730f6e1ee459880bd0bde400c3ab905124e62b5c08c811b0b7a4a9c54082a91d7e02645ba4465943a10745fd441383260c22208c7b1169d0c26017800908fa0c248d389871802302c64d848108421ee4679900716fe396c8068c10861300244d584b9031a4e04253848109fa1ee439683090826104401d847b0b8d10463dc872d1a6210445024413831a12e4232430989724e04253848109fa1ee43968d311a4e401c18482710a6e396c373836908e2104c38385c688e312e424084fd0f6e400c00885d908e114de5d3803b160d0c2625c9381094e120427e87b90e5a14dc2108563156a0bec184456389724e04253848109fa1ee480385371cb61cb46988d2706ca158c4f88b1d0dce1c1e6a6831d02da1b8608086818cda44d22b1c4b905f6294229bca4d05f62d72253d3810972313c4cf8cef07521ee457c872d1a622e6401d846488fb00bc25c800909ea136423e819902be129c24084fd0f6e1ee47ff872d200e33442b18fed12de2ed469884211f0a396c5b28b1f17720e5c06a82390a6e1a7437f4563930612e426c848109fa1ee4803872d09ea349c698856301aa1a042108e5b0dc226148048ff88dc30044606468196f22b6c1b580110fbe30222b1c4b909b2120427e87b90e5a34c480384f5180e10847c28e5b161e402459c44a789b212e45fd897f084233bc7c283a90f722cc456b9007072e035472d904317fe17bc0088d9f176111f626c84b9031a1a04240841d09fa1edc3dc8fff0e5a334423e8563141e349c2108f851396129c4f0447d8972107449184b909b2120427e87b9200e10745248e5b08fa12e420e8a4908423e144f64681831a136425c8681133224742108cef1f0a1edc4a9900321064a544b94681831a136425c86810dc23d242108cef1f0a0ea43db9003169a28ec49a908315951a060c684d909721c1c3888cef07521ee440a89d30e5a00ec3404711831a136425c8a39102a3d2427e470789b212e4383842119de3e143db87b913ce400c39687f524e634c440b4707897228e45a58f4909b213f49988aa70f720464339872d1f32211a37fd25302791b9e5d68b6300762c32161c2c31ac50cee25c86cd023e420c3e890030842313419d89988dc328ec25c84fd0f6e3ffc1c38f97238a46045e48973017a17bc2108f8507522c8c4088aca8d9b2f345e48ce312e51ae662689990f362bca340cd3113f5189e6688a10887f034c03a80f0805f00bc0c58009005e064c5fe8c0f097203fa217c17b0c6e08fc14a80d117c10c8e0048bfc81ff107450f402f805e002407f8983031a26ac9c084b90646266c240841d09fa243c3dc90070f6210fc49240ff805e002407f842f0972469c97384fd0f721cb469880d5072e057c98b823920862dec6a5836b1d1e149a217c18d01ff00bc27a819900124e043138c9b085e10fc3dc872d1a4e401c25c832301fe104c586871108f510be64d87b90e5a349c3db8fff097210746688323139610bc15d83631b52336437289da8c4f0024313843f86d210fa313c323024d158e20e8cd1122910761c38d4c805f12e4004856309720024017841d031a469c97384fd0f721cb46989317240e2dea20ec4b9083a4e042328681179628ec5fe90830e6e1cb492088bc883b12e4232862719361edc3dc90030e5a3aac6988a1f083a2802313cbfd0c0b0e243728b52805f12e4004802f0ac7189c0c4c95913360bec491402f801200bc2b18605097213640c484ff0f6e3ffc3568cd1031a2eda356c18d17f9158e25c93810ac6))) (q (q (ReplayFast.packedGroup 6 0x396c3b842c3921e1ec449241d7892e2672074c4b903ae13f2043c30b0781020604381bd01d2021c04080151e820e6c0af869f00120b0c11c80d50dfe101a161c009002a3d041b5905d066206e4161877486632edc1898a86858747ac11440ff897203fc2108bfa8103064c0c68015229e005491082c30972120426b84fd0f72401c16780811bb6248c72d8a48859f489400a42c3831a0054004922524420ae615c8a3a850b12e424084d709fa1ee4803872d050a108416186b4810312e424084d709fa1ee480387b720060bec040411d947224744fd82cf02390ae626d833a823b0b0c51e40e9802a1a7c27a8087057603a401d8e0118de05740cc40e9810e06f408e8087001203a45fe427585760e5413a40e9802a03a433682b924e103a60c484b90902135c27e87b9200e0dac34f83311aee0c2c11d82bb01d20b7a208d0070e5a3d3a198c4b905060cc472d8b3505f62872185c1b906150f0634f836b1aee08ec1ca82bb02be44bc07482e70cce19bc74185330c0236ba074c115021a1cc4074430b8d3e0dac6bb823b072a0aec0af912f038a070c29987311b5e0c2c2034331929e0bec48b428396720bec51042759a5e06a434481e920c906261ca8d3e823b064c0438275097200540048d750fd2063414181890972120426b84fd0f720b1c08e42838972120426b84fd0f72353417d831d0506256c1e5895685070dac4558b5e84eb005400481931aea063413a80090f720a0c4cd40dd9696254c72d8b4e810f021c8a78014810f00240438193097203740c5813d966e0bec50f40dd83262ff2043c13d010e0372195ca731305037625c84d7090213f43dc872d130634c45bd4087831a12e426b848109fa1ee4803872d002a00246ba84b906560d9424084b92456021c17d80dd084227fa043c08708421712195ca73031104f600a80090d5a04f2184c7f90d210ae62ee85cd109a1fe43894285924234c44ff413d827a09d613a84db147509d625c84fd19de075e97392251e9104f625c87b90e5a00bc09e89fb14e6247209ec4db1aea12e49128847027a06be4ce8d31172d04f6671899a805f25fc6988b74802b04f400a802f0972002462984d7090213f43db900326f6062c528413d802a04f44d541738c064a1c4428730827b00540178009027a314c25c84d7090213f43dc872d002a349c585405b89ae120427e87b9200e4c0434c87c30e161e4c3db837920c6053c0a2805a827b1acc46a8c530972135c240831b135613f43dc872d05760dac7fb810105be06e4552405b8cbe1f8c37a82b90de60cac1e081d704ea016a073c39701ce3324278813c802b00bc25c817309022b9433d841d002a0c240d7828503162842142c309005e00540b981af0972120466187c30e161ee48038ae50ce610741be83311fb20a143d882a70822106c1c8863720c9106e0c589ec882313e416a818b13850cc6184802f002a05cc0d784b9083a062c4ec41af8972120466187b90e5a2b9433d81af201e349c4bb4315867e0cc417141af8972120466187c30e161ee43968ae50ce60df40d783151fb23a141428d2712ae0a9c16a8930862b0c5420d84b909022b9433984d9128e104421083cb063611c43f08a62883712e42408cc30f6e3ffc7c78b02835f12e42408cc30f861c2c3dc872d06fa2b9433981af1fb20a1469382a712660b544ac41af8c3a06bc18a8411857612e42408cc30f861c2c1be8d5b0bde1ee45728673083a0b1c4a383a106360abc3b290c308220b54296892914c641041988cd88823251c25c848119861ee48038ae50cea2acc98086ab0b7e197a0d7c1af062b0dbc25c848119861ee439689450dc23fda0d7c37d097212046ad8cc30f861c2c3dc841d073e13d44a383a104fe1bb4584894513b215ac06b8ea682e70054017800911260c240178009035e0db40b98779200e2bd43d88c5102261a020b9c1af05760df40b98411169a2bd414282a7029a0c54339936121e2202c80387b1249e106a208c36d02ba0df425c8d5b0bde104434e842f1699104625c8cc30f72401c572867306fa104416a84a7050a1ec41538a988823104455641af889e140c3bb87791ffe1cb49b081af0ce60c6c18a45038a062d344cd831b02a60c5432d86731951140e1be84b915ca330c33987b90e5a06bc16a85031286350c49645039a4e129e18d8a5e889f12e40b9877d0f26330c4cd8ccf0b250c5616a8a9682e73f6457a4015802a0c240179207073e403200ac309005e002400a817306fa136425c8315090210745728d5b0cf617bc5ec844f08423e14509908f16510c560de8314889f0d541e58fc4862b136418886cc82e70c240178015001205cc0de83150972120466187b9200e1cb41be8d5b0bde107415d836b094e0c6c22781b925660b7c84d895a889f113c8478a70894f120466187b71ffe3e3c63143158972120466187b9200e13641aa83cb0d2e4c0418d85b50cae4dd43df893082e706f40b9419b8472066a0b9c4d909720c6c18a87b9198633bc7a44015861200bc0048173002a12e42408ae50cf6107425384b919861ee4803831b17b602bc980865703e2062c4da44a7863612e42408cc30f722b9433d8bdb08f3401c1aa93010d56195c2da87bf26ea24aa00ac4b902e6120466187b9200e2b94339841d094e02bc00a847889f3062c4f744798316) (ReplayFast.packedGroup 6 0x3104441802f06221ee43968d31200e12041be8ae51ab60c6c33a8677027e30fc5e28a9102621aa415d82d915dd04fe44e8b8f0d2e1aa42d3889e827b0c445df413186fa136483d8cc30d2e1ee43968d78823b005408e818d17e5049e353897c823b00541338081002a310407fc41d146103a64ca841d1235020600480151859016e24e8cbf0bae33a409f80810a6500d66928cb8805f135c65a401580b6062c02d802f002a12e4004803501d203fc26b848109fa1edc3e190030e164dec4ec8fd9063627b445981b7138103fe07f84b915ea28ec625835108420aac7af40ff86ea135436b86070fe640cc7a9864d057a15c432240e982ba12e46d680e909ae120427e87b720064dec18d89c1118e22cc1ca80dc81d3453c25c8a3b18962d3426d84210e360c441a78bcb063603a201ac02f0972047426b848109fa1edc3dc9003200e4dec01a84b901fd047602d802f073e005400484f5024e04c43789037023a2bd2098c009002a00bc02d812715ea04741cc8d3f1141049e0578c5114760d5426d831107962f2c62583950a6236fc30386410d121a0c74b8890823b31444f18b4c81ff120426b84fd0f6e400c9bd811d149d03a654b90b91729016e074805b005e005425c8009128a266c26b848109fa1edc3e190030e164dec7ec892302622562074c02f01d2016c00a84b9001203fc64d87b90f861cb43858d271a62196c1888101024e04f409885cf08262aa2093c65b020212e48098413030103fe25c80ff219e2bd4693809b0e5e1e44625842103ae0ea207fc5fb147503a602d802f073e005425c800909ea03a4093899b09ae120427e87b90f86401c38583110c1606bc0bb80ff195d06be7ec8944824f03a41cd812709ae326c3dc872d1a4e12e458483ff1a7e0602074c4b901d2266c26b848109fa1edc3dc9003200e4dec16140e98bf603a42ac8c9a81d317ec074879b13a505de9a2893881ff13cc19b860901aa268417f840680b700bc00a800900b612e40bb84d7035e108409e815f0736402c13a8959201612e424084d709fa0c6c3dc872d06e6196c9a583110202023c14180ff14ca19b43e442839a62402c58c427586361c6c18b831106a625dc4b480dd126506be0bb84b90902135c27e87b720064dec2878a4902be0e6c18b831b06222a845d180dd17b105de8a78177169a108425c8379054a22844cd83530e360e843bc878f092505de2878c4a81bb0dcc06e40ff86e619b415d830b05cd037615d912f04e9021e30080448103151c323405b805e0054004805b0102021c26b839f09ea1bc481b8b5f0972318c210871b06a626a2043cc4d133a453c2108353169e0de415283a11a461df43c981530a0102060048015005e016c25c83550102135c24083cb09fa1edc801937b010e13f43dc9007259216d4980865706220c6c23c87bf02ee26fa043c4d706aa0f2c18b8ba281030054004802f0102035c203805b229e021c1b580ff063603744398a6b025e04a43dd40ff89721de43be90070f262b1c4cc8f490ad61402040c05b229e021c25c84f501020ae415d836b073e1bc429a81c501ba1de48038411158e266206ec71d1895021e07f8779010e037458988030e1229cc4a940878e3a0a6a02dc05b035e12e426b848109fa1edc801937b010e293a0d7c0e91b36025e18b8b9680b70a0c1cf84f5035e453c02d831712d1016e25c84d7090213f43dc9007259216dc396869902b23fdc9a58d31012e024c08183fb0e0a10b458c84d7090213f43dc900725924c0429f83110f260d5434c83790962016a141c39f09ea22840d7cd9b033105de0af8d55061640ea043c3171752021c475413d873e3d0208ec4d7090213f43db900326f6210207fc4b90e5a401c4238ac7035d03a651e85fb133902064f385fb12a500be0408015001200bc09e80e901fe062c25c84d709023fc427e40ff873612e456b818b12fe349c04d872f0e5a1e443dc8d3f050903a609e80ff01d2287c25c800925ce135c27e87b7200635cc5db40e9805e03a40f9817681ff002409e801501d200bc0bb811d01fe07ce15d924e82ef04f47a040e9827a00bc0408009002a03a424084b909ae13f43dc900702ee062414189cd03e60c746a6428389ea1bc425c87b1206e0a0a0f9cadf07962b6a0bbc4b903e503a650c8ad717fe136c3d8835f079603a209ec18d002a00bc040813d2442064c00a82cf0972120426b84fd0f72401c3db9003053234d405e8c9309720bec24084d709fa1ee4803817685330b0c1ff8476827b00bc0408015244200540048193244a28ec35c842109b62bd445683a9133900be017818b002a00bc0c98299027a0c8e27b88ef036e43d209ec4b9027907ce0f989050f623e5c4e64299805e064c19141b781b2078414c411d89aa0dd450c84b90dae3414819854d0a6a4b9c7cb8bb081d3200c3c980e8805f020400a84b9001204740c6802f09ae120427e87b90e5a3fe4195895e805f06dc25c802f12fe2b5c397872d01361e443dc90cf050b2fec2108cef03af16f4200411d89ea04740cc41b7897206dc26b848109fa1ee439690071ff224fa0dbc97f15ae1e6c5ff411d810200546ba84b900120054912811d0902135c27e87b9200e1cb41428d4d063a06dc4d383cb135106de24b8d31036e2bb208ecd750972047435c84db19de1ee4396900703ae)) (q (ReplayFast.packedGroup 6 0x23ba07fc017001200546168481146203fc1878bc481ff2d9c33f896281cf12ec964401781ce062c00b40e781ce005c0f9811d01ce005c0ae80810d3e005400480ff024e28ac50b8a33260628bc01787b90f86401c38580570e3a274470089e4824f03fc08e80170102005400484f5185a32bc09890030eee1edc01784bb25fa23c466f411d8326005a07fc0e703120202073c015023a075c004801501020474139812101fe125424080e71e5e19cc64e837b17e5039e00480150102005c073811d024e09cc09080ff092a120426b839505d604c439d873920061d7c39487030eee1edc23484670a0219cc09e84ef0daa17bc09f8317050a365455d413f96e62fc45978ad508460e0c14f8237050e0c643f2413d824212040578c8f0202055c03588e101e104c69bd930d193103fe00a811d03ae002400a811d04e600bc3db900301fe020408e8322824f34dc040411d81ce005c411808081cf005c00a819301ce002400a8017027a04c40c9802f0f6e1ee43e19003200e1c2c08e812700ae04fc50b89d10e3a16a44f2413f805e1edc8018081002a13d465780fe827b0054004817704e600d4073c4bb25fa0c5c5c74035805e1edc80180e6802f020400a8009002e00d409e8991185a326c3dc872d03023fdc08082eb027d06065f9869f06de35dc36d905910e216c43448533035219ac2a8903a827b005c040803509e60054004818104ce12f409e827391422fb20c0c3b1010100d600b84f5006a0664056d221010100d600b8081002a002401a898d1236258c18b897d015a12dc44340ad92c60c5c4be86db05f640dc4a84035802a002425e80ad030200bc3db87b920061cb4698803483032fb42fd8a2a815b12f400b8081002a002436d8c2d005e1ee4396864b05f640dc0564177a44a020200bc01513224c7c0048015010230b4017801702ee09cc61f87b903021ee48038aef0f0230ea139c177002e366c040418185760c2c1b5841082ef4c7c0048015185a04f601787b90e5a186a00bc0171e81049e517937b17e10476519937b17e903fe9bd82fb165d039e5f9937b146100d65b9937b0c95005e0c6931f001200540408c2d005e1ee48038017057600d407389931236015c17d894100762542073c2bb06c600bc3dc801519b230fa01ac363263e00bc3dc803519b2263c48d86df250a0bec4a84035987a28cc36f928505f62d1200bd31f001200540408c2d005e1ee4803872d0f6e400c3258d4d05f634d418e80ad017a00d407380ff1a6205bc5c7808f00ae1aac732801681ff00544c840e7a63e26446988b8a81030054620811d0102049c00a8009027a120407f812317862ebc073818b12e1039e1be815f09b2005400484bd06a641ec6ad81110e7e0aac2f78b2101ce2b22091c48109b20e0433d8123092a325207fc48109b2005407f8283092a12f49c1831702ee06040918a0b1d56049480187771b5636540578ac8830328bc0928bc282ef27e40928b66827b04f45f64127823a05dc04081270302062c00a828303e600541428015062e27e40908eab21e2457c80186730be21ddc5888d95063609cc3f08a5c850b0c5c5c54283942e2fc4090915f0bde17c472f8b2e83030054040812702ee00245f6801500120c5c0f98b86824f049c0c041d783ae285a093c08102ee047400a84f50dde1ebc09384bd04cf20944be4127805e1ea48188126830302040bb869d023a00540048bed131a17ec18b8a2b170e057c1c9836f057635dc938866d0b5a0b8412d904e81d31334336927a8103063400a8009010230b400a848109b203fc24a81810246282a040c19302ee047400a80810506099c074841d005e1edc3dc8fff0e5a3e3c32589e500761992141ca2f131e09d625e841c82ef05dc7f481770316002400a811d02ee30b401787b71ffe33443dc9007090209d461f8285175e0a0c5e14285a00e1cb40af8c3b1f1e015c141897d024e2cbc56a82bb1c020dac001841084eb06340bbc015023a00240bb84bb260630f4617812122be17bc2f88e5f168905de00a811d02ee09d4240841d005e28bc51987b9200e064c50b828386fa0eb496486231ab509d600a811d001230bc5158c2b070e09d45f68367075a35ec1888b3f055a2ba45df92b5151d09d60c98177a63e047400a817701d210740178a2f14661edc3dc8fff0e5a401c668864b0f02282c4e8836b0ded05de98f8015001226346178a2b18560d842fd8bed02ee15ec0d7c4d90e561cb43998fff0f7220148c0928f09fd05de1b08d8f0d2e17c44549293167d047608e8177002a064c5f987a903e61d320c0c125178904c65c38317026105de7c1817682473344091847a82ef002400a81771862047401787b7200606045fb937b031628d20c0c193023905de08e8181002a05dc0d7808109022b9433d81f3178906be0bb80150f51060600a8009030206bc618802f0f6e400c9bd8a35031604720d7c181023a005400481ae83af0c5c4fc41af86fa0e7c0ae84f50dda30b4240841d005e2b946ad87b90ce619ec2f79007146230fc5e2831726024b241c98b8d0cae16d41b682bb0c7e0b8493b82dd1e2d06060c080151881060608e8177802a0024098841d0316064c50b413183262fb208ec01504ce00544c88009002a04740988c2d005e1ee43968ff702020c4430d813f88262f12098c991185a) (q (ReplayFast.packedGroup 6 0x1b6c02d8812830b0364308829482e74af4405408b8116061424c8172850f400c1678d451922079c05e80a92112007a0f9cd5f033105ce57e81850116490460181850f5e422c0f982870116062c0af818506de1a7415d83931aee0a245aa80d5222a08fc0b991c085130df414e82d918690a1e04586d718bd0a0e405873705dd07ce84581f3030909ce1b7917c84af175436b849d054220bc19686010d9e15c431e422d819a46b20d8c32f0949030611b835705a208b464885c10362030405f86fc83ab0d7416841d389d21d740544185830a074c0ea4251a24249ca0c2c251011606146af818d032635d4187896513fa2e243308ba084a3074c5e941d5957a0c3c566418583a607540c28b7683ab0c5c1b381d381161814954408b8116315a0d4c0d909d20d3a0d1c2bb267616746608571119504fe5ac8bd703aa2a7a045c08b031a04fc601408b95fa022c521411b804a0da434e817b0576185c11a82410351022e0d181d301161a7408d825117a604943b58c4684a3064c5e991d90e6e1cb44d18d271869046e08d8c5e83a7022c0e98bd303eb476439e880f23062d520e9c11b0346022c0e98b5917ae0a7c08f81f507de49c42da80251d5a1a4c09d927d1df107d661c8ceb19cd074e62d808b81160aec0e981f5254a03a20fac1a30116074c08d81f5187236a415d83690d3a19b493880e9191a49dc2da81e1021a0094368823f003e01cc8b183af1bf907d61c48193134a0d7415d83690d3a16f4693809b004a1cbc368911501b21d6411a86170353095c0d4907683a7068c045811b03a6064c0fa838905760c9c3ab827304a20a7c5aa42739d564004195425186d21a74139835d0cda49c42da802504a109ce2708955132e08dc2f882d71b4107d60d1819304e6268a0e9c1a301160aec1c4836902362d6414f8237244e064c4d2835d19d630e40e987550cda49c417085b52311074e5ac900302f2326405e8cd31891022e08d808b173a317c95283191535022e04581a30236317c40d81d28117068c0fa811b18be074c141838906d230d41ab84e102b61a742de802501160d2c159877316a90a0e5c48b1519d625920e9c3870d360e240ad8b55053e08dc2f8918322be202c406811902421d7c5c882870df6074c1598300819f033c06983bb003d07d60c981a3823604fc34e8a1b180a068c1448bb323b21cdc39681f513020a0c6938bef024a1dac5fc41f5980a04940fa4289834607ce0f981988507301459982890be22fe4090915e834704fc5bb8367027e046c60281a305060662144cc05166633ac5f78cd3017a32443b0828885af02f4669428386ea1a7416b830d193d068e50d8b7717f23aac39e880f09c20e1c36086bf23060c642f7867316664644541411b827e046c0d1922115b1068e08d9221034509ce1418c348347068c84541f58e962fe20d1c11b06de068c36d8e588347068c16e811a834704fc5f785bd027e07d44c081a306ba349c675872f16661d640db8273150507d60f9811b823633740fa411b99ba04fc08d869d130205741ba830b193d046e09f811b19ba2b6208dc13f06120e0408d8cdd06cd046e09f811b070333745bb411b99ba05945f785bd0346349c675872f16661d640db811b15050d9e1878bb28613268c09f8193180504fe09f8c5685bb0dbc938866d116a0b74184434f87de3a3425a84370c210cc606a833082cf120c60f413f827e059c61a833b81ae0cc627885ec827f04fc6ac41cf89e2073a195cc5f09ba2d520e7c15f07de035c85284b4810722d427784d12276073c309808304c2030c957800a865313bc06c926a8647332c02242dd8b96176c299413f95fa0b74191818b14860dd40c5928d1d0a1ddc8018c9f0d3a326409f830d207249cc624413f86ea327c34e813f061b13a4186413f86ea062c9468e850eee400c64c8fff0162327c1a88c49027e336c8c09273192219cc2f78119017a10ec81292a703d62a4c432831917210c8e0b38323031628b2191c2dd02ce30e41be8351073e13846ca83110e7e1ddc5e08b41200632642f38c28861b05741f7845285bb0b741ba8c9f02ba1a74185c3ef09de114a16ec16718690b6680d89a282cf315c57e8167064a268c0c58a4282cf0e7c0b3908a827f04fc5a4416782ce0c5c0f98b9c85af1bbc2ff413f989204fc62240df867e0afc06f42a981a6007a139cc6d05521a7408d827304a90b3e19f8328858708f48dd42bd8082226a15cc39520ca3c5c23586d4853708e41cc8373002203ac068820d2042338439088b70ce207b454a4299838a1e842aa4285847645aa141cceb16a909b617286af04d9068e56c809b130106860d081a30ed909ce5bb823506de05ea133c5f11b3901761b7805c84a7131422b41f1837240640f883c304a5093e6d8872a845b026c1278d26823b12fc08e41d785760b9a0c4c69d117611020c0c2d71b6d04fe270873e827b4064077822c826308e41c888d0824f34cc19f8f24823b0a741bc8cc682231a2c23a40ff823211d2056c2f91e85005e00b8035002a0c445f94017806a005c00a83b6806b00d405680fe806b00540048111023a30b40c58be7006904760c98111802e0054334818d263e002400a8017185a12045e28f97146103fe00b8015001203fc0c5818d04e604740888b72823b34244b8830d12f903fe07f8193002e) (ReplayFast.packedGroup 6 0xca40cf86e90d2622d406f931d030a03a20f2c19f0dd249c433685b5004a037c93b82e30696043411f801f01a2334a06fd2710b6a009445a833f01be033406885ea830b061430881e506450b7615d836308c90b5e84e925c85a31854343910485970b1c00980d919a50afe054809082f70aec0bd800305c101a603981e300d10a261be82888543343479d429ba5121ee2149c3d31f750a3616b82d084e73c142318fae84cf4c74022425d86ba12f40b642438b22165c0224221a4ee07246da41df867e0afc3388292833f1a7c34e86e88227005c1638331002500566b88df48027005416e80050522004a053c69f09de1062009c01709020d8c22c84f500260e0c09082fb092a12ec25e8c9d0ce6044c1c482bb04ce155489a866d0cce1a446d486e9135235bc05341138902004c09082fb0976005c22c84f50276044c6af819f04ba319a0cfc6df1e260ebc248411385f612f425d8017016e1ebc36d828d0706326439e880f05f612f422c829b135502de0c989a88027005c009938b04420aec00b80131abe0d8c22c80a7065600bc52787b919b2248a053c27305760d8c0ae8dab022602dc34a80a71c8e000c36881df033e090c29491471f32232c3b1864084e71b7c6d4422188b2005c0098d5f09ea48940c9832b005e293c3db87b9059e3ffc31389268027005c27a82730542004c43781e880270a84139801708b213d400981e98dd236a2009c2bb09960d8c34e92710cda22d493d85b50b96323417081e9190643640098243004a1b420f4c38906c6079c11081e9008a4724747819f1b7203c2150c2731422048c528428d9b56102c938427384e612ec01787b9002e116427a828d1ade0b3c491428d897600bc3dc90071492015c4ec4273a442293a133c38308b20bec0908495193a19cc78b937720c90056002829105ba002400a8273054205dc91282cb002e0e0c26d8267056e0a34984811918aa3e5c64a83ab17990b2e004827313350a860bb8267123a05dc00b8a3d0fd24e04146c4f5056e0b3c84a427383260b7200ac00505220b740048273002a0a3451d82a1185631340c98999056e12ec26d83630a3e13f2150c28d1476136c1b180170326099c1b7838105960a847c78f851016108c455882a8543121415042cb89fa31d416587b88703267c63a848507010dbe0c9826707060dbc15b91c5261202f408c84db0326099c27e87b9071e0d8c45583a71f2e0fbc2778bcd082e1b147cc428d9d66005a00ac3f9002909ce148800505ba002451d801706de09cc1468af310ea2bdc0278485075e2b8a146c2b7097a136c27e87b90e5a401c1c99391051a31321c9c4bd070631d41c988f3009e31521c9c4bd09b613f48e287b9017a1cb49c8808f07de13bc1c6c181082d09ce1b784bd09a209cc579859318ea221c57c427389a20dbc25e84db04e63d2427e8f970f6e2f241c482bb110e37b4629427389a2221c14f835d046e136c0ad8c531f1e1dcc40582b30eae1ebc139927087030ebc4c4436f8326266a1b3c4231a8d002619d8008869f1a7c42f42e785ce0022141c7790506418a1a4c72d200e145a195c4bb097a2492133c4bb107502fe2dd835f04cd013e25e838309b64c248e284fd009e02fc3dc900706550cee418834910bd0cae3c0851a86170c2c152829d13ad0c2e50e829f13990c26314862f1b390c166ca8ab082ef357c0bb4005800a2c62177c153029a3cd2143c387050d001614882dd032627b44ac84bd05de2d8420e8b4d000a4674793400589b63e5c27e8b27000a1eda177c03505de0ebc79342ef8326256425e89ed09b60d8c7cb84fd24422c9c3dc86f716bd0b9e0ae883085bb0a4400b831f1e810b6625d907085af053c0a48eb885a337ec0a28de8859f132c396900724221c543e28aed0202023c32b85b5109e10320dfc1bf26410ade1d7931a856b2ff423f8be882bf3e3c4d340d782be035c278923100160ee42e842a1875e307214dcf8f17b233444cc42918676005a144c4bd1ab621ec0a9938e84bb048c5ed41f5897a32ca060c4e10d360e0c11b83571a4e1cac8018fff0eda49cc64882b3056e0ad408c83050ce61b0c2fa85f304fe03020d5d0fd1bd904f63448683035604f20e3c347052506061f790d520cd05ce1bd8167898635ea09ed067077221f2098ce3326160f5471140dd80820efa045c07900ea007a02dc08b1d66016a06dc0db02a605546f240db9db2053c71d40d582ce311a02dc08b06e61a7402d813102be037411c904101aa0e5c2ca8e8f14d20a4487980ab034a15dc0f18067116e036c0c0849b26c50376098818d2382016c3d7808b00b6481c045805b026203740af83730dde0e3482e84f324e2071c12e8e8f02e604f20e3c66d03720dcc80c833f05ce045408680e3218236ec0784173a3ee22da06ec15f07260374842413180b6022c098803b00b61ebc09881730dca1b6c5218bd318be07d462b41738116016c15d813107120dcc336927105c216d4012825a8263066402d81bd0115016e954818d173a4a8c04592a900b60a6c1c582390022034446783730262317c39081c703da4784521405b81164aa4956805b255205cc1448b6917362e840c681f513f90a2602d92a282e73374954405b81164aa495692a9031a2e7402d92a9032630d45aa8a4318ae317c4d184c102e6460a02dc08b2552))))) (q (q (q (ReplayFast.packedGroup 6 0x49ca0abc04709b6005c6af8eb303a62b5c1d782a08217467443340b98656004c00b833b172a29cc3958fff23060d2a04bc02f0656005c19d800b18a500be0178017012e011c0ab801709ea07ca04bc097005e005c05c810b02af0cec4ce410b8d3a005c42f899a8173404439e880f02bd025e017800b135500be009802f02ba005c05883230326011c05c8831012d02e64188156805f00bc08580130172005c26980b102ba136c8bc8831075e16d418b80d797262e0421187dc8173064c0098017062e4044090900322be1ddc2f88fd901ae02e455f410b82ba136c00b810b1062005c26980b103262fec5ff9179075e02e42da8be306ce2b5a085c0170162064c009812122be17bc2f880d7191e105408580ce82af45d45ff402f82ba005c005802f008e0c8c4188c54805f064c0ae8013002e002c0178157062e20c45cc4157801630449218c00805f005c0058157062e2e9c0178423075e2e120abc0170162064c26d800b1822323c17d90110242120408084950e72400c39487030f6e055c2338501075e0f4c5f54083800a002c684895c8017029400540359f2e2d92005c0350016011c0418311172a47745b54035810600d45bd400b86de002a017c37b1fbd002e0418291000a079400b801305ce27fc0058a0309761c743be8793005e0d3c4fd42e7810600140f28013001600d427a86f1174617ec00b837901060a9418889690162134c6cc90df0b6a14d46a48b6c83cb020c01a801316f5020e173800b802e13bc0f28083019e002c89d408383ca033c04142e785ce062c1bb42e786ee0b9c1c9831707190e5e2da8d98871b12ec00b803509ea2ff450f82fb071a2cda1c9c035066d0e3681b90a70de10e062e480e50cb90dde18b8017006a260c684834f17f90dbe194801686973424625432b897a0bea18ec485075e2e0201ac03509de079406785ec861334241a542e98ae60c1a164c05f02710a5e20784b4850b03b406441d389a21a748ba83ef050a074a13ac0d90591095e46d819882ef073c0cc416d886a46e209ec32f2429035e6048317174902de31483ac810f02cc2f083732041011e00b8481016e0a44052816d02ee12ec06b80b10326021c4fa81211f2e353417d825916ca0ddc00280bd0c12011c14b4087802e035c26980b1016e0a4424084d702ee12ec27e87b9200e1edc801816d014a0c449bd91cb259227cc32b85b5072a44cc20683b909560fc409e86b7010e1b5206bc0d7016e0a4424084d702ee12ec27e87b9200e11640b680a5002e13d412b8d4d05f60c7400286ab0c1216d432186df059e257a12bd22513e905de0b68257016e02945d4416d816e0a440b681770326120426b84bb09fa1edc80180a516f602949bd8a0082ef02dc24084d702da12ec27e87b9014a005c22c84f5059e25a20b6c16d002e02c405b80a506122ea20b6c0b7052202940b68177140625ac13a8bac82db02dc14880a501ae27d45bf827512bd035e05b8291014a25a42fd8a00816f005c17480b1016e0d6c25d848109ae13f43dc90070d5616d43db900301ae062c0c983f9062e287c17d816d166d0ba606b80b706b612ec24084d71a1213f43dc90070d5616d419582e90dbe190c304834b92460bec4ac432b831a0ba206bc0b706b612ec240801709ae13f43dc90070d5616d46cc80b70976120426b84fd0f6e400c68480d712463aac4d5425784ae005a05bcd09065605dc05b432b85d20cac19bc31718190cae00b832381620c262ea8d2108aa323a174cd09062e260a06bc0d7002d0aa68018fff10a50a3e05182a8830b0d5425d84db075a0614358828e83bf0e640ef41a38722463a068c363034501a6068806883cb132c0f2428581a6334a009c2c70025028e051828485bb12f436942db996200c2165c4ef07de132c0f280cf07190ade15b92f10496395a15bcf57100e3e5214dc4db053613f2027c96d115e013c5d3412b8b8604aa0c2c4bb03090ad68c085ef1b650a8625e82b509fa1ee439683492722023c8ba8c0c845f08bc3554261894612bc42a40018d360e1c0d0800080170ccc00583b904c109be15583ac847f3c2c7e9845d1f6d06ce11b8159036508864c887b1128907960b08435014d07262998f16837f16d40128402833f136c27e881506a2136c27e90e911ce0aac5ec418586120eb20b6c60917e629fc8998641066e152429988a72629000693980011921044e21e840281bf112c15040cd85b609ba052c4f5058e004c08980a500761dea052c0a5058e0ecc00940a9a00a3652052c01702260b1c00980a509ea0c7c0cc838b1ac1029618f84f5033e044c16380130332037c05280a9056e0332054c2bb07160d8c05481e105aa483452d81bf015a046e068820c81530aec1c58363011a4d4416e86c50d061a248b180a90122007c0e486f8819b13d4163801302260c7c0cc80df014a0aec1c583630dd24e04938866d116a03a42da913505d2078416a920d0202061c6888231052a19cc2d281190c6617bc04780cd15f605b424a84bd133e25242348c9d0f460c743ab811a82db13f498487b9063a1cb43ab816d02362522066d381019a05ae25e8922819b13f43db87b91ffe1cb435e816b124d029615d838b06c602340f28e89078a0b44307822111e9023611f80cd07e6029404640df863e044c163801309ea06641b1838b0596) (ReplayFast.packedGroup 6 0x73e0028a74835f0014536419f800a26f20c2c005153905de002896482d700144d1415f800a2a7a0abc005125d04ce0028a9a82470014214410b800a2d0207fc0051665039e0028b5481cb001462b40d7800a2912061c005148d02e60028c38816f001463040b5800a317a052c00516b102860028b008133001460f4097870e13843f5880b0e6e336c0be867301fd021e2708cc4810715140ee40578d421a8c022404f8a9621e2023c32d1d2100d6162801e805f001451b8a4709ba27a200bc2a90eed004e3cd8ccf16bd002e27284b4801316ec2dc8ad4800b02940028017001209d4004804700ad002600280090662005a004c013002e00bc00280350016136404189ff0012280c0278da508460ebc4fb404f8b6a16ec04c89c88013020c00580350012004c0178005002e021c4e4835d06d212f427a89fb0246326c4f987b90e5a09740b78101011e22d406c804e8107002400984bd0016107402bc02f1729002e01a8013002e00bc0058ba7140a020c02b87b9193602e202bc013005e0014005872d200e1c5402b8aed011e399456240838012004c005802f000a005c5d68087158a0d741b484bd09ea2e642408c9b02423e5c14d87b904b22dbc080872d017a05bc45a808f009f134434e83ef0c2e45e41d782610b9612440618f4a806b004c017803509b2020c02789ff13ea0b7405b8288810700bc009803509b2005c002804f13fe27d4501837d010e0a244e485ef01b20aac74681f5090227ea027c013097a005c01785fb083a0cec5ba403580162dfc2fd8a04802700bc0098968805f020c01a804f002e00bc2408485075e0cec5398359097a002c60e8c17062e06bc5f1818d144900d601a802f0902005c19d8c50806b00d400b800506d20e2c02783591a1229cc395833b002e22d4268869d000a002c62984d9039e28ec04b82f31795013e00b802f002612040404035802e134434e801309ea05da017c03509b200bc0278013061e25da027c03509b200bc0274001a006000204cc0b32059025e1c3869d0722400c7ff92b10d7e241c19f8345048219cc0f686f9011b030c3fc40818676266a027c04f031a00d40408013124502060098005254a0c64499404f802e001419880131e8100d600b8005006a12f4539872d0f7213f419d801700160cc49c040358016004c4d5402f897a33c427e4013801602040528013005e12040ae8831172900be0c58083011a026401780350026029402789c913fe09bc501404f806a02641be802f002602940058081012e013c25d8ba51d0a1ddc19d900326f62e5a04bc08d013200bc01a8013014a2afc0c28ac2811b0264017800b010202c4002808d0026134c052818b0b9212cc1c080b5012e03940d3910b0b6a078c0508295097617bc50191e516d902660178013014a002c5d684bb0132062c06b40998016020426980050702026206bc0a5002600d4002800b158a2eb450282d906f64bac98482a7013202f408c928714f1028601a8013014a330c3dc900701ce280c7cb8b6c813300d4052800b11bd013e01a835106fa136400980a5000a067c83d82ab13fd00d60c98013014a002c04080990326004c052802f16fa12ec0058b7f09b20204058800509fa1edc3dc90031ffe401c01a8ab921d6015c34b8b790b6a011c0c58b75226627d421880a1009d00d60c9800b0102134c0c58381006a27d204cc485075e2dc2017c00b01020c8c0c984f50dde00ba041c3b30009004e18b81930106004a027ccd724e6336c6a88bb08027004c027835b001602041cb8696812f0dc4810404f801602040ae8099012e011c027409980160204191804e812f20c45ff40838016020424283af17d1013e005808109ea1bbc19b802f9a0a0dd422a8c9e8027002c04c4005852200144f680050026280400b8005005e0cec0b5800514760c24017c013000a2804017804f06b6005c6cc80970b6a120434b404f805e001418b80171b3216d41d78193070a13645108a1506463acc50e830b08464322017c017000a004c0058a05067628fc684892703260c5c5114005809e00bc0028083097a3424539872d02662d32041c02f12b2005c19d804f005e00140c983af010600140238317202e2cd42118b2c81070c5c598404f805e002c00b804f01060cec5a8404f801600140c98317167500be009802f009e035c25d841d09b6005c19d815f06921ee418e84fc81af013c017801301ae005c085833b0976133a085c4bb083a1a9400b815d0326366404b8d7d106216d4875822f16e9035e017804f002612ec20e84db002e042c06b89671f0a0ebc211896081af005c0ae81931b3220c41d785b501ae2dd2085c4bb083a005c1ad8097067626642f880bf1b3a33dc4a14097802e05740c98831062e2ff2027c02f0706004c0278097008e005c005810b01730cec5cc4097809e004c0238017001602e400b800b02ba064c4188b99062e3002027c02f0026025c25d82fb02ca0e0c00b800b0216013c1d784851709042e00b83610976136c0058a73020e1cac14d9003090a05fc1d780bd005620d460e4097805e12ec1c1801305f6005c005809701730cec4cf4097802e002c0ae81931b3216d404b83171062300204bc4bb00162dfc38c8ba6805f004c0178097017217ec023801702ae057c0858b9682bf12f41ac8a73020e1cac14d9003029a)) (q (ReplayFast.packedGroup 6 0x2fa418b8b8282eb2fa41bd8c130f362b9c35281650b7206842c18217151a0a940478b3d03e2066c8c94125813201740cb8be880bb02645e7827513160494613834f04ea262c0928c2706f6026460c8311062e32645de8b8320060c6c1ca805d151a30940ba87e715cd09d60ca8098824b05e4514837b01320d4c13a8c251d660cec27d8ae718321ddc09283a11fb236545de82a7167a30842958a8c84eb05e451485fd013109be0ca898a84c318c47f7422da0b60efa10bcc250bee262a0fac3631c8d07b632485a70cf2227a05fc4c3017e0d720f5c05b067d071e1cc8671038d04c6098827d04ea0a1c71241cf846645141144003832e000a0e6cc6519b629220c6c0570df106160f185bb01c9000e00181850237046c18c8132830b063414d81b7254a02d20bdcf9d0c423e7a0abc4c900b5046e0e7831904b1033632a82c5027100ce0f9915f0141002e26383ef001500b6120826f02ee1e6c130400387220d8c15d81931b52065c02d8003020200b446582d503d600cc145817b0cae3d6c76e8157042e03bc04891150e4219bc8584033805a232c0f681851f3100b608d82ff0776046c0f081eb000604040cb805b1b52064c1b1803b07221b14145817b0cae3d6c3268edd02ae118437482170a4e03bc019855d019a00b40fa80e1128905ee0f582bb05c231a40bd411b8006065c02d818d1b520aec1b1803b0722483408d822d0d8a0a544db8d11213a0b8437486c50c721a3c118852503990a56362805b05761a1437485270aae1ffa116c2bb031a000c0c2811b8aea1a348b190d8800706341b1803b072208b400185750af20a54076857105ad000e1b182bb045a0b8c326855500060e4437c83470772046c95042d785761a342bc920d04620b5a116c3631c8e000c4658f9903d607b48e486d10516061615d916306c60ee415d9163031a0e4411690d9022a23d20abc18501c2055a1ddc2bb22c60d8c1c8822d190607b41dc8edf09510ee615d83910006391c17185552392199c37c43b180823df21cfc4c51e45088611089a8871b0e340a681551bd50e3677381491c050e061c08eff029238921c0c14d02aa37c21b6c36d0aca159c777814d1ed90db61b6856d1de205347bc436d9f7e053478042558d361a6405b412786d609a4093826480530d8412a802884db09b43d7401786a6005c1d0436792364dec4c6435586aa0c6c550435586aa2a121aec5f12306457c843851d101500a6270869b00510d5618d8c068687150c10a809c852721b43cb42898b5e1032143c27d07a238da13ec13104ea0f6c1e78e2684eb0f7c1ee829284af14cc18141a186aa0682098c13126160f841eb8fb0843b087454341d786d6075a12ac4e125bd08d618d8313176d087618d831114f907962a98d90834330cc3a2408d811a011207fc0ff03ca0a941b340ff853e0aac07f418b9f4e4b5c7d04179831e05e41cf80ac82ff06340564179831a0a220b8c1c31a6500a60ac85b90051057602d81f4826b1234043412f8dc61fba096c54d05c102561ae817104a900063c085f70a721fec04a8103000104a629085e4823b047475a814f1bed04760a481451bc5005600a815502a6375a087c66313a216ec5194109843a28ba001c34300060b7a056c381071a09d418b8259025e09d418b8259070204a41c681e3015a14ac12b80e702d6078c02d833f04ea3f640d082cf0ef102b613a805b067e0aec0ae810f06da062c14d81091dc208d4056811d01cd02b615d860903c2335416a8727015a0a540c38554823b0e547ec811d053a1ddc198883902f1042615d810f00b60cfc13a80b50a26039c7ec811d0eee0cc41438109076104a60728275062e09641c0838d00b60cfc378812d025e078c094829b06f605cc6bd816b097e0c7c198412f80b60cfc15d8d2f06d606e485c86571c8e09f40b5412981ca0c5c12c82ab111604a40808153025e039c16a8e211f3601ec428412f80b60cfc1bc811d1af60cc426183b102d504b613a831704b2016c1c682bb0702053c0a4812d19aa05fc073412d80b60cfc0728129053616cc1dc81e305e604b409a83ba8253016c19f80e5025e04a41dd81e30b7614e40c5816a8777016c19f81a5217207c40b543b980b60cfc26f837b0b663cd40f190b902d50ede2cc82308767016c37843b186da327a1d6c5490a9e191a0d0c33104ea05ac00981e282ff09d43788d6901c903d62dc853880530d8472d85390bee1fec0149003034205f407a817e8757174c30f86290c623faa148c0d705ba0a4472d82d8865f425c20a40d5865e47c2002c00501a904fe002813e80b7001402d43a9800a40e21cdc00510250e5e00292d087270014575438d800a422a1c2c005243d0e0600291c086ef00149134375800a2f1a1b7c00510ed0da600288fc86cf0014557435b800a27a21a5c00516ad0d260028424868b001447b433f800a317219bc005186d0cc60028c34865700142154323800a121a18ec00512e90c2e0028bc0861300145e942fb800a2f52179c005188d0b9e0028c4885bb001448f42d9800a28b2154c00514190a8600289fc853700145214291800a2902144c00517c909d60028c0284df001455e4261800a2e2212ec005172109660028b9c848300145cf422f800a2b320fac00515fd07ce00289d483cb001456c41e3800a2bf20e9c00510c1) (ReplayFast.packedGroup 6 0x2bbc15a8b088673061419f42b58b722c0a139c2732509093631185a704f6159c2fc419d8b7a16e458441039ffe0ad2049c19d049a251404981030de508866e183fd1c5106a686f81a882570ce41d08779200e08841ae901b025630ea1aec34716050d461bc87cb12221e6c4e3434f9c7209947de4349863627021a3caef1ada2c221a1c353264909b67e68fd704da3eca095caef187e059c4c84009981a002456d85bb025630ea19cc35306a2251219ace731fce0ff47e5432d9c6211f471c418f86fa063a18ec00304690c2e6d4819885bb0b74072429986d60a6216ec3930a4603fc7d34145828a08be0bf829a828b051408f817f05ba016c17d83a90a7216d42dc85bb061608bc0598335138a109a17dc0d7023e0bea102c20503e10b7618e811f05b90cae8e784468647058496242618c5e0982139c32d228508fe11f827308be116c77e4319875a4daa189d2051d750bbe00b858085170a2c6ff82ef02aa3cc2187c30f050d0a2e1898f2d07ce3ccc2af831905de3cc419187890f560a2a191c31905060c4a18cc45905090c4e1778f311e5a095c01841158ada0452187d0a105290bbe17783e5061e37fa177c2ef1e6600c412d8f2c85df0bbc6ff831309120a12189c2ef1bfe0fa424888951a0e355a177c2ef00610c3e226814f1d790bc6207864e854f428415342ef9e5a0f8c13241d5961226a461f82370b7a0752173c5a10e6d0aa61548313033d0b8e225812485bf0e1409942db81421e6c05c41f3994e0dbc050835d03e5030e17380c32022029216bc723050d076e0ed87510f160a1a162c5491dd108b601b822c85631314876417985b60adc12b8178855b0dac1354071879a01c2153c3cd06910a561e6832a85170f341914287879a0f1a141c3cd212501b61e68588802301b4008427d87ba004213ac483002109be1ec801084db0f54008426587a6004212dc3d10021095e1e7801084730f7c00841f7872a095a0f2c36305bd073e03d83b6810718d4041404f8ae6013a0e6c72500b506ae0ab936282b3056c0d540c182b203020e5c0570ca106ee18d8a90831328ec6258bfd15ea314c21c8188831f1384177418993362bd41928c2c81bb152406e417b81da001a0bbc3610d321c043c04151855a0aac1528a548297052c14d80b509c20c241bf825882970c741878176828707dc22e845b1df1043e77981f708be3e1a084c10f0211045e00b86ea806b0eac30f817b0c3e18943158fa2802b00d400a411580b2345a03bc07700e6007a00cc019022d043669d8155268103e61328155267902760a1809d028e05446f9409d9d9e3ac40a58dde80d33bdc78286291e21005e00b83b5002e01a40dd80ab00b601dc13485dd218e073a034c05b002e02ac0cb8519038604541364049883e004201ac145029a05246f0402397460c5c60340178312016c75985dd02ae431c1b981e5091e240c357802301d601241318017006a03dc0d28067024a08a41974049a14a115a01ac37300b63acc0f281890bba008c0758017091e431c01a832f024900d61b9805b1d6607940c4846f0046098c075801712061abc2478ae10b9a08cc0518243082a08040e580690d2600d2011c01703120dcc02d8eb303ca240c357848f15c213940c785b5004a17341e68197014606548638157048a1a742cf80f1087e0a3c21a84b508ae103c086889b01f2049404e825b1d262a241ce81f906da01241c082eb0fca0f1c3c387670f32073411c909f0046392c0a68e5c839b2e8c195831705623d8204ec125079a091428c8243202a19cc04e89a718762e8c2608d310e563ffc0e6409d83f2027211cce071c2618a4705409d87020e3411c8d3b013a009c85e4239871a08e43148565126e0996718814d1be508e611c8e3b029a37e211cc14906863c6200bc18906e6016c75981e512061abc2478ae1031e065c0518195218e055c03a807b01160f9c077843508ae043407b80f9252e099419c8239095a39d454389c1154a2a844998a6f10b60a9400b418986e6016c75981e51b2219b40c4807b01de3a4c134418980b613941b98eb303ca3644247866d024a09bc069820d01d6062413485911d2509be09284150b1615bc0c441e5a13207941df4249801a003c67f42478a7a0b9211ac17f0331087644681dc842f36a41cd41a1896e130c2608cbf066d05e654581791ca609247344179848e092c79f417586120c3c12c4131846a0872037c06f002104961f58131002102f620190988133063c0bf405d832602b2008c099042e2fa40088ae7024a304c02e8c21064a09ba02ec09900ba3094371821703422fa202ec09904de05d4008c05d184e05e451484e1042e2fa404c819513160d4c0088b3d0e7e30848638c25050602640ca898b00ba309c0bc8a2909c2085c5f4835300222cf439f8c21271609f2008c21717d202f406c8c25002232b205ec05d184e05e45148099032a262c05e87df06d609d205ec80b0e6e460466d8c9124e617bc05e82f120860e445de427d813206544c590c70ac2309213ad23d1705085e0cb809880bb026413a898b042e1b6402e421784ea262c04c819717d2068402ec05d1849068618b87af1705017604c817500ba2f3a0bacae7024a1e6c609405d8132065c5f481a1184201740ba41a18132065c67286dd167a06842d087372022306478f8cec8343))) (q (q (ReplayFast.packedGroup 6 0x2ac2918fa71fde18c47f040ab812a016c00080d90156060420a40ab811e02c40b585f703d5028606b915f016d00b60008005012a016c30c83290a460842000c09501ca05fc02d81e3015e05ac016835b069600042dd85f70f36029404782cb021500b60bf80af072e05ac05081e300b60cfc14d80ab0202041c0168258815f064c050c09501ca016c07f80a080030d7c04a80e50b76056c00040a1876608d416e8005012a3e84072805b1b323e4c86a86251f5100b604a80e5070605dc65382b3035a0792002c005005a05d2002c0ad01a2064c002816b03d607c4050808f1a590016057819302d6001408080aa800b0014068822302fe00b41b1832b044a15cc04a82e5002a122c7a240af800a0344111817f005a0d8c1958225075202bc10f80e11d5e053c6f740e1800a0344112809501ca016c314862f023a234c6fc814f1d6d02be080819302d602ae04a805b067e0ce429c402d800a0344111805b005a0aec056819306c607d40b582e10202195c070833e805b05fc016819901a200140f0802d012a039405580ff044a02bc710805b05ba079c2b9854900ae05fc0a4814f1df63b2c18690d8815f00b404a83b28157034400281e70446025402d80ab06e202bc43588bf0476069c64f40ab846a00b60028573012a03940c9816b00d207ac0168539075e16e4198402d805a0254068819302fe016c14d800503c2039c111816b03d6441c39b80a307060d940f3857300d204041d788bf1932041c05581a504ba23d4888402d83d6034400281e1032605fc14d80e7012a00142b98069070605ac02d83af0059034616f8095015a034408d40698a92166a002c10f01c603bc74b80ed000a0254197400581c601ec2a480950b3615bc0c68549012a038c03d859b0ade14a40be817f02de1244002806902d205940fb4069812a03940bf83a9027601a2087c0e3012a03940bf805b02be06142a4807b0b3605f4294856f0252043c0c6816f075204ec24880051e1e188c788418d812a016c37480ad01da09cc13b80e6821f0254072805b021e05bc3748fa71f5218847c9416f812a320488283b2821f05fc09d8491021d057e071809502be05bc0b4c0950a9201ec174415f81c602540bf805b02be1ba41d98395030a152403d8ee902fa44140b44185812a038c0b7c3e70b45057e0af80ac821f0bb4087837482d30c0c0b2c2c10591038e07180ac82670254072817f00b604cc06b415f812a085a0acd27325c202e205fc09501ca05fc0cf81d3035e02fc0af414b812a03940bf805b01ae0bec099c0b70cb20d2a071c193012a04cc1c5838f074607ac0718229035a052c89b839a829705ac04a80e502fe07cc0734133832605fc2a4814b02b24adc0998ec111960c2c8b4816f0a6505762da85ad004a3b82099c14b02b24adc2a4813306ca0574348871305860be42da8025225d05760998365074e052c0ac92b70a920612099c14b02ba04cc1148159256e15240bf918d02ca0e9c0b4818586020c1c60d865322d205be3638ff482d305fc68a909c82cb0e940d88f1f2139056604a805b0dd2085a0a5c09500b6052c37483a706c60e6a0a5c17500b60cfc0c9815d026608a40dc81ad02d60d8c2a4809501ca078c0c28ca7004a14e4073810103be052c0ac84490319057604a805b03f2082400e83a30dd2152c8fc914d09d60e1404a817f01a20c1c84e929882b3000c0bf859105a212441d4800502763c3a0a5c09500b604a429781c6803b00740a5828a803b086400e414b83fa0854703411f84063daa060cf81041e086410d80311c4622647d84095846202d404a822e81431efc2da8204812b02b416b809503d605fc0b2814b058e0d1418491d9023e1cdc39e915f200e203c3e28aed03da336a04dc5f50be61dba04ac05b067e02b404a819302d60d8c15d817f19b20684056809505760d8c0c9816b0462336439b800302b205fc16d833b0185025602d833f015a02540c9816b014216d4012817f15da1fec801809b01820a84755883104b9030605085b5015a064c41f816a813708c405a4095814216d4056823102b2025402e816b02fe016c00180e706ee00b60d9802c812b057416b805b04820d5c00180e7046e05fc06b8337016e026c260810702de093c04a40a1846205fc02d80ad0006039c1bb838902b201740b5825902d202840d980d706d20574060833683670cc40d981e2814305fc1bb805b016e02840d980b882d308c405a817f053601740b5825906b20cec0838f1b011e05a439590031d560bca0acc15904634894056415982fe05640de819902b206f40b5817f03d6168405a81a1864e0a6a0acc17f00b602b400180e706ee095405a938b032605fc14d800301ce05ac0d0825907120d64698872b20063ffc648918105020562095c3ad2645038e1048132819713b406580e305a6488a01fc229046200fc8c64111854e0a1a040c6dd0102400c1b787770e3a0c12040c37b26f602040b385b30232047c0884081a6f615fc1bd86a515620a9438e808102550dbe39b90030eee36543a28317201e25145608a6105761d6c66c411192ee04444cd40818ef21c7c040436d87ee114a174c17d05d2166a0bec5490b4900a61c3802881530dec054817c85af064c0b5414380b20b5a087c143021d0d7622681248423190401a80e480e3009c1088070856b) (ReplayFast.packedGroup 6 0x2d404c80390322152c027805503a200fc0ae410d816212d201cc01722a615bc0868068803300e400c80ba821b055c05a8099018602e434e8519004623bc03d822903c248740f380b10fb216bc0a3813d002a043407c926f0c5e11140e084b4828f427409c8c8902d9051621890ee823724344e189b90f3626ba069c0d30235050605d938920c102ae05580a501c904ce8078adc823b3f247f282651c89037e219864d026501de7618e3080e301dc2ce401181be004403882651c81037e7ed8fb904de38d2038c25b002100d601a8070819f033c0b0817680e300cc05a844d08961c3c28c403580b600cc06f80b5005610f401a840900e2146206fc341066633f428c4071889a112c06f83150559009e01385410e8601c206ec01b0c8d01f60a98e38809310f4005402182a63b4a008cfc3047238ba007cc0f1d56287a001c00f01da039c00780b101de00dc076802d0006415c48480af04d2028c20a90a5023605e40a083ed128a0404010811d01861864362801115de03740af807d0092067438b82a503a9008600180b1015e028c04c8033005a0084008411d8006003c05880af0146415c077890904d20264019802d002209d409a40dd80663034004853881a3056c67d407d84ea2d32001c00f00060cec67d4061802e49c467c4003801e000c19d81448007018405b800f006e10c4730809900fa00ac00190570455000e05b8e61006e054400188f520890186218800f006e018403e80d103c2026406e904508e50376007806101a231ac0a2809501de00ac0d440d1816e10c47b1400f801e03c401e812501ce20a2056c0990066287a010c2750159003e06880eb013204942a480d302fa02441df800f023a02bc06b8f370ae2060a007c1250a920efc06e800f213a008413e82571bba051c6f840d182fa02bc00880d082fb049407f82c5017d05de21a800a82eb035c86c41718c7205aa0b7c59f040102b64cd8bfd015a28ea0b5c0b1015e028a009c29d1686004c4ac41699a1e09e4103874f0ece1f520b2c56f00d1057e13a80d71895057684e8014813b33d403440939f963e2c7518d0f1ee101be6068add13061e6c5f940219a560272008c01b005a05740929057105203740af8021007a0adc1348aef065a004403781651cda00c47678fcd036a024c3a04165869e09941fe8e6682bb006c077815d02ca415c01b9099056e09a4577833504b6399c1fe8fbc82cb03b4162841482bb03bc00d8e6d19f605720afc63b00ee01a20aecfaf1f163f2c82b80370abe00c484c882104da415431687cf042502b605580ad18a6063c628415b81da039a0accd8308e5054604a8163203d052e1058f8c8103054452c829f14cd00060408000828b08b400041418562000209fc313000104be0978000826b0624000413384a60002096cebb000104a61248000823b0ec4000411ba15a000208cc39f0001002e0058000821f04d40004097812e0002085c889000103fe0ec800081cf202400040e59aca0002071c58500010386481800081af0cf400040d587920002068d1570001030e5708000817f347400040b99a16000205bc4e3000102d624780008167123400040b189ca0002057c4c5000102b6371800081571b7400040a589ce0002051c50d000102862848000813f141c0004095898e000203bc2ef013d01760c582611d3a3f6a02dc505000100ee0008577098e05041448044806b00ac0894033832e0002017d0d91d9900b60ca80008037142c000400589120002001cfa50003006c000809501ca05fc02e816b015a000c073800505360e0c0f5802d04ba404439b90071cb60b3c198402d83d6130c79082f2800b01740b58001000a041c12c400580ba0cec02d800102d600b412080050a7100b60b5809501ca016c19884c11a621ccc4028e5b067d006e0008174800b025407285b906760cc2000c001037a08d400d809500b607a40c9816b003600b404a80e5028a052c01a8033000a2bb4813802e806b05ac01d802d012a03940bf805b0e6e1cf4803880f1cb60a4408591830171001600d802d0296064c0b58001012a03940a28033040a02fc00281ef006a49cc052813f015500ce01d8001012a03940bf85b50b72056416c4005803600b40008119000a064c099816b0b42202c39b802f00ee00ec019800106d6025402d82bb11ea0a6493f8170805f0254072817f005e49cc06140778002046401681330b421cdc01a927301690016019800106d600140dc8d53239e01da01ac17f0551006e05082df006a02841c7817f005a00146d480a31d12427410882bb007600041b5809500b616d40ae80250bc6006c09640a38d961b1415c403581420e3c04a80e50002001405180ef05be36a478b86c5006a0b8c1ae826303ad02ae1518eec814700044e280a1071e028c0e180ab00360aec16f40ab8002028c0e280a1071e0dac135823d03920b7a051c03b00020dac04a805b04d203540968d32814300cc000836b000a028201dc03300020dac002803b014306e46a98077239e3b7a01dc03b063e08d201dc2df000202cc4e2802d06d6001404a80e500b636a415d83890dd244bc27782b90d8a14cc2ef80348067028c000402d800200ec0564001800a0254072802d0b6a016c1c980350bde00046cc831d065205fc0a280330b760282016c005012a039402d802d0dd2)) (q (ReplayFast.packedGroup 6 0x5140198bff12fe0ebc5f680f517f5002e1b580430a92000c31c858d11221054431828e8013049400180091c32002c0068639039e105406c8a6e801b38647068c7318e204942a480050006054c6ec8041005a028404f85e9075e110c22a8453058e38540158f3d1c2218bc14a8c3b0f2e1e7486187690a22170c157400b801238647068c71024a0014001800b0c7202c40a9802d1bb2010401980a1075e110c2f48015237239fc37582430d8a4c72005ce0d0006384c2b2827f0c52372c14a879521220a0c22c800302a637641da81868013049400280030ada01640a1802104f60c3c08882eb04e209e430e862f07f2004c004800b01b601040c380cb11fd002e17581250006005473f910f043a03ca004cdd51ba6005404140058006001400480270036002c70d8c7f001a3714075803d1b9e00bc07c8077013e03dc2298085003e019c7058d1b04f20082006c01b0016002404780f118fe009c01780f900ee027c020800c804315b402c81da8017034400d80050006049403d807501da03bc0058fcb1d4639b42af805300fe0a1c3c3878d21f21d4c063809304e24134416400b8006006c092800b013e0024013814d00423c1c6c68153009a3b42010c01b0132000c092807500f6008401a81531d8e05d40258f39006d0086002855f00a2006c001812501da053403d8153043600847408eb100a60a1c3c2878b20aa1f4c41087c100623d6c7844021800a157c028801b00060494076814d00f6054c10d804b1cfa014c03f834d050e3b143c387890f163ce487c879f0fa6008406280c700da161c22d86590cf9012e001801b024a002c03a807b01323444822817500961a2c339809110ba2a92028c01b00060494077814d0016027c00480271c9a32ac0a98e49009b03dc1b6808a8097026407b800300f201d403d91ff21b200b42f4814500660aec34586eb002e03a2024c2e726f500de0a5821b0c1900d677a814d1f15006e004801b005f002c71a40278006058c0b0808b18f9004e04c80e3027500260a4806b001207e468d80131e72019c04c81750432053c763401384323bd2004c14900d60024024801b01f100260a7800902d6113476a4009805a02640a78155000a013403580030036027c05081251f163b3c6c48d870a9201042f4845508860ebc22980090026187431d86391f9a3f3c01380311a1a1d8c12290a31ee1004e7e882c71b0e3e2c015914d1e7a3f4c06b8fcd0c9204ec0c393770a7e197c1758ea31ee21f8c3bf8050801300b40aa814f00363b3c2f48d871f16028404f80330006166401586eb1e7a3f343df8009056a0aac00981b7094100ae00b8c59035500460708002801b114c044889a800b00340028e2302aa3eba006c01b1f710016005801b0022003400240119f5e00447da815308aa3b32008cfaf000601ec00680111e72053477e401181a23ec429d8f8100063dac86885870f9a1dfc68780ed1d3d00367c08d670182047a002c00301323ebc03a807b01ae2a5c0a9802f047d000e00280030036002c00840058056152400180350b1e015c002843d00b6003431d81bf013220a484e804a801b000c00d802b0006190c006854900b600d42c78057019e17b2015c003000a0174414801b0252012a005c00b01da04b2005c3e5009600ac005805f18d600da005c04b00be00ac635800b19f5012e071806900aa000c03080ed013a012a02ac0030056360402a803781c6000c01b843d00b6012c05e864680ab3e2467d845100aa0fe407180ed1ede089c07780c91d4207ec735406980d215f40084069800601240398e4100d215cc2b88e191c5e047423182f5006a07e4069406980e639040348e2f01c60182005c549001501ce0a48048801703fc005816508661742024cf0d00e6340468180b91e06095c0248f12817302d405f407381c201cc6fd82651e0501ce0708f0304b633ec78a4065943e0484032405d82ca03fa025c02b089a112c21e803500b600b400d801101da00dc03980ef18d602f402e89a70172012c7ed8edb1d523e8473b810507fa01fc12582930245012e077801b01da012c76a8ea71f2639c408381691746091c7bb404b81de006c01a81f904b63a847c48e6b009605a4142853d1edd02e67f08fc704b63fba030c0030172018402d8113022a225c08c825b18fa03740184119912e321406e8e04822b018405c8003006a06b4119411380c202e4001803500b609941378d8d1b1608cc06ec00320ae044c06e40d3822a1f6a030c003006a018402d843d0a92163c02b81bf213218ec04c909d089a02e414640618006034c006806081a7000c01a85490b1e015c02d8f1b03fe1014069804e817303b4001805b0bda006c0954091812204bc5274091805a248c0018033143e0ebc518879b13b20c5c500831114221f9c1a44065a62e303c1288a1e80c3006c321405587ce00d4001404f82c20afa01fc0b5018500362b781710a92015c02d80b50c7202bc67d8829063210f40068091052e03c201cc171016a152404c909d077d00662d58c3a802b15bc034801722a602e400a807b20d606ac28c4015802e454c73c8061007e15bc03480390166026406180170d3a08a400a80f1081e01941068118802b02cc01680eb0032005402781e10e19013e9c490f7224604da01fc01722a649c201cc01722a649c42b78069002e) (q (ReplayFast.packedGroup 6 0xb418d8317000e24cc0dd8a770012073455180970f362a5c0248a60800f00046218002800b001c0028003000202ac00f8015006600b404c8bf3119a303c5fe84c1070e04847908eab00ca457c5bd87370e7a005c1b59007101e30343ef87c515da336c59b853f0c92026a003c003000202ac019800d181d0016019802d130500060168005000200cc4c14005800e000400f8015005a002c0028991133635b439a937a800b00cc002800b0d4a1bac071400b800200b4003801f001636544a280171351002e000802d000a002c00689aa8017007c3bb900326f60004016899a800b00040168021135200140038001002a00b404c800b0eee1de480190071ada0d9a005c001005a001c00f8d950e3a25148a78958800b15fc0024007800200b44d34001800e00040198c06800b000c059800b02d6369c076800502b23d32006c01f003a000a003c001003e0054019802d01322fcc003806f15ba4c5c675872b166e400c085800f181e0c8409a4007802a00cc0008bf3003e000c00b8c0d06c2358c2dc80f500521fec01285f70202041c6079003011e2dec8a78127166e0714808800717f9000600f80150066000c1bd800d000202cc008808718820c940b581171615004600180010166030c008800b11d50046000800d0016007c1bd801502ce0c4418b8033178a2dac80781310b720812005c0030afe02cc78f868b11ae369c8a5852502f5001e05782cd1e6e229a000c011000200341a980330dd6005c00f831b062e0c44003801320fd001e00b8033005a026409a4001814a006400d82eb001a008434f801f002a0c5c000800726f61cdc80190070eee0d1c1a182a5001616846b68b8c80030c6c00f802d11422a5c0008c5080370034010801f00660c44477801b11d601245e54021807e000a00cc0e50005003600a8c3b001a196c0808317174600cc00c84a0801b007c18b8ba300421cac39690030ef24dec1a18c4b0066000c0598c6509420d54061800c803300643d9835480431aec019800300462c0c00b80208047005461d801f0066349c667872b16b612840818354803f02640168923000602d400f80990122005c05680151462292419289d8803f000c05a80330132024400f80218dd6038200fc099000602d40488a49013202b400a801f004228cc19289da8043026400180b50122005400f8109015a00b42618aed0bee2014047870b06361c7408d807b01e2036400a802d01320d446bd89c6803f026400a8a310132007c08080f5149d007e04c8a4f0132000c05a8091015a16e472d85f70a72201404781070e160c6c188871d003e26cc4f9819b13bd007e00a8099024e453c0dc89b0803b0e1c087401b862200cc016809917b622cc099817312ed004e04c82ab054a27645308b0b15822b3c2898ab08017002c5ed400d98c61f9c34582d522a9002e5af83bd175100063f3800080132a9418d8c0e800f137c09080a8800b0014003806301cd001e00280e7003a026409c80fd000a013c092809501d6029c07f816f22f10016004802d01e200f404c800b01ae050400b8125027e00cc00286eb025900160928009005a03c401e80990016035c0a08017027604fc2a4800520be077434892b7263a4ddc68c8007001a18bc0a781551dad003601980228013004c005801b1a32001c075803300c6026400e813901f6000c092800d003e163401c80090a31007e0928549000633040388e7f0606068c10c804701020d52009c00b00c6026400e813901fa05840928549015e0034001859100ae004c207810c8027000c09285910b32002c009401d81ae002e00580a102d5002e00e800b08da02dc03181250a92000c6508057041a12d404482bd0a92000c65080df1e6e0112005c063024a15240018ca100ae026409c90d9015e03f406f8457008a43ec05283f50015007600a8003194204942a4809901e204fc01e802d015e007c09d814105fe0be417e801d094612ac25781cb225e453412f8228803b0bfc00b8549015e00b40018ca10b3a007489b90dd01a9007e01680f10006328402b80b701c611b48a6801d0176058c8ad401d806603c400b86eb0d921b1482190cd226e127c6d14015875e000a006c13b247203f4877400b827202bc1914009816204942a48ff504cd001e0928009000e002c019800d082a02c430c85ed025a0054375400b824a001c04c8009001a019c8668175001610540928549000a000c00e8ddd1bce014c2b48111061e0fe4317801503ba378a00ec153024a152400280031c4a38f4029856902220c3c1fc862f002a077403e400b9ba2054c6e44007824a002400680670ae6002c06c9235219a004c0b58125001a02c486680eb00ce08340198099246a0bdc001854901420074121803b0b5e46e400a80fd0dd6001c695401d81620bc4066401b808205140c340138066417c092854901623fd497a80a3011a1baa005c573001500362b980030b3204fc005c0d9215d00260928005000600246518e091c5e002c30e863b0c720a547148e2b0f2a1f5c126400b9c5e31e47128c7b024a1524002800302a63774020802d0142027c2f482c7075e110c22a84531c5a00ac79e8e290c5e14fc14a8c3b0f2e1e5411090c30efe03ac32f85151b990026004820303f2049400e8d0d002e00b4749854900063834104800b229a054c18d8e1708b6) (ReplayFast.packedGroup 0 0xc05a8005000202ac00f80150066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32037 : (runProg 6 (evenMask 217) (s32037,get4 s32037 0) p32037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h98 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32037 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z993,(R (R Z5244 u60 60) u124 124),Z993,Z993⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨Z2818,(R Z6798 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z221 65),Z4373,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,Z5367,Z1164,Z1164⟩,⟨(R u12 Z2249 12),Z6002,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3037,(R Z7060 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z459,Z4715,Z459,Z459⟩,⟨(R Z1407 u92 92),Z5502,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6290 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3331,(R Z7366 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z755 80),Z5143,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z5611,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2649 u60 60),(R (R Z6598 u64 64) u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3620,(R (R (R Z7652 u88 88) u99 99) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z1018,Z5266,Z1018,Z1018⟩,⟨Z2044,(R (R Z5783 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2843,(R (R Z6828 u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z275 72),Z4447,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1206,(R (R Z5412 u60 60) u124 124),Z1206,Z1206⟩,⟨(R u109 Z2317 109),(R Z6054 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7144 u64 64) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z519 12),Z5069,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1471 29),Z5523,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2506 113),(R Z6400 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3378,Z7494,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5183,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5646,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2678 u124 124),Z6648,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3716,(R (R Z7677 u64 64) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4211,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1083 93),Z5303,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z5815 u60 60) u124 124),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6873 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z317,Z4511,Z317,Z317⟩,⟨(R u93 Z1292 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2338 45),(R Z6122 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3235 u64 64),(R Z7207 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z564,Z5093,Z564,Z564⟩,⟨(R u93 Z1494 93),Z5554,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),(R Z6448 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,(R Z7536 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z925,(R (R Z5205 u60 60) u124 124),Z925,Z925⟩,⟨Z1785,Z5675,Z1785,Z1785⟩,⟨Z2753,(R Z6712 u64 64),Z2753,Z2753⟩,⟨Z3763,(R (R Z7781 u64 64) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4293,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R (R Z5324 u60 60) u124 124),Z1139,Z1139⟩,⟨Z2206,Z5868,Z2206,Z2206⟩,⟨(R (R Z2972 u42 42) u60 60),(R (R Z6974 u88 88) u104 104),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z343,Z4599,Z343,Z343⟩,⟨(R Z1355 u92 92),Z5464,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2398 45),Z6214,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3300,(R Z7308 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5117,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2579 49),(R Z6488 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3542,(R (R Z7570 u88 88) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z967,Z5223,Z967,Z967⟩,⟨Z1838,Z5708,Z1838,Z1838⟩,⟨Z2780,Z6757,Z2780,Z2780⟩,⟨Z3830,(R (R Z7811 u64 64) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z997 28),Z5248,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u98 Z1968 98),Z5748,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2822,(R Z6809 u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z233 65),Z4383,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,Z5376,Z1172,Z1172⟩,⟨(R u106 Z2269 106),Z6010,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3043,(R Z7087 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z491,(R (R Z4727 u60 60) u124 124),Z491,Z491⟩,⟨(R Z1411 u92 92),(R (R Z5506 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2477 80),(R Z6356 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3337,(R Z7374 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z776,Z5151,Z776,Z776⟩,⟨(R u93 Z1580 93),Z5620,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2653 u60 60),(R Z6604 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3647,(R (R (R Z7659 u64 64) u88 88) u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4149,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5274 u60 60) u124 124),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5802,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2850,(R Z6851 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4459 u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1214,Z5418,Z1214,Z1214⟩,⟨(R u109 Z2321 109),(R Z6070 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),(R Z7162 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z550,Z5073,Z550,Z550⟩,⟨(R u29 Z1476 29),Z5530,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2511 113),(R Z6416 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,Z7498,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5190 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5650 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),Z6660,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3724,(R (R Z7684 u64 64) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4235,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1108,(R (R Z5307 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u106 Z2174 106),Z5856,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u49 Z2895 49),(R Z6909 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4535,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u28 Z1310 28),Z5445,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u109 Z2358 109),Z6146,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3244,(R Z7231 u88 88),Z3244,Z3244⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5101,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1498 93),Z5572,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z6464 u88 88) u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3495,(R Z7540 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z929,Z5209,Z929,Z929⟩,⟨Z1789,Z5694,Z1789,Z1789⟩,⟨Z2764,Z6731,Z2764,Z2764⟩,⟨Z3773,(R (R Z7796 u64 64) u99 99),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4318,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1144 u88 88),Z5330,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨(R u106 Z2989 106),(R Z7004 u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z380 72),Z4619,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1359 u92 92),Z5475,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6244,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3311 u124 124),Z7314,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5124 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2589 49),(R (R Z6572 u99 99) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3551,(R (R Z7577 u64 64) u88 88),Z3551,Z3551⟩⟩,⟨⟨Z971,Z5230,Z971,Z971⟩,⟨Z1864,(R (R Z5714 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2784,(R Z6763 u64 64),Z2784,Z2784⟩,⟨Z3847,Z7825,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R (R Z5255 u60 60) u124 124),Z1001,Z1001⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5752,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6813,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z255,(R (R Z4410 u60 60) u124 124),Z255,Z255⟩,⟨(R Z1195 u88 88),(R (R Z5387 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6026 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),Z7091,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u106 Z503 106),Z5059,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5512,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2492 49),Z6378,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,Z7379,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5162 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1590 93),Z5638,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2664,(R Z6618 u104 104),Z2664,Z2664⟩,⟨Z3675,(R (R Z7663 u88 88) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4171,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5282 u60 60) u124 124),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5806,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2859,(R Z6856 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z288 72),Z4467,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1227 u8 8),(R (R Z5428 u60 60) u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z2325 109),Z6080,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,(R Z7180 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z556,Z5084,Z556,Z556⟩,⟨(R u93 Z1486 93),Z5536,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,(R Z7505 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z900,Z5194,Z900,Z900⟩,⟨(R u98 Z1751 98),Z5657,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2720 113),Z6668,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3739,(R (R Z7770 u99 99) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4250,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1117,(R (R Z5311 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z5860 u60 60) u124 124),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u113 Z2933 113),(R Z6947 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4543 u60 60) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 Z1323 28),Z5452,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2363 109),Z6178,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3260,(R Z7266 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u12 Z580 12),Z5106,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1502 29),Z5576,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),(R Z6472 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3505,(R Z7544 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z934,Z5213,Z934,Z934⟩,⟨Z1824,Z5698,Z1824,Z1824⟩,⟨Z2772,Z6741,Z2772,Z2772⟩,⟨Z3795,(R Z7800 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4334,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,Z5338,Z1148,Z1148⟩,⟨(R Z2236 u99 99),Z5978,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2994 u124 124),(R (R Z7015 u64 64) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4687,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u28 Z1370 28),Z5479,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6260 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3316 u124 124),Z7328,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z696,Z5129,Z696,Z696⟩,⟨(R u93 Z1534 93),Z5598,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2603 113),(R Z6580 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3595,(R Z7605 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z984,Z5234,Z984,Z984⟩,⟨(R u109 Z1905 109),Z5721,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,(R Z6770 u99 99),Z2796,Z2796⟩,⟨Z3855,Z7844,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4133,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1006 28),Z5262,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z5776 u60 60) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z6817 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z266,Z4426,Z266,Z266⟩,⟨(R Z1199 u88 88),Z5406,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2312 45),Z6046,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7110 u88 88) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z512,Z5063,Z512,Z512⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z5518 u60 60) u124 124),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2500 49),Z6384,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3359,Z7392,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5179,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1594 93),Z5642,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2673,(R (R Z6628 u64 64) u104 104),Z2673,Z2673⟩,⟨Z3691,(R Z7671 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4183,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5299,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z5810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,Z6864,Z2871,Z2871⟩⟩,⟨⟨Z293,Z4479,Z293,Z293⟩,⟨Z1278,Z5432,Z1278,Z1278⟩,⟨(R u45 Z2331 45),Z6088,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,(R Z7187 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z560 u76 76),Z5088,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1490 93),Z5540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),Z6434,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R (R Z7531 u99 99) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z920,Z5199,Z920,Z920⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5661,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2748,Z6684,Z2748,Z2748⟩,⟨Z3759,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4262,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,Z5316,Z1121,Z1121⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨Z2953,Z6953,Z2953,Z2953⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4565,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨(R u45 Z2385 45),(R Z6198 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3293,Z7274,Z3293,Z3293⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5112 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5580,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2575,(R Z6480 u88 88),Z2575,Z2575⟩,⟨Z3531,Z7553,Z3531,Z3531⟩⟩,⟨⟨Z957,(R (R Z5219 u60 60) u124 124),Z957,Z957⟩,⟨Z1828,(R (R Z5702 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2776,Z6751,Z2776,Z2776⟩,⟨Z3823,(R Z7804 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4354,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1154,Z5351,Z1154,Z1154⟩,⟨(R Z2240 u99 99),(R Z5994 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3017,Z7029,Z3017,Z3017⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4698 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z5498,Z1402,Z1402⟩,⟨(R Z2456 u64 64),Z6274,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3320,(R Z7341 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z745 u16 16),Z5136,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5604,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2616 113),(R Z6588 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,Z7614,Z3615,Z3615⟩⟩,⟨⟨Z989,Z5238,Z989,Z989⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨(R Z2810 u39 39),Z6775,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u28 Z994 28),Z5245,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u98 Z1956 98),(R (R Z5744 u60 60) u124 124),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u103 Z2819 103),Z6799,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4374,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5368,Z1167,Z1167⟩,⟨(R u12 Z2251 12),Z6004,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3038,Z7082,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4722 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1408 u92 92),(R (R Z5503 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6292 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3333,(R (R Z7369 u64 64) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5145 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2650 u60 60),(R (R Z6599 u64 64) u99 99),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3642,(R (R Z7653 u88 88) u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4143,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,Z5267,Z1019,Z1019⟩,⟨Z2047,Z5785,Z2047,Z2047⟩,⟨Z2844,(R (R Z6848 u99 99) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z276 72),Z4450,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1208,(R (R Z5415 u60 60) u124 124),Z1208,Z1208⟩,⟨(R u109 Z2318 109),(R Z6056 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7145 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5070 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1472 29),Z5526,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2507 113),(R Z6402 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,Z7495,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5184 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1642 80),(R (R Z5647 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2679 u124 124),(R Z6652 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3718,(R Z7678 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4215,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1091,(R (R Z5304 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5816,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6876,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z321 u8 8),Z4519,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),Z5441,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2339 45),(R Z6134 u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z7209,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z567 12),Z5096,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),(R (R Z6458 u88 88) u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R Z7537 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z926,Z5206,Z926,Z926⟩,⟨(R Z1786 u39 39),Z5676,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2754,(R Z6722 u99 99),Z2754,Z2754⟩,⟨Z3764,(R (R Z7786 u64 64) u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4298,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5325,Z1140,Z1140⟩,⟨Z2209,(R (R Z5869 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u106 Z2978 106),(R Z6975 u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4609 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1356 u92 92),Z5467,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2409 109),Z6224,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3304,(R Z7311 u99 99),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5118,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5586,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2586 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3545,(R Z7571 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z968,Z5224,Z968,Z968⟩,⟨(R u98 Z1858 98),Z5711,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2781,Z6759,Z2781,Z2781⟩,⟨Z3842,(R (R Z7814 u64 64) u104 104),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z998 28),Z5249,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u98 Z1969 98),Z5749,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u103 Z2823 103),(R Z6810 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z239 65),Z4387,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,Z5378,Z1187,Z1187⟩,⟨(R u106 Z2270 106),Z6014,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3044,Z7088,Z3044,Z3044⟩⟩,⟨⟨(R u106 Z492 106),Z4731,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1412,(R (R Z5507 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u80 Z2480 80),(R Z6366 u99 99),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3339,(R Z7375 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5154 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1581 93),Z5621,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2654 u60 60),(R Z6606 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3649,(R (R Z7660 u88 88) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4151,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5279,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5803,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2852,(R Z6852 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z285 72),Z4462,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1216,Z5419,Z1216,Z1216⟩,⟨(R u109 Z2322 109),(R Z6072 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),Z7165,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z551,Z5076,Z551,Z551⟩,⟨(R u29 Z1483 29),Z5531,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2512 113),(R Z6418 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,(R Z7500 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5191 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5651 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2713 113),Z6662,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3729,(R (R Z7686 u64 64) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4239,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z5308,Z1111,Z1111⟩,⟨(R u106 (R u98 Z2176 98) 106),(R (R Z5857 u60 60) u124 124),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨(R u49 Z2907 49),Z6919,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z328 72),Z4538,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1316,Z5448,Z1316,Z1316⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6148,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3245,(R (R Z7237 u64 64) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u12 Z574 12),Z5102,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1499 93),Z5573,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2552 113),(R Z6466 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z7541 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z931,Z5210,Z931,Z931⟩,⟨(R Z1791 u39 39),(R (R Z5695 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2768,Z6735,Z2768,Z2768⟩,⟨Z3774,(R Z7797 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,Z4326,Z141,Z141⟩,⟨(R Z1145 u88 88),Z5334,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2225,Z5958,Z2225,Z2225⟩,⟨Z2990,(R (R Z7008 u64 64) u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4679,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨(R u109 Z2420 109),(R Z6246 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3312 u124 124),(R Z7319 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z5125,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),(R Z6574 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3553,(R (R Z7597 u99 99) u104 104),Z3553,Z3553⟩⟩,⟨⟨Z979,Z5231,Z979,Z979⟩,⟨(R (R Z1869 u99 99) u104 104),Z5716,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2785,Z6765,Z2785,Z2785⟩,⟨Z3850,Z7833,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3923,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1002,Z5256,Z1002,Z1002⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5758 u60 60) u124 124),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u103 Z2830 103),Z6814,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z256,(R (R Z4411 u60 60) u124 124),Z256,Z256⟩,⟨(R Z1196 u88 88),Z5403,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2297 45),(R Z6028 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u124 124),Z7093,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z5060,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5515,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2493 49),Z6379,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3352,(R Z7382 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5163,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1591 93),Z5639,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2666,(R Z6620 u104 104),Z2666,Z2666⟩,⟨Z3677,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4175,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5283,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5807,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z2864 u64 64),(R Z6857 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z289 72),Z4469,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1254,Z5429,Z1254,Z1254⟩,⟨(R u109 Z2326 109),Z6082,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3206,Z7181,Z3206,Z3206⟩⟩,⟨⟨Z557,(R (R Z5085 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1487 93),Z5537,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),Z6428,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,(R Z7506 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z904,Z5195,Z904,Z904⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5658,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2731,(R Z6672 u64 64),Z2731,Z2731⟩,⟨Z3741,(R (R Z7771 u99 99) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4251,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1118,Z5312,Z1118,Z1118⟩,⟨(R u106 (R u98 Z2180 98) 106),(R (R Z5861 u60 60) u124 124),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u113 Z2934 113),(R Z6950 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4546,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1327,Z5453,Z1327,Z1327⟩,⟨(R u109 Z2364 109),Z6180,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3261,(R Z7270 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5109,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1503 29),Z5577,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6474 u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3506,(R (R Z7545 u64 64) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z936,Z5216,Z936,Z936⟩,⟨Z1825,(R (R Z5699 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2773,Z6743,Z2773,Z2773⟩,⟨Z3799,(R Z7801 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4335,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1149,Z5339,Z1149,Z1149⟩,⟨(R Z2237 u99 99),Z5980,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2999,Z7016,Z2999,Z2999⟩⟩,⟨⟨Z406,Z4689,Z406,Z406⟩,⟨Z1376,Z5495,Z1376,Z1376⟩,⟨(R u109 Z2424 109),(R Z6264 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3317,(R (R Z7334 u88 88) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z708 80),Z5132,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1535 93),Z5599,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2605 113),(R Z6582 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3596,(R Z7606 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z985,Z5235,Z985,Z985⟩,⟨(R u109 Z1906 109),(R (R Z5722 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,(R Z6771 u104 104),Z2802,Z2802⟩,⟨Z3857,Z7846,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1007 28),Z5263,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5777,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2835,(R (R Z6821 u88 88) u104 104),Z2835,Z2835⟩⟩,⟨⟨Z267,Z4430,Z267,Z267⟩,⟨Z1200,(R (R Z5409 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2313 109),Z6048,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7111 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z513 12),Z5064,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5519,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2502 49),Z6386,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3372,(R Z7489 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z830,(R (R Z5180 u60 60) u124 124),Z830,Z830⟩,⟨(R u93 Z1595 93),Z5643,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2675 u124 124),Z6632,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3694,(R (R Z7672 u64 64) u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4187,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,Z6865,Z2877,Z2877⟩⟩,⟨⟨Z298,(R (R Z4502 u60 60) u124 124),Z298,Z298⟩,⟨(R u93 Z1281 93),Z5434,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2332 45),Z6090,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,Z7202,Z3211,Z3211⟩⟩,⟨⟨(R Z561 u76 76),Z5089,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1491 93),Z5541,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7532 u99 99),Z3464,Z3464⟩⟩,⟨⟨Z921,Z5202,Z921,Z921⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5666,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2749,Z6694,Z2749,Z2749⟩,⟨Z3760,(R Z7776 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z113,Z4270,Z113,Z113⟩,⟨Z1128,Z5317,Z1128,Z1128⟩,⟨Z2197,Z5865,Z2197,Z2197⟩,⟨Z2964,(R Z6958 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z340,(R (R Z4578 u60 60) u124 124),Z340,Z340⟩,⟨Z1352,Z5460,Z1352,Z1352⟩,⟨(R u45 Z2386 45),(R Z6202 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3294,(R Z7282 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5113,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2576 49),(R Z6482 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3533,Z7555,Z3533,Z3533⟩⟩,⟨⟨Z959,Z5220,Z959,Z959⟩,⟨Z1835,(R (R Z5705 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2777,(R Z6752 u88 88),Z2777,Z2777⟩,⟨Z3825,(R (R Z7807 u64 64) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4358 u60 60) u124 124),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1155,Z5353,Z1155,Z1155⟩,⟨(R Z2241 u99 99),(R Z5996 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3018,Z7039,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4699 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5499,Z1403,Z1403⟩,⟨(R Z2457 u16 16),Z6278,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3321,(R (R Z7342 u64 64) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z746 u16 16),Z5137,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2626 u99 99),(R Z6590 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3617,(R Z7617 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z990,Z5241,Z990,Z990⟩,⟨Z1934,Z5739,Z1934,Z1934⟩,⟨Z2815,(R Z6778 u64 64),Z2815,Z2815⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z995,Z5246,Z995,Z995⟩,⟨(R u98 Z1957 98),Z5746,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2820,Z6800,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1169,Z5369,Z1169,Z1169⟩,⟨(R u12 Z2260 12),Z6006,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3041,(R Z7083 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4723 u60 60) u124 124),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1409 u92 92),Z5504,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u80 Z2468 80),Z6350,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3334,(R Z7370 u104 104),Z3334,Z3334⟩⟩,⟨⟨(R u80 Z757 80),Z5146,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),Z5616,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2651,(R (R Z6600 u64 64) u99 99),Z2651,Z2651⟩,⟨Z3644,(R (R Z7655 u88 88) u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5271,Z1025,Z1025⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5786 u60 60) u124 124),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2846,(R Z6849 u99 99),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4457 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1210,(R (R Z5416 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u109 Z2319 109),(R Z6066 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R Z7148 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z531,Z5071,Z531,Z531⟩,⟨(R u29 Z1474 29),Z5528,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),(R Z6404 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z7496,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5186,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1648 80),Z5648,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2680 u124 124),Z6656,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3719,(R Z7680 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4219,Z88,Z88⟩,⟨Z1095,Z5305,Z1095,Z1095⟩,⟨(R u106 Z2172 106),Z5853,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6883 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4529,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),Z5442,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6136 u99 99),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3242,(R Z7219 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5099 u60 60) u124 124),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1496 93),Z5557,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2549 113),(R (R Z6460 u88 88) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,(R (R Z7538 u64 64) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z927,Z5207,Z927,Z927⟩,⟨(R Z1787 u39 39),(R (R Z5677 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2762,(R Z6723 u104 104),Z2762,Z2762⟩,⟨Z3765,(R Z7789 u99 99),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4302 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z5328,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2210,(R (R Z5870 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2979,(R (R Z6981 u64 64) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4611 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1357 u92 92),Z5469,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6232 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3305,(R Z7312 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z671,Z5122,Z671,Z671⟩,⟨(R u93 Z1528 93),Z5587,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2587 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3546,(R Z7572 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z969,Z5226,Z969,Z969⟩,⟨(R u98 Z1859 98),Z5712,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2782,Z6760,Z2782,Z2782⟩,⟨Z3843,(R (R Z7817 u64 64) u104 104),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,Z5253,Z999,Z999⟩,⟨(R Z1974 u104 104),(R (R Z5750 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2827 103),Z6811,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z244,Z4402,Z244,Z244⟩,⟨Z1190,(R (R Z5379 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2273,Z6016,Z2273,Z2273⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩,⟨⟨(R u106 Z495 106),Z5057,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u28 Z1414 28),Z5508,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2482 u104 104),(R Z6368 u99 99),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3340,(R (R Z7376 u64 64) u104 104),Z3340,Z3340⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5159,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2660,(R Z6608 u104 104),Z2660,Z2660⟩,⟨Z3651,(R (R Z7661 u88 88) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4155,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z5280,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2853,(R Z6853 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z286 72),Z4463,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1219,Z5425,Z1219,Z1219⟩,⟨(R u109 Z2323 109),Z6074,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,(R Z7169 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z554,Z5082,Z554,Z554⟩,⟨(R u93 Z1484 93),Z5532,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),(R Z6420 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,(R (R Z7503 u88 88) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z883,Z5192,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2714 113),Z6664,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3733,(R (R Z7687 u64 64) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4242 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z5309,Z1114,Z1114⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5858,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R u113 Z2921 113),(R Z6924 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4541 u60 60) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 Z1321 28),Z5449,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6150,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3258,(R (R Z7257 u99 99) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5103,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1500,(R (R Z5574 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2553 113),(R Z6468 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7542 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z932,Z5211,Z932,Z932⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨Z2769,(R Z6739 u99 99),Z2769,Z2769⟩,⟨Z3793,(R Z7798 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4330,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1146,Z5335,Z1146,Z1146⟩,⟨Z2231,Z5974,Z2231,Z2231⟩,⟨(R u106 Z2991 106),(R Z7009 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4681 u60 60) u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 Z1368 28),Z5477,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2421 109),(R Z6248 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3313 u124 124),(R Z7320 u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z5126,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z5596,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2591 49),(R Z6576 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,(R Z7598 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z980,(R (R Z5232 u60 60) u124 124),Z980,Z980⟩,⟨Z1871,Z5719,Z1871,Z1871⟩,⟨Z2786,Z6766,Z2786,Z2786⟩,⟨Z3852,Z7835,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1003 28),Z5258,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5759,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2831,Z6815,Z2831,Z2831⟩⟩,⟨⟨Z264,Z4414,Z264,Z264⟩,⟨(R Z1197 u88 88),Z5404,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3050 u124 124),(R Z7099 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z5061,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u28 Z1424 28),Z5516,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2496 49),Z6380,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,(R Z7387 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5164,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2667,(R Z6624 u104 104),Z2667,Z2667⟩,⟨Z3689,(R Z7668 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4178 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z5284,Z1042,Z1042⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5808 u60 60) u124 124),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2867,(R (R Z6862 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z290,Z4470,Z290,Z290⟩,⟨(R u29 Z1260 29),Z5430,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2328 109),Z6084,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3207,Z7183,Z3207,Z3207⟩⟩,⟨⟨Z558,Z5086,Z558,Z558⟩,⟨(R u93 Z1488 93),Z5538,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6430,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3460,(R Z7509 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z906,Z5196,Z906,Z906⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5659,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2734,Z6676,Z2734,Z2734⟩,⟨Z3756,(R (R Z7773 u99 99) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4254,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,Z5313,Z1119,Z1119⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5862,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z2942,(R Z6951 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z334 72),Z4547,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1341,Z5455,Z1341,Z1341⟩,⟨(R u109 Z2365 109),(R Z6186 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,(R (R Z7271 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5110,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1504 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),(R Z6476 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3527,Z7546,Z3527,Z3527⟩⟩,⟨⟨Z941,Z5217,Z941,Z941⟩,⟨Z1826,Z5700,Z1826,Z1826⟩,⟨Z2774,Z6744,Z2774,Z2774⟩,⟨Z3800,(R (R Z7802 u64 64) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4345,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1151,Z5347,Z1151,Z1151⟩,⟨Z2238,(R Z5982 u88 88),Z2238,Z2238⟩,⟨Z3011,Z7017,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z408 1),Z4691,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5496 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨Z3318,(R (R Z7335 u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z722,Z5133,Z722,Z722⟩,⟨(R u93 Z1536 93),Z5602,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2612 113),(R Z6584 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,(R Z7608 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z986,Z5236,Z986,Z986⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5723,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2805,Z6772,Z2805,Z2805⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,Z5264,Z1008,Z1008⟩,⟨Z2041,Z5778,Z2041,Z2041⟩,⟨Z2840,(R Z6822 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z268 u8 8),Z4433,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1203,Z5410,Z1203,Z1203⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7117 u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z517 12),Z5067,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1468 29),Z5520,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2504 49),Z6390,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3373,(R Z7492 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5181,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R (R Z5644 u60 60) u124 124),Z1604,Z1604⟩,⟨(R Z2676 u124 124),Z6636,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3696,(R Z7673 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4201,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1077 93),Z5301,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5812,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R Z2887 u104 104),Z6867,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z300,(R (R Z4503 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1286 93),Z5438,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2333 45),Z6094,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3232 u64 64),(R Z7203 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z5090,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),Z6442,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3465,(R Z7533 u99 99),Z3465,Z3465⟩⟩,⟨⟨Z923,Z5203,Z923,Z923⟩,⟨(R u106 (R u98 Z1758 98) 106),(R (R Z5669 u60 60) u124 124),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2750,Z6696,Z2750,Z2750⟩,⟨Z3761,(R Z7777 u99 99),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4274,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z5318,Z1131,Z1131⟩,⟨Z2198,(R (R Z5866 u60 60) u124 124),Z2198,Z2198⟩,⟨(R (R Z2969 u42 42) u60 60),Z6964,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4579 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,(R (R Z5461 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u45 Z2394 45),(R Z6204 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3298,Z7285,Z3298,Z3298⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5114,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5583,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2577 49),(R Z6484 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3536,(R Z7556 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z960,Z5221,Z960,Z960⟩,⟨Z1836,(R (R Z5706 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2778,(R Z6755 u99 99),Z2778,Z2778⟩,⟨Z3826,(R Z7808 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4359 u60 60) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1156,(R (R Z5360 u60 60) u124 124),Z1156,Z1156⟩,⟨Z2242,(R Z5998 u104 104),Z2242,Z2242⟩,⟨(R Z3020 u60 60),(R Z7045 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4701,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,(R (R Z5500 u60 60) u124 124),Z1405,Z1405⟩,⟨(R (R Z2458 u16 16) u64 64),Z6280,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7362 u99 99) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z747 u16 16),Z5139,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5606,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2628,(R Z6594 u99 99),Z2628,Z2628⟩,⟨Z3618,Z7625,Z3618,Z3618⟩⟩,⟨⟨(R u28 Z991 28),Z5242,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1940,(R (R Z5740 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u103 Z2816 103),Z6793,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z996,Z5247,Z996,Z996⟩,⟨(R u98 Z1967 98),(R (R Z5747 u60 60) u124 124),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u103 Z2821 103),(R Z6806 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4379,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,(R (R Z5370 u60 60) u124 124),Z1170,Z1170⟩,⟨(R (R Z2263 u42 42) u60 60),Z6008,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3042,(R Z7086 u99 99),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4726 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1410 u92 92),Z5505,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2471 80),(R Z6354 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3335,(R Z7371 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z758 80),Z5147,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),Z5619,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2652 u60 60),(R Z6602 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3645,(R (R Z7658 u88 88) u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4147,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,Z5273,Z1031,Z1031⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5787 u60 60) u124 124),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2847,(R Z6850 u99 99),Z2847,Z2847⟩⟩,⟨⟨Z282,(R (R Z4458 u60 60) u124 124),Z282,Z282⟩,⟨Z1212,Z5417,Z1212,Z1212⟩,⟨(R u109 Z2320 109),(R Z6068 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3179 u64 64),(R (R Z7151 u64 64) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z538,Z5072,Z538,Z538⟩,⟨(R u29 Z1475 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2510 113),(R Z6414 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3430,Z7497,Z3430,Z3430⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5187 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5649,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2682 49),Z6658,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3722,(R (R Z7681 u64 64) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4231,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,Z5306,Z1107,Z1107⟩,⟨(R u106 (R u98 Z2173 98) 106),(R (R Z5854 u60 60) u124 124),(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6887,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4531,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,Z5443,Z1307,Z1307⟩,⟨(R u109 Z2357 109),(R Z6140 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3243,(R (R Z7230 u88 88) u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u12 Z569 12),Z5100,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),Z5558,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2550 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,(R Z7539 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z928,Z5208,Z928,Z928⟩,⟨(R Z1788 u39 39),Z5693,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2763,Z6724,Z2763,Z2763⟩,⟨Z3771,(R (R Z7790 u64 64) u99 99),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4303 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z5329,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2211,(R (R Z5872 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u106 Z2982 106),(R Z7002 u99 99),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u103 Z346 103),Z4615,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,(R (R Z5470 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2411 109),Z6242,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3306,Z7313,Z3306,Z3306⟩⟩,⟨⟨Z688,Z5123,Z688,Z688⟩,⟨(R u93 Z1529 93),Z5589,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2588 49),(R (R Z6570 u99 99) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3547,(R Z7576 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z970,Z5229,Z970,Z970⟩,⟨(R u98 Z1860 98),Z5713,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2783,Z6762,Z2783,Z2783⟩,⟨Z3845,Z7818,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1000 28),Z5254,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u103 Z2019 103),(R (R Z5751 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2828,Z6812,Z2828,Z2828⟩⟩,⟨⟨Z247,Z4406,Z247,Z247⟩,⟨Z1193,Z5384,Z1193,Z1193⟩,⟨(R u106 Z2279 106),Z6024,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3046 u124 124),Z7090,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z502,Z5058,Z502,Z502⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5510,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2490 49),Z6377,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,Z7378,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5161,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1583 93),Z5623,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2661,(R Z6616 u104 104),Z2661,Z2661⟩,⟨Z3672,(R (R Z7662 u88 88) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),Z4167,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨(R Z1039 u92 92),Z5281,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2107 u42 42),Z5805,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2856,(R (R Z6855 u64 64) u99 99),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z287 72),Z4465,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1224 u8 8),Z5426,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2324 109),Z6078,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R Z7176 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z555,Z5083,Z555,Z555⟩,⟨(R u93 Z1485 93),Z5533,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z6422,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,(R (R Z7504 u88 88) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z894,Z5193,Z894,Z894⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5654,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2719 113),Z6666,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3735,(R (R Z7769 u99 99) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4243 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1116,(R (R Z5310 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u106 Z2178 106),Z5859,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2927 113),Z6946,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4542 u60 60) u124 124),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u28 Z1322 28),(R (R Z5451 u60 60) u124 124),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6168 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3259,(R Z7265 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5104,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1501 29),Z5575,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6470 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3501,(R Z7543 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z933,Z5212,Z933,Z933⟩,⟨Z1823,Z5697,Z1823,Z1823⟩,⟨Z2771,(R Z6740 u104 104),Z2771,Z2771⟩,⟨Z3794,(R Z7799 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4331,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1147 u88 88),(R (R Z5337 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2234,Z5976,Z2234,Z2234⟩,⟨(R u106 Z2992 106),(R Z7011 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4683 u60 60) u124 124),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u28 Z1369 28),(R (R Z5478 u60 60) u124 124),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6258 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3315 u124 124),(R Z7323 u99 99),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z5127,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),Z5597,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),(R Z6578 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,(R (R Z7604 u64 64) u99 99),Z3591,Z3591⟩⟩,⟨⟨Z983,Z5233,Z983,Z983⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5720,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,(R Z6767 u88 88),Z2787,Z2787⟩,⟨Z3854,(R Z7836 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1004 28),Z5259,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5775,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6816,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z265,Z4422,Z265,Z265⟩,⟨(R Z1198 u88 88),(R (R Z5405 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2303 45),Z6038,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,(R Z7106 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z506 u76 76),Z5062,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5517,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2497 49),Z6382,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3357,Z7390,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5178,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1593 93),Z5641,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2670,(R (R Z6626 u64 64) u104 104),Z2670,Z2670⟩,⟨Z3690,(R Z7669 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4179 u60 60) u124 124),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u29 Z1044 29),Z5298,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),Z5809,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,Z6863,Z2868,Z2868⟩⟩,⟨⟨Z291,Z4471,Z291,Z291⟩,⟨(R u29 Z1261 29),Z5431,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨Z3208,Z7184,Z3208,Z3208⟩⟩,⟨⟨(R Z559 u76 76),Z5087,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,Z6432,Z2522,Z2522⟩,⟨Z3462,(R (R Z7511 u64 64) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z907,Z5198,Z907,Z907⟩,⟨(R u98 Z1754 98),(R (R Z5660 u60 60) u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2742,Z6682,Z2742,Z2742⟩,⟨Z3758,(R (R Z7774 u99 99) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4258,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1120,Z5314,Z1120,Z1120⟩,⟨(R u106 Z2185 106),(R (R Z5863 u60 60) u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4551,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1342,Z5458,Z1342,Z1342⟩,⟨(R u45 Z2383 45),(R Z6188 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3292,Z7273,Z3292,Z3292⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5111,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5579,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6478 u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3528,Z7547,Z3528,Z3528⟩⟩,⟨⟨Z955,Z5218,Z955,Z955⟩,⟨Z1827,Z5701,Z1827,Z1827⟩,⟨Z2775,Z6748,Z2775,Z2775⟩,⟨Z3818,(R Z7803 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4349,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1152,(R (R Z5349 u60 60) u124 124),Z1152,Z1152⟩,⟨(R Z2239 u99 99),(R Z5984 u88 88),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3016,(R Z7026 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4697 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5497,Z1400,Z1400⟩,⟨Z2440,Z6272,Z2440,Z2440⟩,⟨Z3319,(R Z7336 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z724,(R (R Z5135 u60 60) u124 124),Z724,Z724⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u113 Z2614 113),(R Z6586 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3614,(R (R Z7611 u64 64) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z988,Z5237,Z988,Z988⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5724,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2809,Z6774,Z2809,Z2809⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4137,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u28 Z1009 28),(R (R Z5265 u60 60) u124 124),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2042,(R (R Z5780 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2841,(R Z6823 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z270 u8 8),Z4435,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1205,Z5411,Z1205,Z1205⟩,⟨(R u109 Z2316 109),Z6052,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7137 u99 99) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z518 12),Z5068,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1470 29),Z5521,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),Z6392,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,(R Z7493 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5182,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,⟨Z2677,Z6640,Z2677,Z2677⟩,⟨Z3699,(R Z7674 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4202,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5302,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2165 106),(R (R Z5814 u60 60) u124 124),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2888 u88 88),(R Z6868 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z314,Z4507,Z314,Z314⟩,⟨(R u93 Z1287 93),Z5439,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2337 45),Z6096,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),(R Z7206 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z5091,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1493 93),Z5553,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),Z6444,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3467,(R Z7534 u99 99),Z3467,Z3467⟩⟩,⟨⟨Z924,Z5204,Z924,Z924⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5674,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2751,(R Z6708 u64 64),Z2751,Z2751⟩,⟨Z3762,(R Z7778 u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4279,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,Z5321,Z1138,Z1138⟩,⟨Z2199,(R (R Z5867 u60 60) u124 124),Z2199,Z2199⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z6973 u88 88) u99 99),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4587,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1354 u92 92),Z5462,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2395 45),Z6212,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3299,Z7307,Z3299,Z3299⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5116,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2578 49),(R Z6486 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3540,Z7559,Z3540,Z3540⟩⟩,⟨⟨Z962,Z5222,Z962,Z962⟩,⟨Z1837,Z5707,Z1837,Z1837⟩,⟨Z2779,(R Z6756 u104 104),Z2779,Z2779⟩,⟨Z3829,(R Z7810 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4369,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1158,Z5362,Z1158,Z1158⟩,⟨Z2247,(R Z6000 u104 104),Z2247,Z2247⟩,⟨(R Z3023 u60 60),Z7054,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z455,(R (R Z4711 u60 60) u124 124),Z455,Z455⟩,⟨Z1406,Z5501,Z1406,Z1406⟩,⟨(R (R Z2459 u16 16) u64 64),Z6288,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,(R Z7363 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R Z748 u16 16),Z5142,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5607,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2647,(R Z6596 u99 99),Z2647,Z2647⟩,⟨Z3619,(R Z7629 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z992,Z5243,Z992,Z992⟩,⟨(R Z1945 u34 34),Z5741,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2817,(R Z6794 u88 88),Z2817,Z2817⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32037 ok32037)

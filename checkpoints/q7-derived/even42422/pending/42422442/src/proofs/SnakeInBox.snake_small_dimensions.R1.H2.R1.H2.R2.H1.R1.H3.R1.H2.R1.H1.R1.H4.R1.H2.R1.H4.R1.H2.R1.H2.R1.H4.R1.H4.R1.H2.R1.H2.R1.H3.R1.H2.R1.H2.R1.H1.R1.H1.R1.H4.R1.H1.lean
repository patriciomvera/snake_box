import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s34746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 130855172161606) (lf 57349)) (node (lf 1433647) (lf 7822320286348798918672) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 7379562419573154644020) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 140750777180230) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5033287691) (lf 954870334661230632) (lf 8707908152260916215888) (lf 5033287691)) (node (lf 1581225) (lf 8264961087021922041886) (lf 1581225) (lf 1581225)) (node (lf 1810587) (lf 7822320312737077985344) (lf 1810587) (lf 1810587)) (node (lf 66528440295513) (lf 13288128520) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161436819) (lf 13087801408) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 864783495485456424) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 8855446073854818779212) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 7674728317161321299980) (lf 3490065) (lf 3490065))) (node (node (lf 8412526040113556504708) (lf 6420178585559972954128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362699792580) (lf 9371900847131911159852) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040960235) (lf 10403037198) (lf 16040960235) (lf 16040960235)) (node (lf 3244363) (lf 720918) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 774708755769425936) (lf 129757942218856) (lf 1204363)) (node (lf 8781505959233624260750) (lf 8265096187314162008080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 8855355988668131672116) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 17181925464) (lf 16577880275) (lf 16577880275))) (node (node (lf 5167751181) (lf 1080958479508570156) (lf 1153056760107286632) (lf 5167751181)) (node (lf 1466523) (lf 8855337962174994251806) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 139650862661696) (lf 6510338135) (lf 6510338135)) (node (lf 14093884494345342271550) (lf 936857579513495560) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10256777044239291965446) (lf 13690830883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412670172896167502018) (lf 954855488033030184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 15033368672) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490079) (lf 9529622542) (lf 3490079) (lf 3490079))) (node (node (lf 6715398561535624495238) (lf 7527028265980833103888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124497688531386436) (lf 7527091332868290822190) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057873069) (lf 1130512369127571492) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359067) (lf 1153012775078117412) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 1008895936393117712) (lf 8707800059272789360708) (lf 11074117765)) (node (lf 64324987297813) (lf 6715389548831227346974) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 9371954894725486215220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705544077493) (lf 1107962482066030600) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17043571204103) (lf 864790088797028387) (lf 17043571204103) (lf 17043571204103)) (node (lf 8523341879) (lf 8855392005370522796062) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818520) (lf 7896125307828606435400) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304291786944) (lf 1062977062656868360) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1581201) (lf 14362001475) (lf 1581201) (lf 1581201)) (node (lf 963880284776317062) (lf 9371756731943835041836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 1080981566367072342) (lf 16577847527) (lf 16577847527)) (node (lf 3309867) (lf 17181032462) (lf 3309867) (lf 3309867))) (node (node (lf 15637749927) (lf 7379481334988652527632) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 109962840309806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 16846028880) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260771) (lf 1153049058962374692) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208351879) (lf 918821190502998046) (lf 1044943972181147718) (lf 11208351879)) (node (lf 11437512784544503480342) (lf 9371729702649489375262) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332425) (lf 112162400469046) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975031351) (lf 108856348950536) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206178758790) (lf 864791194952532022) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 21475369022) (lf 8264916056523206393896) (lf 21475369022) (lf 21475369022)) (node (lf 1876131) (lf 963880279473832008) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 9395421196) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044227608610) (lf 116556286296099) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 109962706092076) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 138005084798984) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473729) (lf 720916) (lf 3473729) (lf 3473729))) (node (node (lf 59926403915789) (lf 810727105817378832) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553901350691461164236816) (lf 9371900848231422787630) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144046262788341934) (lf 1130512371275055172) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3408241) (lf 9003056034351061729318) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548871) (lf 3539325) (lf 13959364688) (lf 548871)) (node (lf 11142112669538808283150) (lf 112159850332176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 8265006135112823734324) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 1044949473161969744) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624270987) (lf 819749701120606252) (lf 1153051260938453072) (lf 13624270987)) (node (lf 417835) (lf 7379562407478526738462) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 112163071557696) (lf 1826971) (lf 1826971)) (node (lf 1693419988264484952) (lf 15838576648) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3556941829) (lf 1008911880586788928) (lf 3556941829) (lf 3556941829)) (node (lf 97926681079912863791333380) (lf 900812292504485928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9372026965513663807564) (lf 7852564517) (lf 7852564517)) (node (lf 3162391) (lf 891789697939456012) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 7379409277394614468624) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328511995280900106) (lf 1008900882584829996) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 138004279394324) (lf 16040943787) (lf 16040943787)) (node (lf 3490125) (lf 140750776483862) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 130857722298476) (lf 7158066364012550996100)) (node (lf 7717969971) (lf 963849493148254224) (lf 7717969971) (lf 7717969971)) (node (lf 134154714497220) (lf 117659824472116) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007157) (lf 140753058881640) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 819750800632234030) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056347) (lf 7822338308443889827870) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 954868682172563520) (lf 6376054815) (lf 6376054815)) (node (lf 141304358887615) (lf 140750776483848) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2326548) (lf 1008918477656555596) (lf 2326548) (lf 2326548)) (node (lf 8412670172895966150788) (lf 1080956277599633448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 17046683768) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 8560027918612425900046) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 9371702673355143708688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 8264961095818015064110) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 16845684774) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539291) (lf 11006574628) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 89619862323216) (lf 1062957271447437380) (lf 1105927)) (node (lf 16443154611) (lf 7895981169550786134046) (lf 16443154611) (lf 16443154611)) (node (lf 1108007568553951430) (lf 7379562420672666271798) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1103514964915290292) (lf 9529573384) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 25840603750407) (lf 918833290969448500) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953575607) (lf 8855401012569777553438) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 116561655005256) (lf 15101321425) (lf 15101321425)) (node (lf 141303352131776) (lf 1071986461069115400) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1335331) (lf 15033172035) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 7896026213243641315372) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1144046255204139120) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 9076734911060837531662) (lf 3277107) (lf 3277107))) (node (node (lf 3154485291) (lf 7895990169053459496976) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 112161863598126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 16846225512) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3211625) (lf 114360350015526) (lf 3211625) (lf 3211625)))) (node (node (node (lf 22541129293831) (lf 954852741804097566) (lf 140750776631366) (lf 22541129293831)) (node (lf 16577388711) (lf 7527082316872943042590) (lf 16577388711) (lf 16577388711)) (node (lf 12691792317210438565960) (lf 9371864823832450269238) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805995245751) (lf 90165859352584) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 44531361898505) (lf 1008906383028650038) (lf 44531361898505) (lf 44531361898505)) (node (lf 1581247) (lf 95668786282536) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 9372026963314640552008) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 91268860657676) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 1144030864524427348) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 8265060173910305767468) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 738675560435449868) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178821) (lf 140751447654420) (lf 3178821) (lf 3178821))) (node (node (lf 130303739125925) (lf 7527091316375616405520) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353741) (lf 1008901982096457774) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 138001863344196) (lf 62129856946257) (lf 62129856946257)) (node (lf 3277175) (lf 114362363281476) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 134154378182736) (lf 1138821)) (node (lf 11142328850567594819598) (lf 918813496874467344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 109963242962996) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586640) (lf 140754334384208) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3020005387) (lf 918828887084392492) (lf 1153056758496673872) (lf 3020005387)) (node (lf 1548459) (lf 7896071241543333707806) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 8855355995265201438784) (lf 2056395) (lf 2056395)) (node (lf 25502318700) (lf 2097160) (lf 25502318700) (lf 25502318700))) (node (node (lf 30238650327059) (lf 13422362659) (lf 30238650327059) (lf 30238650327059)) (node (lf 112713432342661) (lf 8265060171711282511912) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 131955623329876) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 1153035863212032012) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120685952352403462) (lf 8855148803294062952464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 1144008871808794668) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742765) (lf 2056214) (lf 7315742765) (lf 7315742765)) (node (lf 3539285) (lf 129749620555798) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 918813493921603600) (lf 17181818990) (lf 2483101701)) (node (lf 16308936883) (lf 6641584558137745408030) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254355) (lf 139650057355316) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121131093) (lf 76967290437640) (lf 8121131093) (lf 8121131093))) (node (node (lf 774698310208405636) (lf 918829986596020270) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105565801316524) (lf 9371864810638310735902) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101321375) (lf 963875881427320896) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099733975230) (lf 1098992666072973320) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1288081174635470862) (lf 112158239719491) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12027736542807803314182) (lf 6715425585324827770924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 9371909876321398472788) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 108861181181966) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241161) (lf 7084324422609508073488) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 7527136368864564609070) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 1130531060959739942) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3440993) (lf 134151425392676) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764803079) (lf 774708756708950046) (lf 1153049061109858372) (lf 4764803079)) (node (lf 1098981675319574692) (lf 7084333437505344225310) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135254830145734) (lf 7896071254737473241142) (lf 135254830145734) (lf 135254830145734)) (node (lf 66528440377399) (lf 1098956382188716040) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 96217938927759) (lf 963869287243235380) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292335) (lf 9371954882630858309662) (lf 12819292335) (lf 12819292335)) (node (lf 17248821457) (lf 13422755912) (lf 17248821457) (lf 17248821457)) (node (lf 3219847) (lf 140753863868424) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 1335416) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 7527136367765052981292) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 138001997414408) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 140747018534926) (lf 3359035) (lf 3359035))) (node (node (lf 11611234443) (lf 6715425569931664982032) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 116559910174766) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 16846274670) (lf 132507192058031) (lf 132507192058031)) (node (lf 3195245) (lf 134151559610406) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9740205138888510980100) (lf 89620801847326) (lf 1153055658313941062) (lf 9740205138888510980100)) (node (lf 12953510069) (lf 8264952079822667284510) (lf 12953510069) (lf 12953510069)) (node (lf 12691900407449987481672) (lf 12214796342) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 135805189939383) (lf 11140382728) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1225023080250851336) (lf 100063611740214) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 565315) (lf 7822230227550390878248) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 123158993305676) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 114358605185036) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499013) (lf 1080987066810892384) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 117659287601196) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789159081) (lf 891797947766325260) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342661) (lf 140753058463764) (lf 3342661) (lf 3342661))) (node (node (lf 130303739076749) (lf 9371765723749927010320) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178546321) (lf 1144009971320422446) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657386792527921232) (lf 140750642962500) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3424633) (lf 130855037943876) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 98966985793588) (lf 15838576728) (lf 1138823)) (node (lf 1071961176664260774) (lf 123154966773776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 900818889574252596) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 138004682096728) (lf 7718199347) (lf 7718199347))) (node (node (lf 5167521805) (lf 954870334929666092) (lf 140753326932056) (lf 5167521805)) (node (lf 1564843) (lf 9371810767442782191646) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 117660629778496) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 1044942872669356040) (lf 2089087) (lf 2089087))) (node (node (lf 47832447049751) (lf 963880284506996808) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377247941) (lf 131952670539816) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 131955757547606) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 140746884317196) (lf 3522845) (lf 3522845))) (node (node (lf 100616656707719) (lf 6641584550441164013584) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 8264952088618760306734) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 747687708499165220) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178841) (lf 91270471270436) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 13087408144) (lf 7674737355146901635140) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 8264898036627138740254) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 8265105214304626065460) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 936825693675814920) (lf 7852564533) (lf 7852564533))) (node (node (lf 918828891447050372) (lf 1080959575597105187) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362592287) (lf 131951999451166) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 9372026958916594040896) (lf 1843297) (lf 1843297)) (node (lf 141304358904001) (lf 129749620555784) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1302673) (lf 14227767363) (lf 1302673) (lf 1302673)) (node (lf 118210990497927) (lf 7896017206044386557996) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1144030862041350228) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 129751902421006) (lf 3309863) (lf 3309863))) (node (node (lf 1333122667058085896) (lf 8855211853688846254096) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 130306155323533) (lf 8265006131814288850990) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 16845930564) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 1062939679261392932) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617434119) (lf 864780749256523806) (lf 8560226107782356140102) (lf 2617434119)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 9371810780636921724982) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440148023) (lf 129749619998728) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 711647915559436422) (lf 98966986227764) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 17114325167) (lf 6715389554328785485864) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 954873080219074632) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 9002650696090946486284) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 963886879429279828) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 8265006130714777223212) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820872) (lf 16845045768) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 11006148628) (lf 3350935) (lf 3350935))) (node (node (lf 15771984011) (lf 98965710602256) (lf 15771984011) (lf 15771984011)) (node (lf 53331750363153) (lf 11677925422) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374758) (lf 16846340214) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3211631) (lf 1044926379995103270) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740205152083120300036) (lf 783718705078321192) (lf 1071971067906162768) (lf 9740205152083120300036)) (node (lf 1581239) (lf 7084369466302363254814) (lf 1581239) (lf 1581239)) (node (lf 1827037) (lf 1008906380142968886) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 1062940778772611080) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 114358941237388) (lf 918839882200670272) (lf 114358941237388) (lf 114358941237388)) (node (lf 1614019) (lf 7379562412976084877352) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 8265096220299510841420) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 130851279847436) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 131952335061104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 139649520484396) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 137998105247756) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293511) (lf 891803990382395414) (lf 3293511) (lf 3293511))) (node (node (lf 1062944631225090188) (lf 7822284257551779889168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080978823225868432) (lf 7896026217641687826484) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419363561) (lf 108862053744710) (lf 141303419363561) (lf 141303419363561)) (node (lf 3187075) (lf 114362497499206) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 134153707094086) (lf 90117)) (node (lf 61026049810471) (lf 8265042144118633463824) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 7527136372163099492404) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347153) (lf 140754334302278) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9597722763) (lf 1008913530189774888) (lf 8781695128555888640080) (lf 9597722763)) (node (lf 105565331554472) (lf 8855256897381701435422) (lf 105565331554472) (lf 105565331554472)) (node (lf 1827027) (lf 7896107289032050409536) (lf 1827027) (lf 1827027)) (node (lf 66528306077785) (lf 13959299080) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 115460667555987) (lf 954868685058244672) (lf 115460667555987) (lf 115460667555987)) (node (lf 46734412161093) (lf 109962437656616) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1008918474770874444) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 882782498684698636) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 6641539514444890226704) (lf 1368103) (lf 1368103)) (node (lf 127556839325892) (lf 8265105209906579554348) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726091) (lf 16845488142) (lf 15906726091) (lf 15906726091)) (node (lf 3293515) (lf 15570108438) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 810737552788455440) (lf 130857453863016) (lf 1335435)) (node (lf 1466419) (lf 8855391997673941401616) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 918833288083767348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 1130533264412213352) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017446539126980612) (lf 94568939716652) (lf 1153056760912593012) (lf 81000834017446539126980612)) (node (lf 2056371) (lf 900806794946347038) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 7896161332227578953792) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953199) (lf 108857557303304) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302683) (lf 13690830915) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 8265105207707556298792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 139653010145376) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 9529638926) (lf 3522847) (lf 3522847))) (node (node (lf 8486322024707362447522) (lf 92368640737296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249124497688531386380) (lf 100067235512366) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307900154029) (lf 1130534359360454692) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391835) (lf 107763145932836) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 1008913528579162128) (lf 9002947964452679057476) (lf 13221601413)) (node (lf 1387172460461703204) (lf 7379472335485979164702) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511432038939215151126) (lf 1080962874669400116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615636) (lf 140746883694600) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 25839664226311) (lf 864790095440904244) (lf 25839664226311) (lf 25839664226311)) (node (lf 4228243487) (lf 954849990474891294) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818512) (lf 8265060189303468556360) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304291655872) (lf 1099005860212703240) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1843345) (lf 14362894422) (lf 1843345) (lf 1843345)) (node (lf 1035937878814244998) (lf 7084369473998944649260) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1144031961552978006) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 936826793724870670) (lf 3457325) (lf 3457325))) (node (node (lf 15637749925) (lf 7527055287578597376016) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 7896107279136445759534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324271) (lf 1269848) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309923) (lf 1153056755543883812) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 10940039198) (lf 1062958370959065158) (lf 13355835527)) (node (lf 12282388647) (lf 6715425577628246376478) (lf 12282388647) (lf 12282388647)) (node (lf 66526963769429) (lf 7822338321638029361206) (lf 66526963769429) (lf 66526963769429)) (node (lf 113038991888536552793096246) (lf 127550328324104) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1187857) (lf 864791188510081078) (lf 1187857) (lf 1187857)) (node (lf 21475369022) (lf 774711502937882664) (lf 21475369022) (lf 21475369022)) (node (lf 1925351) (lf 8855446071655795523656) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 1044912086343401484) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 116559172272212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 900814491527741484) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 17181138952) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506497) (lf 15570108436) (lf 3506497) (lf 3506497))) (node (node (lf 1351104630041640972) (lf 9371756716550672252944) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085556937) (lf 8855401021365870575662) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 936856485035114564) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3482023) (lf 1153049059096592422) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 127557308317776) (lf 155659)) (node (lf 11142328850567594852390) (lf 7822338300747308433424) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 8855301945472603127860) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 1130531063778312272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7453250302387237781643) (lf 864785690750451747) (lf 1153052360450097232) (lf 7453250302387237781643)) (node (lf 172627486720042) (lf 7527136360068471586846) (lf 172627486720042) (lf 172627486720042)) (node (lf 1728715) (lf 7822338327135587500096) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 15972810760) (lf 2089211) (lf 2089211))) (node (node (lf 5704425477) (lf 1008913531800387648) (lf 5704425477) (lf 5704425477)) (node (lf 97926681115941660810297348) (lf 9371846801737359360040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1144026463994839116) (lf 6778560549) (lf 6778560549)) (node (lf 3211543) (lf 936825694213242892) (lf 3211543) (lf 3211543))) (node (node (lf 56628003266567) (lf 7526983229984559317008) (lf 56628003266567) (lf 56628003266567)) (node (lf 15772262603) (lf 9371954890327439704108) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 138004547862548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 1044949469739221014) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 900799095143424016) (lf 134156257230956) (lf 1089541)) (node (lf 92487031301390908245950482) (lf 1008885489422041104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269653364932) (lf 123157382692916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131123) (lf 1130537662727225452) (lf 8121131123) (lf 8121131123))) (node (node (lf 95117487743109) (lf 864786790262095907) (lf 95117487743109) (lf 95117487743109)) (node (lf 9224227824150015983770) (lf 7896125284738862252062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 9371900858127027437632) (lf 8523603999) (lf 8523603999)) (node (lf 140204310388959) (lf 114355115524104) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2326540) (lf 1008918479804039244) (lf 2326540) (lf 2326540)) (node (lf 1630279) (lf 7084333445201925619756) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8265105231896812109908) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 91268994875406) (lf 3260709) (lf 3260709))) (node (node (lf 1384489) (lf 6420241635954756255760) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 819750797746552878) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1130511269750145062) (lf 130307497500845) (lf 130307497500845)) (node (lf 3318163) (lf 127554355527716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 79172890812432) (lf 1098986069003272260) (lf 1006706695)) (node (lf 12685058213) (lf 8264916051025648255006) (lf 12685058213) (lf 12685058213)) (node (lf 122060220809414) (lf 7527136373262611120182) (lf 122060220809414) (lf 122060220809414)) (node (lf 1103514964915290292) (lf 936826793187459080) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9961448974183116652550) (lf 12080930868) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953575599) (lf 963857189729648670) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 117661166649416) (lf 17248821471) (lf 17248821471)) (node (lf 3162371) (lf 1099008059235991560) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 8264961094718503436332) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1269768) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 1153035863346249742) (lf 3424565) (lf 3424565))) (node (node (lf 7181033515) (lf 8855220860888101011472) (lf 7181033515) (lf 7181033515)) (node (lf 8707854109071898083468) (lf 7896125293534955274286) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 15838961772) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309929) (lf 11140792358) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133315338247) (lf 1008913529518686238) (lf 8781695123058330501190) (lf 40133315338247)) (node (lf 135801968418983) (lf 98966650126366) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 116560447045686) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 140204310323415) (lf 1062939679260966920) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 44531361882121) (lf 1008913531129298998) (lf 44531361882121) (lf 44531361882121)) (node (lf 17248559295) (lf 8264925063722461151272) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 1144024264971583560) (lf 1990891) (lf 1990891)) (node (lf 3490055) (lf 9076545758776975998988) (lf 3490055) (lf 3490055))) (node (node (lf 95119098552453) (lf 1080981569252753494) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333810761) (lf 918828890037256236) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388489) (lf 10403020812) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 129749620555796) (lf 3195205) (lf 3195205))) (node (node (lf 130303739125901) (lf 100065222246416) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579089) (lf 9371954891426951331886) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913489) (lf 1130531062973005892) (lf 62129856913489) (lf 62129856913489)) (node (lf 3342711) (lf 13154058308) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 135253889826896) (lf 1204357)) (node (lf 131403384971407) (lf 9371864802941729341456) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 7822320306140008218676) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 127553751547992) (lf 1990771) (lf 1990771))) (node (node (lf 5167489035) (lf 918841537910636588) (lf 1062977062656868440) (lf 5167489035)) (node (lf 1548443) (lf 8265006123018195828766) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 918839885153534016) (lf 1663131) (lf 1663131)) (node (lf 3113076) (lf 891820483057057800) (lf 3113076) (lf 3113076))) (node (node (lf 47830836371475) (lf 13423108168) (lf 47830836371475) (lf 47830836371475)) (node (lf 125908377215173) (lf 116559507521576) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 14228062292) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 1044912086343942156) (lf 3440925) (lf 3440925))) (node (node (lf 100617059377319) (lf 711647914015047696) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 98967723868206) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 138001863180310) (lf 7584194661) (lf 7584194661)) (node (lf 3424599) (lf 135247849783318) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 9663963152) (lf 135256305746036) (lf 4630585349)) (node (lf 12282388627) (lf 7084306415907579953182) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 8265096207105371308084) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131061) (lf 9395339272) (lf 8121131061) (lf 8121131061))) (node (node (lf 918813498284261508) (lf 11678277678) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1008911877701107776) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 1107999865461932040) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819095695) (lf 112163273244748) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1008922872817385556) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 114358739402766) (lf 3211559) (lf 3211559))) (node (node (lf 57727112224777) (lf 7527046280379342618640) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 105564793733166) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218401956012) (lf 1130537658029604902) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3473761) (lf 135250937036836) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1543626759) (lf 783715955963707422) (lf 1153051260133146692) (lf 1543626759)) (node (lf 1499191) (lf 7527055295275178770462) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 8265006136212335362102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511255) (lf 1107963581577674760) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96217938911371) (lf 1008905283517022260) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292319) (lf 1080950780041494558) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 139651399532616) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227907) (lf 140753998102536) (lf 3227907) (lf 3227907))) (node (node (lf 1351843) (lf 983107) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 105564659515436) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642281) (lf 114359611817992) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 1153049057485979662) (lf 3391803) (lf 3391803))) (node (node (lf 15772000427) (lf 7084360451406527102992) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 117659421818926) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735727) (lf 16375832692) (lf 140203907735727) (lf 140203907735727)) (node (lf 3244397) (lf 17181229094) (lf 3244397) (lf 3244397)))) (node (node (node (lf 79791760605864921497911300) (lf 86869472206878) (lf 1153056757825585222) (lf 79791760605864921497911300)) (node (lf 12282405033) (lf 8855247890182446678046) (lf 12282405033) (lf 12282405033)) (node (lf 778323) (lf 8265096208204882935862) (lf 778323) (lf 778323)) (node (lf 1144050111280365782) (lf 891803990382395400) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 9731956877) (lf 1144014371850010678) (lf 9731956877) (lf 9731956877)) (node (lf 581699) (lf 810740299956912168) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 131955086458956) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 9395961868) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 1080987068958376032) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135164195684672269221896) (lf 123156845821996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461640) (lf 936833944040112140) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162439) (lf 140753998102548) (lf 3162439) (lf 3162439))) (node (node (lf 130304812884109) (lf 7379562399781945344016) (lf 130304812884109) (lf 130304812884109)) (node (lf 132506252353681) (lf 7084369478396991160372) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 140754334285892) (lf 132507192107241) (lf 132507192107241)) (node (lf 3449251) (lf 134153572876356) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 123156241842243) (lf 16375513176) (lf 1204359)) (node (lf 1071952929991475342) (lf 131951059927056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063486623812) (lf 9371846808334429126708) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577896691) (lf 138005084799064) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217707533) (lf 963864884028997667) (lf 140753863868504) (lf 42334217707533)) (node (lf 1564827) (lf 7527172388865490616350) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 123158187999296) (lf 14832804045) (lf 14832804045)) (node (lf 1720444884563640382) (lf 1062957271447273480) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777031044682629126) (lf 1080973869248479267) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747289221) (lf 11275272232) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 14362280022) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 9076842996352382992396) (lf 3359007) (lf 3359007))) (node (node (lf 100617059360903) (lf 6715371526736136437776) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 810743598491795502) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1130494776941264932) (lf 7315497005) (lf 7315497005)) (node (lf 3211609) (lf 747687704002871332) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483200005) (lf 954852740864573456) (lf 1153030369411907652) (lf 2483200005)) (node (lf 1482805) (lf 8855193846986918133790) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 9371909858729212428340) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 76971719622664) (lf 7852433461) (lf 7852433461))) (node (node (lf 918828891648401540) (lf 95665565057059) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8523358271) (lf 10604183582) (lf 8523358271) (lf 8523358271)) (node (lf 53332690018385) (lf 1144019866925072448) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304358772929) (lf 134148203937800) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1581215) (lf 14228676692) (lf 1581215) (lf 1581215)) (node (lf 127007083520135) (lf 8264952087519248678956) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 8855446079352376918102) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 130851414065166) (lf 3326247) (lf 3326247))) (node (node (lf 1333122667058069512) (lf 774698308798349328) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 130306960629957) (lf 8855301942174068244526) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 13288824902) (lf 69826572574827) (lf 69826572574827)) (node (lf 3162467) (lf 140748494929956) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764917767) (lf 900806791725080606) (lf 8707800060372300988486) (lf 4764917767)) (node (lf 11437512784544503578662) (lf 8264925058224903012382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 109963377180726) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260759) (lf 17180033032) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 783705509597364358) (lf 98964100112436) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 17114325151) (lf 7084324435803647606824) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 9371900862525073948744) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 9395404812) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 1008922875703066708) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 8855301941074556616748) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487820840) (lf 127553751547912) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 11140382740) (lf 3375425) (lf 3375425))) (node (node (lf 8633859947400709554314) (lf 7822230214356251344912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843385361) (lf 139649654702126) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017710) (lf 2097307) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3244399) (lf 1062940778773020710) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1006739467) (lf 810740302842593320) (lf 1098992666073038928) (lf 1006739467)) (node (lf 1499305) (lf 7527091324072197799966) (lf 1499305) (lf 1499305)) (node (lf 1810643) (lf 9371954895824997842998) (lf 1810643) (lf 1810643)) (node (lf 1144050110474928310) (lf 1098969576328445960) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 105564391079976) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 8265105227498765598796) (lf 7852597349) (lf 7852597349)) (node (lf 3244303) (lf 134149814779916) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855906) (lf 139648916504696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035271) (lf 7896161321232462676012) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992018976014504) (lf 1044920335097200652) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342663) (lf 13153894422) (lf 3342663) (lf 3342663))) (node (node (lf 1062952877763674252) (lf 864770301345923088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1080987069898653840) (lf 8264961099116549947444) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192074449) (lf 138001997561926) (lf 132507192074449) (lf 132507192074449)) (node (lf 3219847) (lf 13288276038) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 135253218738246) (lf 155655)) (node (lf 61026049810447) (lf 900799098364952592) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309199059) (lf 105565196386356) (lf 16309199059) (lf 16309199059)) (node (lf 141303419314385) (lf 114359611883600) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624254603) (lf 783720904101576748) (lf 9076843033735778336848) (lf 13624254603)) (node (lf 516147) (lf 819742001653530654) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 900825486644019264) (lf 1827019) (lf 1827019)) (node (lf 1693419988264583272) (lf 720904) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3556941843) (lf 963875879145439267) (lf 3556941843) (lf 3556941843)) (node (lf 97926681115943860034904130) (lf 7822320299542938452008) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 9371954907919625748556) (lf 7315693605) (lf 7315693605)) (node (lf 3195157) (lf 8560172032700990390284) (lf 3195157) (lf 3195157))) (node (node (lf 30239724216359) (lf 6715326490739862650896) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557309112518) (lf 963864886311043116) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726059) (lf 1269780) (lf 15906726059) (lf 15906726059)) (node (lf 3342667) (lf 16509747222) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 819734300642795536) (lf 134155988795496) (lf 1597579)) (node (lf 3691421747) (lf 954842293893496848) (lf 3691421747) (lf 3691421747)) (node (lf 120960574963908) (lf 9371864822732938641460) (lf 120960574963908) (lf 120960574963908)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 95117487743115) (lf 1144008874291871788) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400987) (lf 9371846796239801221150) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 8265096213702441074752) (lf 6510338079) (lf 6510338079)) (node (lf 141304358953151) (lf 1044943972181000200) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1269907) (lf 954875284275494988) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 8855446054063609479208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 16107110512) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 6125057700878335901710) (lf 3178789) (lf 3178789))) (node (node (lf 8486285992611741450374) (lf 7822176171160722800656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531337228) (lf 7822239238048180518958) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057823949) (lf 1130538757407031332) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473755) (lf 108862657576996) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 1080953530431176720) (lf 1153035866970128452) (lf 13221798021)) (node (lf 1387172460461703188) (lf 7527046288075924013086) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135804116164807) (lf 9372026952319524274228) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615604) (lf 738668406630367240) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 25840603766799) (lf 864790088998453300) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341871) (lf 9371900839435329765406) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 918844283200045128) (lf 193520556769360) (lf 193520556769360)) (node (lf 1157564758318907584) (lf 1108013059601661960) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1843393) (lf 15033172003) (lf 1843393) (lf 1843393)) (node (lf 8486466154191170060422) (lf 7527091331768779194412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1080987063925211232) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 8560226076996030562318) (lf 3359023) (lf 3359023))) (node (node (lf 127554691580068) (lf 95667175669776) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707800064226900869260) (lf 8265042160611307880494) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291503) (lf 2056280) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342691) (lf 107763280150566) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 1071965570348023878) (lf 13356032135)) (node (lf 16577388723) (lf 7084360459103108497438) (lf 16577388723) (lf 16577388723)) (node (lf 66526426865737) (lf 8265060179407863906358) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310421719) (lf 129749620015112) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9346855575561) (lf 12214362166) (lf 9346855575561) (lf 9346855575561)) (node (lf 21475369022) (lf 6641611585233067819048) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 1008916275747618888) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 90169349013516) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 116556286296131) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745221) (lf 112161729380396) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 17181925384) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522881) (lf 2097172) (lf 3522881) (lf 3522881))) (node (node (lf 1351139264859291660) (lf 7084369458605781860368) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 132505178579145) (lf 963865985822670894) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1130517868833275972) (lf 1974385) (lf 1974385)) (node (lf 3228021) (lf 1153056755678101542) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 129756331606096) (lf 77978150488493595035746308)) (node (lf 11142328842320922066958) (lf 8265060158517142978576) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309182611) (lf 864790092555223092) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837136) (lf 1130534362313244752) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1155085) (lf 864785697394393132) (lf 9076897076931306881104) (lf 1155085)) (node (lf 1564861) (lf 105563719991326) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 7896125303430559924288) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 16375513096) (lf 2056435) (lf 2056435))) (node (node (lf 5704687637) (lf 105564055994432) (lf 5704687637) (lf 5704687637)) (node (lf 117111747322053) (lf 112161460944936) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 117661971955796) (lf 15906709733) (lf 15906709733)) (node (lf 3277079) (lf 8560226075896518934540) (lf 3277079) (lf 3277079))) (node (node (lf 88859811084653856798556166) (lf 86871082516496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1080958476622889004) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 137999849668630) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 1107999865461932054) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 918813493921341456) (lf 135255768875116) (lf 872488965)) (node (lf 12282405043) (lf 1080943083460100112) (lf 12282405043) (lf 12282405043)) (node (lf 134155184283844) (lf 131953475846196) (lf 134155184283844) (lf 134155184283844)) (node (lf 66528306159669) (lf 1130538762775740532) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 112711552868493) (lf 864786796906020910) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953559213) (lf 8855355976573503766558) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 8265105220901695832128) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106334) (lf 1044949469739221000) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302559) (lf 1080976068271767587) (lf 1302559) (lf 1302559)) (node (lf 56630687883271) (lf 95669054717996) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986864231) (lf 8855401042256591503444) (lf 7986864231) (lf 7986864231)) (node (lf 3309861) (lf 8560036925811680657422) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 6641602564839673528336) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 9371765740242601426990) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 936839992360697894) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3375457) (lf 129753378816036) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543577607) (lf 107212048367632) (lf 140750642413636) (lf 1543577607)) (node (lf 16443220149) (lf 8855211861385427648542) (lf 16443220149) (lf 16443220149)) (node (lf 135254830145746) (lf 105565330604086) (lf 135254830145746) (lf 135254830145746)) (node (lf 134705476960436) (lf 1044913185854963720) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 96216999387275) (lf 954862087988478004) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953575583) (lf 9371909846634584522782) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 123158724870216) (lf 15101305041) (lf 15101305041)) (node (lf 3187075) (lf 140753326931976) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 819749698234925100) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 2056200) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 1044913185855569934) (lf 3359031) (lf 3359031))) (node (node (lf 90068884478223274941366282) (lf 783705508053106704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 918829989548884014) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 16846258284) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342697) (lf 127554489745446) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40134926016521) (lf 1080953531370700830) (lf 1153049061244076102) (lf 40134926016521)) (node (lf 135802505322663) (lf 7822230222052832739358) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900403601495457864) (lf 123157516910646) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204310323383) (lf 1098968476816801800) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10035389073414974177288) (lf 1080963977066709046) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1581245) (lf 783718702192640040) (lf 1581245) (lf 1581245)) (node (lf 1925315) (lf 116561923440716) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 107761535320076) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 117658683899990) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852041) (lf 9371864818334892130348) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789388457) (lf 16845471756) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260741) (lf 134148203937812) (lf 3260741) (lf 3260741))) (node (node (lf 103915460010125) (lf 7822239221555506102288) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353737) (lf 1080959576134516782) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 1130533261996294212) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375481) (lf 127556503011396) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 17181573200) (lf 1335429)) (node (lf 131403384938639) (lf 116557896908816) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 8265042163909842763828) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 138004279394392) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957189) (lf 11544059948) (lf 1071984262045827160) (lf 1140957189)) (node (lf 2056381) (lf 8855301933377975222302) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 9371864829330008408128) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3113068) (lf 936856480001851400) (lf 3113068) (lf 3113068))) (node (node (lf 30238650327047) (lf 13422362691) (lf 30238650327047) (lf 30238650327047)) (node (lf 117111478853765) (lf 117659019165736) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 139652204838996) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1062926485121859596) (lf 3473693) (lf 3473693))) (node (node (lf 96218610196615) (lf 9371657637358869921808) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710789) (lf 7822230230848925761582) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 138004279394326) (lf 7584194637) (lf 7584194637)) (node (lf 3490135) (lf 17180590102) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 10939924496) (lf 17181868148) (lf 1409392645)) (node (lf 16308953267) (lf 92369580261406) (lf 16308953267) (lf 16308953267)) (node (lf 52232775720983) (lf 8855392017465150701620) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528306044981) (lf 882782497342062600) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7527046280383705464964) (lf 954858784151683107) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362592311) (lf 117658348077086) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 9371954901322555981888) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 140751447654408) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966579343) (lf 1144026463994478627) (lf 14966579343) (lf 14966579343)) (node (lf 12027736550504384708614) (lf 98967589650476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 9371954912317672259668) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 9530179598) (lf 3227943) (lf 3227943))) (node (node (lf 1333088032240467976) (lf 94567664025616) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130306960662733) (lf 7822284274044454305838) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 140754334040102) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3490145) (lf 17181212708) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617368583) (lf 810737553727979550) (lf 1153055658179723332) (lf 2617368583)) (node (lf 30239992635415) (lf 95668115193886) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 8855301946572114755638) (lf 53332287348821) (lf 53332287348821)) (node (lf 69827109511223) (lf 140747017928712) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 96217938911367) (lf 1008913530995081268) (lf 96217938911367) (lf 96217938911367)) (node (lf 17114325175) (lf 9372026940224896368670) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 8265096218100487585864) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 78074720927756) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 1597560) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 7822284272944942678060) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 138002668584968) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 1153055654555844622) (lf 3506491) (lf 3506491))) (node (node (lf 11745452171) (lf 7379508356586416799760) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418129) (lf 123156980039726) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 16846323828) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309933) (lf 8560226090190170095654) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9740205152082650513412) (lf 1144003926154002462) (lf 1044949469739286608) (lf 9740205152082650513412)) (node (lf 1499317) (lf 810734802398773278) (lf 1499317) (lf 1499317)) (node (lf 778315) (lf 9371900852629469298742) (lf 778315) (lf 778315)) (node (lf 1144050111280365750) (lf 936839987327189000) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14026940559) (lf 900825483422728227) (lf 14026940559) (lf 14026940559)) (node (lf 614467) (lf 8264961092519480180776) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 13691191372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 127552744914956) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565637) (lf 123156242038880) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485861384) (lf 131952938975276) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461608) (lf 1130517865075179532) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211591) (lf 11006148630) (lf 3211591) (lf 3211591))) (node (node (lf 846771849111306380) (lf 7527136352371890192400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1080987069898653896) (lf 100067638165556) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363565) (lf 936857584546742342) (lf 141303419363565) (lf 141303419363565)) (node (lf 3506553) (lf 135253084520516) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335431) (lf 10939727939) (lf 16509747288) (lf 1335431)) (node (lf 1071961176664260750) (lf 9664659472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308436063486623764) (lf 112162266251316) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443662547) (lf 138005219033176) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020005381) (lf 1008900885470511148) (lf 140753998102616) (lf 3020005381)) (node (lf 2056383) (lf 109961766567966) (lf 2056383) (lf 2056383)) (node (lf 123160135106764) (lf 131954281152576) (lf 123160135106764) (lf 123160135106764)) (node (lf 1720444884563509310) (lf 1098986069003108360) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777044239291965458) (lf 1080973869248479299) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 125907840311429) (lf 139649252048936) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 139652339056726) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 1153049057351761932) (lf 3408159) (lf 3408159))) (node (node (lf 127005875364007) (lf 7084306408210998558736) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 11007123492) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277145) (lf 8707610890496253411364) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 954870333050617872) (lf 936856480538820676) (lf 4630683653)) (node (lf 29140480991253) (lf 756691606870229022) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 8855446060660679245876) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434528969722038816768052) (lf 1044912086343319560) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 95668451344430) (lf 1171471) (lf 1171471)) (node (lf 4228309039) (lf 139648580960286) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315920) (lf 112163608428616) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303419248833) (lf 135247849783304) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1843359) (lf 14362001443) (lf 1843359) (lf 1843359)) (node (lf 127008023044231) (lf 8855247897879028072492) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 1008923972329013334) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 134149948997646) (lf 3457321) (lf 3457321))) (node (node (lf 11342766245) (lf 9371720687753653223440) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 864786794020339758) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 16845946950) (lf 69826572574823) (lf 69826572574823)) (node (lf 3195235) (lf 8707908128071660404772) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 918821190502735902) (lf 8781587036667273412678) (lf 4765048839)) (node (lf 11437512784544503578646) (lf 8855220868584682405918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 8265042165009354391606) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975260727) (lf 91262015422472) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 783713206245908618) (lf 1144013272338382900) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1581121) (lf 7379472340983537303592) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 8265105225299742343240) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1044912086343385100) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 1008922877850550356) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 864785694508711980) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 138004279394312) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 13153894420) (lf 3408193) (lf 3408193))) (node (node (lf 1417261) (lf 8264952072126085890064) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 8265096203806836424750) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080995317913796782) (lf 2097403) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3285391) (lf 140748629147686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885787659) (lf 819747502097350696) (lf 1107999865461997648) (lf 2885787659)) (node (lf 1581237) (lf 100066161770526) (lf 1581237) (lf 1581237)) (node (lf 1810635) (lf 9372026953419035902006) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 140748628738056) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 7822284270745919422504) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 8855401037858544992332) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 17181016076) (lf 3408145) (lf 3408145))) (node (node (lf 8412490009117514285188) (lf 6198817656675055681552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 8265096202707324796972) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 1130531059214909452) (lf 7449976939) (lf 7449976939)) (node (lf 3457353) (lf 13288128534) (lf 3457353) (lf 3457353))) (node (node (lf 8707709974640019669132) (lf 9371810759746200797200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898621072) (lf 8855256909476329340980) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419363537) (lf 1130531063107223622) (lf 141303419363537) (lf 141303419363537)) (node (lf 3375485) (lf 127556637229126) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286727) (lf 3506557) (lf 17181491270) (lf 286727)) (node (lf 61026049777679) (lf 9371846788543219826704) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 7822284277342989189172) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014928) (lf 138002668650576) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476787339) (lf 810742501865848876) (lf 1153049061915164752) (lf 11476787339)) (node (lf 516139) (lf 9371765731446508404766) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 9371846814931498893376) (lf 2056415) (lf 2056415)) (node (lf 1693419988264583256) (lf 15570108424) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5704425491) (lf 963875884313002048) (lf 5704425491) (lf 5704425491)) (node (lf 97926090784102505085681668) (lf 8265042157312772997160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1080976068808933452) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 7674737324360576057356) (lf 3277077) (lf 3277077))) (node (node (lf 30239724199943) (lf 7084261372214724771856) (lf 30239724199943) (lf 30239724199943)) (node (lf 127557309112516) (lf 8855446056262632734764) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040943819) (lf 2056212) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 2097174) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 819744752043212816) (lf 17181769832) (lf 1597587)) (node (lf 3691405331) (lf 9371900831738748370960) (lf 3691405331) (lf 3691405331)) (node (lf 134155184283858) (lf 116560312827956) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787531) (lf 810743601377476654) (lf 112709673787531) (lf 112709673787531)) (node (lf 2056363) (lf 112160789856286) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 8855392024062220468288) (lf 8523604055) (lf 8523604055)) (node (lf 141304358887647) (lf 1062958370958917640) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269899) (lf 963882483530252364) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 1008898683561574440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 139654083887216) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 90169483231246) (lf 3195173) (lf 3195173))) (node (node (lf 8486322021408760414342) (lf 756683910288834576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 7896026214343152943150) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 11141341222) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490139) (lf 114360215797796) (lf 3490139) (lf 3490139)))) (node (node (node (lf 107763146522757) (lf 79172890550288) (lf 1044942872669519940) (lf 107763146522757)) (node (lf 12148170917) (lf 94568603549726) (lf 12148170917) (lf 12148170917)) (node (lf 135804653068487) (lf 1144013269855305780) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706416484532) (lf 747675606019325960) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 25840603750411) (lf 900818892459933748) (lf 25840603750411) (lf 25840603750411)) (node (lf 8523341855) (lf 8265105202209998159902) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490641) (lf 9371864833728054919240) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157564758318907584) (lf 140753058463752) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 123158188507280) (lf 15033720928) (lf 123158188507280) (lf 123158188507280)) (node (lf 1035945575395639430) (lf 100067101294636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1144037459111116896) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 9002947934765865107470) (lf 3408175) (lf 3408175))) (node (node (lf 1400875) (lf 7822203192758487072784) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 900815591039369262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361578709332567834670) (lf 15570526312) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3178857) (lf 108862791794726) (lf 3178857) (lf 3178857)))) (node (node (node (lf 108862792384647) (lf 13087522846) (lf 1107994367903858758) (lf 108862792384647)) (node (lf 12819292327) (lf 7379508364282998194206) (lf 12819292327) (lf 12819292327)) (node (lf 66526963769417) (lf 8855355989767643299894) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310421687) (lf 11006148616) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 44531361898509) (lf 954863187500105782) (lf 44531361898509) (lf 44531361898509)) (node (lf 2621505) (lf 7084333443002902364200) (lf 2621505) (lf 2621505)) (node (lf 1892547) (lf 1080973869785677896) (lf 1892547) (lf 1892547)) (node (lf 3358983) (lf 9076536751577721241612) (lf 3358983) (lf 3358983))) (node (node (lf 88255274414894044026257412) (lf 116561319755860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 7822338316140471222316) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404841) (lf 137998104690700) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 1107999865461932052) (lf 3547567) (lf 3547567))) (node (node (lf 95119232770189) (lf 7379517363785671557136) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 9371909855430677545006) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 107762542116932) (lf 62129856946281) (lf 62129856946281)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 130855843250256) (lf 1106053)) (node (lf 11142328850567594852366) (lf 8855355968876922372112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 9371810779537410097204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731804368) (lf 1130537660848177232) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140957195) (lf 918828892922937388) (lf 1153055658985029712) (lf 1140957195)) (node (lf 1548467) (lf 7822284265248361283614) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 8265060184905422045248) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 16509747208) (lf 2056427) (lf 2056427))) (node (node (lf 10182981059645083369476) (lf 1144019866924613667) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 125907840344261) (lf 7822338313941447966760) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 123159530176596) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 9076734909961325903884) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120682653817520134) (lf 7822131135164449013776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 9372026947921477763116) (lf 15772246155) (lf 15772246155)) (node (lf 7584194667) (lf 1269782) (lf 7584194667) (lf 7584194667)) (node (lf 3424597) (lf 140751447654422) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 918823943845543952) (lf 17181802604) (lf 1409359877)) (node (lf 12148170899) (lf 1143993478646005776) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 12080578612) (lf 1761367) (lf 1761367)) (node (lf 7852679221) (lf 140754334695542) (lf 7852679221) (lf 7852679221))) (node (node (lf 112711552835717) (lf 918829986595848227) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685058221) (lf 918821193455861790) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 8855401031261475225664) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106302) (lf 1062963868517138440) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1288081174635470870) (lf 112161125761100) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12027664485213765386246) (lf 8264925065921484406828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 963886876543598676) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 107761669537806) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 6715389541134645952528) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301381) (lf 7379562416274619760686) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218402152620) (lf 1130517866820010022) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3408225) (lf 130852890460196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 1144003925214478352) (lf 8707908145663846449220) (lf 2617319431)) (node (lf 16443154597) (lf 774706005379743774) (lf 16443154597) (lf 16443154597)) (node (lf 135254360342726) (lf 7822284278442500816950) (lf 135254360342726) (lf 135254360342726)) (node (lf 2023543) (lf 1062927584632881160) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387271) (lf 954870335466537012) (lf 96216999387271) (lf 96216999387271)) (node (lf 17114341567) (lf 1008893186003435550) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 131954818023496) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 140753461166088) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 16107724912) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 7379562415175108132908) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 138001863180296) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424567) (lf 1062927584633487374) (lf 3424567) (lf 3424567))) (node (node (lf 11745468587) (lf 9371729694952907980816) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395977) (lf 9371864819434403758126) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 15973179502) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178861) (lf 130853024677926) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9740061023700435124228) (lf 86869471944734) (lf 1153051260267364422) (lf 9740061023700435124228)) (node (lf 1107989974220161190) (lf 7896017198347805163550) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691900407449987498056) (lf 131953610063926) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310192311) (lf 140748494503944) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1225023080250851340) (lf 100066497855542) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2105537) (lf 7084360464600666636328) (lf 2105537) (lf 2105537)) (node (lf 1925283) (lf 117661435084876) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 108861046964236) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130181) (lf 1144031964036055126) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874249) (lf 116559775957036) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 882790748511567884) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 17180590100) (lf 3293509) (lf 3293509))) (node (node (lf 130304812884133) (lf 819734305072136208) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085524113) (lf 9372026949020989390894) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792662171728) (lf 1130537660042870852) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3408249) (lf 129755526299716) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 92369916026920) (lf 15570108504) (lf 1597573)) (node (lf 855780147877691534) (lf 117657408552976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 8855337974269622157364) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896947) (lf 138004547862616) (lf 7986896947) (lf 7986896947))) (node (node (lf 3020038157) (lf 954857689941966892) (lf 140753058463832) (lf 3020038157)) (node (lf 1564851) (lf 864777997927317534) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 116561118134336) (lf 15101305045) (lf 15101305045)) (node (lf 25502318700) (lf 107758045659144) (lf 25502318700) (lf 25502318700))) (node (node (lf 47830836371463) (lf 13423370312) (lf 47830836371463) (lf 47830836371463)) (node (lf 125907571875973) (lf 123156577386536) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 123159664394326) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1107962482066653196) (lf 3490077) (lf 3490077))) (node (node (lf 127005338443943) (lf 6346436645261274316816) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 7896017207143898185774) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 17181925398) (lf 7584194605) (lf 7584194605)) (node (lf 3539287) (lf 140753998102550) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483134469) (lf 9664225296) (lf 17181884534) (lf 2483134469)) (node (lf 16308920467) (lf 7822176178857304195102) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 954862085102796852) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305913909) (lf 891789696731021320) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828891648401546) (lf 963865983540641827) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362592303) (lf 123155906297886) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 1080969471739166784) (lf 17114587295) (lf 17114587295)) (node (lf 141304358904033) (lf 127550328864776) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 999903581552459918) (lf 14227767331) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023060679) (lf 7822230229749414133804) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1080980466855444564) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 127552879132686) (lf 3260711) (lf 3260711))) (node (node (lf 1333122667058085924) (lf 7822194185559232315408) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 121510062301325) (lf 7896071250339426730030) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994217999302828) (lf 13154607172) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3514795) (lf 1044925280483475492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 819744752982736926) (lf 936857580050448454) (lf 4764852231)) (node (lf 65424633258007) (lf 7822203200455068467230) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106603593) (lf 864791192066850870) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440279095) (lf 163848) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 6420178585566483398790) (lf 1080962877555081268) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819226783) (lf 1144001175227400222) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 8855392028460266979400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 8559928838321111941132) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 17046683715) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 7896071249239915102252) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 10402594824) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522875) (lf 180244) (lf 3522875) (lf 3522875))) (node (node (lf 15772016811) (lf 7527082309176361648144) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192777) (lf 131953073193006) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 16510050422) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162479) (lf 1153035864956862502) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205152083120300038) (lf 774711505823563816) (lf 1062963868517204048) (lf 9740205152083120300038)) (node (lf 12953510057) (lf 9371756724247253647390) (lf 12953510057) (lf 12953510057)) (node (lf 190221820510282) (lf 8265105215404137693238) (lf 190221820510282) (lf 190221820510282)) (node (lf 1144050111280234678) (lf 91265370996744) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14026940557) (lf 918839882200645667) (lf 14026940557) (lf 14026940557)) (node (lf 680003) (lf 819747499211669544) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 139651667968076) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 129751768203276) (lf 3178765) (lf 3178765))) (node (node (lf 125906229436549) (lf 123158389522528) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 11543707692) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 85221547114508) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 11140382742) (lf 3260743) (lf 3260743))) (node (node (lf 1062952877763674276) (lf 105562780467216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1008921229187940496) (lf 7822239241346715402292) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507192107217) (lf 1130517868967493702) (lf 132507192107217) (lf 132507192107217)) (node (lf 3539321) (lf 17181474884) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 756694357259911184) (lf 2097240) (lf 1597575)) (node (lf 1071961176664227982) (lf 139647641436176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 8265060178308352278580) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 17181139032) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167489029) (lf 1008913530458210348) (lf 1153055660595642472) (lf 5167489029)) (node (lf 1466539) (lf 7896107270340352737310) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 12885884992) (lf 1826911) (lf 1826911)) (node (lf 1720444884026638398) (lf 140750642249736) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10256777044238822162438) (lf 109962102505544) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377182341) (lf 8265096200508301541416) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 131956428636256) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 1153056753933271052) (lf 3440927) (lf 3440927))) (node (node (lf 127005338427527) (lf 7379454313390888255504) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551661581) (lf 7379517380278345973806) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 16845668388) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342681) (lf 9002758795676143108132) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630814725) (lf 963859940119330832) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 64324987412501) (lf 6641602572536254922782) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 1008905280631341108) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 1062926485121237000) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 17043571204107) (lf 819754099167117364) (lf 17043571204107) (lf 17043571204107)) (node (lf 4228309023) (lf 7896161313535881281566) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 7822338331533634011208) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304291786976) (lf 17180590088) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 15100797073) (lf 14362632278) (lf 15100797073) (lf 15100797073)) (node (lf 1035945575462789314) (lf 810742498980167724) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 9371954913417183887446) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 135249460641806) (lf 3162411) (lf 3162411))) (node (node (lf 128104447402149) (lf 6715398548333900709904) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 9371810776238875213870) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897071) (lf 13959913552) (lf 62129856897071) (lf 62129856897071)) (node (lf 3228003) (lf 9003056033251550101540) (lf 3228003) (lf 3228003)))) (node (node (node (lf 79187223900077411688054791) (lf 918823944785068062) (lf 1153035867104346182) (lf 79187223900077411688054791)) (node (lf 11437512780695877238806) (lf 783713204634501150) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 900819989085880374) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975162455) (lf 180232) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 783713206245908614) (lf 864791188308672547) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 21475369022) (lf 94569274638376) (lf 21475369022) (lf 21475369022)) (node (lf 1876163) (lf 8855401035659521736776) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 1107962482066096140) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 1080980471888609364) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 9371810775139363586092) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751456828358694338600) (lf 138004547862536) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 13959299092) (lf 3440961) (lf 3440961))) (node (node (lf 59926403964941) (lf 8855247882485865283600) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716465226405969936) (lf 954858786567913518) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1144046262788374702) (lf 891820488761327684) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3342703) (lf 8707908129171172032550) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2885804043) (lf 11275624488) (lf 140751447720016) (lf 2885804043)) (node (lf 1482921) (lf 7896026205547059920926) (lf 1482921) (lf 1482921)) (node (lf 2056413) (lf 109964048269376) (lf 2056413) (lf 2056413)) (node (lf 66528440393817) (lf 13153894408) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (node (lf 1728707) (lf 8265006128515753967656) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 9371909871923351961676) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 7305793435686459179020) (lf 3457297) (lf 3457297))) (node (node (lf 8412526037914533249156) (lf 6346391609265000529936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747652) (lf 954857687056285740) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742795) (lf 747682759824424974) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 13959299094) (lf 3162443) (lf 3162443))) (node (node (lf 1062952877763625100) (lf 109960827043856) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 9371765743541136310324) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 1130537660177088582) (lf 141303419347177) (lf 141303419347177)) (node (lf 3391869) (lf 129755660517446) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p34746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63a90cc2f3029a14dc0c7833304a610bc33c52178ef2483c0c6521585e614cc21b8332a42744c43ba52118cee19e42a09170a41f1eac39c520d890a0f02905c4f90abd482627585e2a40f463c3e3520585e2141c209830aa40719d42ea84f488a308ec324444f889e120c228514d80ca4532900c403089947fe30d851b09e947f620a830aa1b30be486c51fb84b247ba8fcc2f30666046c8f28776a3ef14cc21f8332a3eb476402891f38f9601d4379c7ab0de547c62878576a3df05348f647358e6a1bee3f386faa3db14ac02c818ea3d7186c33c433f85f60cfa8f4c11f23cf1cdc8f2c7dd0e190d0e0318342a3c7128c163869d23c3430c097512f80ca44ba8efc4b5089947761be85110ae505e60a9804102f1193615c8647894a460a2dbc64d09ba191a2d9c5b709b616ca8edc3e309320f2a04dc09b22f6166c0f288050e871f8c3a151d98a52157a0c0c51f0301475e04180b0a3ab186c32251d38c36146c32251d189e600a28e7c3dd07aa33c28e6d07920ea179c83b47cd8eb21f320b1c14b006e07840b140b5810602d28e5c68b0d8519ee30d86488cef19dc272867aa393403480785e72015471e1659146a38b404480586832011470e06d81d1010607f28e0c8150eaf0a2c3b38756a37f0974408c8110e9f1fcc3a751bd8a821a8c33a51bb83ee07fc0e880b2a373112c33951b7810602ca8dac127016546ce04180d8a32b465480551b182ae0744014519f80a2467a8d7c01d09e946b629b833185e60cc28d5c2f300ba0cca8d4c1550a8a13d28d3c5df0dd94696319863113b51c9e039872723471fec37751a18bbe1f1a8cfc2f30662467603987738ee61fe437651678036459a8cdc36f06aa354286ad0d52333073c10b51978836200c3c7c7f30f1d4656808867d2025464e27a868d2323188424a47ff8a7215d23f8c28b0eb620343a846df8ffe1b7c3d784c08d0f200c34386e18dc21fc2184c2f10611463e3fc8772a31b120424983c2a317052c0b1461d8d1a18728c4c2f109fa0d8418451878bba073c155461d8c3a12528c2c4b5026d02ee25b82db0d6502de05b80110175460e8ba84c0a303126c18683c2a2ff1a2c259866f0d6145f615b82e4a2f7166c34a5179894245de261917585ca45ce3da87b70ec545c6257868b0d761e4e16786b28887110c3c9871ea2df130420b81288da3102c013801b089a112c2a383428d9f003436886cea2db161c1c8514f8986448634f8f5790161eb2210c2d90d690d1e288832080d713fc0b14007809a01440038f7c80d30b54357400781d601347bf804d009e3ddc2a582fb009a013c0288049229e1b641a383771f0610bc7c08f7b009a0554034806b009210843408f8504d2069c0038f56884344847ab441f883e108424a516b8972051a8b4c50f0ae9459e01080d8a2cb126c1e346b58d161ad28b1c2dd028d458617c8153008a00a28afc4030929457628b83bb0641456e1bc80088e0b1fec38247d78f8e1fe43eb51598a3e01141925121882a44823b7c79b0e5f1fec39346d986f6002629e9156800f13f4004800700021054185876f037a1b647ba872d012e058a36ec6dd0e5d022e093808aa2430264890479d8fba1e72893c08901b11c6e893871a86830bec1a0515785f60d0a8a7cf7d05f6453a8aac5430a9608628a9c0e3028d453617d914ca297452c38d51518b720872374c6e90e3506a634581a90a8a152435a514f9efa3ddc8a6c54b0685452e40687aca29313ac3225147839e08728a2c49b0849450e17d8346a28344a4261513f85f6152c1a3513d82aa152c0d4513b880610aa89cd1390d761adc64851399a021ae464751378eda1c1e3ee87068fa71f9c3e951358c36190a899c499078544c63fd876aa25f152c0d3512d8e7e1eba374c6e922571eb42615129a1a21eba893c80d0ff91e563db87948f271b843c951258ede1eac3965123855a43d2890c00900020c1c236911f8ed61fec3cd511d8e961fcc389511b8f5e1c4636f871102511abe34586aea2331dac3fd87c8a22f0aec1628baea22b16042d751138e961fcc4015111839e0862887c53b0ae544360e785ab02da07da2bdc4d90ce915e62bc84d90af5442e27284eb0bb1442626c84db0bb1441e0fa82ab02b6088c1215105a162201a881c08d0b1a43d2880c5410ce943fe18d842ca1fb202c3fe50fba1a243c287cc26f053e088287bc15702b20aaa87ac1cf03f51cc639887f90ed143ce1c68494a1e318cc34950ef8eba1cfe40087108e03437417046e38dc61c02366c6cd0e7e0732876c2fd05fe1252875c401088543a6057817103f9439e12390dea1cb18a421350e38b2e1a52870c22d21bf073c15782aaa1bb43443ae50db856e0ad45cf50d98a360c9a2f0c7250bbf1fe439840df8bbe138c2f040dd81ba006406f50d78eb60b823b2c2e10dcb1b943b247bb8d9a1eec26b50d585b20b2c3604745901a1d12869c403084d17be2f786950fc2434640087fea19f0ae4866c2e5219704c4864c75b218f203438d50c58262430e40987218f6e1c82405c80d1015430615781f6a17f0b9485ec80b101a1d6a85dc4a5157542e617290b7812e42d63b190b3825642c63718716a15f025c856c12b0dfb03bc38888010df942ae8558b6b013226ea855c09701422842854c4a5057204ba853c38b0781429669283d119e9) (ReplayFast.packedGroup 6 0x15a96cc52f00a200b407592d70661015e025805725af1dcc03852d58d964b4e37b80a2a40f481c1985119861244642ae52d18a3a05fa967c47908994b3626c9156a5970abc87a52c9882a0c2a963c43906a60cca90cc53924314b16285918b224a0c2a961c53f0a264b0603c81a502fe43840be52bf8a3e05fa95ec29903f54aee28f817ca4f70bcc93d9260a5731cbc0b2472b8e0e1caa95bc52b036206321e5c04f0362498a1e2c3c508fa0f2a8dcc6a323714a5e01e9296945328a4515845514494ad62d4860a9003085440052b3a31e0cc2930c05b24c14ac63d684c0a55f13043a987aea55b17ac7d752ab818a2f4a954c1d709e94a9e21d8662a54b138c2d64559a2321562951c5390a1a17cc2ba52a18a1a15d294fc3dd1a3147a601c91e8a53b10e407e87c4a5371054236529988e2447c1835297882a0c1a94ac50f24914a4e2a191428ed71dac3b35291892e1092947c61b24d14a3624c83c0a3eb00e48fa528b8a0e0c2a943cfa908763eca37dc6fb019549462888324a43714ec2bb52198bf215ca90bc53b24a1483e11981028df71bec3695203884a158e24583c28ac3158c26a8560a3ff01ec3674ce199c2046462f51f9896e04da8fbc38d011543e616890f88ef31de490d51f5873646228f4c39b060d476628b8324a373442c93450ffa1a2438a39ac0cb0e6a0632406c483084d20062a281a48ff31c1c00647df8afa1f7a3f9c54b06891fa629e83448fcf017490c47e38a82480a3eec54923711f1602d91f88f870d748fa47c18a5e485a3dfc05d23d106a60aa81a88f6f0be494547b586b247623d5c2f923fd1ea602e920e8f4f0bcc8fb406b829601aa3d2c49b21fd05860a5816082cf052c0b3416582960592182c2f106090c1e1788306832305340c8433385e60cca0c6c14d03190cd617983348ecf0d9494347238ece1c8a38cc7670e311d563db87548dab1edc36a47898f6e1ed23acc7b70f111b6e3ac86da8deb1d6437a46eb8f561baa36bc7ab0dad1e1e3f187868efb1f8c3be473d8fc61cf237fc7e30dfd1d2e3f9874a8ea720043a946e790021b9a3bfc80d0efd017e406805e8e9b20343a6422b8fba08aa3d1c7dd0fd11d263f387488e831fe43a046cb8ff21b2a26bc7c509ad1e863e184d68f0b1f0426b47838f7e135a23bc7a908ed1e063d284768eff1e8423b47558f4e11da3a9c7a308ed0e263c283888e931e041c447418efe0e22375c78307110a2e3aa828a8dcf1d4c145422b8e9208aa0e6c7410399017e373805e8dab1bac02f400d8daa0032369c6d300191b2e365800c8daf1b5c00646db8db60032918c543067d015e02b9230a437017490d426d86b609b21a1c2fb068506060a9818082c714140b151ad80ba46b28c2c123230945b617e916c8f271a2c3c9515d85f245721a3c2f9068d040e09281028c4f1a3431341db82ae076a356c68b0d591ac634586b08d671a2c35941a582aa06920d1c15503450e4617e839082ff054c0bf417b82a605ea0bec15302f906860aa81a086470be4191432985f20ca22c5c68f0b150d1617d83448473056411c440f85fe103a09bc123026d0c9617c832486430be4190517f85aa45fa05dc68b017544f6032913ca2b30be48ac528b87660c924cdc99b135219544d341ff880611220fcc1f9052207fa8f6c059029a49048f391eca3fb0d948fe52898a8e455a943c03d23f94a162a19156a4fb149c93e91faa507484c19852398a2e48e2870c2d121c11c5e38b828b0f6e1d5239dc7590e754a061c683c684c7098c15552698a8249a293fd1a10ab949f68d0855ea40f481c2ae527b8d9e1dd293cc15504d215240d1522b82aa48aa93bc51b226a10448e9823b021d47f617884fd23f949d60198074a4e71fec9315271a1de0b7a930c2f324c149be2a4826923d549b621c8ccaa4d70534103818c86170bc4185418f829a063a90bc14d2462081c90b52698d4619ca933c0e500e5499628a9134a3b313ec34191d8a4c700bc03a526188720cca897c15504d244ba92fc085092949760319142a4571524915525b8b021a8c2ec52598b06125289fc065227d48d62c085ac8f9b1bd43e6855c8ff71f3437a47d9888e48d23dec57d0b92135c3ec87fb0f79495e24d84268017002c065514f8946453a3e8c7fb0fa11be63fc86f88fb71f9c3ed51e984b210fc8f4921a8fbf172439d87590fbd1d46406875105151c3638687dd0de148b629e922ca4ab03f420a803d021d494e1578250a4a3186c339524f8b0217cc2d8432f85e60cba926c4eb0bb91fae0aa912e885b198c3f5873a885310a423d842c864f0be4193524b89b61772924c53b0ae9491e14f82168e131fe4384523985f2010c91c476b8ed610543fd879b08e149162be859ca487188c155524181fa047a91fc4e709d200a2907c2f304b247dc90d8779a41e1de291ec76b0ff61bbc03a523b85f61434021837924730efc1925237877a0eac24a522d8a2248b291ac445092948ce04180daa46314bc198426d80a24852135c26b04da0aaa917c5f3244d1fae3ac87ea834f1fec3de84d680f305540d340778a7a0de42888576800301dc0008078a45b0de42b9522b84d2069a914c2f100660c2a913c5810bb948962f985390bb9488e39f871ca443075c15551a3a3461daa90fc033240948760a6853504b2063a90dc14d0a6e)) (q (ReplayFast.packedGroup 6 0xac6b58367161e1b646dd92f925b701441b386ef0dda44c48c7921f242a374c30d8dd6961f370c6db8d6b0902123c6df918d073616c46c28047084a05ac20a8b0ea49f370c5b38db7005635ac6a58367249e36fc1cd8d85252e1dc437a92f8a49f2d9c6db8dc31a960d9c6e7802b1ad612042478d85008e109420a92f90dde44c494b81c3160a02641bd89a51b7603d496d8d8096cf223c6b582a5052601140fa8d9d1a9636145b3924ea7a736fc6a583571ad603ac07c89fea627049c09180e301ca035c6c0524f9a9600ac6e1924f262614fc29e853b1b4e36ec6eb84370ee5493e6a5850d06920c441be83791b7e36ec96c924f1b9d4c4e2868ddb0bfe15ca5bdc5ff1bb52d9e244848f035606b46d3922b0a7e01e46eb8d8f04a601346e1844d087649048f2877704da36ec1bc87e8911f0a9414981fb111e372c6b58b671b6e352c6e18b7b06920d6c1b893d296f7352c6c28dc3008a36740f0802b0912123c98981ab036606b49ec8dc71b4e48ac29f8dd7089a363c03c843b16f6043413a8b38a6274c4c0b153d99a9601146ce8481091e0c542138add036606b46e38da70a7e47c25b3cd6b1b96223c015850316ce352c6c28dc306ce4b243b886f5012e01c49ebc04d1b1d4f4e9e98dc696cf12042498301079235ac6e5839f05260a940fd8d85060212042478b671b854f561b38dc2a7a700246dd53d1809a01ba000c34900012d9e212841516cd4bbe977872ca79f4f3c6fa836d1bf14f3e1ab835b1c09468e18491a300e54f362529398a78f01349204893824e048c070488f85260a940fd8493024a12040938dcb1ad6224c6ce81e1111e0f2417c88950051223e6ce81e1024a049c447839d073e36fc6db82f9005205542708da7064a0df46a581c5035a21da449cd6b1b960a4c15281fb09260494240812702a645849e68029079236dc0d582fb073e140c01c8dbb1126025c9e783090ee2352c37a93c6a79f0d446a553cd824a049c0be815309be00a29e5c2b905c5223e0928127111e224c01453c986f207129e3c05100e54b062a5806525814f160ca819722854f0e050812aa78317448ab53bf88c2118c50253bd8b3e169427a53bb85fe0bec22553b98a2e1454211474f8e9e1d7a9dbc68f0b0e12529dac15702aa085a9d9c3e506220e1a9d8c4a30ea54ebe2018424a75b075410e53ab85f20bf41e053a989464c7c7ab84c0a74f0e1c1c0853d22854c7e160931ea74b3ef49d1d12d09814e867de939fa25a130a9cec565066e0dfa9cdc48b090a11329ccc131272f452c2604fbd812e04aa7ced1a7031d39ae7358fbd03623e729cac06308a5087e25986b08437087c14c821aa7271adc9c8c5d327194e3e2db9034a71b0b64359538ba1a249329c4c2e1217a1a729c3c74504114e162a481a2a707072404d53818816040a9bfc47b08994df616384ab0d3d4dee2a99026a6f312cc3c953778c42103a343c6870d25454605e915082f714640bd5375830a0822889d11304854dce1448242a63f128c98f532d8c764cb29b8c4af0d694dbe36b87a0a6db199c336936b8b4e168427a536985764d062539340a6cf18a4349536585761a729b1c80924994d8631d8692a63b12a41638653263a4932052c0ab01494d7e0e782d904394d762e0869e814b0294014535b890a0f1a9acd0dd0d254d5e28b8326a6ab1d5440353538e021a4a9a8c4ab26414d3e170934da1ba1a523acc48b078d0e863ac83a0a65b4cb4349471f8e9e1c7a9a5c51b06494d262a281a2a68f174c16c821900c208729a2c40702054d0e0d68fcc8f231c643c847f78dca1fda9a0c6530d394cfe0fa851902fd4cf62c68694a677100c22548118caa08940c2869d1022096a7bcc18504b507ae0f582ab047213747bc53398c6218cc6095337900e1e2425e533588ba1312999c2c7218a1a72998c547067d4cbe046815b03e94cb68898244a65743ec407532988e6106a993c251053e07da926c6310d254846908854124994c9687e8692a647198434e532185824c7e32a869ca63b43f434e531b8a7e068a3cac79510251d663ac8806a63314740bd5317872212521d1c8050f0e0e8a98ac5150c8a3de627585ac9ce7064c10b4e618a2605ea72ecf791cc2017402d8e5c9cc33de473980591cc13de6026804f00a23de23b9c04f06b614dc03a877306654c462879310a6271cb437992f9a5f201d23a3c52b009e4adc0c78225057a1b9c3a3820ea62314e42fc8574a61f018c942530d806648f490251fd805e498c8d191fca5171064945480180c22002985c4e524990ef602183bd06494b260178367259146b690991aca5ef147c97b53098bf64772983c00f02fd4c1630f8238a583147c02292c0834b06948708078a607010c19153018a3e011419452ff847213740bf52fd8eba0b8a2c4c58903b54bee0188074a4cf00b40259266a5f3001c00052f7808a0c9a3e6c7cd00e51cae3958164a5eb0ddc3db52078a4a17ac90340b58a160c248c5839303ba02d2979c51106fa1ede02187b6a58706fc96152df8a224b7a8adc06522b54bc62878572a5df1bcc03752ed8a160c22970c53d25c14b8e298802d01ca4b8a975c52f005a03ac8cf52e98716162a395c72b021d4b9e0318008a5cb14c402780e925c7081c03991a703194b861bd8342a5bf0de419252dd8a96069296dc02d01ca) (q (ReplayFast.packedGroup 6 0x38c2948d6f0082367493380431b6e48fc294839325060c22933c0b703ba01ac9598724a3eb077405c4dd3805600cc0188db71b3a0efc0f880b89ad335a46dd8dc71ba600b46b54dd386ba14a493d8d6f233d35a66e9803700ca499c14d8063054a085c0078d6f1b9647d49fb8d691b4d4fde1bb85b09ad3373c6b48037009249ec9e987390de601cc902d2051b8d4f4e298818d040e3602933c29b006e018c1528065042e01246b78dcb1ba647d48fd8dcf1b6e369c6c08dc71ad60da497151fb86ee4f4a8fac5810a8617dc2ee4dd3853600dc03182a500ca085c00e8d6f1b96369c6c08dc71ad6363c6df852b005a0dbc97292671b9e1bbc37686f30b02150c89885df0f9647d48fd8db71bae1eac6e984fb0aba17942ed86a31bb54f5e8a08694a7a70ec48ac4d6f9b9606ac9e98d4b27b64f5c9f8803700ca35bc6a553d79b8e06cc6ce4d6fa7a606ac6b78dbb1b8e4f5c0d985291b3a0cc49f8877b24f635ac37a802d00e14f4e9e9853b035614349fb93f1006e003c0bf84890536123c9519249243649dc02b86b304e219dc19c844aa7a74f4c14d84890a721ad46ed85ff05de1b029f8c04127e14fde9fb93f4a4ef143493b53f78a7e4f4e28681ab27a54fd66d38d9d035a352a005c00b023d4fce337826ea7e314640f8817ca7df0ee48da47c588721f129f6c125024e13b42778028a7d715042ee472b8a12090439553e98bc2462a9f3c2a50526049c05980b7008207da9f2c125024e05540328028a7c70de490c47278a1600fc393918aa7c3018c1c253dd889a450a39ac2070a621cd29e7c34900e14b262558130a3df07846ce4dad836247ba5bdc4f903621572240ce09036236b202bc05709020a9414d8123006e018410c92c900ae00dc6a58063279e048c02b82a50536120401b80610432018c24480dd1a9602f424793dd16f62bec9f0814308962ba451a8b1d162e2c5458d82b7095611749cc53e189120a6c35985ff07092dee5bd93daa7bb122414d82a1091e4f74286921b04de114c0918a9d1996316c08c8d8ea7bb4f6c58151d987e203726b7cdc706ba36ea02bd3dd006e003c240927b0c02048c6b7814707da0fa402b4d6fa7ba00dc007848124f618041f583f100af352c8ec8d6f1b8e0a9414d821d1b024814581805725ba4f6a902c36906e2379a02bd2051b9e015c6dd52dd80ca4b729efd22b08994f7624082a5053600dc93d821d27ba019493c80f90912123c2298d8f1b76375c21f8a16a7bb0a94240829b043a49ec07c8d811b9e369c10389c4a5f3048c0a34481a5f217d42fb84890902048c26980f9028d4be693d80370be617dc03180611a964f6c1c293cf25f2267a9edcda70362371a989c71910121a5297cc5f30bee00dc6a580f900c60e149e78b02a5af431c86b52c981ea03723fcc7f9021d4a6e2a192268ee710e43b9527b806e35ac93d8d8101ca352a93dc04900c601846a58dbb1b4e363c016814d0a6e370c1ad808f24f603f46c252778bfe15d2912c5812449224e152829b112506fe0df8574912708644494d6f805a00cc6b75149a29216ba902d20506b60d446f352059bbe0d9c6fc4d69806200b46b4519d80a2467413649ab814226aa8b0c6ef00dd246627585b4911f00b497c481780a20cca33dc581235100e617c82fb070500de01b80391b8e223c6e1867b2626363c09281271a96361402680fd102e00a417c82fb1b760e0c21c8918902f35ac6a5802d1b8e0a941498153029205540fa8d9d1b4e07140d783cb10ee205c8b040379ad600e46e3888f1b8619ec9898d8f054a04941498489024e4eec0148153029205540fa8d9d1b4e00dc0d780591a9607146c292f910ee205c07e91618dde0244367467b9b8600e46e38d6b111e122424792051b4e19ec6eb8d8f089a45841a483590fe636ea8b0c43b0d0249dc6a5923f024a049c0d98d9d22c236dc6c292c9223e4a6a93bd23f25ae493a33dd23f0056352c1b8867b1b6e49dc6c75205a40a363a989c34906ca0dac93ecdb71b7e16c628b85b0a40b48141b88d4aa40b4814295923f1ad60a941498481091e49f46eb92d70aba157c2f286831ba6145430d92650c8a093c21281f5063616ca96bc02b0f961bcc97c8d4aa4fb1a0493e52058362352a33dd22b035606f497c8d9d0dde44c43979205061605946e984110476145433d5277809a0dc491f802b008a36746c281b301fa498c37786f30e0a1cbc3e581650482374c92792771bad493e29386810abd1e9e96b87a6a47f13f427f8db7008a36728e8c17103e92c3e092812709e247422d8c3b1064900e64478493024a12040938b0f247e00a417c8039078613b42868ddb0bfe16b201ccd6b024e0494587923f00520be46db803905f636ec27684f116ce223c28682a5052618046e1834d249e07d46ce85b10a160e4c18487690bbe463c6a5826d1bae15d40d581c10fce369a927c1c30ae948fe447815305260a940fa84ef0a1a2dec2d74b67824a049c91f4b0f911e35ac152829b00562d9c6db8b0f0356352c6e18367249e4f6c29c853f0a7a14ec6d382191b76375c027931325ae09b29edc6012541493e58781ab111e493c9ecc50d27a72dec2ba524f96ce14f49278dbb07024f4a927c2a50536049c09185390a7e08640704b0f9a96493c29c888f0a1a005400b858109ea17cc6e18b671b6e) (ReplayFast.packedGroup 6 0xb640e78ddb855e376c9f7c1f727cb091c15553e3896e0b6c35a53d98bae13d29eac24703f94f4e33384f4a7a3074c974534da69a0b9a9b9c2b50e014d763498629085142de85b82e6a667174c2b8860aa647023409552ed895204c2975c2b902614b8e17192db8eba4b6639f8d98a58f1754974409ba2f6026c40482870ec94b1608c92bb895204ba95bc48b07814ace2ca8694a5371cfc7de5297861a10a2945d0e3250744147de527fa1a21a5293ec29f03f9499e157817324b7073c0fb45d18b9a174427a4261869e09822acc3710ab11cd602a873496f714ac5bd520786aa481a3b5c3650ed548fe162935c9b9f12846e7477589f61dd291dc51127c548be01793d0a43f12ac99943cb86e20f2a905c35725b1016e02d92c6a40b00fc962422b82a208aa0e6c14f03991b360a786cc8e930bd43a4438985ea0e22375c2f50dd51d0617a8740a24b12ac89250eb858243aa8fec367243d00f601e928aa3f30bec9f251e9808a4aea3f9c0650fe506060228180a35f0b642eb81972221467e1e884c283c74dcc0f1519d85c643bc9e15189a2b248e40fa419983320712898c8090dca45f2892c2c70d3943ae25393229eaf12bc16a86b09e7312641f484d29ce7128c2604df9832e17448884df58d721e4a6bcc4a1098135de6bc8d770929110e221812e9bcf0a646efc28d03ed1fe603d80350ff1375e2608dd39eae1a726e7c45521d5371e1688e729b8712dc16d86b09b770a641468da78b5207ea6ccc0990255363e16c85d30d5d36168e58e10902f0b6c8fc43bb87520eec24a47c3837a48aa130c03309fa14a403a87c30dde1bb4898918f0616116440b425f84c20a1412f4d8182660b6406e45c78afa171a6bfc03109fe1f0a449c04f256d156627e921f0d061562396d1e91daa1cb41cc8f3927e23c9c40fc03f0a160c2a396d2971e411c9e724804f103e3c9c01884ff0e4e08ec0b2872d0de6224a393c4ff00623c841e586ef0de61cbc3e58727249e3cf48e98f3e903f013c40f8893a4c63c8240fc04f103e3cbc8fe8f20903f14ac02786ed0bbe4adc10086f30f96207c34086831e7e3cf412791d2903f482c2b08f390bca47ec79985eb25363cea3f3ce491e6e06c479547c19e4e3cac0d68e488f53150c2ec47758a4e19f42af47278482059236ec00f22ad16c693f818c8a670ec42d6406b80d6352a26ac4d51bf237d41af8dde89ab13546f383531bc513561a6834b1c090cc600f91ae816b065410b406b8dba01ac6b78dcb0f8236ec40f85b11b7e1f9c05a8dcf066200dc39385328663372c035850d016a373c26a85f30fce1b743e08dbb103e35bc91c8db70662038c44943319ade372c09380b301620e4c0ee81f11b3a142c3d440b59b961f9c26a85b11b7e1b743e08dbb103e01446b781270a5e4bac8cf83311ad6038c0748775247202c46c091310e5e36dc0f880b51b391f9e0168dd31ad51ea61849125231514ce6eb853301d236040308da70f52363a299cdd70a66467a26ac5b11b7e372c36e87c11b76207c0358d6f1b860e0426a927b1ad600b4975919d1b9e375c393c5f30a72496c6ed44d59b961b743e08dbb103e01446b781271ba60efc05c91b503ba07c40718d9d00e61bbc397918b09aa467a2d8cdcb0dba1f046dd881f00a201ac2868d6f024e18042d88db70e4e370c0198dbb00a21224247803724f601cc8ce86ed25b6375c2ef918f0a761f9c2ba8da7033235a622586789127370c019919d221e375a2d8c37d0b61207e1a4835106ae49f23e0c6dd1b961f046e1836d06ce36fc9fb8db68f831f040318d8105360bec36e93e5054a085c6d3804f00d614f46b78dcb112635ac971881e91271f0414d82fb0dba4f941528063042e369c027806b0a7a372c6b78dd300ea1bb42ef93d3103f48bc6e747c185f61b749f28da7009e01ac6b78dcb024a049c01b80291ba648ec0a98db71b3a142c9ea80750dde44c439792ed23160e4c8fa46dd801e00dc0218db727aa01ac6e58d7f0f8236ec0078037005601ac6b78dcb103e369c6df88931b9e4b9436e8d809127003c01b850d1ad11f0600780371b9601ac2868d6f00a235fc6b48da71b9e224c3e08d809aff14fc0e093d881e703cc8d94d698b0217cc2d680af0b5d207e29e850d0c020dec2b9406b9b9635a4035834924724812035c06b1b8d1c9e1dc93ef0172038c0ee81f10e4e3672035cd6900d6003c0218d6f1b6e361436e8d81009647f46e146dd81e6048c8d9406ba47e1b7417d8d691ade372c9f2806b2312207c6cc8d7f00e5366609281270092013c01481531b31207e6b4923f00d6462436e82fb27ca35bc0ad81c5250601cc025881ea313372c09380e30162499c8929188903f207c03952839b9635fe37791312311207e09281270092013c0148d7f01e6207a035c6dd05f64f9491f8d691ade049c05c91b503ba038c941806b0e5a1bcc039804f009603cc6bf52839b96049c05c81f11b3948fe6b48dd31b951b766b48d6f1b96049c6dd80510a521b746e980730dde1bcc898872f0f96499c8c480b9247e15742f285b2a3130e4c1dc83bf1b7e46246db52679ade372c0ee81f100d636726e9c1271ba51b760288dcb024e038c36e802b006602cc1df8db68dbb038c6b78dcb024e499c05993ef01620e4c1df8dbf03ba07c46db91891b3a1dc436e806aa4cf)))) (q (q (ReplayFast.packedGroup 6 0x51fc15581c7102e02f45ea820f0b724f8c32780f12886515c58840f1855e3cec16f87610eba1cfca3f875b0dfe434432786a3178a03c49b3825081e305cc90d92b5079a52040784bc59e762f1462e548180da2c5a5e2cbc528ae2c1aa3fc2af053e091c99181f4a8fb4534227547b8fd6113aa3cc339089d51de97b947588f6122c1e4547385ae4612a38c22f268949c615c9270a8c35184173546f82b2508a682cc7b1a0a0ad49384d05825636640468d050b524b2aa36c5d301751c0615d8700a2a34df48a892c8a8d70234a34c69528cf44140955465a1a21cfc0958695011a1634965535b88f24d6aa31c68f03a60aaa5bdc4ab16f51b8e37180f0a87f49c40944f63855e43dc071875b0eba1d1439f820f038e0aac1188f63264650faa30c75d0e7e517e7de8b72a8bb182430785a907ed50ce3149432a8b70b7ca2cd0c9025d515e3a68745030a5122144c08d22c9080e144820304b551561618130a8a7049411790dea8a35134094542b81aa50aa94dc0c5058612a494d8130a89f031416192eca89b4414349544b8e861c5258fcb27249a2c7aa24cf7905120822a23cbe9249a1a4c5ee8629252d51166cc8cf0a8873664632544182e246daa1fc2af0b4e05cc0fe5387856e45f40e493870eb550f606d8816a8771d741735439861a0f12a1bd0b11b3150d68f48428a86716343485431856e0ae452d41a98352018440b524b89b2492a9acd35922f950be1878386a85b0a7c14882a521cd4ff61c193fd070950ae0698028a8530e141d88382a5374a6c38e54278462189a4b9c2b505c9227e44e889f09e925c64b8897309e950962cb8b68a84708bc0145421855e437c87b823109e9016e02d8c9aa83f126c18692b7084550769898fbca803166c34a880721624f0a02dd40100b5506e044808307854f4e33693d2a7ef003c8a183848dc71b8c3b153ef84324fbc10e52a98d16108424a85470c42111433c422183aa0882919c043070d439e87b92a905552df615c82b51501016e6918c2b27ee016c873827528361c9c0a3881716fa0e041e2806324652df679d82df0eba1cfc393830d1f7a2df2a0dc3e50e4d506606e929d0fcd3cee15b8f3aa1cf30ac13f90e6a82f0ad49714b7d97122d2c5be9415856a504e380924ca1cf348c61593f700b6439c0a3540b80c248aa9f7c06100f1439e2e982d9096e108409b80d52456086414f829102ae075c13a872707ca182c2b5856521ce19e49bad3bb09e9439e30d866504a247a49d3472785ce1d7439f92d91f7a2da202dcc9b0e4e016a79dc2b517511c9e2c687271e763d4c9af929d1a423cd47a082e70bfe1d7479b90d10d061a4279dc817017617fc30182af0b1a01ac34582db21ee12dc79d86b49ec70cc427a802501b53cee79d854707093d4e34580dd05b2073c873934723651c9e1a485f30bee174c7a980dd253a09fc13a93490fce0e1c1c28f351e6e1c9c7954f53902e0abc2c6806b0d160b6c87b85f51b86173c2fb85f31e7700e41c2936b00c619948a14ee184620aaa5bdc0c502611f1626e84d90cf11cb693e82508d4f1f4c39442739ea23d4c3418f5480b71f0c3538b7b04e615ac2b885650c0a016a077c2ab21ee074c27a405b85ce1d74868854d069203bc06e8d21253a493479d8f3304ea068c7918f211c923cd479580fd005e14c408787030e0e463c3b6805b0e5a3cc41bc8f2e81df0b9c3af86e10ec21cf437f875d21a21cfc3ad8745055e1a2c1a48123025a12dc16d86b50c9e49e409b80bd1ec603bc8ec81c703a2036c03183810f8a505c186924d17ba31cc9ba8b1e8f8b0a7c1578b111a421a24342862904a2056c0f381bb036e03ac7708edb1df23bbc07e85310f89476615793ee81df02f47e49009201e3dfc0778f5f0a62023407e81fb03a2036c03187c51ff13d8e157868b045a199c15581d103a60cc406d42738f86182c1e68f6304e605a40fc808d281645f43b086ff01de02f440b929c9ec7182c1f283cd0f860d24173875b0eba1d843a2873f0dfe3d8c8ec8d21253a3cdc077808d1e6a07e4341824f1e794a76a098bd49ec70abc09684b705b61ad493c9415026e02f407780f1011a07ec0fc81c703a2093c06d8063282e2c447b181b128323f427b1d0171ffa3f347c18f630a6e4a72a0cc1b10d063f2a588cd991621505e5f48b2718f24dd615b9374a82b0b6c25b8123055e1a2c11686670cda0aac09b81d103a602f406d80ef06620234a06c17303f12dee05d81468d4f2dec2fc85fd0d521a9ca068146a827031455b540d8f860abc3458123026e4f841c2824700c60aac0e880da96f71f0c5bd80dd281a50462fd940fa02a3d040748e90a81b09fc13a93491d22409c7e981b1162d2dee5bd85fb202a0b9c3ae873f1d2249ce075812a96f7370c3e185e5069209fc93c8fd3205e409c7c38f651d2201640d8927316f5502e5d482b5216b42d417154098e7e04aa3e1c2af0d160b642e981cf22224d1c0fb82470f86437c24486b4a7c34f848e1540780860ca2a02c62109e9500e1fd9014a7ef326c9fb94018b1a4d32873c1cf055e01ac87381f484170a2410553f78d924fda9ffc30d07814ff618783faa7ef4fdc9fe902e83b7021c0ed53fd85ce1d7439f93fb0b2e2dca9fdcfbd170d4fde9fb868b028e0b6c6e180bb1bb615040e985dca7f305c40fc53f78d16) (ReplayFast.packedGroup 6 0x5544a9cc2e50eba4344a9c557580b6302465990f12ade1ff44038ca5101642c4a458d99195a323c201849b084e10948e991deaa9f553c34955738c9e113aab8c73f2a3955bea8e910526c155b639f954aaad718bc0d3556981be40c2ab3d5631a4509160868244aacb05ac05781f8aac72f542e08d1eaac31ff43878129047e1a4aa9ad5350eb5557e25a9200aabb0ad415d8c7aaab7077c3a8555987ca15c430852db8c3619d231ac2d525b518b6316863509ad555e29e84f4aaab003c06d555385a64612aa8c2b7058a32d2aa7c62921a555365b98fbd2a76542aa1dc73f2875552e3ae8188aa9308cca155547842616228dfc2c10cc246fc87546db820a042436d55458d7251b28a4c5152291550e0cd8216aa83073c87a81f72a7f0104a9ec51302fd54ee38c88092a7343c469055379dfa05e47da5535a18e4b22108c1cf2206203c38e9150841b0844143820caa67143ca4a5531a1e243f49a0552f808205faa96c05b16764a2c61e428b8e3a1c8486886950d26163411f81fb038e0a2aa95c5e90d2950e61f29438aa5353a42459180aa4f1c64a92c80921e1548e87d871caa430b7c86e90f0aa3f0904349551d821a04a2996c10d2659546e3ae8972a2071cfc8689102a2a30b1c8a855199b32441495952c5857e4b12a8bc6332981545631894c0aa27136432255118ffa43c2a87c70f0ffa440e09591030d29543699593508e3f011495f425d823212a412e871f025d542e02d8c2aa23b143c3224245a23a0912a50d4a10255542602092d0aa0f008c00a80b2a94f541ca538c7aaa0f54146a386591a7d541632a86611a794dbe9b7875aaa07085c2c081970bb14f662ea93d89e873d0c78580e51d55540609a90ed285553fe25582c7025d4b2616392c8a9fb473c68f54fb86364512a7cc49b0792122c21554f79a3e0f6c66654f589ca15d2a79d28b170534062cd8d00a9e30cdc1c2405b84fa016aa77c5b9017a086aa76c4eb09c619e2a75c40329d30c348a254e78a9219e2a72d0bf0d3d538e0ab81550431538625986b4a18b4df416384ab2189537e10e821900c246ca9dac0d9276953766918c6d0837106c55b52218d1e4882a6dc40309360c3421154d98a1a15d4a6bc4e30b5d106e405841b057e431c40592c904ae02f43a881c70439095e16084ab224a095c0974ee18d1a3b82a4ec21d042e151403c515f8936457a2c4c0870b113b56a4e8ed501ca03a477854d58c3615ec32154d388161252a68c61d0c85533e494892b005153363fe8694a997077c373544b8caa031490f536f901644920f2d44b03c9062615d82e4830f06240c3936e84070af4405874d04061d42a64c49b078117c62a885f0a98f151c33a54c58a9219d2a61d0b110255306a268fbca9431c64a5054bf85860b1456841db83b60aaa7b1c5cb1ec552f6246847f084952ee0c28b16a93314e4a4c54b58cb21004221c4a908854d0ea5a8fab26863a1aa5ad4b5036206cc7cc54b98d0a105c34446a78d4e059aa5bce911fa606b47da549f855e091ca4f54b59cce06bc73854b386524c0402181f4a963139c27685d8a95f14fc2ba441b8b724df21cac395083552b60959443011a369aa55c4b30d924e32a54c6c90175478616384ab23c24df2a53cc790ca631daa52c48f0912112aa51c5ab0165430e16390c2a92f0314a4b50b3811a42caa50c8090d2d527e0f482aa8d371a6c7484ed59c923b540758f32a93b392471980e71d05526e2c6946aa93314ec35a549781ba3caaa22d4451cf920064008816a92b15d43ff853b0d5d524e29d8674a6c71c649b15491881e1252a47c4170ff1523625482c721d604648f0548185865202a45c2c52681016e02d8c9aa187073c10b9111017a16e486192c8a9134d249c286aea90f3bcc74280e51e6952160fb82ab0d1a4daaa41c68d09e9016e16e805aa90317045bd90c3a1864df2682c2d91a0951fe20b8692a1bf0b5c86f52678b4e499aa30c2d70ba62c449f7545f873a1a52a23d385227a113aa22ce6f035e3b1aa10c49b21a506a625b82db03514b6e33786b4a56b193c89247118e221d7234dcefd01ca3d02101c2030d353d8e2cf92e89ea705a40fc4ddb8bae1082682c5d70baa508262ec5a903f12f1615b92e2963f12a48674b1185b2175c10c854927c51f0e96d82e68dfb026437e4727853207f20dcc0bd041103c62dc864f27c5016e078805b04ea31b415d82e30eba43449b38d2105760b8c3ad880b21d61d74868924d1a3e345c68792b30806495c67840f180b60aec171875d0d321b0c07881b928ca1c9a0dcc05b0d321b0c07882bb05c61d7439f80e328be073c2d48ddd1bb60b5c0a340f184ea09fc07882bb05c61d8439e8b1718da2f540c28ccd1a42155c03681b881e30aec171875d0e7e511413f82bb05c61d7439f90d10eb609d49b380f107ca511c94b812b0f8603940738eb48f87348415d924d18e61954a2b40f196224a5c58f405b81c603c413f823b00b61b242bc90271d22407c1b88ce3160e154c67240f181e25182107c5570d1103c613a827f01c603c468285d30f86083c9af858d1ea5083e16b81cf0ba64d1c9f1922b222103c6071823b00b6348c0a3820f01e202ea107c2db0d16048c13a8f3b05be16e42e585cf102e02f47b18bd481e30b6c345812304ea3cec13f82df0eba1cfc3ad8745055e)) (q (ReplayFast.packedGroup 6 0x43244b94305aa1600e479d946d0f7e0e4c01c8f3b1b2e038ca3680bb2ade16e4173875d1d221cfc868812b21e203ac6a28d332ade17bc80a859307fa0d241868e911fee407c18280330ee24a6437a90f1111e519a92dc58d0c52464692b848b05153cee79d8b16a2a7547c0944f3b80b630ac13d8d971e7654e2886c16d03f10a2e24d83c905160f1a885c51b0c91442602d8c091b321c6440490f11965441e28d8642848b0914a8e4fc3a446513a7b9c089072138be010801b01b536d618d80469b2f09dc64d428b861a0ff213bd54d007209dc02d8c2b059e0ab40e7868b1a4218cc8788807216204ac046927b1b2d09de58b80392a9a09dc1454d97a20e07ec3a5858d10061a42145d50b02760ab46cb8be914b62ea431990f1044a0afc3fe8803100e1d443a590b1038e0a2a6cbc2cf055a1a2ca9d812b011a49ec690863321e21ff4401874b18da0af41128751038e441a6bfc58d03f1251e30f864491d743dc15581f72842188c0b684f491d319bc90045d9815e07d22e6d1030eb900e601c8d2288a718942058238851704ac997824282d70b2c156821080732c5c145803922a504d60c9812185a2444201cc28b0242553416b8453051e1734361827b007216e409a8137230a127c33b957b0bb104d610a80d5129609ec36182d71bf204d4474801502d607142b8856d2782174463688eb089e36d2475c6770c42112a474c215129623a40e2856d128e35fa474c15302da35fa0f9c8e911d500e613d82d71bf20a54147812301c644448a394e3037a0704069860928ba04d42c681f30b5216842d380391b2e011c7b9839109ea0c54717849d232123ae5fd88eb285655bc9a28c729f2f3a4477e80eb202935fe6bf85d09ee74c4ca214e11a17e43aa6cbd36b1aff50ac20681028bb352fc62945cdaa9a048416b828b039e1b142e685d902da06f488882171296442c13d8c6d0fc604d471745d98242553414582d71c22365c0fc8d7f22221604ac185d89aff5534090828b08a638446cb81f90b9a1b1414a828f0246016c0cb8193038231b409a8d7f1c5e19dc7b993bb008e50aa717c05b1c5e40da7b9c5170cee19d42758409077616b2717d5050caa480461f956f1a6538462e686c505ae073c8a38dc7221252c4ac04d97aa9a114c0f981210b9a0a2c36282d701aa09ec6368d9722224424a58910b0fc6071429c85730bb2161c6da91df089e11ec9e492e1078253f47eb8f8f04b242426dad50522863f0c7f28f73213a3e5c769907300761dca6cbc28b02425534229828f0d8a09ec63682c10b9a016c07181c11afe365c0578db49b2f0234a1590b5121535fe0cb8103268a103420585b70cea4f14a828fc3213a428476990a320e61a0c6bf45cd85ae13a427785d929c5114e09082d702460a2caa681cf0b9a43d40fa815302da05ac2298df90d863844aba936b29065374311942b2afd1efe0718db488a7553409081cf0b9a43d416b95032a9a048414586c7039e17340fa816b02a655dcaba816d05ae048ca1580fb29ba1efc0808d9722221f8c2294d9782da054c07192e91b691efe16b81cf2906065c3df91108b9b023409082d7051655340e780e30d86365c6fc95071c2255d47179147042e1734886816d2352520c311957ea21b0b5c02d8e112aea37e409181cf24b652142c6936b221a188c8c2957a9c5f038ca83957505ae048c0e7954902da05ac71795512855552606980e32a0e55d40e782d71bf2048c92d948526d616a42d082a30c4a187c8db83910086048c09a849508521272886cbfb18f218cca504e11839e0b5c6fc8dc7129638440b6816b2a92520a708c2d71bf2048c0e7925b290a08d49b54d9785161b0c09082d7024655340e78e112af255f492d950324b6016caba812305ae1b0c70881cf1b2e443405785a32856537497484f52222560e29c81c4aafb5534090828b0d86048c16b8e112af255d40b6957d228e560688587e32aff04dc25a957b18d9520e16b81232442520c155557daa9a05ac090828b01c61b0c09182d71c2255e4aba81cf1c5e50ac88880fb29ba44043df810108a7048416b954d2222035414586c318da04d4229844d252555eea82903688a704d422995051ee63e5c7f290731da642740178772aaf30b5c0c99111221255dc0b580af246a496aabbc2d703264444a5881cf1b8e03540699577005203ec3df557785ae073c0c98dc704664444a58942aaa07540c8a3557592160aec88192fcaa0f054ca8385a924b5554688894dd0ba138be06a80d305ae048c0e7816d02d602cc01494dd25d138466ee90f69b6b0feca7e90149b2f0b5c09180e3236e0feca7e801302d638440f5925a8f7f0b5c0919221055617646da85410a8638bc70187bf1b2d4ba60e78197042a13d42d192e8a9bb1a3411b82aaa97f0aeca72542189e2009c11c516384722dee010801301650a2e090954d02760a2a380d0c710164542145c2cb055a09dca6e950e82431c04aa68d2317aa038ca859163297e04845498cb32a462dea090c2ad297e50840958129011a0a2c09054218e1e431c090cb7b156d04763e78709000b0484002811c8e0304ec02d942117322fac5f48bb90e0243c2a10c05b2aa250846208d472a4232d2a10d5752aa2016c172875b0eba202c39f90d11b3255dc60f8c3f0d26522c9268629187250846195577aaea) (q (ReplayFast.packedGroup 6 0x56167c984bca4b34ee42d6868f24b154d6a9a82e6ab0745d473955818b2e4d3aabfc467098955f66b48762aaf714f419f557985764e22abbd4dd266955d61639340a38307248e0923eaacb128422e84c0aa170b146eb5307aa160da41ae8fe68347068c0d084d9260d09860288260a58f075c9635563854a01ac2c6829303f51d1e0d88746aaab0c54a388028a26344c48bd5121894644842604bad85760adc15a8bac9d2f3a5c1b08eb6a9a31274a6855518032003c05c554d9d0606b47e454838a22520aaa4c4a3094a1284566553b8a360ca2864c0c5219154e625184a5132927264e48980aa6f0314a2a55338f5e130aa96c019001e02c28a5d14b0985547e4d389a513524c744be550f8a9613d2989c3bf26253f560d981ad1fa9542e7f683511ff9541e7438e7f069e3a021a2c4d906895416245847d084d479e8f388129ba7374c261550389464d92a80c4a329fb0aec8bb54f7898a53768b982e6a8bb054ca2e5441855e07dca2081faa97f4d0c73b8dc91a9a52c60d88da8a95b0aec8a754a3a2b210a2a4ac369207952167708674a907010c193545d82ae07daa21d2f70789509650983cf140d508e2c6806aa843102c11754198e1a046aa03d32f0c154f269e48a04a80b14441934cb18caa198465853fd992a02644fe53fb85764d4a7c9d1290d25350e32c8f92957f350c22e8463157d350e5618455159534c66a1845d08c634c26a1cd4308aa34e26ebc4a31bad4f967d48fcb035a3a1248cc4dd12314f261e78a10a78b0c9400a84f49907320c2338cb0a7830b0c57349c9937e4b144e440d78022003c06b40ef855e03ba9dfc4090cca11329ddc6ab0f5d4ed662b92c519614e6639f93c2a0af415c83a835d1d554e5e16a86b4a64f0abc993532f8a2e0c82989c517280d4c1614b828d04a14bfe08c8fb6a297452c0974fb7894a4e5c0974f9ba7a61ad273bc24b27c939a67db8e69035e06cc73b4e699cd206c47cd4fb79f6e3adc0d68fd885230a7c1488250a5d30abc0b9850f264d36d66da8cb108c6328a117c22f02054a7696289e4a53345641278428a44743dca1182aaa3cf1e2426151bfa1ba0b9a8d7d3bf144a119c5005151894a130a88ac4e509b2190a884c62926a5406680c8ef303c23ea287ec4c3229604c27bccf791952118464250c985864f327bcc46708c6320279dc2bd1ef136d622e8455195135fe25282b9273135a63c484c48dc71b8c1734d019016431c0e782d122a13386a8e92232589200615d90bf268105ee15d82b915a105e68f4817b02f20f12355c73f21a204ac34a808d1afd091631b82448baf43f434a44818a1a4452108c51d0c89078e31990c88073038c0f18147007206ac10880bb05b620040d58fd3296e3a4468081b1204d07ae008955483c7084416781e3055a00e40d5805b0d16038c09d827903d634042eb81cf09021ac424482ab0d56527400d800f25fd1aae35590f50a3205fc3dfc011001e0362355c041236605fc00d84dd047112060e782ad059e06ac3458481238e085ca4e86ab0a821fac00d800f0e2a05fc15584dd091e35a2240c1cf0356502c10c8481039e054c93d90f50556146431194210fc512060d580e3008246cc0bf801b00c64ff438a83fd29ee0aac2408e828baf06ac0719489283107ae10882cf03c60ab409d8279007206ac02d868b0f7e1ac43578489096636d40e785d703ee07d415592a326861fac03c801b260a07ac1dc83bf070e53dc7fc8f7f238a3a0c7f4835119c22ada3dfc211059e078c15680e3027609e401c805b0d1636d40e787bf03ee07d42c694df1ade0aac31194210e2a1f8c0108013294536d60d5821101c6522494e80dd0f8134062899494987b12cc3594b87a1da501424a4743a8564faa2c4c4b32719078e07181e3028e016c0f18d010b120a0c0f1805b0562084416d80bb1b86048c79d458980b6078c680828303c6016c158821105b602ec6e181230b111c56311823884bb0afc12e41e3aa5a00e40d581e304220b3c38a8b890c66154c81a9533204d1c5601c81ab1b69078e01c81ab00b630f45c393fb2212351404b87150e2618cc3a1874b03c53cee34582650556084c40b45898d1609941558589102d082e0c2820b1ef1323e08c91be8423084469141bb80da06ea108c05b042230aa0c8d1e7032108461088c9b057654e220dc1b11fa5084679d82ad191e0b2c09d827904222a0420d950ea32706bc7565109964a05745c34f3b9e76542a864c63118653cee6808b731b6b00e40ae805b012e54da6cbc2071fa534060d58038991f037cab1903098f7102424a48eb9d0a3a1c1ac8e808547102c08182a30929223e2a391928e9f0afc1638c7a860b13949044277a1a24aca0f9c1f30b2a50920f9cd01170d00e658b827701c6051c01c83051e76553416c82770d16223c36485d327c64d7c09a94e32222193c0c1805b024607cc61f8bfb12e61d7439f90d12206366434a924d051e307c2c68c33268a126cab2950083e7073c02d825b18f243c440390b1295a510c14785a92aca07ca12dc225056a25cc3a7825a911f048c8d782d9039e1a2c02d8c0912162424884956f191e32943648cb30ba609ec7b185a921e218cc9f1935f18a623ac4018807044a0a3c3a590b1268a090c095942b02b602346da430584ee038c18281468f7f008c00e93b48bdf) (ReplayFast.packedGroup 6 0x36f40a982610a3e543c6d482612b961dd438f8d4d02a6147ca87854d055211b412787b50aca0f34291888f009e354403986f30f96383a6accd591b791ed619583cd04c2572c3ba871f08fe12343da853f070a4bdc12784268f6b159413095cb0eea1ed46a68dcd1b924fc429c8d6d24163742236c5650eea03ac23647b59a9a36a43ba82610e3e1534154832b111e1ed26a8c775005e359c9f88d8a9a5f0f4c6834b19889619da2b2c58d16320f3413095cb0aca577c2a1860a8acb0984ae5888f090e1a2c2468d2f0a7615942248cd11996334c3298dd89a5f1dd413083cd2b961c7c44783850c1615141548b02963316341e682612b962c646ac8d511ac20e146974d61890e123429d84491b8a36f46ec84371a3135462f48dc90a72374258cc58d079a2c64697c2610eea124423f848d22b24bdc1e3950924ad2c662f6854d079a09843ba871f0a3e054c1c2950f05522c62582c2a7052a07ea154c2a705520a74a5f47dd8bd24912130c2612bbe1f746e445b18362013c2d847dd84c2223c6a687dd1b5206c4931426184c236f23eec775090e12342a587eb00ca09a49ee451d963a194c58a446d9ada4fc46e642618a3a2c14294846d1b8a223cae482611bde157c3e3918f24c2364a130cdc5091a11fc2118b0508da34bc195888f0eea09843ee84131ac12c166978deb08da3714195888f0eea52f46c484150fbb0e0c582446d8d1a37a46a88d2f0fba37ac6ae8dc5111e389420991fd0eda1e742368d949aa334bc3ee8dc5111e1474712867f1c4e369c6c447dd9b8a0cac34684870d1612346d886830d0214746b08e2d03621f746d9451d8a3a35426d8cdb90d1a36c46f4c51d049e52f43254db19a5e37141958383111e11fc24684231baa104c66c4da79bd636ac6d38db09b571a34345854904d219d26d3d1ad0079359634582ef09a21b12697c5131aca3544246847f0846121c195864f089236e46e28d2f1ba93596289868f0d1a121c34581531bb214ec9ba86729aa31a34a5e86429a5f104c33f84371a5d223e1a4888f1aa24564ae94d519aa20d243ba85791b4e35949798daa9acb35443ba83490af2369c9f8888f092211fc1e086051ac9369e3ba849108fe369c8f483c30c020f226d3c2a7052a369a6a8cd51111e35746fe835b2ba935464478d5106ba575a6a8d5dd1aa135568cd8d5506ba37da6d5cdab1bc337041a98dc49b57223c6de4d4f9a9e36ac6fd834b1c0d36ae1af834d1bed353e6f08de506a637a2447c88f1a9d361e1b58dc4911f223c6acd5df1b91223eaed834906de0dc46ac888f1bfe06c46c3914d1b55361e0a9851f2a1e36a2447cde9111e19f46c38e1a911f121c17d815308fe1a3c24882a90a3e223c70e4dff9bd2572c2a18e192b96148c28f8dff0ab657642f295cc9bff45641c9877523d207743e487d11bfe15f42f3859c9bff37048fd8e169ab3576c1958de90eea1c7c1278dfe9a9f576c6a783492bbe35746ac8d550eea47a428f82a7052a47ec3db81faabb7576c1b28dc489af1b6c26b55dbabbe576c6ae55df82a6144caab550f8d1e1a3417d950eab9b1a3c6e685331b811dd60de8da90eea3532a63c68d0d16531a715cd551ab30dac6ac4e0fab9638ac7074def9bde1a0c6f4522989fa0da49144e2b89f63752707cdc106de57342ae4775abce1dd41b88dc49bff13e427d8e2b1c1e47ec6ff47758356579c3ba92638a56013c6dc84fd1b0e3754aef855f0d0637126c3c68d2bd11dd6af381ab0d1e124434682a9090e11fc0a982f90a3e361c3da888f1bb21dd493147b59b0e1a346de87b524c757a46ea47b58f6a37126c3c7cb0de6013c9318d86abd3093c10855e783863722af2c27f0301578e2688e068ef31de48d555578d1e1a3417d9556abc30bec447523da47a48a26b3c02d005e359aaefc7cb0de649d2aeec3591ab149d61b49274abb70d9c70a55d989f2179c2ad55d786e237eaaeace1506ba35626b2ce031be60d446b255d3aba635646fd83511bd1574eae98d4f06b63782ae9c34d06ce3542ae8cdd12b9f17ac6e055cd8bd636f42a18dd0ab971a3c346815305f2147c27a55c989fa13ec6f755c7a5ee0f8c98055c587e60fa405b85fd1df9570e28d90d2ab830f44adfc59527ad283e2cb859b141d56f6295855e8ac7126c2b1842a8b6314ac2d855838576560aaddc5c1229d56e61ee80c521f956de1f585a90c1956d615c84a522ed56ce2cb93d69a0b1a2c68250fd894a43f2ad8c4a527ad56be15691029f370b447cd55ad8eba1d8cad5c73f21a21e24284d16f0d25059e01d850902cd54261279508ab4f11e499d55a5ab4a569c75455a9888e4cc2838d09b1da20d6c838505fab52417c834835720fd417e1ad836d20bd56a675f8eb506a63aa2ad0d5a120be40ec1af9068ab4f40ec1b39068ab4b569475f8351209956961a6835b1d3d5686ad0904d069641faad0c32b06a65682ad1c38b078d11b621c846ca35714dc8d555a1a08a0d3482f559f8a5e1eea19ad18f0669567631d9352ab370aeca1f559988aa35e29c4c2bb094e4e228f3c4a323ce4d92acbce7f069a3a02acac3fd20fd564e245847d08455646256933aab1f120c269558da73e04aa6e9c4a31ba5562e24d8422ab1302b40fc44bfa25a12faac3c499241a134a869c49721a51cb615781690e594f56157829f27a9))))) (q (q (q (ReplayFast.packedGroup 6 0x104c65f47e9835609846e28da91b82367c6e88d4d0a620db401892e51b06018c3f482611b3e00c40278487091a11346b982531f3a01d26b2c2611b52367c0d68d4c922718146b246739bba19cc6de8d890d16244c14086c09227005c347868d0c0a159c2b68de1122613d26c4c5790c0a123424384491b8a11b46e08353199519ce243848d0ce535d66dc834b1b8119ce225868d0d1614ec3394d738d1a1a2ca494d6d857242d26b0c3dd22ed354602291e925964afa51bca3d1462091451b439f9aa20e7c78583991e050e7e1ce839f2079354683b8f15073641226a7c7891af13516329936499cb0f74a7b4ce3a2e606224bbc3dd098925c6405957326c9259e25786ac92bf0b54359495d87ba255616295ba929f3d046cb903092970b2c8884943894610aa49dd445035a06cc7f14933858a4702495d0f108ba4cda493c701225524963199584922f0b3c357490b83c24032480ceb5035a3f5a46ac6df0d29233eaa68fa6913309840fa488389720fda440d0bd031121ae2eb937c90cf02f4421c08d01f120f613082a7052a07da2f7c5ef258920e613b875c897f12fca8e480587f641fa278c2d909e11e469cc87ae8f0f54743c8841c89e3174c10e44eda1ba4f2a1d2d2b30b2a20143c383a484bb089432c825c89cf44b426244df858a448226ac2bb1bad1336ab887ae88570f4c26143c3895a1122133c2671ff50ed6256844a87433ffc7d281e11ddd0d3e165919885ff12b426942fd9ad2201a17dcfeb06a23fea17cc4b30929007e25282bf2295005e1d08017003e0bec17c82ff05fa13541e684d112660d3470042ff803e0bec17c8d4f079a1344493834d1c050bf617d82fd05f20bfc6b695a1099a132424a401f85f60bf417c82ff19c60f34ad084cf0996353c26a8494802f0be417d8017003e0d3c1d083b506be3f9a1dac2fb1ff10d3e1d082f906a60d347f4402784a619d200fc01f0742009c1a582fb1ff5009e00b9008804b0ae49a9401f85f23faa00bc2f9078620e44ae83b5110610ac00b8139028221ac48582b91ac24bf200bc017004e009400f94cf07420bec17c884312e202cc04c806d1c6e390c71a834f0c0a38f2215c839078610ac4ae43b5878620e44ae83b5085624aa1dac83912ee13b427384df09e20ed434a917b21e2163444f8d8911aa03dc7a943b59072201c40490b10dca36641da884290730f0c1e682f91072219c48087af0e7e434409586930d2a0234314858d29f220f47de8899122e220439688ce922f0f341e1886712021ebc39f812b011a434434a858d05f21a4c31494f9107220f41d0806d12ce06ac1d0834909ce137c2bb84670aae3ada467c8cf21e2259a480c3a1098a119c215896690cf20e41d0834907ed20e61e68139028220e2426c14f02a21b9a41cc8672b6a2402263c2b922ed0f2616195b887870f341d0894b08c213143d790d1249a25521dac139028221ac9e5890a87430ed44a5891707420bec17c83ef07010e8648b83c307920e846c58017004a02cc263884d19ca249441e883901320fb42678f10909b1334267907e898f131c42649339c0a134470f4927abc63882426c017004a245c1e180b30792362c492883d107202641f68d731e2235d426590ec898f13c41e484df0c86005c0128917078602cc1d08d8b19ca131c4938631126602644264927a136134483d44c785fa0bfc6bb8f0b098e3c6241cc83d2a32257a215c2f905fe45121e4c3b51a8a252a1dacd8b079210ac1da83a105f21ebc39f90d11aa204ac3498695011a18a42c694f9127510ae1d0842b0f5e1cfc868812b073e1a52215cd8b0793130c24f84a105f60bfc41c43b59b1610ac1d082f90f5e35446b089248743362c17c8fe91b16338c4a589171b260ed44a1808d07920fc41f389270742253a493cd8b124d250e6c58ce312960bec17f812b0e7e1ebc261849f094220e622589428857130c24f842b12650f261e4883887435704959859508ea0e821e4c08d1b16338c4a58d93076a02641e443b59b1613b426f858d0c061a542d686bf100e0ed434587890986127c25290ed0246219a1e4cd8b19c6252c1e48d95093625546d384c508c624ea6d3c7af21a2493449d4d959b16338c4a58927879211e417c849d126610ac6b087ae88570bec17f93350896249a1e4c2fd05f20f2449982f905fe10ac4038789098a118c212892488570be417f8693249a18a421589249b270be47fb4ce39b2613442668ce29b270be48228de51bc635b21e1c3e30785362e48b83cd05f60be41c043c389320f0a4b8c4ed09ce137c27888432a3225c26c4c84300b623526b6c4cb099e43b26b3c73f21a2517c0954d61a1a24d726acc39b073251a26a8c73f21a204a420c86929a8b0be417f929087870bf417c93ab29360f0a672c413082a5142671c2f91be237cc26490ec964b122ca644267a03a10fc7c0426384ce098a037c0e500dd01ce02580e906de01ca583c4ff0ab91e9e02687a6960b4c1ca834a3b8a2a47523dac7b51476154451e488f884a4d2c21347b58aaa155c56947758eea2c9c6a2855519c91dd63ba8b250aa22c1a3bac5530aae338a2b2c5470f550aa6022826123f24b02130c2a904c23702291c24f0e3d09863ba82610e3e093c3ba826123d211fc246842726020ecc1d88b0488db36f46ec84371b890aa63da8d590f6a) (ReplayFast.packedGroup 6 0x1d5e85b8894859b0b8c3fb868885934dbc0c4403784fa0a0401b82cb05920b34442887b10ed0b361648281059a00dc1658757114e21e4112815d22261a4a3abc2c90eae21ee0c2803702aa0bac7e9475785920a043ab887a85930a0401b82c902a6222445f887d02ba0bac7da48bd8b2e0f5c9eb4757859a00dc159822503921d5c404869291473cac79f82591e45175e2dc894e859b00dc45188bd0b1a0b3c16482cd1bfa3804463863311ba12ac2eb9320918f355446c48bd89e60b3c16484e90cea0b2c16688c711ae37f47008597205a23b446c897b117a08942558932918f0b3c16482cb1bba0acc6d488c7119237fc6f78e011bf62374319897a9c0323bc31988be9bff13bc27486bd07d2178c3064dfd90e218cc42a4dfb9aaa37ec46c4d558c662542464cddd1b5237c431484ef09d213842798d55227613cc27486751192166c81688ed12f623bc330896c9bf7119c9d44ddd9be2126ca0088c89b5337c43148da9061a564c6e44da989e613a433a88c90b3640b447688d911de22f411281c91b5123b631988dd0caa22fa464c8ed119137261f293fe806f00dc1778ddc9b531d44a664d9f82aa054c6e48d9f035e36a2497c69f0bd2130a476c633125d0bb62cb88ec806f0bb40ab81590556050401b4df19be2233431888d89bef3ec47e881ad1d1937ce06882169be318cc31d8962806f005400e8023016200da4bcc15702b20ab4a2e94230555235e46b863312f137be4ba863311a537ae355951a9bd30ad415b88a89bcb04f443a4de3844a4cb26f0c3e309a5247e09e8854918f247c31988c69147228c31988869bbf0fa41e24dd9894a12ac6914dd5812e228a034c8d500d137462e986b49b9b14f492e4a0f93fe26e61ec83d7143526ce50789b30b2a26e26e2d1ef00d519ee10e867b042d3706ad787ae9b7b0f7455c4db389ea01bc29c837e9b630874a718b089b5f006400780b29b571164a5a4da785724b5ca9b4da5857242fa6d1c45b07b213126d0c50f2269366e335866509e9365e25295369b2b025c0f28fbc9b27128c36f93608d7712bc35d82cf0d613646868954e9b1b434487286929b1718cc3434787821a1e1a0f7c031035a013c9f4818e83d307a40f782aa89fb13f402781b124ea1fecade4d8980660d8c02791a29b0f073c6ef91109b07018c1a0406f8b02150c27a404b809600b40374d75878a06047d34d738ffa201c86390b102621fe609487f9025507fe25681fe9abb18142bc40858b0602141c84017802e3e6a6aac0172789341600b955481df005c0774cbf802e51ba3a1c0170e852c6600b92229617005c9ec4b09802e50aa583c0171a09247600b90e69227005ca1648d5802e4f4a449c01726d919ee00b867a8fe3005c9b545d1802e17423f4c0172779029600b80a48fc7005c3f147c9802e46c23d3c017235113d600b84f48053005c014477985e6567a3a3d15709c60e42339c03306a21e9a2d7c6d9001e4b7a2afcf930981156625188d488ff121c345848d298e2c62236c5b723a61092211c68f0a1a16b2039c50d00e50a7660d956f19b501ce2ff85ae804f009c6ee82ef09a2472a013c26108da009c27f8d9e804f35346ee847f0846009c14e846d296215646d4804f04a60984039855f0f8e1f2c8c786f30ce64bec6d24673809e098434594c70cee10bc8d592fb1b41157e29595d10ab901ce236847f08460a746a694b10ab236a4130868b00e61f24ade86550abd01ce3a3867308da11fc6d4852b029a1cbc03981a68e8f0a7448a467388fe0a742368d4d2962156434586510cba33aa2edc7f105c101ce6ee847f0846009c14e846d1a9a52c42ac8da904c21a2c039855f838a2c2a039c52b04c219542af87c70f96177c37988930b86072c7068da30062059403987468ab33774211847f004e37446a6846d053a09842ac846d1a9a0a7423f8daf0bb601346c645db84c2366c01885250bd647cc5834559809e367c292818f0bbe1f1cae78b0688db108c6e4429d88461562013cdc91b82361c6e482611b3e36a40d7868d0ce6009c6de829d0ef210bc934846c853b3724339868d0d16094c8808dd90d023712013c2611b3e36a40d7852b0d1e0a9c346829d0d164c3c2a182171b06176c02a85e5160e37143e386810bbe3764013818e8ce737241308d9f1b5206bc0e28b088ab315647058e1506da35722acce2b06de0dc4703447f884615646e480170d1a1a3c8d484f708fe37046e2836b090e12346c186730fd236f46c8844b24d919ce1b582611b3e06ac6a6803100e61bcc3e5924f1b5637622acc4230ab257446e44559884619cc1308dc91b82367c6e885591b7a244c58181b31a99244e1308d9f09fe06ac90380511a9915661308d9f029637446e4852509fe370433981552a1e1fa40d58b071a9a1f243978559006205946dc851b0a2e37546e6860b0afa2474ab5455984c2367c27f803f22320e646e685151baa15646e247e980ca1fcc243848d27bd19ce8a68d551c1635741ab8dfc88ff1a3c3458545042a178a211c0171bba108c29f81c124ee15e4302847f09221a34347815509ea14441e0914d1b8236f46ba8dcd1b720e6465e44239bba1a3c153829d0d1619cc3f4891308451fa629e930f0bf2085c2ed44238a7a124423f848d0fd201dc93b91f108460f046e28dc11b9a36e46ea839906be)) (q (ReplayFast.packedGroup 6 0x372400a827f223a40d47b28fb51f0e407c00ec4170076254200ac15912061b24361864b003a008c00a943d028d005643f81df1b56056448186c90d86192c13d882309c213cc15786450272228400a890c9b9321fc0aa8153038936ae0a9887f03be5174481815902aa07146d4c5ff0d91240e140887e90ef12b48a1415990fe051409f827b04fe21dc0ac956f1205230e48686331185208e6f48822925339ac4948fdf035a3b02494c1b3035e39e2244c29b09121aca44ec89d233a24a26c4c595269d35ce15a95809277390c0f08ecc90bf24eca228fa103623f02428c85f22f621426aac68b05aa43da6a2c3d322f132fe24b83ed09a5323e15b952098bb0f74ad9497b87b255fa4bcd0c71b2d25be992957492db4d249c286ac92d7183c2c0861086eb1554036837492d305c465f496381fa014c36546fb80a601ec37d495986ee0d0a3f2c7d30fc9254607e872a927f14e4984480d901a134a499c4af092e15dc2ba83ed0d6e134a48fc24f25a1244e019923c92170d9c9864907824a0294ab148f38576128ca7248ef8e3e0f12474c4b311d123b64858ef091cf0af4a2b48e1893637220f4c26103d1208615f882091bb128c6a248d98246437a46bc26125850bfe24b82fe890317cc24048d385b23742468c497227522ce28791d482cf09040b343ad853222ca042c3ad010923360aa950e9197168c9e84187829a061a105c2bd0415204615e88109193143497448c784c2527a45fc2611ced22ce1538912915b12cc6cd86b0915308d431348a785724f02452c0ad18b922860a982e30d561d7244bc2d90555221644293ca912b0894647488d8a163622443c4e909c215d243ac979006d21b615c84a52b6a0b9407390ca90c7128c9cf464b82aa055c325485982aa054ca5b4855a1722252429c4a5219d212639f87af233d1bf637e8d9890830ae4971482391c20af445648198bee086a0acc1591185192e16c885885db116c6bc4159827e234c16e815311b2056445f82ed12e61d6c405931f11ba208c6f582b082b304fc469815502b20bb4169826f0c9e206432588870eb6237440595029033236446887f788ba53746bc42ed827e234c176841111b21fdc6fe84a5057220640a48841216a50fc32690cf01fa014ca4747f790320524a2886930ffa201c40490c70f121b94ab2897311a222fc32588550572129409890a900a603f46b9464b910e062446e42ed827e37c417688d311b223343498463100e2024ac187890dca2374ab2887d12e6234425288bf110e2152176c13f0fee37c427084f30c960bb442490f109da4d4c403886905760ad43c4896911ce55944438958909304342318f6c908b56b4172483ba37e1a4a3fbd56f12b5135e31490d284ab4dfc269413f827e135c13a82550fee442486947f7827e135c13a825509c213cc321883b05c61d748688849112e42e43fb483b89c213cc321813f09ae09d412a82e30eba212486890b5282637543fbc1431075095609e825489af1384279864521a637c426b935305721fda26bd3532ade0ae448f42ed91b255bc4b1413f89ae04fc09e888905da050c96b8863116620d4a27893e85db0ae415b813d10a504fe43a813f05da0ae49a68597027a2142176d581112904fe43a896b114242dc422813f10da0ae4254945b26a64d3c08c88d704ea0bb243ac95102ae054c43a9353216a4d3c319808d0b1a07f415788ca90eb0ae409e825505ce1d7486888750d2521ee15c9580909f46fc871484982b2054c929481d88021e1a26bc849109e21ec4b684a7103a0aec0a4813d10e24f2ca2d934f26a6566c85a875b022e1404863880b04ea04c4892937d11b201ec32f865b0afa135a43dc84f057620049a9863304ea234243ac13d04ea37f2427c97b02ae054c42788a510ea1cfc868812b0d2a43c4046858d10f6237243ac75d27963792427d0b7109e22343ae93cb027e21d2446d0d121e209d446e484982b2054c424896f11e625ec15a897326a61d6c3ae86290c66431c39f88dd258a21d412882af114a3ef409f884e90930aec0c4875b101621249a0893e909325b487588ee90772124926883a907f12bc41f4889895e4e4a442c75b218e202c3ab487b855e07f243cd3730d251a1e31884590d0d2106252945a89db13b4878483f8d6e3ce2417d1292ac90bb6176888890533e1c12c9036904f0ad415b825510f622a2411c12310f1208608c8daa8eaf4b24a77937c83bf09fc0ef84e109e619120efc75703be208409c813d1081208613f88851052077c3ab827b027220844118827056a08944b9919d048a1d8c417883b0f12495cab28403107d221e169815502b24fca442c1df0eae04e442441df90521d5c13d827f04aa077c42488710286215c4ba41df84aa077a43ec4630981215e25282e3216a1d6c3b1808d218e1e2409884c3017a0f3407c425585720ad442b41df85c61d7486881df21e2221a0efc2e30eba434439f815502a64d3c09590f103be078445f86e704aa3e6242cc5d30431095612a8f7490531d5c01b890d105204e400ac85902aa00540a9827b04fe23840e288c3044a097412289071206100c2149257084e4b7cad3487b82aa055c16b8df28eaf09fc3ab48798d160b6c87b4757806e1d5c486888d2a2e230a43bc8e11186243427084f3027a216412e89070c8a434a3fbc13d10d1) (q (ReplayFast.packedGroup 6 0x48fa3f4c7e922f92286926912910f922460298861818e216e39f90d105e204a409592b301fa00d496a4257858e431c40582570ea1216698c9434906f4c8485e89728f7b0bc425582c705ca1d6c405869f0d3a14b49a9934f0fd218bc31c87bc90631fa40c447978f22467a08fc2f10c66014c8789451100e03f408490b1023e04ac8ff870a8e470c6ca7c42f586224e9a178c2f105ea254c22e89410f2e1c8c09c88368f2f0bd442d87230f2e1e1c20182f112a6119c41888ff11ca0ad4971892329d224523cbc2f105ea21844a942f78a8e2c2217ac95305e20bdc17a92af10b61c8c41882f110b223fc3cb8939112223944b982b50eba1d8c9a78879216a43443c4858d0c52023426283cd28be248ca7c916506320e2c325955e9123216c391866f12a224e242cc85905e1219638787ad0ffa04aca2f84c290b312844a047238e462192418c72302762192391c2f1094a0bdc17a872308ee1d5442c8719100e1ebc349916f12711c8e17a82f705e212943aa880726ce1c8c17a82f705e212943aa880726791c8e17884a505ea0bdc23b871902560234a8288590f5e130c1e68755100e459434a82f1094a0bd417b84770e3204ac04688590f5e130c1ce88a111f21c8c16188b1224622447de88308e470bc425288590f5e130c3918831828220c2450c2f505ee0bc425288a090e7146c190486188c624e242dc957170e341409d8c4105e2128c17b82f527621ebc2618755100e2c2c38c92af10e6119c095869328be216c314929710c1341617884a305ee0bd49d88755100e203c95791251292254a620c2f109460bdc17a93b10f5e254c43e8938970f23fc17882f705ea4ec4aa54b0b85e20bdc17a84a308ed2c268a1897580c6205a4b3c30d07ce0e1a4b2c185036d256e2049426848b08941224951880612dc226494d8cde234a4a4c67f0d2524c63648038925f0f9ca94490d83a6074498b4089902e2274031808905d6036a178c2f11291242646986c8920f0b6c8c2484b905e43c209ac5d302690bc6178884a920709648f6489f871600da1d2d4990ae50bc61d282f11229135e86884d70d251d96a96834085e31d944a982f108ca117c44f893885e3050c41b89530f2e24e4178889e8f0312b4900437380864362179c43b22490bc617882f705e60bd415c84a90e461e043bf87530efa1c3c38e83730256039409848fd867e0d0426c800f0649238635b833f26622382478c5470685238e1918321001e4b32470c5cf12cd0d161918321001e0d1246dd1bf21e11e1e337955e8c6f18dc3c348d58e7e4c8a42ac30d10aa18a4a0f95930b1a51ac8c043a5874a1d9609e8864888318a434a858d283d0e96220884b0eca12ac4ab84a9093e050c42582b911aa0e94a098952874b250449c82ff197e0f341f183a491ab12a40a1884b05721adc4a0894d106e54649a98711124618a4a6d89388e234d4c17284170e21231624c8de0874b0bc4491894d106e02641d248c38cde113a391c2f705ea11dc39187190262039c09544418882254a456c6e5279511063cb89390882212c44fc0250c52434c4a0476585720bdc17a876508ed212e0a288fe8f2f0bc417b84438c62465c926444189520bdc17a8443088223c423b87190286212c6cc812b1262023413a83e32a52236ca8e8964888312a417b82f3023211043cb87232589110e17b889f0cb20afc08c8442913f227c25482f705ea051447188a18ea61d749e5489f89520bdc17a87530eaa1d74403814521e24f2c13a88c4913b12d499d489397ae031455c488784b207ba43fc2eb026d176e0e485da90eb34d4ab78c4090e3250c434d12d1b31216617a82f70ea5215624d8693100e42cc90141e383c630fc31d8d32903f01741a692152426207a428c601221d20d61d8932e904f4cac98f48238b52448a40dc2b722ed1fc67ee82591f291fa63b187890eb6202c15d84a3125e4d3a3f1c2d922211eae30a867f254d1e3628a8583006d005600a89068e8700544564069802a01a2037c01500dd192e00a8d9a8ba300546d94565802a159200bc015002d13d600a955689e7005468244ef802a1d0a274c015170d138600a95e087c3005458542eb802a2c220acc01511a9055e00a889282ab00543f84153802a17420a4c0150fd1029600a80a4827f00543f14107802a1eaa01bc01509e900a600a80288047016490e4015806e23f401180150356192c443813f02a60554083815709d249dc86085f904ea052415982191bd1052642a8834820f04fc13a80370272050c083890d12ea21c44138856820f13a4270813f002a06ac32585770286054c0aa8023110e181446780e30692055c93b90c10bca09d401b84ef029213cc0ac89091036227c41382e1233a22743ae83e103be1cfc3c6895b025604a40468091013a041c1e286cf00ee39720acc037027e008c00a81ab0c96221c274927709c215dc0ac813904ea118c47e882705c21d7486882eb10ae21a2175c15302ae43040ef885710a104fe09f8037804600540d584e9006e0ab4175945d24ee367a09fc4e109e6191409f801502aa054c4618df68c9700540aa815326850bae01182eb10e904fe09f802305ce1d7439f84e9002a054c0aa934303560b74141927727ea1b0c6aa82b1264607e20efc8e1091653a20acc01502aa054c9f2402390b20056279815310fe) (ReplayFast.packedGroup 6 0xa3495e4e35824a534a5e9cbd3015200a2716ca1b07a22822715c4a51319389e2e5803702e623247344e25a7d6489c70648978d16073c44b4e1da826264a70dc4d906513866332868b1c3208e4a31864a9c33136426e84db0472461a70ac0c517a1383e7878eb301ca3d22705ce0b089d38360e981fa9c174f8c98788169c0f08dc9c04e038b0e3dca700c4a51bfa42ea6ffcabb1bfb118c5594dfb92f62b0a6f9cbbd08c62ed2697c3dd1a5d37c62528aa697ef43c4318897317ed37be0fd81f902e605c401b87c9230a10249ca4de99bd2303431d8ca89bd318cc3188c069bcb0f741e98c909bc30b6c2d085a70c961d0c6eec5f527c537562e5858a9b67286c2e089c49b6328542318a1c9b3f27bc23189ec9b3728bc2318a269b1f11ec9674d3f945e49345134d3b8c76278269ac5ab0b4600da5e9cbd300510cc63388669066134b638f838299bb08b433880ee883b18c420e4c7787ba0f4c6794c3b86524c04288851727c130e61e98cf690ff0b5c43f4c298e8e12525fcceb51e9603947884be7a76e232a5f2c3192b152f4e3e491f697970f641e98cbc974f45349879110972f10243134b49993e4c7c6264b39993e2c2e2318c96900b1b1c4024a9f99ea118c6764a59839e07d2524c3d3191126fe1e98cf492f718ec3188a74842b073c25982d90ba6234c332866b042925e650883d11459251e4e68827137d25060ac8d8e91af235c10d491588ce2a7a45bd1e500191f9615d90b888574dbc4b9426b84d6188ca7341bb9b2e431c3d684a5085506460c8814503751f866d791b283d31634a3a41bb8322285c0f481bb193204f46cf90b9269e0b942c6875b0eba1cfc8688d1d16e2346c09590f1039e023496590f514de0a3438045558c2a25e20ddca171112346409e8c990fc24a2c5b881cf1a36236c0dd82b90fca09d453741bb9a36236c9a9934f05ca18a4318858d0eba1d8439f873d025602346148d0d252e0abc3968ccb03fa155458a815b03751f864448d350572366a2aacccb0aaa2c520f4c1911932285c09e8a5905ca1d7439f812b011a36c406e8f4109a23b520c8c19105ba07a20c8cd170322051a10ac15529be43d20c8cc990fc2285c0c88215116e25ea10ac215116f0aec68e4215a6a60b9497186290eba1d8c8818789055e25045248cef07b2343494b8cca832332643f08a170322085485b8b70842b3104157894705cd06463f0812d1932080445b82b50d92370c05d82f7102e08547e990071f0e016429b8191000922de50b934f26a60b942c686290eba1d8c39f87891a3225dc6c4943f025633bc20b808d116d1f8668b81e9122a1f824bdd0b916e1245650b891512f52926ab795ad094630ea4bdc2e50eba4b8c3b1878921a24d3c2c68cef1a36493468681df12f6332a4abc6150b8a170c4a9cd552489251e3ae90d112ad1f860f487e1122b0adc5e947e1942e1f849a9934f287e0b94314858d0eba1d8c39f87890256023468c8977082e22de8c88d0c8fc32f2c5e28cee83d322dc64c8d1703d2285c48a8947079a0f4c1ec813b0fc2346c6778ccb11422154686494782761f8450b93a116e124560f48a1704fa24541e98cef1046023409587191012255a48ac2ad02761f8444dc93909851f8624f95490be31ae49c841e9942e226c69d94f31a7a016c61c82cb055a073c881951921e255bc3f08cfb100e34ac858812b011a448c0fa927b0b1a16ac0f48947252e33741ed85f09137285c4a9929f142e04ec44d84a515924a2c524489b922a130c3d78b0b27421cfc86888a121e2226c59c827116920afc00f8111022a1fe487e4953942e0ab409d8953172e0f341ee83d91592350466f84a5114221546964b97a2061ebc6e884c292a70ab44a991031a6a1ebc8a846eb8dd61e824bcc6d70f411e463c884c290d321a426148b7916e326409d8979142e04ec69e805b187209e463b8ac71b66543469f497984fa09e450b8db312f22f945cb8ba7104e2f9a4bccd1b1baa2fe487888270ffa25e453f4bf994de512c5fc4dd5959a30eca918d969ba3129455a492387b24e8245bcc990276345c68c8a17156a09e41ee84a512460f2445084c3116e2e9c3d782bf003e1cfc86890fd022a044487887f89b93365c06282c3243e1c749e690d1129136ce50b86b901ba3d046d8d2ab156936ae04c80c521591ba625286e91b2d1f6e1f1941e8b9317243ed87829b3f0aec15c8acc9b370b943ae90d11a324acc67747e585721f926aac7d30f05258e15781fa91f323e419342f185e2258a37dc2f10df51fe617887f88c5b0bc431646db85e21b6a0c3c2f1030d1b4e17886d2801b0bc400646cb85e21b2a3c1c2f10f051e8617887a0834f0bc40d3478585e21e123ddc2f10f751b5e17886d68d9f0bc43674be3862a10a252cc2b9056e29625e5cbe32a322f2a69acac92a322aaa34bc63b0d2d341616b81230b520abc0e7926725963b8441e80af02a6514c6d84cfd89a24132620c1cf05ae048c34584b711a6174c58882ab2222188c1358678970f16dc80d4b85811a0a2a585cb8525163502584c3cd10a9255e68d90f11851254e1ee83d319f9250626184a31a391f9615a8a7e8c7b49143f2863c88831104349486d90da35b249cd1030f5d248e6a083c917c924565248c5d159123fe40592b491f3004c20748e588ce0bf2458c2bb217e)))) (q (q (ReplayFast.packedGroup 6 0x12e407886c91c5a41fc0fe80df1b3636cc84541fd8972051c97c8005055e241c16d80bb09de07ac0e98581236e22fc0fe487d9b66287a078c4b901e2240443e494d8d46253243ec4b9028e0014078887d08060abc09184b51b0a073c93382d71dc2054c10e8219288215260aa85490a9611226c2c0f110fa2fe600284030972477c44e8be70d862fe4635c2750a8e0abc33a92db09d608c412884290bc605c496f83770c1d2fe68ef854709720fdc5e588f122ae36bc5fc4be78806477c44e854728420abc4838de10cca07ac03191c30f9202240b98dd5006d21f6078887d12af12e4480c1470936100c09184b517ce100c8ef914524ae159444e44ef920e370c05d8e2f03d613ba43ec4b901e221f40a38005097231dc16b83fb1b0a514c25a8123080610440ee86c923be461444e887f01aa23c42a3827f02e20c540d283491f4e4114480920490fb12e40a384b910fa1b1c63b940290fb12e44838005055e1b246e180bb0cd607ac8db8e2481e312e407881468fd30aec15a8a8688e711cc43e47d19566493455d458b8b161312078c0050fa203c416b81cf055e048c770926702a60864682821d288205542a58549089d03c63e885e503ba03c463582e518d61fa41c9875d0e7e255c0944c6b85760adc5ed49578ec61e243ae90d112ae51fc7398bf7a82634a2078c7d1000a241c13a80bd19020b946f0875b0eba1cfc868812b025202347a980f128fe49340d48bd918e22c6c0c28fca81e31d145e88c6b1626061447380f1041925de9cd8d8f078d255e3ae90d10eb6202c49b8d1517a21a4c34a84a30d3e540c28089568fd30b943ae873f1b3233b47008cf68fa31f443f48bf708c625dc9c587ae97ef34946948b9b87ba54023e8c7d1000a241c5cd827518ee2fdc3d787b90e7e1b946cc897318c12fde05e84c50dfa2a7a418c73f21a251fc09447e99a2a20c468847d1800a2fdc3e887b90dca09d45d682e48fa31fa43e8897708c60b9415d8d2892ef25dc7398d268fd334545e887e91a211f463ae8f4907ba1f427a4c75d21a249346a48e01894656b23e8c73f025243443e84bf7800a09d45fb87b90dca0b94640c2b5056e2e8a5fbc00504ea32045fb897712e631ba640c4b9000a1d7439f812b011a0abc3648dc3017619ac7124c138a7a113a5fbc2e5056a0adc5d2846317552e6e16b81cf02460abc3458907112e514c06a80d305d625a42ec494d9196192a002c00513ee12e40a38005143a27644a684030c6621e49a991df13d60aec3378a1e929b00143c3c9d92ade2852273d4eb191100164a6878709ce001464f90f129d6201ca1b8c88929b1e1c2738863aade325a3c3cc0509cf0014273878710c6236ca7589be90c7236c5cd4787800a139c1ee83d3183a30bc61685a905ce1d743c3873f184e04ac04694388f0f4e2c3ae44e78972051c002894d0f0e139c431950121e253ac403943719ed218e694887129d633d2273c8632a02139c68a48639a2634a4431951c89cf547423184e68f0f12e44a6800517ee1e1c60990f10c6653ac4038879286e3182609cc7129d60ad49718cf497ef12d42db8b9b17ee19bc8bf86350d9217e42fe919497ef55bc319887918d52e6eab78d12929b2534a808c30929b30bc00282fd184e53ac3c38c1d282e2fd217ed24d08c60bf23e8d47f0989001600289f7000a1f44715898d27961d8c3c484c111cb287423389fe8fa300143e88a0f096a23944b9818913d60b8c50f82b70c6a174c4e248e593b21d7486890f114391f463e88005143a27fc47290f08fa300144ec470b89662532368cabb08ce2a722c5ce010985001625c8005028d0a760628bb282db02bc5e94005800a0f646088c7f023b236c6684005800a100c25a8123004e12e447891df113a241caa985470d86455c96d8019001e047425c83f701663b5208ec49b2b16125491b83a717f100167ce85b71ee612e40028f791bd2320484d907b02da1b0a002c5b71ee6179409681dd085e12e42c583f7072616a4368811d02da1b0c60984c52132426c7ca87af0f72140486886e517ee094c002870b0fa249145cd917d295a2f820b6c3f70b52241c7058fa111e211140b68f9b076656920b6c5a90c0a17f47cd88cb0766192c290816d050504762db812d085e12e47a482531f421b0c609829d2132426c7ca94ad0a020474922458b9ee612e47ef8f6d05ae46144788ba70916113c82f858b0d853db67ef8fd71f423db423084671a253f7e7b98fdf05ae46144788ba70916113c327858b23ce0a722c5c1cf1bc23e842e994610b1630643254fdf9fae3e847a44fd789721b0c609907e9f4319bc7054f9d87b23044ab78cc89ec33d8420c8fea8da316a425a82d7230a23c43688f9b015e21fa7cdd47703f13e065d3905e91e312d48ef88f108953dce66c84b907fa3976364901499b326e41ee8cce93e727ec23389f2983315b43054c139cba0a7425182bb19b2304c4508c1899b355bca908cd89a77469469d4e5d87b239727b6cf4907b213143d787b921a21b945fbcbf7173745f4926936117352fde349917d17ee2f7a7a4d0db05c61d748688693267233649b08c18915b22b43dc4f3f93a655bc4fc4c81990255bc6004f11995655bc6074e6b9cd6289a787c315070534ee69d8a249cef4f2c4c74e6baade278a72ecf7908ce1184a808d389c87) (ReplayFast.packedGroup 6 0xe0428887fe960710241dd457b89ba15ea572c3d9160528c657286e914612bb657686e914792ce6204867493cf38342ee48a9881222a24b1c3d31839255e19c806692030e041c280430ade0ca2454c6691151127623684268167127405991b524bd235e2598883a27a112a402cabd018a2f6a0bfc4db02fd1f3671791848dff1a3469a883c8bb3073c156933f2245175e06e85498276001228cd5191561142626c92a489df123c0b644d58e3a431c39f90d10f5a1422246c2ef00090b4e16282d288a7183c4b585e285a7175c8a7417183f614640fa416d891a114c15540f1818a2aea076c37106ca3a52002c4d502e212e448084b9028e03c40b8840301da00141578123096a0b4c0e7926705ae3b840a9816d0a924442169c17117f203c607889f702e2255c169417182e2135607889f682e312e40a380f1000a05c413a8c9f1942313459c93a882e313540b880ed01e231ac16d8743203e30ec7bc44d58972051c0788a4902e203b400282af09aa07f437f84a31135135607884d502e203b400284b913ce370a0b8c0f113ee12e40a382d309de00140e782af284203bc0b885d885a703c416980ed0972500a277c0f113ee03c4169800501e22ce426287ad101613bc37f8275169113be07684b901e2051c4028b391c42048c00282db09de168c3e64805897203c40768147000a37944418b391009220e05d890709de07ac8db81d30b02258a37fccab05fa32ea353c3d112a903b60768cdc842b2d2465040ef896a21fa076c0ed039e001415784b31b0a499c469821509e225346f0944081db12e4361800501da361425c8be7028d03b625c86c301e227dc6c28005097203bc0768147110630ec4a640ed81e20e7c7bc8d8501de001413a84b9028e241c0d480bd11e22eb422286a3129a13dc0b980ec873f0f6463f40ed8b520e4c2f2823b03ba13143d986ff073e181413f8f9b1cd202341d98af9260e03b21cfd0771f4e41e4755857d0b3a00c435340ef9b0a12e48e584b9000a051c077839e910303745e947f1901e56ac40944d599422924251886919110b4e1ee8c9c853b0a7454641fd89664e420b6c1cf055e4b2c0fb94410c1236bc0b888d682c30abc874413388f64ada078c4b9028e03c400281cf055e508425a887f02e217640fe40f183fa05b42d48161097200144808147096a4be40788db31baa13541f28133089611ec245848d08120f043f8830f05a504cea1082af0a8e0ce4440813303d609d43e4948489ab193c8d784d504ea53526eac16119bb12e436142d385a633726d9c1fd02da058425c80051202051c0788883235e560c50f48839b1e4e6c2d483e528f20f1c4418881a8420abc8c28bd3053243a20b6c0f103fa05840b684b9000a240436382750fe3193ca6a888109ab135484d8a270c6228ba0b6c4b91202051c0029421055e12e48ef844f08121b1c06f88cb0fe20cdca3c8d35006e05cc18791c302da51d23f8c4b9235e283caca4161897200140fe8901028e03c4483827503521fc46358bad02c230ec3254c6b83a63d8a61dc3e5061e15ac1c34161975a19ac332823b03ba46bc61d80bb1fba3e542e580590c9613dc0b98fbb1c4e3afc0b0803125dd30ee478848b08f62eb48d78de1129a05cc13f8c3b079a4eec2624c3b8782144473489a2975b37847058d8f273651e41f283c7110702a406d47f1897200140fe814705b61a2c97c837f0cca19ac69a86c909de1f360e991d886ff1b246e141fd8972051c0029421096a07f420192010896151c1bf82d710fe4614008800f068613cc21494bd049223621bfc4b9028e12d40fe84030896480400282af06fe1f343618c6b096a4804201844b0a8e23c4aa9918525b60a5c94c82508f9b07f41bf84b9028e12d4900864f01e238b4441437f8972051c0028be7028e241c25a92010806112c2a382af03d61b248db8e25017507f625c8147000a4be415781fd06fe073c93382d7230a3b84a2081531bc2444413f82750fd65314227439f800a12e4a108147120e4f8c0f591b70b9e37521bfc1fd0972051c078800506fe0f341cf827f0fe21f3432791e7143e279e0a3868b01df378407747cd86920f342f28dc323be113c204837706f60cdc96e815513ce427475f8f95209a425c7ee9099009a140c019852703621f324f3d5011b351fc625c81fd000a0dfc1e6814701e2472c30185fd0fe2193c0778883a3ce287a440cd9b1102540a077d2f9028e0abc48382db0cca19ac0f5944123760a7c0b980ee8fe34f8c361439f91060dfe0fe80f1000a36cc1cf827f06fe1fc432782af04ea38045d692db0cea08c41289301070e15346d884d5059a28ba3f8c44f25ba09d45d68db1213a460c3f884a313e10dfe25c92f9028e0014157868b120e02ec6e181eb187612742e58e030c961f642b5837e873f36cc0fe84b9028e03c400291af073e41fc9e49425275209d44f383cf13d136ce0fe84b9000a472c6d98def0d8538062a3853b070937be0a3942125f20abc48382db1bc207ac8db8c3b273a375433293d5070e23240774dd59bc20b6c25a82af27c6172c6f74db383fa12e40a380f10d860e7e8d789071bc207ac19191b7073e28220fec4b901e20fec0fe8e2d0972051c0029421096a21fc015812d01e210bc6c2907f1ed23e3c8d780fd06923ad4026941900e1361625c86c883fb)) (q (ReplayFast.packedGroup 6 0x4df489280fd00a60bc42e285c3040a081c36b800d0dda1b9c12b86170f4208ac0af81b7036a153c03850e983c64e3a873c6cf22c11c6e38d92c4a1cb192c4ad50df8802116431b44fd89fa043a0a8c14f02a21d424b7c63312dd1076200841ca1bb10049aa924c90d7170443550db892e109a865c5cd2795430616a8f570d66055c333866d0b962bb430850bd82b23d5a7ebcfd7067d42ce99783470c2109ae70c826aa15b31dc9bc45db856e08942ed508b82b21ad2215c655085540fe05280f8a03b0c94008800f0e8d3f7e81f907506ce3ab27ebcd830a86453410d4fcb870e14f41c04fa1801e03821cdcff71dfa0e6c80a4f9d81fa1fe27cdca1d04ba27aa52ed5c116b51abe34582d928a6073c15784f1268e033400a80a523a22c62135c1cf055a0b3c34585d30d721f8c24486af04d6225a46cc2eb14b9226615781cf113223623c2c22b0f0934769e189b0996332c43298c569293128468e45998576560c0c490d70eba202c86889492a050a1e8bf870b0d91047e87887fd218e53fc08f92c883cb16648ce828703c91a8616390c710164b2405e91c7069e16e43f595730d411d5e40590c728f61d5a7b9c0a112fd3db624684c09e93033406780289e6b0a348814e2d9a022192715d401148d389e259864b11a538960c081c49c3312cc2f84e0d8e025442705ce35005107969e180a103c937d635c917e9b8f45ec4de4db3a80226ba6d8c4a31579364e2d3940c9a5f4f0c4da49ab813226aa696c099014226f266cca4913ed20164028a1e8547049415149799a5e25e21bac3db06e922360d6888c98ef1ae47054a0f99b2283a60cc5a7183130e663b8e2c90a3143442847e985721fa2530c005032129760e78dc68ba316042e849718572516a41ec4a312e11cae41e91d8807700ec39549e7856e0ae45294947856e0aec15c8a6091cb0adc15c8a5c91af30e450f481199120f3c63f47e1a7862d4a2eccc9d07a232222ebd3c316bd15168bd8b4289fb1c1c006448d894a2a3223ac2510b1a49f21d1c79122f6166c23a83a285a70b4c4fb4313862a011a17cc5c119390b4e644938316a50b2e504859b136902ce1b484fc800b0014059813b04fa0a0413c82cb1c321512165c2cb039e1f84a4e800f1b5e17620b6c16d05f1087e0358db32ac502ce002827d000a204413c813b05a612342eb8005055a087c13c82d3027638ac06e80b3080612cc6fa88d70502382c4ab85a70ad60c4c7128611085254241e68f48891b0b4c002813b09192046002827905a6001410f813b0d72175e50f8281134638ac4ec894713d6204450e448d91ca38ac26087af21a228740bad0f113b102ce002827d05a602cc0ba44498a7a11220bace6b1b6228546c989d88167001410f86b90502389c167813b01ba09f42598df51c161ac434585a7000a0b4c15684b91e6a407c8d7856b12ae184442f8d2d07ca05d422280b31c49087e002813b05a6087c06e80df138a12344a782791c19087e2468005059e175c25986b30d62150410f84db03a6489c156827d13ce54bc0fb4f53943a28544f5824513b13cd64d389a512fa12944504e27896645fc4b64e21a5ba49e42274e0d8bae511a6e4c1b31f6934b6696885e89bf170426f488787ae255237fd159231207da2a4c535110d0b4e00282d31c1a175c2a488230a8a04ec07980630dfd15262eb8e0d000a12341698dc90a921f840fe82cb039e0ab41a782790fd6113c23f92432989383600282d31c1a175c2a2854904fa386637f80630f7e03cc2ec46ff855a09e413e82cb039e113c23f91671c31151616581cf055a471c1a785450dfe09f413c949d0fd6113c00d8e198e2a529415547e18f7e1f8413e85d89c1b123425c83fb1c1a15243df91b71f2d383625c83fb1c31382e2e58e0c9c03172c01b458b89360c6421243b79e6a03a474242d38a9203741698549091a1a6ca0783b707664ebca0783cd0b161ebc39f93230d352fe62d495588baf0a0400242d3800a04ec24685d726f22fe4002848d04f2175c9bc813b0502511c06e8e011e82201425182d309861eb4405931f17452dee8e993ae96732ce422740f181e22f62518cc6b0ae9175e2eb8a3095db15b401b4a31891a2bb4518941101bd28c65768005091a09e409d84b9050209f47058cab0bf6172c76a8e0d011a54fc2b58bcb119e28c2576c4b9000a123413c8e211b922bb470182e9060a09f41568279089e150c2f1815503a6518c8b181fa95db001413e84b9091a0ab413c8e2105024d246e484b3059e1ac42e785cb0cca192c0aa861107ee2bb422580670706102c0b683170f912bb625c8005055a123413c8e2109660b3c35886650b9e055430883f7079a172c325868b05024d2409d8dc9088a0ce4712808d16f61c5415581e7268628c65768e2714613d269dd84c29c4f519c8784e2582e207e40ba81029c4309e413e8e0a9c331234a074e0d859e1d0a705cdc9055a037c1fd84b3059e1ac476a8b7b1c31380e88085412411380655d86e917b137be74080e51ddd379606080bf0dad087e06f93eb043d3786616956f1a21375693f87ae9b9301ac93d8db38b1a4f9a6c2c19b069d32ae96e88c3288d0be634582f898d70cdc29d844e987711e49064bf987a630e44df8bc91b922a9a081c29f02061f225f3c4631a21279e91389e68c6b12cc31a4bad870a) (q (ReplayFast.packedGroup 6 0x139c27e864705861294692846717ce3f845968cf289fb0b0c25295b5287e0b941e8875b0eba431c39f8131215204ac06380c901fa00d427e495790f6224227ec75d2b5a043c27e87030d962484201895689cf32742528baf193e118c23395c1192e139c63f4baf91760b0c25280e31f6e4f342608053018e1ebc86888fb174b438c42d44fd926e13f2323c2c30c8d2e860448ab5011222ec5468ab9056e2e845d28d89154d2e966ff840329d21b425d0cba1056e2aec172935328261d8c3148ab30f12536c5ce84c497430adc55382e507a255f25cfc08915192e761eb8a9c965736f44c649578936363245dc7f9172522e642a89c0916b0afc25284c11f6e4f343d781150e7e216c03d812a8eaf0ae425287ad0f5e431c39f943f215204c43ab812a8ff309f43fc48af87a621a2422cae702611fe65ec808914aa2114326845d08ce460413a87f8915751c41f8827f1c4222ba3fcc4a511420ae486b90c7215204c44558b2d0ff122ae45a8ae704ea1cfca8d8ba4908b02244228a55094a22ac22e84671be62edc5d7942129d62ec4a0088651656431c530827f07e209d45ce9447057e04c405e88af92ae40fa455c8ab0112295425284c10f5e1cfc868924d04ea2e7415f8fb715ce4f32422c08914aa129445788bb177a0ae496b90a9026221145cf48af8112295425288af11722eec15c90d71142431c8548131173f49c4573c0531f3a04a2457c08922d629542528ae708ba119c231918705724b5c09781312b822f4413a87f98ff22e7c7928bc28ff3014c5d088af12e604443ae873f0ff12e7e20194eb24ae2e7c3148878a30f37cc5db8baf29d657045d84ae7894a13043d790d10c9a12e436492b3249a1a543498bb1176a1634314827f11fe2b9c2bc8553212d158e25290c7215204c485a959b0222158a5dbcbbd08ba2eda8c0c08922d545ce05680f88ac700d437d40ff861a50e4a198562803f046400f4089811203fc09d8bb2a2df1394a89420d83160832044c08901fe189609d8c048473189411c4c3788ba30da79dc3dd185936564ec83d91821239e7c39007087e40da044c13901110b4e17b929327c5022609d808881871ebcacc408981fe3654044819104ea0b4c061845d193d030e13f8c9f018627944ce8659102e02f46bc8185057a1eb43a2874d2891030e20884a109821ebc39f87ad0e9a23ec6268afb0cb23cec473822701861fe2169c0890322327c6da84a109821ebc868924d192d022609d89072842001425b868b024607ac8b7808922be0b4a8b7cc9f192e27dca8a8b5291ab0f749eb84c30b1a1ebc46a947483d304ac34a808d03d1458e9d28b6e9b2b04e46ca4c839906117422d8c849b2b03fc09d8d94a2a319644f84d9593ee36548a88ca09b2b27dc65082c51b2a0014530916304ea32c28b1ccdb1bae374c6da845b079a0f4c64288551925336e22e8cdaa2c3315c5a18463274936562518d9516a6327c0c893a1274a119c66c846318fe53ac64b4d9589462d4c0e493a52742365422a845b19b2163464b81df18fd15162a28c4aa2a3257464e514b8ca619844f74ccb90aa332a895c3e510a93f86a758cce81ff04e407f4c3788aa30da7cfc0ad0b52510c4524cff99fe19646344f2587ce21526a7c6030bee02ea596d0b5269e0e748bb41d183a247da07fc0ff17262cb407f89c4965b03fc5ec8b2d0fef1fdc5304b2d965a42e413a8c8081ff03fc4ec80ff185e3e7c8be8a610ec611746a74dc78cb21a1a69fc2b72305336e3298dd69957119c2318cda961b128c5bc4adf937644c450840ff95be0adc07f8a61000a32aa07fc2b705ca4d4c3ae87630c5243443c48a1d0b32504c315956503222c3440b8275017a0adc172875d0e7e1d6c9a9934f0a0218a4a1f812b006a34fc4db89ed0392164404893870ea203fc0c34d3f8806495c1654cab894212e41729353230645dc3ae862908ba116c5148a051ace4a5c5084b0d9a7e371c201925714252b7e15b8adf14c212849a99179230618a41ec83d308ba11546688cf5252e344a56fc2b705ca1d7439f8fe128262b7c7de8b6e95bf0adc17287630f121d7439f8fe12aca06442cc93530c52100c44e842924ae09fc8f480771e4a32ac9a18adf22622c327f0cfbd16ed373e7de8b908f2b198487587951b9d3efe25093a08c7b0aecac1950108aa0f4c31e4a0790aa281a31ec4a105ca4d4c9a7875b101614049c4869f0cb618f27cfd17d0eba1cfc7de8b349e4b0adc8be875d0e7e3ef49718b6c968b3ef45a249538afa254a477c3eb015a16a447788a49d8719b43338149113d3ab61d682189d57435c9a7955b216905e61f581789cf706c47924891857245f43ad875d218e04c4448812e85131634144489f878a459418c889e9cdb39ec7368fbf03623e7a74bc0ed1d2d3a6615882aa9cf73a640d781b31cf53a667f081ad1d8503b674c80ed1fbd3a661af836b06da3a62750cead20ae0d647504e979d2e3aaa894ceb9212606c47ed5119a7ee54ea7d0c0111f41444e05593f8a20319dc87bd2db0a8e227287ac7490da543b61199344946352ec5ea48ff87ce507a3d0c3e701f11d5e07e810b0df519ee2548d168c2f491c137454f853e08c433d41b78c9651e20dac8ff0ead057e518857880e312ac15d82e52ada1d6c3ae8761025604a4863880b0e7a024c04f94ff0262) (ReplayFast.packedGroup 6 0x11e4243842505560c940ea8029033e0cec03347a58c5204ec05b84b90d86004402383910a3621740c886770bae0c541fb878311ae4fec66c45d78322175c5bf87a490bb048c25a94d1220248023d2c8dd0989153e2d984b918720fec8448f971365141e68a87e516dd00f613f803c81df5084077403d8a9e04ec01e87a5008325240c884b90d862dfc6b384c121361eb43d7880b0e7e18c4520403d807a153c09d84b90d861fbc020901f235e2edc7bc83d908331f945b0404185ae4614a1080ef0fde03541e6813b09721b0c1a483111f9601e420c901f09765084077813b09721b0c0208d9f1b360b0481a94b70276508407782d702460984125824702ee24744ad8f650c9e105c34e90bf13f101067cb8041296d106625c86c308322bec42e8b1a8833426c7b78f951d7e413402685070832244a01ec54f007a1e96a3887a524ae120c43f403d827612e4361803d032219dc4a48b7f09861eb43d7880b0e7e290484e86530cb231d2520ca4121d631c201ec54f027612e436182d7047612d48c2942101de035444b803d203e2edca808f78807b0d24188901f15b2423c7c78f69208a495489b803c95b32aa41c187eb0835225e44b87b90dca1ebc39f8ad91f7a268a2a7c13b09721b0c5a287ef032219dc2a747efa8e21fbc0774b45827612e43618b4516fe407a5a2d11529aa18a416b9185284203bc127844f06860c44023808d289a04aa422c3d3274a2d922ebc19109422dfc26087ad0f5e1ee4422880b0e7e1b941e985d721d62d1246ec7b90dca1ebc39f87ad1016128442285d721d6318ca8091608baf0b9c2eb8c94908b1ebc39f87ad1016128456d88dd108a284a46ed0eb11ba27ba631cd9918c5359e8b18a2513da4ea45134b7f832212e46988db508ba115415d8a2921722dfa68ec3d321722d9256dcd1d13e92b6656d897315b12c2e7e88e8d0362409244bcb0b09851e0e7c79091087641fa2a7cf87203e10ec81b41718d160b64a2982af015a05c4ab1889682e30abc0e780ad014e1fd40fd81710a9e00a2296c4c10f5a431c3d782c72242375c96494ff109a15f4296865b087a1e0c95780810e9135662e9849b09661084332866b02924b1c3258641063244ea6a1ccab1a1b1c2c53e4c75914231d23c2d0d10d2a1a4c42687510a0215f43c24cef8fd20b92665d1e9052103367e583870aea143c286941e814f0754066838d014e022a2a7c0cf0a9d32ae2508dd0875b0b64351866507591cc6398922897cf126cac59593078210140a44949894625225e1d47105d52eee8aa925c973f0d5c83043b7876e40223acc47b0eb10eb61d693ee9673409c6e48e9088373a4420d90268ad315a42b7803695cb2b944d14b0b89462c72554cc6b0db22a7e59c844a9483373c51747f5839e0abc8e847ef880653ea3f6cd2707ba287a3a6c1191a85082e2a9845d0942196434487ed0fde1fd43a2874d21a21e24105952b0979282e54190e314812596a618ae6926f0f5c55c48ab8ae20e12422c9bd1b364e8c9e147d195ce04ba0c3c27d030d195e32b8abc8ec336343d746578b822ae20e4c4a5056e45f486b875d2b5a431c39f88452151061e0c388bb0112072432b87611569195e0c38c988393061c3e88cee830f061c0e488bb0ec2195a42ec59917751d86161873d894a2cb2388cb7708c62dba32bc18703921f4432b841111760b0c2528bc3218e04c4854892115ce43bc8be465791762a7c32345919422228450541c98fa207240c380c7191222ec17e81bb04be104416184a511f6327c432820908ce431c63f8131017a22aa17ed40116a5097e00294011361089e031933a841312949e68fb7098244b457341c98fa222ec0c38c9f094a06dc58582c3094a4f347db84c10f5e1cfc17e884d15cd06de4508c8a830f022445d8b9f030e38ac55d81b7056e07244b9827f0ec24d4c6f58a350e7a1a0c0ad8964836f0adc0db82e2839309d453e41b78eba1d8c6b38d68830f1f4404488bb018e2e7c3888411056e5084557885d0b322ac413a8a7b269e4d4c85a858d0c5202342148187148a0abc53091131b2607ec19281d3036e1f220c3c9730eba1cfc0948035056e4d4c315934f0a021d6c3a6874503923aac2c88091044e043c0c3870304120bc43dd865704bd1c4615b8937155237f43888ac295532aa45d7d0bb23052aa617e8ab2926f2abca098aa885fb4934401878f0c620bf44508d5926511f4649b87d1018e22ec5f38191175e0fac3238d1b08ce332a5d7cbaf0c8d2f9e49b8c98976f32ac69c846119d524de45d87d1176e0b0c49b8403093644242134937858612945f38131215245f43ae95ad0e7e24dc5734be7a18e2f0e3ad917c936f26dc23189ba977734542318d28976f1f4445d8bb1082253ac5db8c9f08ce31fa5dbc2c3094a4f342608fb70f5e23ec39f8ae6976312945d0cc9f1142325a3e8c08911762ad43e884031742495c31493588fa32e848be875d21a21f425d2c5e30a7218425d0ca97127a100ca75849b1b1a2a243d784671ed924f654b8a8f091a2282435c8931435139e2cb886a818f22ec5d084e719320b0c2528ba5287e0b943ad875d218e1cfc09890a90256031c06480fd006a2ebc208810f0e0624f43654baf9a1a118c68d4ba58c8e326227ec2c3094a3edc9e684c100a6031c3d790d11749139e45d8ba12302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5604557875795a607f48c140ff8eae29f415a8973233a1d743b190b521a21e240469565155632ac1f580ff122a13023abc75714fe20bc505475792e61d8c3c4956515691c0e04e803d1576067c20183170426027401e87030eae0ad44b9919d0eba363424d8aa68eaf50042cc8a7b1ab22a1a381c3170426027401e8703109e2a0a381c213033e100c18b809d007a0ad44b9919d0eba43449b39257109e2ab218bc09d062d084e04e803d0492050454641fd88ba116c8958aa282ef12840bb899318ba2b4a0bbc4a108ba55949d287af21fe2642087c27d151902763ab827504fe092411d8141094a067c0bb87972802084c3cb84a508221eb43d790c70e7e434409581290d261a5404e809103c218a40878429057e47a46288c5708ba3ea20bbc2490e0608ec0a084a5033e10442018b53280221740bb84c309820f3444586930d2a18a42c6842724ae11e464988f7102219fc38d8c9511a619ac0fe488b8ffa201c86390b1122505de20887ad0f5e222c0bb4213898613041e68c8310aa312c64982131919217616382bf18b2356462541778f5a1ebc86390d11b1a04bc24d81768e071c0c3abc23b1292067a381c2750eae067c1248141094a1e5c42e84c309820f34641940110aa324cab28c8c821f04c4097805301fa043c38186cb11be046448247578476067c13a875712930ae496b90a9094a0ae420893cb127b1d6c484c75d11171cfc46e4757833e09240a0840301c610443ab888b0ffa201c858823b028212948638909122723740974909857e313246ed0c702620544573488b8d2645ec871862924ae32423abc4a516ba2d0c5ad888b116a2974233875690bb1eb43d790c721a2438c62a92c5195d1e5e5ae8b4304262d5a3c8c79719111d5e5a794eb16a1084e22e82128baf163403583ba8ac726c46cc8b50875b284c46b879084af4f0c0f2873f15aa1ebc73941b7857246720a7c86d0572158c0a78256819721b415c84a505ca50fc3ad875d218e1cfc85481310256014c07e809d0122043c06586f90e05067e0db819f062d091e15c84a5098235fc7db87af0e7e21343ab8ae6836f06dc1d6803d0bae21741238ac30b322b12123c8dd0f5e091a46ed0d1249a560c56b485d849205040db803d1279175e2eb8249036e0eb401e88dd1566174ca00885d155e42ec1f584c12b5a1ebc39f90d102561a54046858d258e4d6c1e2860b05ca234c28882b502b22a1246ec141127922fe25c827d028d175e01e81b70bae26340a08a8d04ea2ae46b98a7c912f2acc42ed24d10121b9413a897314f920f615d9182836f20f41d6823b0492050400bc4a509821ebc39f864d025602349e184b9002e1b0c80f4017894a13043d790d10d2a16343d690c70ba621742a781b711420afc1f592c7189e4d6c30583c50a22005a42ec5d319260fac963935b0c160f14469851102b2192c9da483d875a175c25284c10f5e4344871864d107a288c0a08ca6907b129426087af21a21934871924d145a050464e43ad807a067c6ff41fd8966234c0fe85d307591fbe8a6883c8e37478c90f89652249067e38d819f17621e9615c8856875b4ccc305856b07591c6e0a082488baf038c12445918dd64ec22a7c4a509821ebc450884d0411151642a8a04897727cc12f94eb13e9121e22e8b4d0e361a4a18bc03d148d0c4e22a845d1a250a4625c819108ba28a2127c99728022682126c099012e2912124c27d033d091e6d884c084270afc97f40798fd601e429f838483af12946d8419f897200f40a34177857e151201ec139007903be5888678807b00f440b827f097204ec01e804104ea0b5ca0580ef28e20bac0bb819f0fde100c05b831311e1067e25b87c505ee019ca4c921b23d62f8a033c1911e1e019c734845d08b6320c50290b716c5019e78784b915ca019c22d8b0520ae0c6c1fb4177849e50d2077c27f097204ec01e804128160b5c09180ef0d9252a410988bf203e52dc589846316022ca44278ae281df09fc25c813b007a010413a868b033e03bc332866b02ee091c6d081d6848f00f4345819f01de12e409d80410cca19ac0bb80d504fe502c13a824722ae092473491af1ef242dc173875d0e7e43440948693082e2dba124c067160a19aca369461075a146c148424789720104335946d276602dc0238317075905de16b81230496091c0bb891c833f00f4a3680d504fe12e409d804104ea1f1489a819f243618149d38ccb28c1067e25c813b007a010413a87c5226a09fc0cf81d7852251820cfc4b9027600f402082750f8a44d40c882f704fe502c8f48b050706019c5858cd1199211747b04067933e2be485b8adc808312dc4848dc2807b09d413f813b09721b0c01e8067033e064433b804128e210a40eb887f090611e421341d78972003c18a83f706821e0c82f8bcb13fd067e09d80b709721b0c2a782d7230a03bc0cf804703ae100c18a88f083af03bc05b84b902761b0c2a782d7230a067c02381d707ee42ca0ebc0ef016e12e409d86c30a9e0b5c8c2819f008e035480f81d70492235c66c84bb057634742c89401136d092609d84b90d8640520ebc4b90d860f341be8377112e113c915885e833f035425a82d7024622fc0bb81d72a8e16d4306860915520fda033c03d02760b5c0918249049e093491087a501de175ca3886410c7e2f0c43f80370906) (ReplayFast.packedGroup 6 0xf415880b705b61a2c09181db21da19b4333826505d6247418f84290422011a0edc4a109861ee437287af0e7e00f405b94ed0f8a16d48ea842903023e9c476856312e631c44958b3083b3019c09c84b907f630e472e4199902e097a0acc7e11911019e09d81770272097c01e84b900ce1c0c48340678272097c0c882db096e05dc01e843f00ce0f341ec837f033202240ac830d03be16940ec838723aa52645f341d99bba370a0ccc3cd093612dc236875682b3212c6684067807a0ac409c825f0322128416d868b02ee048c033837f0b9e205c71781eb23ae076c3368667029211cc12f8177027207ac8eb8ec3007a060418c81591ec6172c0ec80bb01b61814030819926862bec2fad4dd0985173e16d868b0246370c9f185fd0b9e17d440b81eb23ae551c44f91650556187ca82437f8272097c0c884b906fe0bdc3649007203e10e47c34067807a097c25b813902ee12e402082f7102e101c459861b23a647541088a3b0f8a09ec23991d724de019a240c45d1a4910fe12f82db0d1604e40bb8123007a0ac421f83cd0f2e12043f288171c5e07ac0ed91d71d851f9601e817704be10fc3cb83cd093612dc236c40723a628ec592846c89030f3425c8a0f061a0e1ca5488b30902507a3cbc43f0272097c0c881771b864f8c3cb85cf0bea077c19f824904cd1e5e0bb8139079a215450747578972010221fc1390322128421f4473a8ea451221fc13909861ee437282e713ed076ea76871503b5101e24d84270852101c1d1c31b10fd0b2e7fc9013087e3dfa12fc13b02ee11cc09c8191096a48043ab83a304be0b2c1e98a490fca2d92165c64f0946130c8f387af0e7e4e842b1425f8eae05dc2398139032212d4900864f0746097c66c9503101e4344165869484bf1d5c0bb84730272064425a92010c9e0e8c8f3825f13e91d5e0bb813908e6126c01e8191096a100c24e92008e071c0c20184b5089623c403180db0eae536c1c6808322920a2a3abc703080612d4225849b11e2018c06d830d07ca506a381c40305ae1fb48c243a382721d5c46b870307462c343cb43a3812e0e8c67b475782ee04e4239819108061d5caa987eda9d223c23abc17708e604e40c884b52402100c225849b0e06048c880847f29b6562c3ec88f1246e0e9c76a4625937e11743298d8a88e711cc31287ed0eae0f4c5b247ed8c4a11cc3f6881107a61f9409d8c88902311cca00813914111fb6312813908e6235a388c97313e1189609d871108e6128409c8797094204e43f695010c491fb6a7e89b08f2f26f44348b6c8e2304ec3884795894224ac508471189424e84239813909861ebc39f8adb27865404509447382ee1c443ca8473079a0f6442a8b6088e7128438884c30f5e434439f87ad0f2a05dc24d839308e61794095808f0d2a1a4c6c6850107fe1dfc2bf859d0e821f3a3cac13b0e221e543cb87e5079a05dc1cfc855073d1e5e388879507b20f340bb90b710aa321a3cacfbf0e211d5e09c89b48e2304ec3818139143a20044fb47038272287a31bc4c305da0f34503462590e22d42283cd2d142511ce09d813908e6141c3128c9d0fca20045c64625894231745cd8b528a0f11cc25087ed27422e445c78b5f08ba3392239c47313ee0aec25fccdb143911ce3f689fd2aee28ba18bcf3b13b1092622e845b1409082622d8ce682ef05dc12481770272285485b8b6e82ef04ec0bb82090426327a0bbc1770112547439f875d042645f45ec4213aa3a1cfc3d7846308e505de109813902ee241c18b84bf2a3a1cfc3d790b716ee1c44239c4730c6d12fe01e84bf0e162cd485c82b517e912fe05e803d1e7642bc243c03d16690c5e0e4943b2a39084e1098139007a064425084552b321ebc39f951d274a228459f42138272285cacc87af0e7e128401e951d114227820bbc21302ee092609d8c96842705dc2838177027228520bbc1772ade082601e862482ef04e4104803d287605da104c2bb2b3a0aec01e81c921722cd20e4c03d13b105dea8e89e31f7a2d02087c455097d03fe021935a813b04643ca403d839203fc11d803d030e128404487f9013a043ca008aaf02ee050454b82b72b021d5a0bbd401155e12840bb899303fa4e92087c23b007a02240e481870ff255943dc86e522fa043a04ec09d039308ec01e81870426116c22e82090ff20b0c07f842f062e0924243917d0eb605440e44487990650047928c92862f08ec01e8187042611745bb4213847600f40c384a109821ebc39f87f905863edc3d680ff08220b0c11d88dc8413050407f823b007a061c10487f904ea117422d821304930b0c20884a12536281444586952802438c2c68a1103be28b2109c45d08b6121c4dd8b630c5206ec94b8b6a8413050411d803d030e1fe407f841104ea0b0c7db81192192209410440ff847600f40c3842f011203fc55f8d790f721b943fc917d04262a3207fc0ff047600f40c3842f0ff2092422e845512c207240a08db4849308ec01e87f901fe061c2508d790f721b948be81411741084e0a080ff847600f40c384a1085e022407f8abf013a4e944c988a1131d03fe11d803d030e1fe413a82c3085e03fc1488d791f6e1ebc08c90d113da49344f7419f88ba153a07fc3132191027611d803d0112291a01ec275062e084c0cf8249013a00f438180ff150a2b2c15a94010942)) (q (ReplayFast.packedGroup 6 0x1a4c65487fd1096431c65181310e160afc627401782b2076401e8b33180e005c2318c0c84af00f416392c9279a1c74863873f21a204ac12b951d16aa5584a65869484af20c46034237894a301c45d84d528a906de16382c3177d05660ec803b091a06dc2ec84c30f5e1cfc0ac41b783b232740ec803b091a00f4602956f192e06dc26182370f5e43448788b5c836f0f3442a81b6846f076401d848d2b65089642a8c968197032c0ecc00b017a214c0ec41db9096293a0ecc03b007a29ac173875d21a243c455d40fb90923662048c80f0e3a1ebc13284c0801700ec25c800b028d021e05089ae8017021c08e8091010e002c07d83eb02ef129401e8c05193e2154878817718fd0666878817788ce1b7a08ec2fd1911036e413811e812300ec5468087801603ec06d808702ee066404882b90e7902465b281d9057212942f280e3007a45f4ada943f0eb61d7460e89210212431ca0490a902620244178878b07be0d2408e41d9917613b45e64199810e066401d8a552262291a0ccc0db06fd05de04380db0076251c42b8aa702ee028452340b988ce33d2043c0db001603ec0cc85d304360b649d6808707e203e4aa880b9008648cc9d3857111d201e2043c03b046e00f40438e2b153637c455781db08ce24920ccc00b03320fc407c808d00761e940bbc12b0e7e05da0ccc0db0332076432682f316c1076615c864d044a467415c8cc7198a336c0c481d919810896252846719ea4f0c1e7939e83bf119c32641998076291c6d8819903b6500454d41db879e2a9a0ccc4c30f5e1cfc9e195011561036e07d819903b63c9406d81df023b193408e82b908b6119c5bb822504b5077e01e81df1822119c61741df8c8e22ea06dcf250076036ca6e81df0da213020efccab11d2095a0edc00b01f60fac0cc803b03b6077a12dcd1b11d231c20efc3eb03be1cfc3ae87af04b6130479286d084b725cc6a14257948e29542ed8a7c8333002c07d819907d6076e93881de83b31d6c3f7888483330fac01d8db103be1cfc38c87af1012130422086d08017002c64e81d90332002c0ed41d9801632740058b530332002c07d84a503b10796a758c9883b72d4c252879083b33c9445e8c7e836f0f5c63f41998016032e01d8a8c8017032c5ba80fb04ae002c06581990976126c5eb917d1a3236443ae419997ae44c467940cb8332095c07d80cb03ca0f442368b6129d62dc2065c87b0331002e0cc825701f6032c0ec8b750b16076c005825b0b9e23a468c400b84020ae407185630c3e06240db95b500161d6a30fc467233a341a2e7d40118cd162e22e84c68ac7467468444c7a14a56d20ecc0cb0332095c07d81d90976346416c84b9080612cc36485890d6217542c5864a89773c94104431f841235042338cde8413117410441d99e4a076c0ec84671a4907661008ce912361ef2065c19901f610440ec80cb03cb0ae42529175233e2d92065c2010572129407180cb03ca4f2ca1f875b0eba042408290c70e7e42a4098812b12421bea0ecc19901f608040ec831f08db129421fc3d7098d0f4622d831f9e4a2d82179c46716ed076615c84a50822038c06593cb2b6a50fc3ad875d079a0f5c0848105218e1cfc85481310256023437d95291221066612b80fb007607640cc8f251542119c55d41d983b203ec12b803b05e6560415a831f07a210fc23388e9150910fe65588bc87a300ec7928a9c863f0aec21f427794ce116c5374257863e03ec326803b04ee2934556825727861cfc3ae87af12e635e454188e9159109de01d846d148a0f4426282770f5d11b60f2837f80762a9a18fc64d01f60dfc01d831f1e4a2a8218fc03b063e3c945ce443f80762af218fc4c50f5e1cfc1bf803b063e2a84095808d125d0dfe01d893729ed0c7e26287af21a2438c179c03b148d097e532956f151d03ee07d825f192d0a7e863880b04cb0bcca7f425f81f600f4ab78c04829f25cc0a7875a84b70ae4112c2251d55002e863814f05721294854800b026103ee07d8237a7961d74ada873f079a077e421812a8017014c1ef878b0df21c2400541db807a30b20c1c64f0306096a0ecc03b03332ae455381e5148d060601d80da82ef1d7417282bb157903ee01d80db007655bc55940db807a29aa043ca3f280229a2033c2d504dd00ee09d803b04be0b6c25b868b027205dc091803d00ce241c474840308961f344a880630e2a036c0438e9880cf00ec04480670272064425080fb19b206044258adf139903ee03381390322128401d8089098603ec3d7873f21a236647de90f116d503ee25084c30f721b943d7873f0f2a2b6c8be89ab025503be21d8f7e8077019c12f813902ee06640ec803b01de23a420188f119b20f3401e82832666163407d83d3216e2d9207dd34f056a36cc4f440ef80ce04e401d825f03b206640bb803d032203bc07d4181937e117442240fb9796365442593c88077076c0cc8177080623c412f84b708960764469866b11d203540698139082200f414181ab03be18a4214818112b20c547d3802901f600ec7af41df9f2613140ef883b29822d4a0efc4bb10f227aa0edc25f03b206640bb803d03b603be06a82d301a603bc9d38385062a15c401490ed050503bea3684b711a618147878029268a43b411b829f01dd076e25c813900ce0fdc12f819103b212dc469819902ee) (q (ReplayFast.packedGroup 6 0x4e4029809f197635242368ad6813f014c0cc813901b6038c23382f307ae0eb426287b90dca027c2398973121e22d2239d3cb18b1027e2338053013e002c09c819905e60f5c1d684c50f5e43442a884b90d8e009c071827b0af243c4714867b21c2303a1d6c13929ee2a62179ccb90c9a2b520ccc1410331096e25189268473128c12d41998946027c02981991a4a0f5c26187ad0f721b940eb93cb1016002c6808b4883af04e455d41998946027c09c805308ce06641eb84bd0f5e434487886570c3d066623384a3027213043d790d121e2195c2cc8a94813f0504029809f033232ec6a483d70471066604f805301c6119c09c8199177e32e448784fd153106660cc864d03ad06664a39520813f014c04f813903322ef44438cb68333128c0cc95b507ae349204fc46705e604e445d809f058a153a179c4670946101211cd5b502722b5a0cec579210d06665698a971162297a04fc4a309821ee437283ad152a137c52840538282066400580530272027c6438aa519d613b460d814f855e432a04fc139040200545518c85013e053c62f409f801604e455184a304f634040bc88651989005600a81390126128c04f819d08564c7c32a88f50fe21c6a0cec5991891027e09c8093058e027a00ac00b0272024c163802705a209ec861819d0336027c00a81a51821014e0a081990272014c6438aa519d6251c276854f05e6306a04fccdb0b3223d408f40938b322a22029c13909721b0c0cc800b00a616a405683eb047211cc1c5916480a7445c54e8c7f197a334466d8187182210ac66d84a3031242d4acd8971219a1d6c049809f020a014c9208151116d075e53b85150942061a0ccc1410016066425c81d7015a0fac6dd80f90d863e020ebc00b033204e40eb80b90f5a1ebc2c586470cda176c00581cf097519b6a328a748c8f002c09c81d70172162c3d780e308ce191c336867b28ca303a33dc201048d19b6a328a768c8f119c09c81d70172162c3238657858e153a323c1d701721ebc30fc00b0b325194532458b8f721b943d790d10f5a04e4878858b15ae176e4568cba8b17002c09c81cf090e12ee79a8700890f062454b40b9898202e426141998282002c0cc83eb015a16a411c916507163374239c3eb0b5211ca0ccc199027205040eb88bb097634a41628cf5090e327a25dc1d708ce12ec28a81b70a9d145654c8947230512ee23384c10f5a202c45d82c52916061c60e8c05090f0f3c8bb4199801612e40cc85a9015a0fac11c814122ca0e2c3618473974a56da0ccc1390282066467a81d7079e130c3dc86e5075a327a0ccc1d70331101626083fda1f61eba1d6c94705c50bce22e818682f316a44528179015a4b2a05cc3cf017109962178cb0849f125c406423987d63e7a0f4c4dd21c905e64778178836f0ae40db40ab81561fd20edc4a50cf5074645d8b9881b7077406d41878476061a080c1010471072605481d0807708ec3fc400b807a036c01d82f30016291c25288af135a072440390b11a5d072687889ba8017036c0058b6483030c34095808d080a4a5c28a847282eb215418683cd0302130a005c1750016099406d8b61061a12940e48b090985072624d81818f5e1cfc86881e882eb002c1798265093600ec06d897f148653ac186885503220f341f284a10986293446a876080170bcc132849b0076036c00581910806291c2528b7708ce1d84260400b85da1ebc868873f0f5a431c22d82f304ca0e4c005803b01b600f40c092c5039205d409586950d2602342c6862929f20c640ed86b9049e43c401e84bb090e2cc2127c2791699076e250803d13722e344958b3c83930bb43d790d10e7e0d2401e84b90bca0f5c1fe95b1025616340468d7522a62cd20c0c1db147d047ea86811e82eb0bb43d790d108b6129434a86930a0214b45bc40db8b160604252803d01b63ef49d089630e3254944df40db801609940c084a505e6162c2ed8175007a187c0e481910806036c16786b91c3237d42598c3d110631dc140856b10b2217c12740db894a0eb4a0089d7105a036a0e4c61f1096072230fd4011421176e61c93a1098626cc6ea458b84ca05d4895858a880b4a5ca7484050c89162e179818104ca05d4252803d0bb634942c589df29d6212c0c845db82ea09941798181094a158cad945cf861a53ac1c08dcd070d03361f3830d019907a60f48d8c8b174e842b1c3cd10aa30e20bac03d05e605d44ff8fbd0e32202460890f119a105d60c082f3094a00f44918a1d094a248c23384c10f5e43440ba4487a58e25020c0c2f30076121c0c0863329822632243c03b15750996243826516dd121e132956f090d12ee01e89ad219222ea1efc3d3273d043622a810c86ff317461a426584ca00f41bf8d132a2e309a1e8cd1321e2309a1bfc26505e62852132c26506fe4a0c9b0437f807600f41bf84a5114230ba1bfc97b29810bf632b8a5484cb00f4179956f13b10436086826485e70504005407980c201e2132c4a52236130212dc7012561095e28a8644846f0b1c9e6843b243d07663f5934282ef115422e8d3682b32b040658a72823b30bc9b08d1281971334acc40179586212c536400b8016076408e400b807612e40a380cb03b205641f581770196076401d848d001602f401e801710c608da00bc03d03b2002c05e82571e2205646f480172ade) (ReplayFast.packedGroup 6 0x36f455684c30f5e1cfc868812b0d2a1a4c046858d0c52056413e8a7282b3005425c823b2322056210ac6e91b2e0f3461c8a0f09aa2154688420f802a00140c881e5041e263400a883309fa084e22e8a1c841f005450d41e584fa04ec0f2826b0015079600a81e51176002c5308a6b0586067c61741e5802a037435c800b000a09e40c88cab03ca1a6ca07808d079a56320f2cf9b03af212c4c9419d811a208a0bcd151145d04d69628c70823f08ec38f8428819f099465d865918b1033613a8c4c8007216c09580030df5031e45682ec814f22ecab78be0814b0be4650407994d2467c539401582820052029d5c1196d005606381d70016014c00a8079015a0f9c05381e501f202f406780a5015609d4014811f28424f344298db4814b214c0668c0c812704d4621407980f2031c0eb84c7041d01e60a0801507e2002c029819d0ba61f8c03c827b02f2002c02981cf033a13c405e86af05b200541f881d7094a084c38580a505722eec098838101261c720cec053002a002c25c86c3033a2fe40bc419d802a0fc406381d7033a047c42b820f818e327a0cec0c703ae12940058053002a09d4052819d184638b4623419d8f4a0336ab78ca8818f05040eb84a50016014c066819d041e031c15781710bb2226a063c20f042a06740eb84a5002a228406383e70449031e25285d909861ebc3dc90d10dca43c434a80c70b2a300a107c20f042b067400580cd03ae005425c827504261b2410a83e703ca16dc6f49034842b12942ec825f180656fc60542138016014c0eb8275094a00541f8870b014a37a46da855e841f00540058053019a174c1f880790fc503360ce8ca103ae083c066819d189a0afc0058655243e374c05e83cd22e61762107c0cd0016014c0ce820f055e0bcc10a420f819a067400a83f103ae3014252820f058e091a107cc5921e20afc107419d8f4a075a066c1d70016014c0e7801505a209ec13a87a5033a084c06685d9094a130c12d87af21f6303a109c3f1014906767888e0d180e118c11c40a585a2073c876819d0149075e0a081d70016014c09c8213057a29941d686af02e2123454a95c115150eb6005805302720af41098a65055e2a6413a8a79263e0bce881880e857b084c0058053027229ac157827514fa17344b942138272236c54641e5815a173c3d0419b8b1217543a14079839e13c42e982d900f215c49998c19070a16847138bba814b03e410b819b0149067606790ed1e920c549d38429070e4ebc4598d8e826b341c42a956f1a6d014e0a081e500a6327c0ce813483cb014c5ec413583ae014e0a08053026a22ec0f282c3033d07960c38c05026a22ec029819d8586215a029c141026a04e454688bb0272014c0c38a6a826b050409a8015033a084c3d28c971096079412fc4a50bb24504878419d894a05041f8819d0586091e878820f8ffa201c86390b10262077e433812a833b1e945d94135828204d20ccc54d1e1d04d609c8a55191e2a3205cc2f91765024e98086aa80a711742508d3e802b005466880150282014c0498c7f094a0ae445090d7218e42a493888dc8127024c029409fa79625c4a09890921ad024e2768c7e80a704e454e40158282027c09c80932176005464f843f1a49005604f800b00a604e400a80932176073c27880bd0172047c09890c70eb64f2c64f411f857e0ae462b40b98016073c27880bd027242ec09a817901721eb486381310572327a04fc1391576024e0a0809308ce0054029800b01b6038c25c809f0d92047c0ef819907ae1544107824702e20fd413f819c848f230445a8bf2841f080407182468333002c071819883bf047c00a80530126027c25c86c908ce002c071827b0af206642a890268333129426087af0402091ca328c0a823f047c04940c7981625cc5fe409f88ce129426087af21a2002c0e786af09e202f46bf90f11809024e0a0809308ce002c02981390972027c36480c715720f5c26287af0f72440c37282af14ca25cc53140c7827209ec2bc87b5204d027e04980150272027c3198a8d10f229f204fc4b90d92119c09c917f1956027c1eb8924813f212c5644093802a002c02981390d5e29ac00a814100a604e43198a8d109621e46868ab480a705040298c9f0f4a014c00580150126116c230809f018e04e45428ac310f237ac4b984030c521d746c6849b2945031e09c8aca813f04e456588e91585024e04982b702722eba049c13914bd014e233809300a608ec063803b05da1ee4372809f027245f454a827f04ea28cc1058a7880a7024c23380e30272014c326811f1176302c46084fc823f119c0cc405388ce014c26283d7152a2394a908a7280a71ebc868805321e22992049c4670272024c08f823b030e00ec04f82ed0f621b84250846704fe34fc53c8a330cb2083a08fc09308ce047c0ef819911762fcc15e854e83331294202411f8272024c5468a6b19025482049c275002a04e4005811f012609ec477411f88ce129426087af21a243c445d809f8586153a049c09314ca097c42588e91521024e04983cf13ce5484534409388ce1314029c7b90dca0ff48be88ba802b050409c809f002a321c3d28aa4802b027c668809f002a050404f8cd3013e014c2518093178e32144588ce68127027c88b809319b6061c2cc88f5023e3002049c09f0272024a04fc1410332)))) (q (q (ReplayFast.packedGroup 6 0x8fc04780eb01ce1d440e5859d0f9e1b2c3dd874103160cb423b843300bd05de00f8015143d04fe00f801504be064425088af1a15024600f8015012227f207dc01f1941031e09d803a8123007c00a93fd192a0f7c095403b802a00ec52a803b0016298404882c519b62aea053c2c5094245f49c491830eba196c32f843111e64ec42e1810c813b22bc5574091846e00ee04e84a5007617940058a61014e03ec45d813f058e25bc04880c721a2250c6d184c3079a2f342208bc0827f22ec00f884b17e103ee053800b14c2027425282c31b2e06ec062871d0e42204c07d921f0d3e197c32d85c3219210c43a9810da1a21cfc09586930d2a21340c340fb9b2e431c3d68da3003e1ba4ab283cd01f6215466940fb8376007c68540a78016298405388bb10962732053c0a701f502462528090818f12943d687af10160a7c0a890d10d3e1a742ac86930cbe196c2be86390b91029e0058a61058612fa04ec09d014e002c16380c714c1029e00f80a6813b0274864813f2192365c38e873f02ee002c0868a60830f023c28086ea82ef007c7de8b81000a34c209fc4550415027604e88bb2ade271a04eca15027e002c1638a612b32027422a87ad0f5e4f347db950b2242044c32f865b040a032c3c2413f803e39ac4e7823b030e0b0c09f40c799b6031a086cd97018a431c90f87ad0ca6566468940c7917604345ef403b818e00ec55c410f858a128c261914f1ba61ebc2e285c30cb61cfc8688d8d02561a4c1ff808f0c72164201dc20b094200ec0cf817707ba12e426187af0e7e4344095808d0d26496c34a403b841605dc063810f0076257411bc01f1579043e0bb80c7021e257445d80cb14ad043e25083dd003e2b140878a76833f007c0bb80c70a3225744388a5282ef082c00f9539018e26444c08995247e204c3c4880f21a21a9c4c59599131e25541e683d708822622063c0c70076061c0bb819f018e00ec1618187047610120cfc0c700760f2401d82c3030e067c66d827d007a07744fd884707f9067e01d82c3030e08ec00f813f833e28ba063c23717ae082c09f82f3046e031c1c983dd058e22ec25284c31ba643f48a787ad0f5e030405f85bb218e53fc21e877f07121cfc094884d0db50bce11b801f018e04fc5f782f317c2007c5f783dd094a130c3d7873f2b62163424d84b9079d0bce45d83dd094a13342614237827e365c390881305e64df4062921f29021c7406386e907b211842e185c501b6002c530865b079a434411b8441182d08de86882c307261a4c34a884d046d11866cb9481218e1eb40058a612b323442179c2f3003e349a179c3c9027f271410580fb14360b0c252923f0b82139c40791e1109a04fa07dc01f143d031e06382f301f610fe4388bc881f7129400f8bcf01f62fba179c25f003e365c0dd80c50e3a1c848688813079206443748d09184224b490f937d01b6196c32f85c30d261a5411bc6391aaa1f72063c4a5018e272cae089c2827f08dc08b8860818f097c50b82c3018e007c4258cdb13c5031e00f8a2f145a1a9c508401f803e031c09f803d055e005400282f318820222148d29d130d04fe21f80c7002a30bc3fb800a803f007c25c829105b2118401e82af039e00540028275027d10162028990827f0bcc0918ee10d92010405d87c5027d118600a800b087e031c53084a1062e17d221fc0c7003e3012202c19f14590ff6252889085230054063808905210fd61ee85f4879f3634095848b17090eb612f8191094227ec4578c92818732a4005951d14c21cfc06142f99b32312a179c0150523007c8b5425f800a002a063c015001600140c8884b0942097c06382f3137e17d2063c0c704be005400580050322032c4258d1300160054002819110965374107c4a11b46130c5848cd0818f097c1488015001600140c880cb1096289406381d7096e09243d791750e7e434415a812b0d2a1a4c107808d0b1a18a487683a329f109262508248818f032c42580c68523097c00a800b000a064442584a103ba0a4417982bd115e2f3215ec2b71a8a0af2179c00b000a06444258a1c8523097c00a800b000a064442581dd07260a445ec82bd89420adc8be8d610eb61d743b1934f26a645e48c1873f0c7218bca1f812b02a20424082823f011e03ac07386e7039616743e787410f761b2c3bf832d031610cc36a42918196212c25089cd144a0adc132d175049313042618b090491031e51295b5018e0f342a2425f803e005400580050322212c64f425ba68a0bac0578722842b1b248bf401f802a007a0f2cdc10985007e09d801e82b31284ab289790985007e00f800b14c212840f28b2b04bd007e005815914c208540f2825b0942001413c801f07ba097e12f84c2803f1174148824913de158c00f425f8f5e0564ad7800a842b002c156815914c2128410a425b80162984240800b048f298411cc4a1044b0ab410ac9390981083e42589ee8417298400541598276002c0ac820b002a00140c884a11176212c0f28a5f17da0f7426187ad218e4b1413c8baa841700544e24177894222bc1e486e921920f3422e820902ee215468341598016083c00a8005032212840ac83dd27ae130c2c687af0e7e43440958693011a18a410a83c914d609c43968abb079228d41058a7c842b0f244258aba82b3005400281910942083c45781e5042a) (ReplayFast.packedGroup 6 0x6fe337844c837719ac6ed419f8a1a48d20c5c68d0d1e00da084cd2f1411041628981be8193001458b40a3821e01e203ed3cb216a4d4c9a7875b0eba18bc31c858f0b2a1d140a8873f02520414084823f0ea201f405186f70d961b343dd80c90b7e08320c3c00516e506060028d1e82f303ecab78177800a343a0bac457103905ae002956f19a905660028cf082a700145ea413f800a2df4a90410f800a043c0a18d20821f236c0a180fb800a30aa076c2b9279624f44b840db800a3482066cdd925d5032e319863114d9031e15c82e50eba434408e40c387664c0a053ce9701da029c7ef8363208d029e1b79494813b001420a839919f1024e0028ccc812318c43198af0811f001450c4089800a43a203cc005193501d6002893080c312a486e405f800a2ada02dc00518a632cc12e8a9280a7001402d403d800a31b201dc34900e9007e8a58178802f0014a5340158952369a005cd23000b00ec002803d055e073c00a800b02460b5c770801724ce34140a99111043a0184a2080d30b1a51ac0e782af113225a40fa4017800a00f402f84a103ba08ec00b801f057616640298d610c79014e00f80170576017c7088005002a09d44f5401f802e001402f827d003e014c160866119b6374c1ee8cb680a7001413e80cc803f001400a827500be09f44f282c119b627ea00bc05f0942007c00b805300f20ad48c18d6108ba352203cc01f000a00f401d801700a609d402f84a1055e031c63e4053800a005413a805f0942007c4f882b5230611745174017800a09f407d400b800a005445f4005802a001400b803b0016017c250805300f204ec061816b08ba30dc4c181fd013901e6029800b055a023c0614053800a036c02f808900a6179400b810f014d014e00b808913a616644f040058126024400b803b0016017c00282ad0942032c09d80c3220605ac13b87af00a601e2065c05f0942024c01d800b055a005c00f89e3188a031e88183dd2a65024e00b80db00be031c06580931816043e2cc863c8127031c065887100be12840058091002e00ec1ee8b9b27ae130c601858d0b261eb43d787b310161cfc868877d21d604ac3498093011a18a4876929729f23004180831b08b60dd42968aef11b22992065c0c700be1284048801713a6277ca8095c1079a0f5c4eb885513a9031e02f84a10122005c01d801f0972278c6228c0f115e0f749eb886d1ac23094261858d14ee0ad43d78bff0e7e4344876812b0d260234314828b29f212141d14091802e00ec04484a3019602444ed8c35018e0dfc1ee81e5166d032e06580c30015032e0448017062e032c6f08b9b1809032e04480172a02274a063c9db180e2e6c61a40a7802e3012049cbf313a22e6c5fe409188aa017a044c01f1862005e00a801680a7126c02f84a102e9005e02980890076002c02f8005055a128422e845b011e005c048816b2206203c3d790eb0492130c1e683dd10aa009c18f8aa318be16a405340918076002c156808f00be1174250816b012204ec04e409180be04ec0eb40178112017c22a800b007605ac09d8016811f017c22e845b0942002c002803b003e34c4675809110aa440c1e6953280a7023c044800b00be001422e845b00a6024c06580c7041e1ebc3dc873f0dca06040c48c82818f031c02f40cb80be117425083ad0576084c8ba86250985024e00f8ceb22560242029c08900be1174250800b000a023c02983930196043c09f8cb70412024c15d83cd22ed04fe02f84a101122e6c1ee8c83098644b40c0410f80be12840658053018f031c12440cb803e32ec6a483f5145d014e250815900a6338c048c01f027e28ba047c0890626017a044c015011e022400580c300be35e43d6880b012243ac3d7873f21a200ec25c86932b0618a44f2810f05f1024600580c300be35e43d7873f0f721b9486884a1007612e4349862901963664048810fa4ae120c20381468123007c048897318d1032e00f871113f9030e123803a8113022406184a3107a030c04780cb10e2017c6bc87af0e7e04ac04687b90dca434401d800b039e43b425182d10ab2212c349858d075a18a431c94f90a5a0c6c24382eb2a862f4a065c05f1af2031e671884b13f5030e02f8d790f721b9400f80c305ce32ea061c84b00bd023e04784a30982031c67180c2818f00ec00584a30449030e04784a309821ebc86890f10185029e09182d1039e0ab489182ab015e02a411982eb1b0a00a2047c01f00be02246bc94dd1e21022601d800b0472017a029c053192500ee01d805f80160054530403b807604ec0478089002a128402f80c70576029c06591750986368c1e688551781032e250805f22ea130c17683cd1171029e02f843f014d031e02f8bb2814f017c4e2408f80be007c5ed40898076017c04480cb17a1017e063808f00be038c01d808900162984087917d0ec61e244a180a6821f038c0058a6111f621c40658c89192e126c08783cd073d023e047803b0112017c16284a30016005453081770196099450a4177802a0b142518b2d1411023e00a89f680bf00ec09d80150016298406d805f0076022407d82b7057a00540058a61094208ec00f8e6b22ea18da02fc03b0112007c00a825f0322036c25080c701220adc0bb917d103635843ad875d0dca4d3c9a9918307a61cfc3178639126a50fc0958109020a)) (q (ReplayFast.packedGroup 6 0x16f42dd812b02521a54349809501fa164c2aa46378b1e27fa30cc093027a2a722ecc13d1311166609e80928b1f050c04944bf8b1e427c25f90a28b1f163c33e86832139163e850867f212d12fe340909a88cf20a47e9445599be135c66b420f9b322a6c6cc813d041d0f7e15d82e30eb612ac4b8875d0e7e504ca9088dc81ff0c8419380ff1e710bce23d958e84ab12b412a424d849a3dcc4c542cf9c8210ec71842ada2320e1a0bac0fb02ea05da11fcbc5178108ae54e822b199d04060808e98845721ec5b041cd90f6003208bc14303ba2a740c8800d89520ae458f8d8905ca50fc9a793530eb61d742c790c702a21cfc097812b022e044c03d8035001a216c36b86d3002a07343a486e70ea6186411f822a84d70c94ae1832284bf27944fc8de313a5097616c93708467436428d8107083e0e2c192419d85de06720d1c2ad2a824a8c2868598833b12d401c80e304f204ec02981a308ce0674167826b0502066406e81d1090a097c123948905e609743e087e70322047c28790ac833b038c0d1846704f204ec22a805304f204ec1e9837f048e08cc14084ab112a0f7c350870f1b3204ac0ce848088cf09e409d846704d6115422d41a381c609e409d84bf08aa116c2ec81ab03451766071813b04f212fc22a828104ed068e13c820100a617640d1931b167117660c28279097e038c09d84550402525c1e944bf8402038c13c813b059e0a040cc80dd291200f425f8f2a896b050404744a588aa023c25a813b00a6118c22e84a52a4112d60478053096a18cc07d44b5896a21e403c44b582761152239c4b5240243dca6d445580be00f4047805308aa1ff440593510015115687880fa82e7169c0b98641264d0eb6a8e91050d2d0e8e06480fb02ba061a18fc0632525031e063814503c5031e0f180c7027a37ea063c0c71bd105c661686330c7634da055c14301561a2c16c94531e9205c43578817030209f4143c07900be158c0ac42058cd208d4900820484bf119c12385d903a10876327844f002d06660ab805e8307038c0cc404185b6073c02085d303060862108c1cf01ea03dc40c8e43042d07b6146821c83330264239831e82af03140a940d185b20f847564075827601e402086670c9e0664068807500a60a1c0c8820d06fe1a1c85b839f07920b9c8768c4102ae1d74175873f0d5636640f68045042253e41d6420d91b6036a0ccc0d501a20a1c169819101a2010412f864f0d0e115487682eb033209d41d141998d0e115431990f11b16200c22f86e1041a066434245c980a617522dfc0531b32549c1c44599a95e252a198c5990b7e0cc42e48ea28c5f4ab47d54625a04217a4811461f88363984a5b409181222c8431d8af28c2f45bc8f845f585a2185a239c097014211ca283c1dd012e141a2edc347280d159e298926a858b3b342f38ece8473159c5764225844a09241628238844b0aec15b82248987105426145d9848a10ca2eac38908ba10fc12283ce82d71b0c0f1907102d511866cc84608b9f1794260c6c5098255a21f3c3e703e511d61579353269e18a423a45cd8aea3f2c2bc45c38b56170a0d7c1af1c9a3cb40d68f28835f173472381af1c8917360d98e7a8b9316fc1aa8eb68b8b257c4b645c3861e476a2e0cfa71faa464c73a45bf8b320cc41b583531d490cc61b7836d173d09be137833126611666750905706e20d6c82c45898b1233ca2cac2d52115164614687268b174c04128458999ee17045e4456390724f2a2afc8a7282515666e383dc8173128c12482c307ad029605c80a5177d0a96152890c8a9f135c3ae454589521f42296d2e1102d0bee17d95971d090bee17d836706b63f9a28cc8eb0a323fec1b88ffc8a330d6c1ae90168a2b45c490886ba89fb1364a6b40cb819637ea273caef2ade2bf226fc3e90c2113566e28d6a899b4f6c6a542f9a39e0602155c053011d082e917870d278d07de17c82bd055617bc145416b82d6082a081c40b2702040c14781f6898f050403c44c587ea4b1422e4167882e059c3b7846a89870d943b3911f08d10016002943089830014ab344bf800a28c20f1c00503c512f60028874897700143ba4039800a00e20bdc00502f512e6002874e83e700140f944a5800a5572251c00516f91286002876a891b001489c4487800a2cba242c00514b512060028d0288e700145064469800a11a2235c00508d511be002846e88e30014238446d800a34aa233c0051751118e0028bfa88c30014632445d800a314a22dc00518f111560028a2088830014639443f800a3292219c00517b910c60028d32880f00145c14405800a345a1ffc005158d0ff60028cfa87eb001465643df800a34f21eec00515010f660028a7087af001454943d3800a2b3a1e7c00519650f260028b3a875b001460f43a3800a27721cfc00518650e260028c0886ff001461f4375800a2d2a196c00514950c7e0028b68862f00145ac4313800a2e2217cc00516450bce0028aea85db001457042bd800a28e2155c00515e90a2e0028afe84ef00145934265800a251212fc005145509260028bb8848f00145f44239800a32d211bc00515a108ce0028d46844b00145f54213800a2e2a107c005198508360028a028417001460a420989ae203c892864f0f0108162db8b9683fb169c88641e5857642d20ebc6b722fd072e22592890899) (q (ReplayFast.packedGroup 6 0x1bd41fd80e3279e00bc7ac430b86563ea4180838106160fbc1c18fb3086e0fee227819087070cac180838307020c2c1f6803300a23ea428181ab121600ec7d886f10f3a0fec2a0c469082236821fdc3fb1f51140e195830107063ea494a8fb1082647f43b6879d0a810c2e1958301070600cc0288fa906161da43b68771231e1e7437a826d00763ecc0d5853b0a0645a47d884130a830fec234450386560c041c18fa9231e0e0402885fb1f5e14bc19983fb88723dd2185c32b06020e0c7d491fd1f620e0418581ab06ea143c7d48575252a13947d9843704da1ddc196c79d08d21044321430b9f5247f47d8832b06020e0c1c0803300a200ec376918f04da3ecc185832d07260c241838503082249947d6430b9f5215c42fd860104ee3ebc7d6852f0a060ccc22c830a865b0fec0a0832c885b1fec1a441078b02041a203c02304b210b21cbc00f064d0dd63028fb4865b1b247da4047808e00a2178c6c3129d0a9e0e08302821728442cd89ba810305a423a406189520ae492682a700c2100422c87fd100e042c22190c702a242c495d813102560204178839725a50c5e18b86950b2e061a18bc8090dca45f403c42ed862e0dd420385ef06590af608b875c85170bb4145887b0579148608c945922f9146619890748a0f144490c44e99c86451a083c541020d12f631490d301210b264ce82c9135111ee24b888e845f08bc9078282875f12b41d7933a88db119422f846c86930d242ae4469869211a2237c34908dd0c2e1a4830a860f0d24183430986920c22238c34908e10cce1a48332865f0d24197436786921582049c36701250da61b4809286cb0d94049406d80da024a232c46501250f6e1ed809286c70d8c049436186c2024a1b6c36d0125117e22f809288af115c049435d86ba024a1adc35b01250d661ac809286af0d5c049435586aa024a1a9c35301250d461a88092869b0d34049434b8696024a1b8c37101250dbe1b7809286d70dac04944738aae024a198c55101250a9e22c833083cb34b40f24175a2aa05d2152c2a70549115625981be883b4e342e2405580aa159a0cfc5f3033d041629f810483d313ac0f442f5801e0bd2205d57b014d0ebe24b84ad0f02100c8698547084a455c007823285f7024c17d83470a310d7e1af8092807300e4047426784ce10e421b8f84870b3df4133843b2009031651a80c515d10cc620e86310f1e200c34942a98c160aa450d42b5915219a49cd861c8553472415a8624837b06f415442f7833a051a16bce831d0e17ac74542c181c646da15ad1c90bd617b481442219e6e3a1c074900a843b152c032887683cb141c5b641d181e22872070c5cd014d0086010801b01c1029e0538387012506ee130915925ee065e1d3915e82eb44fc92e821680eb0ad415b846300ea074200bc01f142d002e09d8139011e014c005809307ca05ac00b817511560a0a00bc139011e19dc36180171e3e42440758ed282d702340b5858d28d105be2d2816f029105ae046800b01260f9409c816b027604f4155819726660a0a0cbc473097a07942ea416b82d6002c04983e50bca080489f81750cee065c2588c3b002e0de4816813b0d863b4c7f290a109f216c20cbc16b227e002c04983e505ae065c949911105ea04e416b80b123ae08820cbc01b001e21fa0bac4b705ee234a0b5c13902d604f409d808f00a60a0a0b7c18b18f505ae005809307ca22aa005c13d0015035658181488017002c06a8349024605ac34584b72a8a234c160828302ea06ec33288f122ae052499d847b0916102c96385b709d20bac11c831d02de14820bac16b096e5514160828311a61a2c09c800b01aa0d241a081910f8a53b40cb82390c42087424d8174843b12740bac1e302e9065e16b812306622c141d383af09d237e40cb8e2482d704ec0b5834900160b5c5d380d500124c3c09c808f0d8618242c6941d030d05ae1a4813b0d860b0410e816b20e63b4c1ad909c82d719dc2bd91d5113a05aa160c1390555040e2d481f9015e040c014400b827a04e4a398191011e205c029800b007a036c07d82c12a610c0e1c2833101250a265828092847f0c0c049411789361cfc8688d8d02561a5424582888127024c08b8c7e81270514049420f8806496208bc0930286024c09e8cd1022e0adc172875d153a083c0c8823f2826332211fc4d70125083e08b820f095200544158956822f045c5e0420f841e024c11f883f199d08fe11f858f022e270466882b70126504c8be8a010eba135c0c884190bb108fe08b823f19791066172875b02a2236c3ae873f218e151458f422b8d6e12bc86041178126083c4448619025a045c0ee822a845b153c9e5411796c21864049820f111218dc0718599057208b40c8841927961d6c86392c519a2045ca908c1688330ae496b92c504ea316a116c09327961d7426b8cd10eba43449268cc8841f334c31b8419041e316c668858f0576024c41b93532826129c314819121a63322107c6370b1e0aec04984550aaa0abc1168cd103121d6c3ae880b0e7e43449a0812b0d2a1a4c0c8808d0b1a18a41ef84d704a2083c97b8dde8aab164c60844df8b52137a22accd10aaa0aec04982e72826200422a875c8b270aeca908cd08aab16642c789ff153a0aec172875d21a21cfc3ad81511016431c25592eb025e44949be80c1017e) (ReplayFast.packedGroup 6 0x6ac0e081a700aa02ec1ad8093200a03fc7e38fe70a1e14d4979893f200e3bbc800860525e2138c2998fff074214140b1857d03de1c9432887ba8177069c2328e711d023a3c40f867f1cfe3a44746851125e624fc30292f11c663a2c27180bb0a663a2205dc53700ba052c28281630afa1c942ef87790ca2063a02ac1a70002052c29d885103b239c47408e8900ba14dc1a685051cfe1444979893f23ba38cc74585e50c0a07840b1857d0e4a1ca42ef87790fa601540c6818f0c264914724820104a619d41c980bb1f420c920ecc53b06b6024c7f391dd0c0a401a0d3c1a71d060d6c7fc41a786a60db4740414d9d220db480a41079daa03e4047409d813a0db41ad8ff91aba401a04ece8106a6027207fd0030cfe4012028c05100ee03fc1b680931fd235747fb40ff9cfe0d7c04ece831aba3a42028c53d000206ac0e080511ce2027473f835f007e142c74192e11c9203fc2b984db0a1a143c7448e8d0cfe3a3c748810701ca3a2a083c14b0a6201542be87330e7618b495c40ff8c0a3a4204ed22d0bca027491c8e8925ce39240598e8b0a0e3a42059c53100aa081c3ef409d813a48b429e845f068638cc2888e491daa03e403d808f142e1cd474585070be60bfc07f409da45a4bcc970893f0c0238cc7248e8b1d12058c2f0805480a307040d5836d0126014404e8fc51f921814916409d83560704028809306da00040a5809d01663fa2072c6a30f5102ce29e860525e23fcc33f8ff50ae614347f784dd25c2070423280b31e5e06ac13f827b237a3fc410d853100aa081c2be873b0c5a2e52059c53d0c0a15cc26e92f1050209ec33c88d10d9102760008031029648b428885070c0a17fc807900d0a6215f428292e71e660154399872f034e0594309862b04761914808405181260db40008ff7202a3f4c91692f325c224fc3008efd1e8200ce02586ef0dda1cbc2ef816300aa40a2000cfa91cce00041b8836d06b6024c7d58fa71f4a3e8c29e837523b900060008e67009a3dd2000ce6701663eac000832f1f450006180809d029a03940838fb501663eac0008e6700a200cc7d2819106f64e6c6c783c105de36a204ec14d1f5203940838fb30cfe3ec47da80b31f56399c0288fa506f20dec7d18fa703b20ce4019808f01d603a417c8ee51e4e17fc8d98fad2abe02747ac403381663eac73380511f4a0de47d180331f52039400080e3279e1bc43ce83071eb1076673380511f4a14f4072800107fa0e647d692770bfe09fc98a414d81ca3ea40838fb301663eac0008e67029a104423487990f3e463c37a826d1f4a0de47d18033279e1e040718190829b02cc7d58fa901ca041c7d9867f1f62143c1858fa506f23e8c7ba8fa901ca3ecc33f8fb11f6a00046ce8f59060e133c26581430f360644382939b24aa187422841079cce0cac08380b31f5603940008e671f520de47d18033121600ec7d886f10f3a1502083c1ab1cce0cac0598fab01ca00047338fa906f23e8c0838fb123fa104c08cc76d0f3a11a2083c0b31f560de40838da10a1e14ec4998497275e485a083c0b31f56143c73383791f4600cc07280011f5244d420884690f3e1bd49e780e3055622ca059c0e51f5215343408fb3020e02cc7d480e5020e000408c83771f46130c7ac41199f5203943418fb10d023ecc30d854d0002399c053851b1eb200bc01d832d0de1041e1958e6681cb399c7ba804d1f520c2c7d28f59005e03f4083837106da024c7d58fa71f464bcc97085111dca3c9c03d80e50232486c0d581c121ce05347cc41199cce3ea408383711f56024c7d1836d1f4e4bcc772830b1f4a4b8479380e51eb23dd47d99287023206ac0e0820b04b23e6208cce671f52041c1b88fab06da3e9c6ae8fb4820f3dd47ac8e67005e0c2c7d2804d1f52041c29e837906f63e8c7d3841508e204643cf83990dea3eb401d81ab24ee3ed2083ce671eb200bc1858fa51eea01347d48fab09423e8c1bb8fa703b24a1c059803b0de21bcc3ce87cb08e20d9c20b85ed0c5e3ec40838fac83b3399c7ac802f06163e947ba804d1f5211bc3cc879f0e121bd49e381d9007502ce0d580b283b3094c0d581d8865f0de4195c0511f490c2e0288e66860f1054234411988e2447c1834059895a457a000c0011f52117c21780590616399a02cd2871ee900067d4845f1f561a047d98059085e3ea47338fab00a23dd47d2854700021a0c22c8fb123d649bc12982751f32474c6d687311f45000673380511f4a10bc000913f0389000673380511f4a3eac00080b3a25e4d0a000cfa91eea10d40288fa506e204641348f99016600047d183771f4d046657b8119027a28f2000c25304f204f46d68b01147a1ce4379800104ef03a486740599f523dd421c8fa50a8e3eac21782770d063ed47d8928f23d649bc7d7825304ea3e642928a3b00b24d0c7d6818f09f2179c2ef87c7069109de7d48f7508723e94217913f038a4d0c13b430b9eea01447d283791f4614f47d48f59082a0c2c7d891fd0eda1c1c3ce92550c6611c2185d1eb04ea22ca028cfa906b63ea47ba843900a10a9e17983b480a33ed4028830b1f460e0c1538fb11f520cac20b8f5886573ea42348799231e0cba153c32b1f52146c89a841108d21e648c783330a5214bc29b8fab1f5e3e641be82a726210e0e028832b1f523ecc21b826d0ef6))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c2ea813f156613b4218413f827e378c22d430787120dfc1cf84a3282504e609d813900670aac0ae808f03c6172443c803285f310fc1e7845d1b8e0fd20c6c18d00624862179c539249615ca174c68b096e1252133c26707090b4e24c928085830b0482142819da2024c82a409d813a0a0215fc29d28263854559409d813a0d6c049903a85033afc67e835120d109b629a840681770afc81e8e9506b640e2018c5110ade00c405d826d201100c6289856f006215b480f84d105021b22166c7d926610b06758809320f50afe74183511ff10a3e13f810e850b519c926426d8ade14441e6818284b70d7c1b18eb8835313640d4801922ad01ce05380730789094e702836f1c2501ce899858300e5090e26880a6847f3ae41ab906283ab19640ea4135826a346a020cb1d162a01049c4423da29a4cc491890f8847308fc2008442845348c499886b4841b469c025420b841641241b8904e84170da404990928407516467741ef86c60db482441eba0ee42041ac905a83b317041ce8ee71dd606b472041d588e60b320d4c4db06320e420cbc197209a41fc1b18ebe832f065c822836d1d3d065e1af80931d69063e4789552831b17e42bc418381763fac80483631d0905ae2bc81658976409a0aec27502b700b407d414b80760f4a08dc33108be1a22081c5b303e640ba07fc139011d026e4ba82d2809f3fdc80383511d2100fe18184d100ba00fc1ad835d212d00fe754906d06e241a201dc2b927964d3c3ae858d0e7e04ac04681e1078a35440004035800e0fda016c20d00f1002e0ae8000800f002c1f6819d07e2023c1f280070556060c05b80351df6078c42c802c806b0fb41f882ab000e4c64016c3a30001002e1f683e502b20fc41f680790f86023a003c3ed07e20aac00383f107da023c1f28281005a002c03c402d800e0f941f683f1011e060c05b82810ae206ac2f282011dea3bf42fe86030d863be477b869901fd002e005809b02b1002e18983c9191e121a003c3ed033a0fc41f682ab02060fc41f6808f07ca046c05e827b007e002c0f581a9058207f46a7857103560fc41f6808f0bca001c2fe8e91205e409c7e984f9009d001e1e693e323aa052c0038fcd202e3bd47c19025005a1dcc0f18ffd06ee10a2003c00709f613e48154007809e3f3c7ad8ee90a4a00d400383490ff600ea027c52b085a013a0a5c6e31d1a0f3c3198388809f013c01d802f005a3b6a005c3f107da002c047411b84f60fb41f88103102e00fa081c3f107da051a07fc52509f2171c3eb834881fb107c88340d3892e2dec86940b39c760dac71e409d9d3e0d34754407f9d8e0d9474f407594b20a348a3405d9d7e3b1c1ac8ea880b73c0478683651e15015685e85cb12bd014602d8388809307540e780b08083147458d400b827609ec2f280e3007e12dca3688d300820f3c2df848d001605ac0fe894c8083073c07182ab007e13c4020846300ea25cc43c92e3269e1d7431481e302b21634881828f04b5010607182ab027600fc02481cf09e2034c9a3863300824d4c87882851006201c3a590b1048611840ad81030015012622d804106fd00fe25280da8067118cab7844080630154abd842f00aa0274970805d0a7a0144000814b22ae003c02480b3280a00c473f8e491cbe00fc72b841501fa11ac3cd87990e0a1b3c384925500f601fc920811b047a04ac15f8716806314f48ab800f280a453421792e101263dec7e28031035a00cc2878ff3003a3d72019cfc5035a3cbc88785fb04363fc401982071dda091c1f483f31b5d00c60188fef1ef63f147fa8505035a096429a80230e661cdc39787a302ca1eac331823b1fe6184c287864881670144059805100aa017404e818f0a7a455c0078019229a0004ad4818d0a224bcc2d7922d09ea07e43028f3901fe1354189418d812600c4208842f1fde36e46db8fc50a0a06340d6846b0f361cbc0b1918b23ea3bb20c7c53d22ae003c00d914d25c2352c6a680b32b5203fc0c6818f2aa614b409b887f25b6380c17488d105e2091a0c7d2e11a9a352c29e9157003245340c787d9092e036a0c7ce711c9245b41c88e8b0436136c10381d1221e0fcc123418d8806562c8af91f10a1e186c1c58239221d03fe0cb85ae81671e0406d409d80ba015405d809d06da3a240a685110a7a15cc2bb85070bca06ac0e08e8b1ce202cc1a18e48813b0154abd800100ba40342828e830176144402a853d00a2052c04e88ed03f23bc40a685070ae615dc189900f0d7a1adc0d581c10afa2d745c881631f920aec392804f0a6207bc17085df0f7608a43ad818d0cba080a04ec42f1b7e02ec28884f500860ef48ad8327064a233c7e4841107561f647bf901308d6008c39d879e80bb015429e858d0a1a01ac27a805d0ae617fcabd80bb2472027205dc0bb06da0d7c73f40bb9d06024c7f4409d813a0d0c083409d85fe0bcc25683bb265d0176286853d0c0215ca02ac1a700aa0d6c1a68e7f0a22027402a835b034e0d3473f92f300a2000474481f906b60d3473f92f31c660784288893f1d1614bc05d910f0ae615e4747853f035610dc738816300ba0cd439240bb86264bcc05d8e3280ab069c02a8e8081770fa41f990aa80ab024c7f3851100a2015404ec6010ae6138c299405581263f9c97981f90742401c268831280a300040a58051013a) (ReplayFast.packedGroup 6 0x3eca8b80da82b70674029815a80a301441fa41e39e7a03a480841db80c6449a0b5cf2101d23d7a09dc0e91e4e3cdc79e8f211e4606cc00e409195663f0c09540398072024413c86c0812304ec01c827511d219bc31a827b1c42492c3ff85b709a2038438f9343012240cc812901b0d022c6a09dc13b02d609d447482150b6e078c183416b8d7e00e68bf80390282050c2604039807205148bf80df007204f406e8025095a23147a0903110fa0bf40528589112606dc6c44157a03e3fdc0498e90828f0dc41b58e8282733a1c805836d202d02760ab82c0804b051c012809d02d604e420188e90422076c09c4211805a1afa0b5c09d09a2009204ec09d028605aa0b9c27b0af105ae012809d005a09ec0b5409d813a051c201802502e6076e92b83f6813b051c04e82ab03c640d204ec211027a00940a3827504f6089c04e8225007e571c0ed928522ae217c3df8671012243e425f81d11ea9027636c844f013a144490d422784d251f2108c00f004a051c13a827b03b6089c2bc953d07d218046d781f9013a08448a6861f0979089e00781db044b01fc1118cfd06d2425a111c3710126414203fc07f1d7d0846140909a83b7571ca02803f229a217c048909b1da20dc484f4025804a05360a6901e827309e409c86c903b61b0a012c025089e0c0c13d921b03f714440c1418f86da0d4c1af8e9282cb00747d341079a76032c3188e14804b09e40ae914d020e09d413d8165014e1c7c13c8147027a050c3c0818f0d82019c11180251cda170469d83db02e100962738091004a28da0e9c2b900fa26620c7c7810e3e453435b818f09b2150c19387bf008643e40e98e6d1daa268a0c7c781229a0d0c8ab800f064e4d5c26d860b0bea178a0b2c27b00ee060a083d14d0ce2111c222834322ae05940bf80a70cde009c0838143031e48dc6d7418f8cde063c08381450286029c3278ed504f609d40eb871f2685075e164897c83a737a469d8091128e01a40d74165888a19c48ab83430cde0594083c1070d8605040ce952c834315e4018910e82cb133c0a38427001e50140c1415786da0d7c74e414782ca009c0a384ad09a2055c3c08275267619a43389157001e44740ccc0a7046605fe0bf81991c120dc46a9419986da0dac6ad417f84a6355a0a3c165028e055c47481410d85051e09d8279028d05960bf813b04f2051c13d827502fe45fc30b916f02ca00b4307819908a625ac181928509ba08d4168914d04dd066688e82570c2105fe0ab8173880612b4900849704ea12720abc2750b6d054e7c4843b20e504c64d38653135103de051857900620b6488782f30d59028e1d280310af1015604c809716c900d6016805511120aac003823b006a126c2e9812d028e1ae43c9891709061272034c2bf01e10156051802d01ee064403480f507d2054c02a80151791015603483e9014603d401680f70322054c15c84a9095e1adc0ab80991b321c3c38c90c710124b140988ba300aa257c5ec95c52a4249345c981731c29055e1e68daa82a72ecc644944f25b21c7207bc0f5014604b403483e9079a03dc14e86fd191103de15c92e3057233d416f875d21a2493426b8cec81eb00b403484af07d21adc07a805503ae257c7ab81910c9e282407b802d000e287422f8d8b047227640b98a1481ef00b403a95c481eb028c01689c500d200b416189f713d603d40c884a90a4103d650e9413045a2852051c14500d101d605089b480d300b409682f7005a0f340478157215e061a016c3f307d60564a0083f3005a061a019c18728020562016c00707d603dc01981f922b200b48a680a30512001c29f85130aed00ce07a8007005a028c1f983eb0bee180c2d385a100ea00cc9af8069083a52242418479051a0a6437f8424805b08441f9815307e606740168078804300847d082270f9100b60bf83f3033a05741f9803d030a067413282b705be03d403a875d1e5600cc7bb873f082200b4573417f81460fcc064417b839e2e9c10b4179897205ec1eb407587e6067405183eb01ee03d40bf819900ea01e406481790d860674112800705e252dc94c824682f3001c8a682751b26001c0d0931b001e0c94144407581ee05fc07a83eb000e08448a6800709d201d4300817882ff03dc1f980a30bee17f42fd817f055e364c96581fb060a074c06487a7083505fe00383eb01ee17dc0fc915901460cac8a692850a860844007817f0bc505e68ac828881470fcc0bc827f014506660bc83f3014505e61f9819c827704ec0ae4139855605e2019c0330476001c0ed808f02721ae415581e30b6e066480885d30c1a1634a5080eb1d1908ee0ed808f0476014c0f18b868067076c019423b8616076c0c8846d08ae10c20edc0ed000e0fac17d833504fa09d418580ed000e3f5c0ed40ed82820d2407681db827202e4185831881db0d2419a823b065a0c2c09c832f03b609fc17682f901da128ca09919d029612021a4c33504e2057219ac141061604e40ae810f08ba0f5c21f83f519c20e22199c15d05050cbe55983d30ab20ffa196c19d065a0c2c09c832f015602e418cc31905f10cbe08785d4865b06740ae432b8bf60a22123c4332826091a18cc31902ed0c2e0bb830b027201e40ae84a30633504c06d430b84fa04fc25985f10b6e078c09c83078282066604780dd03323cf209fc15d0272)) (q (ReplayFast.packedGroup 6 0x50404780db0d8205c4227853d245a01bc69a805101a201cca70833901e60acc0008069076e3c84791801d1e7905c60a093be81af029c1df851707520c0c2db8141011e036c360868b00de093c9ab817f25521f6406b94e1056601a40cf817107b63d0c7a283711c95093e18180a70a2e01bc04781410d160ea471a83bf03da0ce4188803700524fb42c2808b2552037210fc0fb02820a0c01288c3040a18d4951942f00dd083e3f492e283a7074c4be41ed98d653c201cc0510342304a016c1410a1200b4028817f014e4cbc09f820e805b142401680a70606145c19c818b0b5a160c01c81ed027e067418a93ed0fb107b62d982af0a2e16b42c294b2807300b405385170b5a161491a85b301f204f498a815d06521efc01c81ed296500e601680a7262a0574980830301f600e489e81c50505067e76c8f4701d63942016c5090b6603e407d813d0a1a108c0cf92a10b5a09ec13f81c3038213ac2c19315043e057401681f30cea034406e940f1ea500b60ae81ab01921b0406880dd005a1f6448082459daa3d4a016c0dd02ba5384159802d03a2228c638402d805a3074676824518c100b606e8f53076e0afc127802d0cfe3d1a127c3d5193a504c68842499336075a123d30529c1090e0a0841e847708ec121907906b24172121c36b06aa419211dd09520d60d4c84142399ff640241a58fea8007090c00142378fb6000a11ac2d3000501ce039800284675644001422d854e000a115c3b50005089e23d8002844b4a44001405980b2000a069c0d30005087610e8002842f0ebc0014215a266000a109d28d0005082686d800284072314001420189be000a0ffc22b000507de135800283e7095400141df8b86000a0eac5150005071e10480028373238400141a789ae000a0cec7810005066e65f80028327093c00141879112000a0c2c83f0005060617f800282ef07fc0014165ab8a000a0aed0d300050566ac380028297571c00141459e72000a0a1d1db000505062568002827f125c001413d8286000a087c6b7000504162578002820712c400140ff8d7a000a07dc145000503e609e800281ef0fa400140ed87c6000a06dc4d30005033626880028193133c00140b98996000a055c4c90005023e24c80028113327c2328c9680f301e47f583691d0901f600184d1044901e61b883651cfd017e12e800280a706ac0bc403f82720b5c1b78371201100f600184990a72489485385dc80770f0c001402d9f1a3d9c0b2908c8043086418f8216800b00fc001c053011e0504002818101fe000c01083d3079e21ec1894021800a014c04786c90042060407f8103204e154c198828b12ce0852001c15d01fe07740018079094600b4002818101fe014c1e9807d06fd00b6a9080fa800700143648003079e09fc010800503024dec064400381fe014c0478003015602e400286c90042060406d805f007a504c2f78177080a409c6c4827f097653ac0ac4021804214fc002818101fe014c047802d020a014401d8141032645a49508275011256241434089800a014c04786c9011240bc47f81f280a315e401885728077014c04781410042070400280530d920084016853f25ba15d47c385111d22401c7fb867304d240da016c053011e050401081c100a2000c010800500a6023c98d87eb007652ac2bc802d0d922eb41f3902e80a3000c0108053011e070498d80ab06650086028802102b9014600280210d9203fc06680b90006060402884b301f203b407b813f29d605646c4807881f3001401080cd030203fc18b8485049221ec243405180420144076803b807603fc17640ed800a0084364827f119215d429d846700790336010800301fe014c04780cd015603b401d82ec81db014c04780ab000a008436480ff030200cc13f8513296e0a2a066c00500421b240018051006600c4199405181fe014c047810f00a100ee002818101fe438c3fe90c7007613141eb403b800a060407f84a32b0100ce16c819a805b0014a6c402180a612d2002c00500a6131c047400585ba0574002827f00a6043c047400580a6023c002802d05ba000c06480ff094642d49a782e3011a16343ad95631c861d1401083d307ba54841ec80ab0e5612140e38185037203e2010c00500a6023c16e802d01fe128c9a7858d216a02347219563000603b401e80db0bde13b420280fb096602ac395802101f10016019800505ba014c047802d01fe0334076815d094600ec0a5840326a64d3c314858d258e2f94713414b80a6023c16e815d01fe067201dc0ff019a0b74029808f005a03b40ae84a3000a06ac9a9934f05c218a42c6875d11fe43440c3803b02960f7487883d91ab20ffc22f81d4833b0a3c0fb40cd800a069c16e8053011e00b407f8003046e084c13d803a800b0b7406681df01fe00140ce934e83bf014c047802d01da03fc00282bd05bd069e16e8699019b0574001c00301fe017a001c053011e000c016807927961d6c3ae90c70e7e077c0664179814e47a49a14115834e3a141ab8ffa82233a0c8048371034e55ec80540038302173c03c817901fe00f402f82011bb2060402980ff10f6080c9e5811502221d6c3ae90c702a21cfc00180cc82b7056c0e2421584fe0222108c00f24a105e607f8178835b3f140d68e7e833b061c2cd815882b744f418140ff81fe014e0ad818700a6) (q (ReplayFast.packedGroup 6 0x263207ec1eb0476179c07e905908723e2a0f9c5270ab6468401141ef9d0606cc80541c187160e3401b833d005106a60988a16832f0c3c0a1407b80f6024c0cb835706b641da03dc07b0126065c82d836d047d065e03d80931d4e3abc1a9823e812701ec04980cd20de0d6c84c4093819a3b3203dc05900f6096c757809320ed01ee06680591d9a024c84c4059832e408403d81c1032e06a46e5957b0012003ca028059074e034a03dc197209e14f40e0807b01ee014203dc1ef00f507060cb81a900f6372c0dd904f038207be0f79040838304f41fc860520a506ee47e814103ee004400791570e8e1364190841f02b906a67118ded0a2213d203dc1971d363b04288853d00f61b74192407b811e14f42888d5f1b9655ec004914d068605040078e791c9e0c9c02c83a707563abc06d8e3f01ce48ec03b807b1d9206ac39a41979b9615340d48e9b1abe04f475c836b1d5e065c7658e59040a07cc8a6902d1cf207042178141037624a44818e64840b146c43983250022003c47e87470485065e75c836b1d5e357c6e58197205a07ee0f985472662455c00781f683e7023c1d382cc832f3ae41b58eaf027a15346e5914d1cf207042178141037624a40cb8e648383064421d8e64832f19f40cb41a983820dbc1b8854d20ee06a43f991290fe63f6c99888fd1b063e4481683b31e9e008c1068f1483530dc41b790771c2e372c0a081bb1f7206cc0f9813f080612541d381a9203907ce471914d1fb610bc70b8dcb011e0e9c3ec902d1f220964011873723ca4f1c7b541f186820cfc26c839683831534105419f822a42141b88eb2822b0dac1b68ec482230454088419980b2360a0cbc61504d9063e7858f0306963c220bdcf07069a3c020bcd14d038905be81385e7206105b68a6817a82ab14e4028407f80fe088c84b8369209901e603c8fed202e024c74340d181a20554002415f9e060d8478940d1819a057c06880a682bf033400e957a82ab17fc284805081a30344108800881a3052447e80270806050409f817f092a06a4192800f01a105261a383210646136436e8302824f099c0c840bb8176063c11c41019fb242541038f4c81cb0504245847d2736161c22580e501b503f68e685eb0bd2424a06bc13d07f1035606a853d03f609fc2bb40d5828209d406a84d90a220e041168a9f021e014206ac0d5089e14ec13f857481ab0354087822c81ab09d40a0844f0a762a7a069c03f02ba100c115818100ae043c0a092010a8e4b6c13a91d281a304fc113817f002230a202bc403044a015c18a815d0a3604fc0a0822b066e0ce40c5819d0aca4fb420f838f09e6127204ec1a70eb9022e67a95191a49015e201822502ba022c0a0802700ae089c115817f0022003c3a3841e8117100c0a094eb02ba08940138057063648041158547033102165bb90b9193d01be047812721e501ae64489f707aa327202bc14100a206842244053a82a2612023c993075a50544c18275130900fe2018224806716dc6f4802c803b03ec09e8141003a00fc0f680330bfe14342b8819b040607cc116913500ee014c0aa80b7008e02dc7cb405383e6050410188a91232188c14182af04a207c47cb804787362822019c03f03da00740a080a70606145c19c818b00664ecc0a48b0f01a900ce01f81ed014e145c0c58303003a03e407d813d028200cc13f82750fd6011c05b89190b6a015c2c180fd02ba0ca43df805312d63b540878248808f05040aa82af081205c4118844d25b605742c54033814e145c01f81ed003a03e407d813d0282011c13d803302aa102422680d326260ca43df82448067029c28b8303028224642da806f04ae16140ae83290f7e021408780330d660acc03580691eaa09cc06340858562246405b81410cea113427782b31daa01ae50489b5233a097a023c03f03da029c28b818b003a03e407d813d02820a0c1028155006e095c05b82b10b0a057402b826306521efc76a8053134500fe00e80f901f604f4012803f02fe0c0c0538141008e04fc0ce840302ba11fc24e85470c7e1e3420f4047814e48e40bf830302824d5c97b932f22ba16a40c283a902de152c0e287bf1daa05e4124403f803a05042ff85f3030205142ed8196805b0b0404e8ebb06c6412a00ec0470072011c053813d003a009c016817f0a2e0c0c0a083bb081201bc01f8a1a808f04f40a0802d011e036c07c80fb03da011c05383030752145c1df831106720a8c0c58029024e0eec3ec8409006e01bc2c2808b01ba1084360404783da00740a0802d011e036c07d813d0b1a14340af81c10386062c13d827f00d6011c115844f153e1a944a6864b0b0a0402023c58d00d614340c594eb072648b419c8047223a34ec8088ff31d1a3f444468fb0808f023c0a084091c0e12541c68085008d00760a0802d011e036c07c80fb027a1634360868b02e2035c00e81ab1ade087c0688275014e0c0c12783a90a2e03f403792f70fb2091a06bc141005a023c119819d080645140ae93b929d6127413f854724920c6c0cc401d81f60504016808f01b61b040b8868b01f204f400e827f04ea03440538303049e0ea428b806f25ee05fc3ec8643048d0346286815e803b03ec0a0802d011e036c360817101f204f42c685b7043e09ec06b850d0382070c035801d0d4a253432582b1071616140b6401d8a1a) (ReplayFast.packedGroup 6 0x1cfc08482bb109a2004038812b139a023496581f91a76047c4f040878082010c07c88011325010e02080f90086043c517899500f713b425482b9013d010e020804305722874a098418808703e40088995020a061c0cd8981131e0adc70e404181f627da01fc12d12de55d44e988130e4209d4148403381f627dc00880f9030a001c0198995057228bc42a9413144d00ce4008a1c802304f401681910066010430080f7027a010c8ac92f3002201ec22f803e80f70044027c13d14390046019804101ee010c9288011027a03e400780d922b2180497981f9005a55eca43804f1bde3cc2027c35b00aa38ca01fc1f9007d010e020802d006655ec302804e808300b401980f7000a23f403e403586da04541b5843b1cc500ce07d802d01ba1fccabd80a700660d040dc833f246223f400786070b524d5c064819322de09fc42f8040806700b402180fb01ba55ec05380f9021e01ec043803501921fcc6c18fd700650326af291e8806704f40c881c5006500d6abd85a92462182a019c0330069021e0168043027a0374abd807b017203240c880ef02fe029c06585170752167c27080eb010e0db41b7901681d703ac09c836b1d0903be0168043027a0374abd807b017203240bf80a70322032c80485170752167c27080ef033d01ee09e819101a201ec0539159027a032c0fc89b50216117c80c40dd805a044206ac0d501ba3c1c1ad8e3881bb0db41a98e3681ab3c2c78483571c75031e20580ba818b063c0bd835306be3bfa02dc05b02be0dac1af8f04813b023c1e34043805a04440168043027a1d92021c02d008604f46d78340808716a401692312af6182a020c04115f500d60d481d6806704f40d78e6908be0742016c14101ba00940168033011e03dc0c2814501f203fc01380d325ee00d404e837300860eac0549405064e38d4002802900c601940bc857b027a03140d78e691cda067c141867f24ce0742062c13d0189027601a802d01ba00cc07b80d325ee00740fc4035805a037401980f701a600740c280350eb2027400780a18282072a04ec02502820c9c2bd844c806b04f4021952d280a0c9c9668004806700b406e8035006500fe80c89b4806b037406a809d014200d40138055007d00d606a809d030203e401680dd027a1a2c01a81650912031a050c0d501f602740c080f9027a28244da80a1030e03d44c09131130d028606a80dd004e027409e89b51412028401fc0dd027a035404e80b7080600b4012814102ba00fc90040d5819a034a065c60b261e3b52063c1bb04650276201802d01ba08240a08403027e0a940c091590a361edc0fa8293052a085a01fc227002204fc96d84e30a8e14ec1c8841f1aee35c41ac8d7a80670c8426c8323001e455c06e802d068e0012016c0dd006601f4016403381ba00b43028156805b00fc06e8025027a007405380bb001214f41a180fb01f2035401985b7005a031c0658d3b0506070c1db8ed508ca54b404e8de702d902ce07380e90165037600380fb01a607b400e814f01ba05c408e414f800e053c0a0814501f6034c07c81b31566037454b8a8b26c636620a7c0fb000e034c07c810f01ba2a3408ecc971942327c255956f249a30143fe827510164c8462640dd81ba061c00380d301f206d408e8d1507be344a08ec00701f203ec06981b301ba061c0da82b92796504c3ae90d1023a053c04241b5956606d415d81d8836b2b5ca09956f0fd209d453b40dd8366001c06980f9027a06d455980dd021e251c0ecd4131575037655980dd000e0b9c3ae873f21a2076492680f083b33d2c9398e54836b03e409e80dd036603ec00380d30572027403481b51e9639540758d6c836b043c15c953517ed027615c806905724f2c3ad90c7259234540c2809c836706cc003801d03da05c60b8810f000e1844306856b1c0106ce07d800701a603e409e81b304ea39ac79f82bb036a387455941b5858e34ec9a941b3827a03ec07c8a1513ee1fa4a098a1c80a72acc4c38053132503161248afb0fd203145599413147903169e5875b163a431c25581b5018a4baa067c1e31d19013628d9134805f3bec0678007060603ec7898d7d1af638f4786867f1e3a3c6c087813d01f203247718edd009a105c0178ab3036610bc3ec833908d2449c3cf8ed70dea03a49e741b38cee064413a8435234a09dc6f440cf8d063bca043c2cf1c75007e0fb810f060644fc053834501f64c042f2813d01f202e4064819103ca07f400f827b04ea16dc043865303660764a8f91a51cd9021e0878ed51cd5007e0c8810f010e194c67f801f041e033a043c303014e07f40f2913f26020d142f2808703b206ca0fec7bf1c3649720ecce0f01ce03ac72940878606029c0f28191021e44fc98083450bca282404381d90652004400993f709ca138c2078391054a07d414982950929076628b81fd205a076412441e5868a36bc9198e1b2285021e05b808703673bac7208f1b1dbe3b9c78b852b079606cc27f842c810f28240f2824d291a021a0fbc303014e0d1425f82ad0a86183a0b2c0f7049a05920d3d31d192d027697182e5013a33b2045c0fb01f22a32035c06b01f607da035c08b01f601aa045ca0901f22a9c15c93cb0eba1cfc09580e7163e06440d3808b282633b20fbc1f701f22ae450d884100d507de1ea806b01f207ae5048a1b0ac6)))) (q (q (ReplayFast.packedGroup 6 0x6ac016830301c20c4402c9343011e087489f87eb23f20ad202cc00109ba06ac070871f23d200b418181bd061a0c4409e84e5123e037408281e90406497486a81ab000200b418184dd01c206f4272871f01ba07a492e87e7261621ac0e88b0b05ae471431880e9142900ee0bb803b29061d62015c105272d002e00385788003000402c800b005602ec28880070356492400380bb0a2206ac2ba813d18d6049a02cc00b000e06ac2bc402b801606ac00380ed0af1002e000800a802f001c64e400b860603b40024001802e01a42a581ab00b20004003800b2685005e02c8017061e06ac0008007001601a4076808f006e0e2c9a18079078d005e02c80010356001c043800b8a7a0de495081428003001c09e805901da00ac0348017014e0efc1d5830f061a48cc0d5808f2686087489f80650fd64b744668e3510fe03cc13a910b000207bc03e809f136a002c4ec409f876e04ec065822080fb286c616809f0482033a015c0fb00b20de429e801700d203b404781ab005600dc853859f0ae901e600e913e80570de4076802b274e012609e952c805703b4287850d0ad60de461d821302660564024838d09ee00f42178393005600049f28df7035a104c08c8308809306ac89f87eb037e1b0201ec13d0161005e034805901da023c0d5807900fa14f469a82130266429c0ac8493092200dc2b58017227e01943f592dd034a11540d186c0802f03b40ac8133015202bc00b833900520bbc2b581ab0d821154a108282802f143c11b856b01da056405680af01f61b0400b86a9007a012401040179b9a143c360809b1b0e232400b407d80f2021c02c407980d201641bc808f01da02bc054830f075601dc89f934280ef0504a7883390316382a034c059011e06ac13080c9062247a406b83ab015201a40a083391c1501a60d580c923d2035c0f383bf00b201f438f824b06220c3c18681bd04c201a403c914324ba006c2078077000e037408284cd246d01de03b8271069e075406f4069815202b4076854306762d9c1548b19056603ec07c91b3043601a43f340d7835603248f48059061e03b406c83370676035a06cc08f006e34d4ad140d7835603248f4805900fa148c38f8311061a06f4076914325262d9c00380fb027a03e406b88c701b207246c080dd8d82106a06cc13d01b2086c3f38ed503a22c2c3188a1481af03ec0478759250208bc01440c98356016407680a700fb03b4047853d06f2144c01b838b214e4fc410a4079806e232c0be407781fe0802036c07d0789016601a8079229a06ac29e85770a2601646ae94b680b300d40c14045800e00fa01ac1ab00ee04f401a83b1012100d68a680d700b20aa40368e83268606ac02292f7123e05740649331006a064202cc0dd03560c0402c914d000e4bd4071814b008a05f448f8d511c8608240ae84831b061f9c09b886b019a05ba071d14d268503768a680dc81af453406b80dd8a3e4d0a06bd285001e006c9188141229a359419381c1099a457a065c5ed1d11024604881388193024480b40bb870202ea04fc16b1cad02460a38e8506de4022045c08f0316450c01b801b07165242043c0ed014d01d60668efc80d704f4003806a80e34f2c0c48ad4809b054c834403f8a7a0142017c33108be0402016c4dd29e9005e3e08df7020e0742008c0d7000f001c017803f006600b42548011020a043c0cd818701f2005c07d804d013201c40488bb4809b0044082810f0336061401680fb1916208486f8c4b04ea300a01fc02d005e01ec016802f000e061c0c28017007e00545e6403f800e061c0168017013204ac38790c7289e2f62017c011000e0414087819b030e061407c802d002e2acc0458abb249a201c40490b10dca45f46cc8a52800f03ec07c802f151a001c01f802f01f600b400b80e300864ff4095870f0e32431c40492c5009a3162038c12b0e261e3c38784010c6211643bf8395294101368788275181d010e2548653058e25bc98e9575243e203c409873f109a1c843e8400781f6010c017803f000e0b1c650400781f2004407d802d000e2a6432988550d0e2a3a021c03f005e03e400880fb005a001c0218a9926822154407938b151d010e07d8ca1005a004400380fb0ca644944078117034d00fe017803381f6327a017c02d002e00fc019938905720b943ad90c7257610f40898b1f095217940174033807e0ae401680170022001c2f2804325c600cc42a8d0a808700b403d803f81f200440168017000e179401f8ad705ce1d7439f90d11b3249345588855156500fe25382bb100221bc01f8189271207749a793530eb64b8c32f865b0a02202c4a9869e807f42e4527403385ca1d6c86392bb02262c7c254802f0802106469c402f85ca1d74868873f0dca1d6c97193531f7a04ac34a815108ee140404a8de50afe1f542ce402d805a007e09e8190802f04f4008800701f6010c2b880a70066282400b8105021e061c0cd9301007e26d405b8075003e27ec89889cc803f004400380a7005a007c026802e807f061c0088571000e07fc0ad40178086005c07d89fd145e03e44ca84ed04fe278a00bc04301f603e400b898713260aeca98827f1305005e07d84a70086005c01f89fa802f1a64016827b002e55e2021c04100861a640388131271101c6020804300662824043954b21a21a542c686930c52) (ReplayFast.packedGroup 6 0xa640fa8de729060ee405d4021801a001c00080a5004200a4900957b0016028c1468299038607d46f383b9077e02ea014c00d008202940008021033a00148a68d83013608a491882b305aa0b6496b8007027a285c50d804f005e2722010c0070002008401c80568043000400d93310009006e00381a0800302540068203014a1a2c0478021003638d49cd894d061e001c006813d00360294020802100521a2c0478e352736199400088cb01da077450d80f92842029c2b481d28037003409e802100520294465801b03be165450b804105ba03e48b3805326be018a00dc00d0042006c09280a501da1a2c01b84e5081a450c91b80ba806f0034052802100360494076868b006e48dc9d34037801a04f450b80291196029402082dd006e13642ca804705b20b6c03b4047801a00a40529499008d00de07680371a6a0c3c0994047827a03b41c39313055100a6006813d0042006c10180a501da1a2c04786a30052285c94982668053003400380e51c690086003813d008202940768061009603e401083c503be46342c685d126162c1c00e8047142d0086006800701f20294101804b0d521a8c030804105ba03b405780a9005251e401a80bb011644fc0e78020809703e40068007014a1a2c03e806f00c203b402082dd006a029c05d8093015600a4033833900ca00c43e28121009502ae0768087015e00741e24093800e003403080ed014a1a2c03e806f00820b7405380351196108435a808b00960a5c14c93a7005215a4313801d02c216da03ec00d00c2080c07680a5091604cc10a85ab015e02a4041802927c6019a030c00d027a080c052830f0622024c030808308424f8c033888080c30034049806107520c4418780a50d16023c03e806f00ce00a2049c00d014a018434585d7001a04f418780a501560f840e782030d5201842d1858d062201042478409160e285c0ba809305d6011a055c00700c2168c2ee92250a8650a2041c94d26ed0186188830f01da018407c806700522f4c041823480cf001c02082dd014a00d4033805f0115019e0068007027a010416e80a5006a232c2ca805304061a944a68a1700c6019c03d89a680cf073c0ca821880c30034188830f040603b4052808f0d46018427584e30b0e4b1c00080d9015200a4033808b00fa113c207408b827a010416e804b28f2285c13d807780a6018e09e80630081019e003800d027a0104052830f01da0364054831105ba023c916807700ca285c04d808b0542019c0298063963e01ec0e84061801a001c09e80a504061aa418880ed00c2150c2ee80ab0162076c03180f3013902c6006800700c2029418882030d52150c2ee81cf17a60ce40ba40ab81360bac8c24061812603e40304093801a029410186a9062203b45e9800d000e0c0c04994990bba073c05a4061827a03b403080f3224e0272030c00d027a029410186a328f2099c50b4047827a34ec34888090dca39dc09e81dd008e0eb403089e0814b03e40558041014a001c09e8a1b131a071c50b948d039902b60068203002102ae055813d0f0d02ae09e80f9131a04f4052804104ea27ac2158a1c814b04f450f409f800e04f450d887b1319010609e8040812b03b442a4093800e2eb2043c0ed05e901fe003817280fb048c1744079800e2ae2038c0071a2101a60038b7480bb001c637404381f63222006c0fb027a0034081898d001a040c546813d008605040c8849f00ba0aec0c4938925c61d6c3ae87630cbe196c405869f0b7604f400681410322040c24f8479090604346c6875508022aca02ec1050206003455e40438206001c55c800d827a010c082800d036e050400381910206017443592ed218e1d6c86280710149017609e8069008600340a08191093e11e42419481176601749e58bd11b1a1d72034c13d00860414006800710fa4df440a86e500f1010e09e800d0086040c08281b7093e20148664043820a3282006c1050086001c69381050086328409e8043020a287c09e8141020a010c0c893cb0eb61d74863873f258a00347de8b78801b07740064043827a01a43ad804300f34f2c4fb4069827a05040c88043291a0b1c863880b25da4df489280bd00d227aa021c13d0282064424f804327961d6c8679389053e193c05c80ab0f0603a475f40698b72193c05c90f9227e239a02ec401058e4f2c971875b0eba433c4268da5218e1dfc39f80c1017e4df4097812b0b76044c04a90f4808704f40a081910086327a026c0071a49012e09e897d134e26742af89a480730334008403581da00b2013cc9f0cb23132011c00700a100460a680271f0e00e403f80351c3e3afc84b835d20d2013484e8011074e0ec41d9914d01263c647ee81b100461ccc39c872f0de6058c0258fbb1ea206640a5404d9d7e0d748348e1f00d100d601c8035009a01741b8835b20d90136026807f00d3009c0fd404d9ac60dc47144035807201fc09e8f8700d210ec0c88141089e11349008409029620d40618093009a21cc86c8035001e453494280791d8e39f416284f90d0207ca03cc3711f823c747f1850503c21522026c069087612fc02640699da60dc4850404d809a0dc47688e6f1cb624ec0b3404da13e3f0478e8f7103c2059a01cd01f009a001c09e8f87087200e40c8404d800e04f401f8039034201340c840598c520572016c00109ba)) (q (ReplayFast.packedGroup 5 0xc002800d003e000422f801b0126011400786530cb2004402b80d5009203cc037401196f200ac5a3400d8a22006c02280d300760c82005c001000600440688039003a007c22f80c7077e002c0198069002e015c58f808b1e15002e03b8022800f000c034801700ae35b2001c0010006001c15c8013282601ec9a98ced00b2007a003c0fb0006010c033801680070004005812d01f6000c0768095192e4934ab78807180a42c4095808d04ea3134410801f003a001c0fc816915f5002e0018095001604b407d800301da00340168b12801b002c9e5875d21a21cfc15c812b07a20234040400b815a4f2c3ae873f01f6000c076812b011a077c005801f003a02743ac838b00c2192c020400b8002000c0768b1f08b201448044003800202b407d8085019a0104002800b031a006c022800d000600c402f802b017600bc010801f08be003c0138659002a2e8a002c0010082033400280a7229a00a400f802501a64bdc026808300661704232808916260ae413f9521184d0136000801700ba505403840338002020c28c402980024534217845f1b0648c4998805f00561d345d1805d06620402007d06720fa0d5c75e400181f20002004c0bb0012029a000c03315764f2c3ae90d1267a00cc55d93cb0eba1cfc15c82dd0052025c00780210002344ca8e812b185e02340fc816925ee002c036400f809a025c041803315764f2c3ad90c70052007c09a8b1f017a01d411e80ad00fe033407e800f0069025e01480ed10aa00a4076803315764f2c3ae873f05720b740008d132a3a04ac617808d08ea05a40168b1a805333d40198029157502163458040806b0b2c227801e800f001c01a402d800e00b2000c0850001024e0038154811702cc000405580aa0002006c007001a028a041c3db000101f6006820280ef001c27e4015802a000203ac0f1000101be1db800080cf546400040659b320002031d28b00010186006844c80af025c000405381320002028c0e70001013e09e80b68097001c56a4041800e1b0201fc00d01b500de03a8ef0805321040004021800e011c02b4013a5c6000607d813d13ee03e4003813d000207aa007c0072371000609e8041000203e404f89b48007001c27280508003001c0018029004200040f8800d0042000497b8037014a02b401f8013001e02bc18e80a101061ad42c883b1003900fe003813d0042000401b8029007e4d5c1548047819a02b201bc007014a000401480ad00421aa4942800f006e0c9c0b6924a806f001c001c029000202b401f8002805f003414d92f7290616441dd83b1003a23e2014c0a500420004002800d000e002c05181c3051a) (q (ReplayFast.packedGroup 4 0x7c86f8a6b0002000c44b4009808e0022003c0fb00062a34006800f01da001c15d82e5001a003c076875d0e7e01940018aa6800f03ec0018a991562001c173400f80062af40008003001e1954329801f004a29f2006c00301f62a3400982bb216a00340018053154d003600982bb001a007c00e800f0c9e42d40468976802703ec0008003001a007c54c82e701a61d749c58ab2801b000400180fb001e00243298a9905ce1d7439f8065001a2ac2007c00f01f6000c546400f81f6000c00782bb05ce1d7439f806515620104056400f8006005c02582e70eba1d7c009873f0dc22ac40078acd002a04a200bc1890002000c3ad880b26d2007c3af86e10eba1cfc008801302522a9c00ac00100060054076833129721a1402c8ab2802b03ec0478041007d00460018078801f03ec001800100961d7c370811b001b010403e400b850a0002004c0f90122011400d80350006020c03c40078eba1cfc0324005803a02743ac838b0c960182001c0fb000600140048007001a002c0318b52801b01f40768021061a021c9d38073003200f2005c00100064f2c3ae90d10e7e04ac02b924d16dd00260018055009e01ac01b40058072002c0018005001a0f140248008801b013c02a80c5008a016a002c00d000a00fa006c08f027e0522002c12d0016) (ReplayFast.packedGroup 1 0xf9000603ec5468003000200440338aa68003002404a8003000e00240768ab300020074002808d0015001607681970009000600080031566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34746 : (runProg 6 (evenMask 217) (s34746,get4 s34746 0) p34746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h62 h64 h76 h80 h88 h92 h103 h108 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R (R Z7656 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z1148,Z4861,Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z5598,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,(R Z6598 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z207 1),Z4288,Z7803,(R u1 Z207 1)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5253,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 Z2317 109),Z5710,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3060,(R (R (R Z6820 u24 24) u68 68) u88 88),Z3060,Z3060⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4524 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,(R Z5370 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z5807,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3397,Z6993,Z3397,Z3397⟩⟩,⟨⟨Z934,Z4770,Z934,Z934⟩,⟨(R (R Z1866 u68 68) u108 108),Z5493,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z6122 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3665,(R (R (R (R Z7336 u24 24) u75 75) u88 88) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3990,(R (R Z7673 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1200,Z4884,Z1200,Z1200⟩,⟨Z2179,Z5621,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4354,(R Z7842 u64 64),(R u14 Z267 14)⟩,⟨(R u93 Z1494 93),Z5273,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3237 u61 61),(R Z6848 u68 68),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4589 u39 39) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1759,(R Z5400 u124 124),Z1759,Z1759⟩,⟨Z2574,(R (R (R Z5829 u39 39) u103 103) u124 124),Z2574,Z2574⟩,⟨Z3465,(R (R (R Z7041 u24 24) u74 74) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z983,Z4790,Z983,Z983⟩,⟨(R Z1945 u46 46),Z5523,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2764,Z6368,Z2764,Z2764⟩,⟨Z3733,(R Z7500 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,Z7743,(R u65 Z67 65)⟩,⟨Z1327,Z5210,Z1327,Z1327⟩,⟨Z2211,Z5646,Z2211,Z2211⟩,⟨Z2992,(R Z6729 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z305,Z4425,Z305,Z305⟩,⟨(R u29 Z1566 29),Z5294,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5755,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z6869 u68 68),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4627 u39 39) u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1813 u103 103),Z5442,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R Z5857 u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3524,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u92 Z1024 92),Z4816,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1971,(R (R Z5543 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2796,(R (R Z6464 u24 24) u88 88),Z2796,Z2796⟩,⟨Z3771,(R Z7556 u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4219,(R Z7776 u108 108),(R u65 Z126 65)⟩,⟨(R Z1385 u28 28),Z5234,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2253,(R (R Z5672 u39 39) u103 103),Z2253,Z2253⟩,⟨Z3018,(R (R Z6770 u68 68) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z352 u103 103),Z4470,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5322,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z5776 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R (R (R Z6920 u24 24) u75 75) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z905,(R Z4661 u124 124),Z905,Z905⟩,⟨Z1830,(R (R Z5465 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2653,(R Z6020 u68 68),Z2653,Z2653⟩,⟨Z3617,(R (R (R (R Z7231 u24 24) u74 74) u88 88) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z1114,(R Z4835 u124 124),Z1114,Z1114⟩,⟨Z2056,Z5571,Z2056,Z2056⟩,⟨(R Z2838 u103 103),Z6536,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3827,Z7620,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u1 Z11 1)⟩,⟨(R Z1169 u24 24),(R (R Z4868 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2121 109),Z5603,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2888 u88 88),Z6606,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4322,(R Z7811 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1477 29),Z5258,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z6824 u24 24) u68 68) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4534,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1735,(R Z5379 u124 124),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5813,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3422,(R Z7002 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z954,Z4774,Z954,Z954⟩,⟨(R Z1894 u39 39),(R Z5500 u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),(R Z6212 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3677,(R (R Z7369 u64 64) u75 75),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R (R Z7678 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u29 Z1267 29),(R Z4891 u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z5626 u39 39) u103 103),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2946,(R Z6670 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z283,Z4374,Z283,Z283⟩,⟨(R u93 Z1498 93),Z5278,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R Z5735 u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3246,(R (R Z6855 u64 64) u68 68),Z3246,Z3246⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4602,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1763,(R Z5412 u124 124),Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R (R (R Z5836 u39 39) u103 103) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3491,Z7089,Z3491,Z3491⟩⟩,⟨⟨Z988,Z4798,Z988,Z988⟩,⟨Z1956,Z5527,Z1956,Z1956⟩,⟨Z2776,(R (R Z6404 u24 24) u88 88),Z2776,Z2776⟩,⟨Z3741,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R Z4038 u124 124),(R Z7749 u108 108),Z88⟩,⟨(R u92 Z1337 92),Z5216,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2236 u108 108),Z5653,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2996 u124 124),(R (R (R Z6736 u24 24) u68 68) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z317,Z4434,Z317,Z317⟩,⟨(R u93 Z1580 93),Z5299,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),(R (R Z5761 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6874 u68 68),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z830,(R (R Z4631 u39 39) u103 103),Z830,Z830⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z5870 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3559,Z7150,Z3559,Z3559⟩⟩,⟨⟨(R u29 Z1044 29),Z4820,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R (R Z5551 u39 39) u103 103),Z1975,Z1975⟩,⟨(R Z2810 u39 39),(R (R Z6472 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3794,(R (R Z7570 u24 24) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z147,Z4226,(R (R Z7781 u64 64) u108 108),Z147⟩,⟨(R u92 Z1395 92),Z5238,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2264 u12 12),Z5679,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3041,(R (R Z6799 u68 68) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z360,Z4494,Z360,Z360⟩,⟨(R u92 (R u80 Z1638 80) 92),(R (R Z5332 u39 39) u103 103),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2514 113),Z5785,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3341,(R (R Z6959 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z920,Z4670,Z920,Z920⟩,⟨Z1834,Z5476,Z1834,Z1834⟩,⟨Z2664,Z6046,Z2664,Z2664⟩,⟨Z3632,(R (R Z7271 u64 64) u74 74),Z3632,Z3632⟩⟩,⟨⟨Z1128,Z4840,Z1128,Z1128⟩,⟨Z2070,(R Z5578 u124 124),Z2070,Z2070⟩,⟨Z2843,(R Z6544 u108 108),Z2843,Z2843⟩,⟨Z3855,(R (R Z7644 u24 24) u88 88),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R (R Z7664 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R Z1173 u24 24),(R Z4873 u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,(R (R Z5609 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z2892 u88 88),(R Z6628 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u14 Z255 14),Z4335,(R Z7817 u64 64),(R u14 Z255 14)⟩,⟨(R u93 Z1486 93),Z5262,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z5721,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4557 u39 39) u103 103),Z524,Z524⟩,⟨Z1751,Z5385,Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,(R Z7015 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z962,Z4780,Z962,Z962⟩,⟨(R Z1920 u103 103),(R Z5507 u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2743 62),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3715,(R (R Z7378 u75 75) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4015,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1287 93),Z5195,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2192,(R (R Z5631 u39 39) u103 103),Z2192,Z2192⟩,⟨(R u62 Z2958 62),(R (R Z6715 u68 68) u75 75),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4387,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5284,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u109 Z2412 109),(R Z5740 u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3260,(R Z6860 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4611 u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1788 u39 39),Z5431,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z5842,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,(R (R Z7109 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z999,Z4802,Z999,Z999⟩,⟨Z1962,Z5533,Z1962,Z1962⟩,⟨Z2783,Z6428,Z2783,Z2783⟩,⟨Z3760,(R (R Z7509 u24 24) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R Z7758 u64 64),(R u1 Z92 1)⟩,⟨(R Z1358 u74 74),Z5224,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5657,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3003,(R Z6745 u68 68),Z3003,Z3003⟩⟩,⟨⟨Z334,Z4446,Z334,Z334⟩,⟨(R u93 Z1590 93),Z5306,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2481 80),(R (R (R Z5765 u39 39) u103 103) u124 124),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3320,(R (R Z6882 u64 64) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4638 u39 39) u103 103) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,Z5455,Z1822,Z1822⟩,⟨Z2645,(R Z5996 u68 68),Z2645,Z2645⟩,⟨Z3589,(R (R Z7157 u64 64) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1076 93),Z4826,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2044,(R (R Z5559 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2820,(R (R Z6480 u24 24) u88 88),Z2820,Z2820⟩,⟨Z3811,(R (R Z7575 u24 24) u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4242 u124 124),(R Z7795 u64 64),(R Z163 u12 12)⟩,⟨(R u92 Z1440 92),Z5242,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2268 u12 12),(R (R (R Z5684 u39 39) u103 103) u124 124),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3045,(R (R (R Z6806 u24 24) u68 68) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4503 u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5345,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3355,(R (R Z6974 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z926,Z4694,Z926,Z926⟩,⟨Z1838,(R (R Z5482 u39 39) u103 103),Z1838,Z1838⟩,⟨Z2673,Z6066,Z2673,Z2673⟩,⟨Z3641,(R (R Z7282 u64 64) u74 74),Z3641,Z3641⟩⟩,⟨⟨Z1140,Z4848,Z1140,Z1140⟩,⟨Z2075,(R Z5585 u124 124),Z2075,Z2075⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6566 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3860,(R (R Z7648 u24 24) u88 88),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3923,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z24 65)⟩,⟨(R Z1196 u88 88),(R (R Z4878 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R Z5614 u124 124),Z2156,Z2156⟩,⟨(R u49 Z2913 49),(R Z6640 u108 108),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4344,(R (R Z7826 u64 64) u108 108),(R u14 Z262 14)⟩,⟨(R u93 Z1490 93),Z5267,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,(R Z6842 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z531,Z4568,Z531,Z531⟩,⟨Z1755,(R (R Z5393 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,(R (R Z7021 u64 64) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z970,Z4786,Z970,Z970⟩,⟨Z1936,Z5516,Z1936,Z1936⟩,⟨Z2750,Z6350,Z2750,Z2750⟩,⟨Z3725,(R (R Z7489 u24 24) u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4020 u39 39) u103 103),Z7733,(R u1 Z42 1)⟩,⟨Z1304,Z5203,Z1304,Z1304⟩,⟨Z2198,Z5638,Z2198,Z2198⟩,⟨(R u62 Z2964 62),(R Z6723 u68 68),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4405,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1556 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z5749,Z2435,Z2435⟩,⟨Z3299,(R (R Z6864 u68 68) u108 108),Z3299,Z3299⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4623 u39 39) u103 103),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1800,Z5437,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R Z5851 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R (R Z7113 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4809,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1966,Z5537,Z1966,Z1966⟩,⟨Z2787,(R (R Z6456 u24 24) u88 88),Z2787,Z2787⟩,⟨Z3764,(R Z7547 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4210,Z7770,(R u1 Z102 1)⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨Z2245,Z5662,Z2245,Z2245⟩,⟨Z3009,(R (R Z6759 u68 68) u74 74),Z3009,Z3009⟩⟩,⟨⟨(R Z348 u103 103),(R Z4458 u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1594 93),Z5315,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),(R Z5771 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4650,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,Z5459,Z1826,Z1826⟩,⟨Z2649,(R (R Z6004 u68 68) u108 108),Z2649,Z2649⟩,⟨Z3613,(R (R (R Z7203 u24 24) u74 74) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4830 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2048,(R (R (R Z5563 u39 39) u103 103) u124 124),Z2048,Z2048⟩,⟨(R Z2834 u103 103),(R (R Z6488 u24 24) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3820,(R Z7612 u108 108),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4258,(R Z7799 u108 108),(R Z167 u12 12)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5247,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2313 109),(R Z5699 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),(R Z6813 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4519,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5363,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z5797,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,(R (R Z6978 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z930,(R Z4710 u124 124),Z930,Z930⟩,⟨Z1847,(R (R Z5487 u39 39) u103 103),Z1847,Z1847⟩,⟨(R Z2679 u124 124),(R Z6076 u108 108),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3649,(R Z7323 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R Z1144 u88 88),Z4852,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2079 u103 103),Z5592,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2871,(R Z6574 u108 108),Z2871,Z2871⟩,⟨Z3866,(R (R Z7652 u24 24) u88 88),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R (R Z7657 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z1161,Z4863,Z1161,Z1161⟩,⟨(R u109 Z2110 109),Z5599,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2880,(R Z6600 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z221 65),Z4296,Z7804,(R u65 Z221 65)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5254,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 Z2318 109),Z5711,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3066,(R (R (R Z6821 u24 24) u68 68) u88 88),Z3066,Z3066⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4526,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1723,(R (R Z5374 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z5808 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3412,(R Z6994 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z936,Z4771,Z936,Z936⟩,⟨(R (R Z1868 u68 68) u108 108),Z5494,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3668,(R (R (R Z7337 u24 24) u75 75) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3998,(R (R Z7674 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1254,Z4885,Z1254,Z1254⟩,⟨(R Z2183 u108 108),(R Z5622 u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),Z6656,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z270,(R Z4358 u124 124),(R Z7852 u64 64),Z270⟩,⟨(R u93 Z1495 93),(R Z5274 u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z5732,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3242,(R (R Z6849 u68 68) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4591 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1760,Z5403,Z1760,Z1760⟩,⟨Z2575,(R (R Z5831 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3467,(R (R (R Z7056 u24 24) u75 75) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z984,(R (R Z4791 u39 39) u103 103),Z984,Z984⟩,⟨(R Z1948 u46 46),(R (R Z5524 u39 39) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2770,Z6388,Z2770,Z2770⟩,⟨Z3735,(R (R Z7502 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,Z7745,(R u65 Z68 65)⟩,⟨(R (R Z1329 u28 28) u30 30),Z5212,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨Z2212,(R Z5647 u124 124),Z2212,Z2212⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6730 u64 64) u68 68),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z306,Z4426,Z306,Z306⟩,⟨(R u29 Z1567 29),(R Z5295 u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5756,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z6871 u68 68),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4628 u39 39) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1814 u103 103),Z5443,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R Z5861 u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3531,(R Z7145 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u92 Z1030 92),Z4817,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1972,Z5545,Z1972,Z1972⟩,⟨Z2802,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2802,Z2802⟩,⟨Z3773,(R Z7566 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4222 u39 39) u103 103),(R Z7777 u108 108),(R u65 Z127 65)⟩,⟨(R u92 Z1388 92),Z5235,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2254,Z5673,Z2254,Z2254⟩,⟨Z3023,(R (R Z6773 u68 68) u75 75),Z3023,Z3023⟩⟩,⟨⟨Z353,Z4471,Z353,Z353⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5324 u124 124),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z5779,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R Z6926 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z906,(R Z4662 u124 124),Z906,Z906⟩,⟨Z1831,(R Z5470 u124 124),Z1831,Z1831⟩,⟨Z2654,(R (R Z6026 u64 64) u68 68),Z2654,Z2654⟩,⟨Z3618,(R (R (R Z7232 u24 24) u74 74) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1116 u24 24) u30 30),Z4837,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2067,Z5573,Z2067,Z2067⟩,⟨(R Z2839 u103 103),Z6538,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3830,(R Z7622 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R (R Z7661 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R Z1170 u24 24),Z4869,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2122 109),Z5604,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2889 u88 88),Z6608,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z244,Z4325,(R Z7814 u64 64),Z244⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5259,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R u109 Z2322 109),Z5718,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6825 u24 24) u68 68) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u14 Z477 14),Z4536,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1736,Z5381,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z5815 u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3424,(R Z7009 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z955,Z4775,Z955,Z955⟩,⟨(R u109 Z1905 109),Z5502,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z6216 u74 74),Z2731,Z2731⟩,⟨Z3689,(R Z7371 u75 75),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4009,(R (R Z7679 u24 24) u88 88),Z35⟩,⟨Z1278,(R Z4895 u124 124),Z1278,Z1278⟩,⟨(R Z2187 u74 74),(R (R Z5627 u39 39) u103 103),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u62 Z2947 62),Z6680,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z285,Z4377,Z285,Z285⟩,⟨(R u93 Z1499 93),Z5279,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z5737,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3254,(R (R Z6856 u68 68) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4604,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1765,Z5420,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z5838,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3493,(R (R Z7095 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z989,Z4799,Z989,Z989⟩,⟨Z1957,(R Z5529 u124 124),Z1957,Z1957⟩,⟨Z2779,Z6412,Z2779,Z2779⟩,⟨Z3756,(R (R Z7506 u24 24) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4039 u124 124),(R Z7751 u108 108),(R u1 Z89 1)⟩,⟨(R u92 Z1344 92),Z5217,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5654,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R Z2997 u126 126),(R Z6740 u68 68),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4438 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1581 93),(R Z5300 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2471 80),(R (R Z5762 u39 39) u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3317,(R Z6875 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4632 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z5449,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3566,(R Z7151 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u29 Z1057 29),Z4822,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1976,Z5553,Z1976,Z1976⟩,⟨Z2815,(R (R Z6474 u24 24) u88 88),Z2815,Z2815⟩,⟨Z3799,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z148,Z4236,Z7783,Z148⟩,⟨Z1401,(R (R Z5239 u39 39) u103 103),Z1401,Z1401⟩,⟨(R Z2265 u12 12),(R (R Z5680 u39 39) u103 103),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3042,(R Z6801 u68 68),Z3042,Z3042⟩⟩,⟨⟨Z366,Z4496,Z366,Z366⟩,⟨(R u92 Z1639 92),Z5335,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2515 113),(R Z5787 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3347,Z6969,Z3347,Z3347⟩⟩,⟨⟨Z921,Z4678,Z921,Z921⟩,⟨Z1835,(R Z5478 u124 124),Z1835,Z1835⟩,⟨Z2666,(R (R Z6054 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3633,(R (R Z7273 u74 74) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z1131,(R (R Z4841 u39 39) u103 103),Z1131,Z1131⟩,⟨Z2072,Z5580,Z2072,Z2072⟩,⟨Z2846,Z6548,Z2846,Z2846⟩,⟨Z3857,(R (R (R Z7645 u24 24) u88 88) u108 108),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R (R Z7665 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z1190,Z4875,Z1190,Z1190⟩,⟨Z2150,Z5610,Z2150,Z2150⟩,⟨Z2893,(R Z6630 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z256 14),Z4336,(R Z7818 u108 108),(R u14 Z256 14)⟩,⟨(R u93 Z1487 93),Z5263,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z5722 u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z6839 u68 68),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4558 u39 39) u103 103),Z525,Z525⟩,⟨Z1752,(R (R Z5390 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2552 113),(R (R (R Z5820 u39 39) u103 103) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,(R Z7016 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z967,(R Z4781 u124 124),Z967,Z967⟩,⟨Z1924,(R (R Z5513 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u62 Z2745 62),(R Z6256 u75 75),(R u62 Z2745 62),(R u62 Z2745 62)⟩,⟨Z3719,(R (R Z7381 u75 75) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4017 u39 39) u103 103),(R (R Z7685 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1292 93),Z5197,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2193,Z5633,Z2193,Z2193⟩,⟨(R u62 Z2959 62),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4390 u39 39) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1553,(R (R Z5285 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2420 109),(R Z5744 u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3261,(R Z6861 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z758 80),(R Z4612 u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z5844 u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R (R Z7110 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1005,Z4804,Z1005,Z1005⟩,⟨Z1963,(R (R Z5534 u39 39) u103 103),Z1963,Z1963⟩,⟨(R Z2784 u126 126),Z6440,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3761,(R (R Z7510 u24 24) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4198,(R Z7762 u64 64),(R u1 Z99 1)⟩,⟨Z1360,Z5226,Z1360,Z1360⟩,⟨(R Z2241 u75 75),Z5658,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3005,(R Z6746 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z340,Z4450,Z340,Z340⟩,⟨(R u93 Z1591 93),(R Z5307 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u108 108),(R (R Z5767 u39 39) u103 103),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3321,(R (R Z6883 u64 64) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4639 u39 39) u103 103) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,(R (R Z5456 u39 39) u103 103),Z1823,Z1823⟩,⟨Z2646,(R Z5998 u68 68),Z2646,Z2646⟩,⟨Z3591,(R Z7162 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1077 93),Z4827,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2045,(R (R Z5560 u39 39) u103 103),Z2045,Z2045⟩,⟨Z2822,(R (R Z6482 u24 24) u88 88),Z2822,Z2822⟩,⟨Z3813,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z164,(R Z4243 u124 124),(R Z7796 u64 64),Z164⟩,⟨(R u92 Z1441 92),Z5243,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2302 45),Z5688,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3046 u124 124),(R Z6809 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z381 80),Z4510,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5349 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,(R (R (R Z6975 u24 24) u88 88) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z927,Z4696,Z927,Z927⟩,⟨Z1840,(R (R Z5483 u39 39) u103 103),Z1840,Z1840⟩,⟨(R Z2675 u124 124),Z6070,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3642,(R (R Z7292 u64 64) u74 74),Z3642,Z3642⟩⟩,⟨⟨Z1141,Z4849,Z1141,Z1141⟩,⟨Z2076,Z5587,Z2076,Z2076⟩,⟨Z2867,(R Z6568 u64 64),Z2867,Z2867⟩,⟨Z3861,(R (R Z7649 u24 24) u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z25 65)⟩,⟨(R Z1197 u88 88),(R (R Z4879 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2157 u46 46),Z5616,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u113 Z2921 113),(R Z6644 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z263,Z4345,(R (R Z7831 u64 64) u108 108),Z263⟩,⟨(R u93 Z1491 93),Z5268,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6843 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4573,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1756,(R (R (R Z5394 u39 39) u103 103) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R (R (R Z5825 u39 39) u103 103) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z7025,Z3460,Z3460⟩⟩,⟨⟨Z979,Z4787,Z979,Z979⟩,⟨Z1937,(R Z5518 u124 124),Z1937,Z1937⟩,⟨(R u62 Z2754 62),Z6352,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3726,(R Z7494 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,(R Z7740 u64 64),(R u1 Z43 1)⟩,⟨Z1307,Z5204,Z1307,Z1307⟩,⟨Z2199,Z5642,Z2199,Z2199⟩,⟨(R u62 Z2965 62),(R (R Z6724 u68 68) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4409 u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1557 29),(R (R (R Z5289 u39 39) u103 103) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2440,(R Z5751 u124 124),Z2440,Z2440⟩,⟨Z3300,(R (R Z6866 u68 68) u108 108),Z3300,Z3300⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4624 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1801,Z5438,Z1801,Z1801⟩,⟨(R u113 Z2603 113),Z5853,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R (R Z7114 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4810 u124 124),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1967,Z5538,Z1967,Z1967⟩,⟨Z2789,(R (R Z6458 u24 24) u88 88),Z2789,Z2789⟩,⟨Z3765,(R (R Z7551 u64 64) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4215,Z7771,(R u1 Z103 1)⟩,⟨(R Z1382 u28 28),Z5230,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2247,(R (R Z5664 u39 39) u103 103),Z2247,Z2247⟩,⟨Z3011,(R (R (R Z6763 u64 64) u68 68) u74 74),Z3011,Z3011⟩⟩,⟨⟨(R Z349 u103 103),(R Z4459 u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1595 93),Z5316,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z5773,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,(R (R (R Z6905 u24 24) u74 74) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z883,Z4654,Z883,Z883⟩,⟨Z1827,Z5460,Z1827,Z1827⟩,⟨Z2650,(R Z6006 u68 68),Z2650,Z2650⟩,⟨Z3614,(R (R (R Z7215 u24 24) u74 74) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z1091,Z4831,Z1091,Z1091⟩,⟨Z2049,(R (R Z5565 u39 39) u103 103),Z2049,Z2049⟩,⟨Z2835,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2835,Z2835⟩,⟨Z3821,(R Z7613 u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4262,(R Z7800 u108 108),(R u1 Z195 1)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5249,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2314 109),Z5701,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3050 u124 124),(R Z6815 u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z406,(R (R Z4521 u39 39) u103 103),Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5365 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z5802,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3385,(R (R Z6979 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z931,(R Z4726 u124 124),Z931,Z931⟩,⟨Z1850,Z5488,Z1850,Z1850⟩,⟨(R Z2680 u124 124),Z6078,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3651,(R (R (R Z7333 u24 24) u75 75) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4856 u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2080 u103 103),Z5593,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2872,(R Z6576 u108 108),Z2872,Z2872⟩,⟨Z3868,(R (R (R Z7653 u24 24) u88 88) u108 108),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R (R Z7658 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z1164,(R Z4865 u124 124),Z1164,Z1164⟩,⟨(R u109 Z2115 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2883,(R Z6602 u108 108),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z227 65),Z4314,Z7806,(R u65 Z227 65)⟩,⟨(R u29 Z1473 29),(R Z5255 u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5714 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R (R Z6822 u24 24) u68 68) u88 88) u108 108),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4529,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1733,Z5375,Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z5810,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3413,Z6995,Z3413,Z3413⟩⟩,⟨⟨Z941,Z4772,Z941,Z941⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5496 u124 124),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2714 113),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3670,(R (R (R Z7341 u24 24) u75 75) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4001,(R (R Z7675 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R Z4886 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5624,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z276,Z4366,Z276,Z276⟩,⟨(R u93 Z1496 93),Z5276,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z5733,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3244,(R Z6850 u68 68),Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4596,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1761,Z5408,Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R (R (R Z5832 u39 39) u103 103) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,Z7082,Z3488,Z3488⟩⟩,⟨⟨Z985,Z4792,Z985,Z985⟩,⟨(R Z1950 u46 46),Z5525,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2772,Z6396,Z2772,Z2772⟩,⟨Z3738,(R (R Z7503 u24 24) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R Z7747 u64 64),(R u65 Z71 65)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5213,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2229,Z5649,Z2229,Z2229⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6734 u68 68),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z308,Z4427,Z308,Z308⟩,⟨(R u29 Z1568 29),Z5297,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z5758 u124 124),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨(R Z3314 u126 126),(R Z6872 u68 68),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4629 u39 39) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1815,Z5445,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z5863 u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3536,Z7146,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z4818 u39 39) u103 103),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1973,Z5546,Z1973,Z1973⟩,⟨Z2805,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2805,Z2805⟩,⟨Z3774,(R (R Z7568 u24 24) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4223 u39 39) u103 103),(R Z7778 u108 108),(R u65 Z130 65)⟩,⟨(R u92 Z1390 92),Z5236,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2256,Z5675,Z2256,Z2256⟩,⟨Z3037,(R (R Z6774 u68 68) u75 75),Z3037,Z3037⟩⟩,⟨⟨Z354,(R (R Z4483 u39 39) u103 103),Z354,Z354⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5327,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z5780 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R (R Z6947 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z907,(R Z4663 u124 124),Z907,Z907⟩,⟨Z1832,(R (R Z5473 u39 39) u103 103),Z1832,Z1832⟩,⟨Z2660,(R (R Z6028 u64 64) u68 68),Z2660,Z2660⟩,⟨Z3619,(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1119 u24 24) u30 30),Z4838,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2068,(R Z5574 u124 124),Z2068,Z2068⟩,⟨Z2840,Z6540,Z2840,Z2840⟩,⟨Z3845,(R Z7632 u64 64),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R (R Z7662 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z1171 u24 24),Z4871,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2128 109),(R Z5605 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2890 u88 88),Z6616,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z247,Z4326,Z7815,Z247⟩,⟨(R u93 Z1484 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z5719,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6826 u24 24) u68 68) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4542 u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1749,(R (R Z5382 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3427,Z7010,Z3427,Z3427⟩⟩,⟨⟨Z959,(R (R Z4776 u39 39) u103 103),Z959,Z959⟩,⟨(R u109 Z1906 109),(R Z5503 u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z6244 u75 75),Z2734,Z2734⟩,⟨Z3690,(R Z7375 u75 75),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4013,(R (R Z7680 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),(R Z4898 u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5628 u39 39) u103 103),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2950,Z6704,Z2950,Z2950⟩⟩,⟨⟨Z289,Z4378,Z289,Z289⟩,⟨(R u93 Z1528 93),Z5281,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z5738,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3258,(R Z6857 u68 68),Z3258,Z3258⟩⟩,⟨⟨Z724,Z4605,Z724,Z724⟩,⟨Z1785,(R (R Z5423 u39 39) u103 103),Z1785,Z1785⟩,⟨(R u49 Z2586 49),Z5839,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3495,Z7101,Z3495,Z3495⟩⟩,⟨⟨Z992,Z4800,Z992,Z992⟩,⟨Z1960,Z5531,Z1960,Z1960⟩,⟨(R Z2781 u126 126),Z6418,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3758,(R (R Z7507 u24 24) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4040 u124 124),(R (R Z7753 u64 64) u108 108),(R u1 Z90 1)⟩,⟨(R u92 Z1346 92),Z5218,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R Z5655 u39 39) u103 103),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6742 u68 68),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z329,Z4442,Z329,Z329⟩,⟨(R u93 Z1582 93),Z5302,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2476 80),(R (R Z5763 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3318,(R (R Z6877 u64 64) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4635 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,(R Z5451 u124 124),Z1820,Z1820⟩,⟨Z2628,(R (R (R Z5984 u24 24) u68 68) u88 88),Z2628,Z2628⟩,⟨Z3572,(R Z7152 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z1065,(R Z4823 u124 124),Z1065,Z1065⟩,⟨Z2030,(R Z5556 u124 124),Z2030,Z2030⟩,⟨Z2817,(R (R Z6476 u24 24) u88 88),Z2817,Z2817⟩,⟨Z3800,(R (R Z7572 u24 24) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z160,Z4238,(R Z7786 u64 64),Z160⟩,⟨Z1404,Z5240,Z1404,Z1404⟩,⟨(R Z2266 u12 12),(R (R Z5682 u39 39) u103 103),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3043,(R Z6803 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R Z375 u16 16),Z4498,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5337 u124 124),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2516 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,(R (R Z6972 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z922,(R Z4682 u124 124),Z922,Z922⟩,⟨Z1836,Z5480,Z1836,Z1836⟩,⟨Z2667,(R (R Z6056 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3637,(R (R Z7275 u74 74) u108 108),Z3637,Z3637⟩⟩,⟨⟨Z1138,Z4842,Z1138,Z1138⟩,⟨Z2073,(R Z5581 u124 124),Z2073,Z2073⟩,⟨Z2852,Z6552,Z2852,Z2852⟩,⟨Z3858,(R (R Z7646 u24 24) u88 88),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z1193,(R (R Z4876 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2151,Z5612,Z2151,Z2151⟩,⟨(R u49 Z2895 49),(R Z6632 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4338 u39 39) u103 103),(R Z7819 u108 108),(R u14 Z258 14)⟩,⟨(R u93 Z1488 93),Z5264,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z5724,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z6840 u68 68),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4559 u39 39) u103 103),Z529,Z529⟩,⟨Z1753,(R (R Z5391 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,(R Z7017 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z968,Z4783,Z968,Z968⟩,⟨Z1930,Z5514,Z1930,Z1930⟩,⟨(R u62 Z2748 62),(R Z6272 u75 75),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3722,(R (R (R Z7382 u64 64) u75 75) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4018 u39 39) u103 103),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1293 93),(R (R Z5200 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2196,Z5634,Z2196,Z2196⟩,⟨Z2961,(R Z6721 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z296,Z4393,Z296,Z296⟩,⟨(R u29 Z1554 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z5746,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3263,(R (R Z6862 u64 64) u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z759 80),Z4617,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1791 u39 39),(R (R Z5435 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z5846,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3501,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z4805 u39 39) u103 103),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1964,Z5535,Z1964,Z1964⟩,⟨(R Z2785 u126 126),(R Z6448 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3762,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4202,(R Z7767 u64 64),(R u1 Z100 1)⟩,⟨Z1374,(R (R Z5227 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2243,Z5659,Z2243,Z2243⟩,⟨Z3006,(R (R Z6747 u64 64) u68 68),Z3006,Z3006⟩⟩,⟨⟨Z343,Z4452,Z343,Z343⟩,⟨(R u93 Z1592 93),Z5309,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z5769,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,(R (R Z6889 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4640 u39 39) u103 103) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,Z5457,Z1824,Z1824⟩,⟨Z2647,(R Z6000 u68 68),Z2647,Z2647⟩,⟨Z3595,(R Z7171 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1082 93),Z4828,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2046,(R (R Z5561 u39 39) u103 103),Z2046,Z2046⟩,⟨Z2828,(R (R Z6484 u24 24) u88 88),Z2828,Z2828⟩,⟨Z3816,Z7606,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4250,(R Z7797 u108 108),(R Z165 u12 12)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z5244 u124 124),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u45 Z2303 45),Z5692,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3047 u124 124),(R Z6810 u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 Z388 80),Z4513,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5358,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R (R (R Z5793 u39 39) u103 103) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,(R (R Z6976 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z928,(R Z4698 u124 124),Z928,Z928⟩,⟨Z1844,(R (R Z5484 u39 39) u103 103),Z1844,Z1844⟩,⟨(R Z2676 u124 124),Z6072,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3644,(R (R (R Z7308 u24 24) u75 75) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R Z1142 u88 88),Z4850,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2077 u103 103),(R (R Z5590 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2868,Z6570,Z2868,Z2868⟩,⟨Z3863,(R (R Z7650 u24 24) u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3963 u124 124),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z26 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z4880 u39 39) u103 103) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2159 u46 46),(R (R Z5617 u39 39) u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u113 Z2927 113),(R Z6648 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4350,(R (R Z7832 u64 64) u108 108),(R u14 Z264 14)⟩,⟨(R u93 Z1492 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5728 u39 39) u103 103),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6845 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z535 u12 12),Z4575,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1757,(R (R Z5396 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u113 Z2557 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R Z7026 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z980,Z4788,Z980,Z980⟩,⟨Z1940,Z5521,Z1940,Z1940⟩,⟨Z2757,(R (R Z6354 u24 24) u88 88),Z2757,Z2757⟩,⟨Z3729,Z7496,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R Z7741 u108 108),(R u1 Z44 1)⟩,⟨Z1315,(R Z5205 u124 124),Z1315,Z1315⟩,⟨Z2205,Z5643,Z2205,Z2205⟩,⟨Z2970,(R Z6725 u68 68),Z2970,Z2970⟩⟩,⟨⟨Z300,(R Z4410 u124 124),Z300,Z300⟩,⟨(R u29 Z1564 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z5753 u39 39) u103 103),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3310,(R (R Z6867 u68 68) u108 108),Z3310,Z3310⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4625 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1811,Z5439,Z1811,Z1811⟩,⟨(R u113 Z2604 113),(R Z5854 u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,(R (R Z7115 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u92 Z1017 92),Z4812,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1968,(R Z5539 u124 124),Z1968,Z1968⟩,⟨Z2792,(R (R Z6460 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3767,Z7552,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4217,Z7772,(R u1 Z104 1)⟩,⟨(R Z1383 u28 28),Z5231,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2248,Z5667,Z2248,Z2248⟩,⟨Z3012,(R (R Z6766 u68 68) u75 75),Z3012,Z3012⟩⟩,⟨⟨(R Z350 u103 103),Z4466,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1606,Z5317,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z5774,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z6911 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z894,Z4656,Z894,Z894⟩,⟨Z1828,(R Z5461 u124 124),Z1828,Z1828⟩,⟨Z2651,(R Z6008 u68 68),Z2651,Z2651⟩,⟨Z3615,(R (R (R Z7228 u24 24) u74 74) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z1095,Z4833,Z1095,Z1095⟩,⟨Z2050,Z5567,Z2050,Z2050⟩,⟨(R Z2836 u103 103),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3823,(R (R Z7617 u64 64) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4266,(R Z7801 u108 108),(R u1 Z200 1)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5250 u39 39) u103 103),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u109 Z2315 109),Z5704,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,(R (R Z6817 u64 64) u68 68),Z3054,Z3054⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4522 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5366,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z5803,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3393,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z932,Z4768,Z932,Z932⟩,⟨Z1856,Z5489,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6080,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3656,(R (R (R Z7334 u24 24) u75 75) u88 88),Z3656,Z3656⟩⟩,⟨⟨Z1146,Z4858,Z1146,Z1146⟩,⟨(R Z2081 u103 103),Z5594,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2874,Z6580,Z2874,Z2874⟩,⟨Z3873,(R (R Z7654 u24 24) u88 88),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3878,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z10 1)⟩,⟨Z1167,Z4867,Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z5601,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2887,(R Z6604 u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R Z7807 u64 64),(R u65 Z232 65)⟩,⟨(R u29 Z1474 29),Z5257,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z5716,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z6823 u24 24) u68 68) u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z466 14),Z4530,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1734,Z5377,Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z5811 u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3417,Z7001,Z3417,Z3417⟩⟩,⟨⟨Z953,Z4773,Z953,Z953⟩,⟨(R (R Z1870 u68 68) u108 108),Z5499,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2719 113),(R (R (R Z6188 u24 24) u74 74) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z32 65)⟩,⟨(R u29 Z1266 29),Z4888,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5625 u39 39) u103 103),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨Z277,Z4370,Z277,Z277⟩,⟨(R u93 Z1497 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z5734,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3245,(R Z6851 u68 68),Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4600,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1762,(R Z5409 u124 124),Z1762,Z1762⟩,⟨(R u49 Z2577 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3489,(R (R Z7083 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z986,(R Z4796 u124 124),Z986,Z986⟩,⟨Z1951,Z5526,Z1951,Z1951⟩,⟨Z2773,(R (R Z6402 u24 24) u88 88),Z2773,Z2773⟩,⟨Z3739,(R (R Z7504 u24 24) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4037 u124 124),(R Z7748 u108 108),(R (R Z87 u68 68) u74 74)⟩,⟨(R u92 Z1335 92),(R (R Z5214 u39 39) u103 103),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2232,(R Z5651 u124 124),Z2232,Z2232⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6735 u68 68),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z314,Z4430,Z314,Z314⟩,⟨(R u29 Z1569 29),Z5298,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2469,Z5760,Z2469,Z2469⟩,⟨(R Z3315 u124 124),(R (R Z6873 u64 64) u68 68),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4630 u39 39) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1817 u103 103),(R (R Z5446 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R Z5867 u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3538,Z7149,Z3538,Z3538⟩⟩,⟨⟨Z1042,Z4819,Z1042,Z1042⟩,⟨Z1974,(R Z5548 u124 124),Z1974,Z1974⟩,⟨Z2809,(R (R Z6470 u24 24) u88 88),Z2809,Z2809⟩,⟨Z3793,(R (R Z7569 u24 24) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4224 u39 39) u103 103),(R Z7780 u108 108),(R (R Z139 u68 68) u75 75)⟩,⟨(R u92 Z1391 92),Z5237,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2259,Z5676,Z2259,Z2259⟩,⟨Z3038,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z357,Z4486,Z357,Z357⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z5329,(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z5783 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3340,Z6957,Z3340,Z3340⟩⟩,⟨⟨Z908,(R Z4664 u124 124),Z908,Z908⟩,⟨Z1833,Z5474,Z1833,Z1833⟩,⟨Z2661,(R Z6036 u74 74),Z2661,Z2661⟩,⟨Z3620,(R Z7270 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z1127,Z4839,Z1127,Z1127⟩,⟨Z2069,Z5576,Z2069,Z2069⟩,⟨Z2841,(R Z6542 u108 108),Z2841,Z2841⟩,⟨Z3854,(R (R Z7643 u24 24) u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R (R Z7663 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R Z1172 u24 24),Z4872,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,Z5607,Z2133,Z2133⟩,⟨(R Z2891 u88 88),Z6620,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u14 Z249 14),Z4334,(R Z7816 u64 64),(R u14 Z249 14)⟩,⟨(R u93 Z1485 93),Z5261,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z5720,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6827 u24 24) u68 68) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z483 u12 12),Z4549,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1750,Z5383,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,Z7014,Z3451,Z3451⟩⟩,⟨⟨Z960,Z4777,Z960,Z960⟩,⟨(R u109 Z1917 109),Z5505,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2736 62),(R (R (R Z6246 u24 24) u75 75) u88 88),(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3710,(R (R Z7376 u64 64) u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4014,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1286 93),(R Z4902 u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R (R (R Z5629 u39 39) u103 103) u124 124),Z2189,Z2189⟩,⟨(R u62 Z2953 62),(R Z6712 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z292,Z4385,Z292,Z292⟩,⟨(R u93 Z1531 93),(R Z5282 u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z5739,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3259,(R Z6858 u68 68),Z3259,Z3259⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4610 u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1787 u39 39),Z5426,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R Z5840 u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3496,(R (R Z7108 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z993,Z4801,Z993,Z993⟩,⟨Z1961,Z5532,Z1961,Z1961⟩,⟨(R Z2782 u126 126),Z6420,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3759,(R (R Z7508 u24 24) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,Z7754,(R u1 Z91 1)⟩,⟨(R u92 Z1348 92),(R Z5219 u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5656,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2999,(R Z6743 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z332,Z4444,Z332,Z332⟩,⟨(R u93 Z1583 93),(R Z5304 u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2477 80),(R (R Z5764 u39 39) u103 103),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3319,(R (R Z6880 u64 64) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4636 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,Z5454,Z1821,Z1821⟩,⟨Z2644,(R Z5992 u68 68),Z2644,Z2644⟩,⟨Z3575,(R Z7153 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1070 93),Z4825,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2041,Z5558,Z2041,Z2041⟩,⟨Z2818,(R (R Z6478 u24 24) u88 88),Z2818,Z2818⟩,⟨Z3810,(R (R Z7574 u24 24) u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4241 u124 124),(R Z7790 u64 64),(R Z162 u12 12)⟩,⟨(R Z1412 u75 75),Z5241,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2267 u12 12),(R (R Z5683 u39 39) u103 103),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3044,(R (R Z6805 u64 64) u68 68),Z3044,Z3044⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4502 u124 124),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5341,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2517 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,(R (R Z6973 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z925,Z4690,Z925,Z925⟩,⟨Z1837,(R (R Z5481 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2670,Z6062,Z2670,Z2670⟩,⟨Z3639,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3639,Z3639⟩⟩,⟨⟨Z1139,(R Z4846 u124 124),Z1139,Z1139⟩,⟨Z2074,Z5583,Z2074,Z2074⟩,⟨(R (R Z2864 u24 24) u64 64),Z6560,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3859,(R (R Z7647 u24 24) u88 88),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u65 Z23 65)⟩,⟨(R Z1195 u88 88),(R (R Z4877 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,Z5613,Z2152,Z2152⟩,⟨(R u49 Z2908 49),(R Z6636 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4342,(R (R Z7822 u64 64) u108 108),(R u14 Z261 14)⟩,⟨(R u93 Z1489 93),(R Z5265 u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z6841 u68 68) u108 108),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z530,(R (R Z4560 u39 39) u103 103),Z530,Z530⟩,⟨Z1754,(R (R Z5392 u39 39) u103 103),Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3456,(R Z7020 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z969,Z4784,Z969,Z969⟩,⟨Z1931,Z5515,Z1931,Z1931⟩,⟨(R u62 Z2749 62),(R (R Z6292 u64 64) u75 75),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3724,(R (R Z7397 u64 64) u75 75),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4019 u39 39) u103 103),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1299 93),Z5201,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,(R Z5635 u124 124),Z2197,Z2197⟩,⟨Z2962,(R Z6722 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R Z297 u78 78),Z4397,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1555 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),(R Z5747 u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3298,(R (R Z6863 u68 68) u108 108),Z3298,Z3298⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4621 u39 39) u103 103),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1799,Z5436,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z5847 u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3503,(R (R Z7112 u24 24) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4806,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1965,Z5536,Z1965,Z1965⟩,⟨(R Z2786 u126 126),(R (R Z6454 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3763,(R Z7546 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4206,(R Z7769 u108 108),(R u1 Z101 1)⟩,⟨Z1376,Z5228,Z1376,Z1376⟩,⟨Z2244,(R Z5660 u124 124),Z2244,Z2244⟩,⟨Z3008,(R (R (R (R Z6752 u24 24) u68 68) u74 74) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z347,Z4454,Z347,Z347⟩,⟨(R u93 Z1593 93),(R Z5311 u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5770,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4647 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,Z5458,Z1825,Z1825⟩,⟨Z2648,(R (R Z6002 u68 68) u108 108),Z2648,Z2648⟩,⟨Z3596,(R (R (R (R Z7176 u24 24) u74 74) u75 75) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1083 93),Z4829,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2047,(R (R Z5562 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2831,(R (R Z6486 u24 24) u88 88),Z2831,Z2831⟩,⟨Z3818,(R Z7611 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4254,(R Z7798 u108 108),(R Z166 u12 12)⟩,⟨(R u92 Z1444 92),Z5246,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z5693,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R Z3048 u124 124),(R (R Z6811 u68 68) u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 Z394 80),Z4517,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5360 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R (R Z5795 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3372,(R (R Z6977 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z929,(R Z4700 u124 124),Z929,Z929⟩,⟨Z1845,(R (R (R Z5485 u39 39) u103 103) u124 124),Z1845,Z1845⟩,⟨(R Z2678 u124 124),(R Z6074 u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3647,(R (R (R Z7320 u24 24) u75 75) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4851 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2078 u103 103),Z5591,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2869,Z6572,Z2869,Z2869⟩,⟨Z3864,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R Z1199 u88 88),(R (R Z4882 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z5620,Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4352,(R Z7841 u64 64),(R u14 Z265 14)⟩,⟨(R u93 Z1493 93),Z5271,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R (R (R Z5729 u39 39) u103 103) u124 124),Z2382,Z2382⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6847 u64 64) u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4578 u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1758,Z5398,Z1758,Z1758⟩,⟨(R u113 Z2558 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,(R Z7036 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z981,Z4789,Z981,Z981⟩,⟨Z1943,Z5522,Z1943,Z1943⟩,⟨Z2763,(R (R Z6356 u24 24) u88 88),Z2763,Z2763⟩,⟨Z3732,Z7498,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,Z7742,(R u1 Z45 1)⟩,⟨Z1317,Z5209,Z1317,Z1317⟩,⟨Z2209,(R Z5644 u124 124),Z2209,Z2209⟩,⟨Z2982,(R Z6726 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z302,Z4422,Z302,Z302⟩,⟨(R u29 Z1565 29),Z5292,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5754,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R (R Z6868 u64 64) u68 68) u108 108),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4626 u39 39) u103 103),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1812 u103 103),(R Z5440 u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z5856,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3517,(R (R Z7116 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1019,Z4814,Z1019,Z1019⟩,⟨Z1969,Z5541,Z1969,Z1969⟩,⟨Z2794,(R (R Z6462 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3769,Z7554,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z113,Z4218,(R Z7775 u64 64),Z113⟩,⟨(R Z1384 u28 28),(R Z5232 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2250,(R Z5669 u124 124),Z2250,Z2250⟩,⟨Z3016,(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R Z351 u103 103),Z4469,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),(R (R Z5319 u39 39) u103 103),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2509 113),Z5775,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,(R Z6915 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z898,Z4660,Z898,Z898⟩,⟨Z1829,Z5463,Z1829,Z1829⟩,⟨Z2652,(R Z6012 u68 68),Z2652,Z2652⟩,⟨Z3616,(R (R (R Z7230 u24 24) u74 74) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z1105,Z4834,Z1105,Z1105⟩,⟨(R Z2053 u39 39),(R Z5569 u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2837 u103 103),Z6534,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3825,Z7618,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4282 u39 39) u103 103),(R (R Z7802 u64 64) u108 108),(R u1 Z206 1)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5252,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u109 Z2316 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3055,(R (R (R Z6819 u24 24) u68 68) u88 88),Z3055,Z3055⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4523 u39 39) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5368,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z5806,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3395,Z6992,Z3395,Z3395⟩⟩,⟨⟨Z933,Z4769,Z933,Z933⟩,⟨(R Z1865 u108 108),(R Z5491 u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2687 49),Z6118,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3661,(R (R (R Z7335 u24 24) u75 75) u88 88),Z3661,Z3661⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z4860 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨Z2877,Z6592,Z2877,Z2877⟩,⟨Z3874,(R (R Z7655 u24 24) u88 88),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34746 ok34746)

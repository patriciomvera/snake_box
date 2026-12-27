import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s23852 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 6641602564839673528336) (lf 286739) (lf 286739)) (node (lf 352291) (lf 78074452492296) (lf 352291) (lf 352291)) (lf 57729796874309) (lf 208914994659388)) (node (node (lf 1138699) (lf 7822320290746845429784) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 108864805060676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 65426781003799) (lf 3457327)) (node (node (lf 44533509398543) (lf 94568603549726) (lf 44533509398543) (lf 44533509398543)) (lf 1482805) (lf 1876163) (lf 3187075)) (node (node (lf 30238650343447) (lf 7822284274044454305838) (lf 30238650343447) (lf 30238650343447)) (lf 499741) (lf 1639370194860933164) (lf 864786796906020910))) (node (node (node (lf 4630585349) (lf 9371765723749927010320) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 91268860657676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15906513037) (lf 3162371)) (node (node (lf 95117487743115) (lf 9371657643955939688476) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 108863462883376) (lf 1433647) (lf 1433647)) (lf 778323) (lf 3522881)) (node (node (lf 936845489248256140) (lf 7379562407478526738462) (lf 936845489248256140) (lf 936845489248256140)) (lf 1499191) (lf 7852564517) (lf 783715955024183312)) (node (node (lf 118209782161559) (lf 7084369478396991160372) (lf 118209782161559) (lf 118209782161559)) (lf 8523341871) (lf 1144045712696983726) (lf 1008906383028650038))) (node (node (node (lf 1543626759) (lf 7084252369413516525592) (lf 1543626759) (lf 1543626759)) (node (lf 11208532105) (lf 129751902421006) (lf 11208532105) (lf 11208532105)) (lf 130856783577230) (lf 3408145)) (node (node (lf 1171471) (lf 7379508363183486566428) (lf 1171471) (lf 1171471)) (lf 8781442908838841073806) (lf 1810645) (lf 3408225)) (node (node (lf 29139004497941) (lf 8264925065921484406828) (lf 29139004497941) (lf 29139004497941)) (lf 1107989974220161174) (lf 7449927751) (lf 1008913529116033048)) (node (node (lf 1677910025) (lf 123157382692916) (lf 1677910025) (lf 1677910025)) (lf 12953559217) (lf 16443547861) (lf 14228414548))) (node (node (node (lf 40133852274697) (lf 94568200896536) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745468587) (lf 91270471270436) (lf 11745468587) (lf 11745468587)) (lf 14430134419) (lf 3359007)) (node (node (lf 10671497359) (lf 109961632350236) (lf 10671497359) (lf 10671497359)) (lf 11879686289) (lf 2089183) (lf 3244397)) (node (node (lf 99516071190661) (lf 8265006130714777223212) (lf 99516071190661) (lf 99516071190661)) (lf 1548467) (lf 1621353597059760200) (lf 864780749256523806)) (node (node (lf 120956816359564) (lf 123158187999296) (lf 120956816359564) (lf 120956816359564)) (lf 14295801989) (lf 16577880247) (lf 5756068777307456864272)))) (node (node (node (node (lf 1204357) (lf 94567664025616) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 108860778528776) (lf 1400995) (lf 1400995)) (lf 128106595147973) (lf 1720444884563509310)) (node (node (lf 11476770955) (lf 9371900836136794882072) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577771) (lf 127556637229126) (lf 130304007577771) (lf 130304007577771)) (lf 135804116164807) (lf 3178809)) (node (node (lf 10035244958226898321416) (lf 7822203200455068467230) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 7852171301) (lf 1892547) (lf 3416479)) (node (node (lf 47830836371475) (lf 9371810776238875213870) (lf 47830836371475) (lf 47830836371475)) (lf 12685058221) (lf 1957999) (lf 11677491246))) (node (node (node (lf 9463472261) (lf 9371810759746200797200) (lf 9463472261) (lf 9463472261)) (node (lf 56628003266567) (lf 1146892) (lf 56628003266567) (lf 56628003266567)) (lf 129757137731724) (lf 3227907)) (node (node (lf 11610988683) (lf 7084324429206577840156) (lf 11610988683) (lf 11610988683)) (node (lf 61026049810447) (lf 114362363281476) (lf 61026049810447) (lf 61026049810447)) (lf 1827027) (lf 3244363)) (node (node (lf 3422724115) (lf 9371810767442782191646) (lf 3422724115) (lf 3422724115)) (lf 3691307031) (lf 15638241477) (lf 963859940119330832)) (node (node (lf 100615985488007) (lf 7896071253637961613364) (lf 100615985488007) (lf 100615985488007)) (lf 12953575583) (lf 16577880243) (lf 12885426211))) (node (node (node (lf 9597689991) (lf 8264843990133075312664) (lf 9597689991) (lf 9597689991)) (node (lf 15637815461) (lf 91269397528596) (lf 15637815461) (lf 15637815461)) (lf 1712329) (lf 3277077)) (node (node (lf 25839664226311) (lf 9371756723147742019612) (lf 25839664226311) (lf 25839664226311)) (lf 1450033) (lf 6510338135) (lf 3514795)) (node (node (lf 46731190509573) (lf 7084360466799689891884) (lf 46731190509573) (lf 46731190509573)) (lf 3691421721) (lf 16040927463) (lf 1144003925751349272)) (node (node (lf 84122707067016) (lf 116560447045686) (lf 84122707067016) (lf 84122707067016)) (lf 614467) (lf 2023543) (lf 14362001443))) (node (node (node (lf 10268778631) (lf 95667712540696) (lf 10268778631) (lf 10268778631)) (node (lf 15772016811) (lf 129753378816036) (lf 15772016811) (lf 15772016811)) (lf 12544308438262509879364) (lf 3490079)) (node (node (lf 11745222795) (lf 116558702215196) (lf 11745222795) (lf 11745222795)) (lf 1466419) (lf 1585320401457348688) (lf 3285391)) (node (node (lf 117108525670533) (lf 9371900847131911159852) (lf 117108525670533) (lf 117108525670533)) (lf 1466539) (lf 15638241481) (lf 10940039198)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 12027736550504451858498) (lf 16577781975) (lf 9371630615761105649680)))) (node (node (node (node (lf 1204359) (lf 7379508356586416799760) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 96766150443016) (lf 12148121765) (lf 12148121765)) (lf 1044945627757707400) (lf 17114783935)) (node (node (lf 15944059559947) (lf 139648178307096) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812916909) (lf 1949806) (lf 130304812916909) (lf 130304812916909)) (lf 135804116066455) (lf 3391803)) (node (node (lf 10035389090457605734408) (lf 7084360459103108497438) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103915996881045) (lf 1925283) (lf 3539325)) (node (node (lf 87421443301523) (lf 116559910174766) (lf 87421443301523) (lf 87421443301523)) (lf 4362592311) (lf 13503584176538450182190) (lf 1008905283517022260))) (node (node (node (lf 11074117765) (lf 9371900831738748370960) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 9002749775282748817420) (lf 12282355879) (lf 12282355879)) (lf 14027382927) (lf 3416479)) (node (node (lf 95118293082253) (lf 6715398554930970476572) (lf 95118293082253) (lf 95118293082253)) (lf 91277957880799342247591950) (lf 794717) (lf 3359063)) (node (node (lf 12013707411) (lf 9371900839435329765406) (lf 12013707411) (lf 12013707411)) (lf 65424633258023) (lf 15906676901) (lf 10939924496)) (node (node (lf 6715326495144419672198) (lf 8265042163909842763828) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 17114325175) (lf 7852679253) (lf 13423108168))) (node (node (node (lf 10134610055) (lf 7084261376612771282968) (lf 10134610055) (lf 10134610055)) (node (lf 127555161342116) (lf 1212436) (lf 127555161342116) (lf 127555161342116)) (lf 14027399313) (lf 3408153)) (node (node (lf 9961448974183116652550) (lf 100066027552796) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 35737416605713) (lf 6376054815) (lf 3228003)) (node (node (lf 99516071190675) (lf 98967589650476) (lf 99516071190675) (lf 99516071190675)) (lf 171528109326360) (lf 16577847527) (lf 900805692213190684)) (node (node (lf 10268868744) (lf 139650191573046) (lf 10268868744) (lf 10268868744)) (lf 1728707) (lf 69826975162423) (lf 15033172003))) (node (node (node (lf 9731907717) (lf 98966247473176) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416811) (lf 134151559610406) (lf 59926672416811) (lf 59926672416811)) (lf 121510330671253) (lf 3162407)) (node (node (lf 11745353871) (lf 9371909845535072895004) (lf 11745353871) (lf 11745353871)) (lf 92487031301390908245950482) (lf 193520556802128) (lf 3162487)) (node (node (lf 7822122132367603810436) (lf 123156845821996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362575917) (lf 7315742763) (lf 783720896249823267)) (node (node (lf 10551960982613777367054) (lf 117661971955796) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 13490512007) (lf 135805995245751) (lf 7822122127965194256400)))) (node (node (node (node (lf 1335443) (lf 9371756716550672252944) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 78074720927756) (lf 15369412773) (lf 15369412773)) (lf 15906513093) (lf 2089185)) (node (node (lf 24740152582149) (lf 7822131141761518780444) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707655931444491223180) (lf 9002803831672416895012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1108003719927611542) (lf 3350935)) (node (node (lf 114910844559497) (lf 7896026205547059920926) (lf 114910844559497) (lf 114910844559497)) (lf 1098981675319574676) (lf 1876069) (lf 3473791)) (node (node (lf 100615985504407) (lf 9371909855430677545006) (lf 100615985504407) (lf 100615985504407)) (lf 4228309039) (lf 17114718439) (lf 12080930868))) (node (node (node (lf 13221798021) (lf 5829873772398985314328) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360903) (lf 91268994875406) (lf 100617059360903) (lf 100617059360903)) (lf 16040648847) (lf 3293449)) (node (node (lf 10537246853) (lf 8264925057125391384604) (lf 10537246853) (lf 10537246853)) (lf 131404458762415) (lf 761885) (lf 3359067)) (node (node (lf 1220629) (lf 9371954882630858309662) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 9003074085041038983332) (lf 819744752580083736)) (node (node (lf 7896026205551489900678) (lf 116560312827956) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9371810785588483047582) (lf 7852433461) (lf 1008922875703066708))) (node (node (node (lf 13355901063) (lf 9371657641756916432920) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 114359142055956) (lf 1400875) (lf 1400875)) (lf 14430150867) (lf 3440925)) (node (node (lf 87420906365063) (lf 8265006121918684200988) (lf 87420906365063) (lf 87420906365063)) (lf 12953460911) (lf 15101321375) (lf 3178857)) (node (node (lf 117110136283283) (lf 7896026213243641315372) (lf 117110136283283) (lf 117110136283283)) (lf 516139) (lf 16577781927) (lf 10469531676)) (node (node (lf 1279072875734867980) (lf 116561118134336) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 13490495621) (lf 13798700558169410289718) (lf 1144037461594194016))) (node (node (node (lf 10268844169) (lf 7822284261949826400280) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416805) (lf 129754184122416) (lf 59926672416805) (lf 59926672416805)) (lf 1098999269653364884) (lf 3391789)) (node (node (lf 26939175854093) (lf 6420241643651337650206) (lf 26939175854093) (lf 26939175854093)) (lf 12282388627) (lf 106994141370981130044981282) (lf 3277175)) (node (node (lf 7822230220957885309060) (lf 7896026214343152943150) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4094074909) (lf 130857723322538) (lf 864785697394393132)) (node (node (lf 122058542669966) (lf 123159664394326) (lf 122058542669966) (lf 122058542669966)) (lf 1646665) (lf 2023657) (lf 6641539514444890226704))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715389541134645952528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 78074452492296) (lf 417827) (lf 417827)) (lf 44535120437257) (lf 208914457788476)) (node (node (lf 1006739467) (lf 8265042148516679974936) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1605700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12617996332616565440534) (lf 3506479)) (node (node (lf 26939175837705) (lf 9371720695450234617886) (lf 26939175837705) (lf 26939175837705)) (lf 64324987412517) (lf 1876131) (lf 3219847)) (node (node (lf 47830836387863) (lf 7896071250339426730030) (lf 47830836387863) (lf 47830836387863)) (lf 12953559221) (lf 15906726061) (lf 1008901984982138926))) (node (node (node (lf 1409392645) (lf 7822284257551779889168) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 96766418878476) (lf 1368103) (lf 1368103)) (lf 129757137731780) (lf 3187075)) (node (node (lf 9731940491) (lf 6420241642551826022428) (lf 9731940491) (lf 9731940491)) (node (lf 26941189349391) (lf 114361021104176) (lf 26941189349391) (lf 26941189349391)) (lf 1558297154291384394) (lf 3547567)) (node (node (lf 936845489248256136) (lf 7822284265248361283614) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691405351) (lf 6778560549) (lf 810737552788455440)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 8523341855) (lf 7986913395) (lf 12215148598))) (node (node (node (lf 2617368583) (lf 7379400274593406222360) (lf 2617368583) (lf 2617368583)) (node (lf 11879637129) (lf 134149948997646) (lf 11879637129) (lf 11879637129)) (lf 130856783495310) (lf 3457297)) (node (node (lf 17043571204107) (lf 7896017197248293535772) (lf 17043571204107) (lf 17043571204107)) (lf 8781505959783715651726) (lf 14832803997) (lf 3440993)) (node (node (lf 46731190542357) (lf 95669054717996) (lf 46731190542357) (lf 46731190542357)) (lf 1107986125593821334) (lf 7986798663) (lf 10200834072)) (node (node (lf 1261021641035644936) (lf 139650057355316) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115624304816) (lf 16443547829) (lf 14227767363))) (node (node (node (lf 9740205143286557491204) (lf 9371720692151699734552) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 96768029491236) (lf 11611234443) (lf 11611234443)) (lf 16309182611) (lf 3408159)) (node (node (lf 11745239183) (lf 9371846795140289593372) (lf 11745239183) (lf 11745239183)) (lf 106114751766673) (lf 1826975) (lf 3211631)) (node (node (lf 117108257235077) (lf 105564659515436) (lf 117108257235077) (lf 117108257235077)) (lf 1548459) (lf 1621353597059760200) (lf 963857187447529502)) (node (node (lf 120958896808084) (lf 139650862661696) (lf 120958896808084) (lf 120958896808084)) (lf 15369543813) (lf 17114783975) (lf 6641512492847125954576)))) (node (node (node (node (lf 1335429) (lf 7822203192758487072784) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 114358336749576) (lf 1466531) (lf 1466531)) (lf 110514274869385) (lf 1720444884026638398)) (node (node (lf 11476787339) (lf 117657945423896) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 1704016) (lf 130303739125925) (lf 130303739125925)) (lf 118211661586583) (lf 3211577)) (node (node (lf 10035389073414974177288) (lf 8264925058224903012382) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 7852171285) (lf 1892515) (lf 3441021)) (node (node (lf 30238650327047) (lf 8265042160611307880494) (lf 30238650327047) (lf 30238650327047)) (lf 12685058205) (lf 69826438324271) (lf 1144009973803499566))) (node (node (node (lf 10000343173) (lf 7822320286348798918672) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 127552744914956) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 129757137633420) (lf 3260675)) (node (node (lf 86321394720901) (lf 7822194192156302082076) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 127556503011396) (lf 61026049777679) (lf 61026049777679)) (lf 14899970258) (lf 3293515)) (node (node (lf 3422740499) (lf 109961766567966) (lf 3422740499) (lf 3422740499)) (lf 7986405415) (lf 15638241445) (lf 1008895936393117712)) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (lf 17114341567) (lf 16309182643) (lf 12886237248))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (node (lf 15637717129) (lf 96766955749396) (lf 15637717129) (lf 15637717129)) (lf 1843409) (lf 3211543)) (node (node (lf 25840603766799) (lf 7084369465202851627036) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622125) (lf 8523620447) (lf 3539297)) (node (node (lf 46732801187861) (lf 7822230229749414133804) (lf 46732801187861) (lf 46732801187861)) (lf 4362526745) (lf 16577798375) (lf 1143997876692082712)) (node (node (lf 10268885140) (lf 9371900852629469298742) (lf 10268885140) (lf 10268885140)) (lf 680003) (lf 69826975260759) (lf 14362632278))) (node (node (node (lf 110511187370119) (lf 9371729699350954491928) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 134151425392676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12544200348022960848916) (lf 3522847)) (node (node (lf 96217938911367) (lf 9371900838335818137628) (lf 96217938911367) (lf 96217938911367)) (lf 3691421747) (lf 193520556818524) (lf 3309935)) (node (node (lf 117110136348821) (lf 8265105209906579554348) (lf 117110136348821) (lf 117110136348821)) (lf 104466222563498) (lf 1908965) (lf 10603749406)) (node (node (lf 1288063580368977934) (lf 9371909869724328706120) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 12027736542807803314182) (lf 16577781943) (lf 5829873768000938803216)))) (node (node (node (node (lf 1335431) (lf 7822230214356251344912) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 107761266884616) (lf 11611185285) (lf 11611185285)) (lf 1044949476249747592) (lf 17114718399)) (node (node (lf 24740152582155) (lf 6641539521041959993372) (lf 24740152582155) (lf 24740152582155)) (node (lf 130304812884133) (lf 1998964) (lf 130304812884133) (lf 130304812884133)) (lf 1108007568553951430) (lf 3473723)) (node (node (lf 79724190736521) (lf 7822230222052832739358) (lf 79724190736521) (lf 79724190736521)) (lf 134702322458773) (lf 1990851) (lf 3359103)) (node (node (lf 100615582834835) (lf 9371900848231422787630) (lf 100615582834835) (lf 100615582834835)) (lf 4362592303) (lf 17114718443) (lf 1008905279020490804))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 96766418878476) (lf 11745419399) (lf 11745419399)) (lf 14966988943) (lf 3449251)) (node (node (lf 10537279629) (lf 7084333436405832597532) (lf 10537279629) (lf 10537279629)) (lf 91277957943850287122169870) (lf 6510321693) (lf 3408215)) (node (node (lf 14161191059) (lf 117658348077086) (lf 14161191059) (lf 14161191059)) (lf 65424633258007) (lf 16443547845) (lf 9664225296)) (node (node (lf 7895918115861830975622) (lf 109963242962996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819226783) (lf 7852679221) (lf 13422362691))) (node (node (node (lf 11208351879) (lf 7822131139562495524888) (lf 11208351879) (lf 11208351879)) (node (lf 127554490237064) (lf 127553281785876) (lf 127554490237064) (lf 127554490237064)) (lf 1728595) (lf 3424537)) (node (node (lf 87420906365067) (lf 9371765730346996776988) (lf 87420906365067) (lf 87420906365067)) (lf 11879702701) (lf 8523603999) (lf 3260771)) (node (node (lf 117108257235091) (lf 9371756731943835041836) (lf 117108257235091) (lf 117108257235091)) (lf 516157) (lf 16040911047) (lf 954848888546943004)) (node (node (lf 1286173) (lf 7822320312737077985344) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 69826975031351) (lf 15033720928))) (node (node (node (lf 10268778629) (lf 9371756720948718764056) (lf 10268778629) (lf 10268778629)) (node (lf 59926403964965) (lf 108863462883376) (lf 59926403964965) (lf 59926403964965)) (lf 134704470204565) (lf 3211559)) (node (node (lf 6420178585566483398790) (lf 123155772080156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12282405043) (lf 15101305041) (lf 3211639)) (node (node (lf 7822230220957885309074) (lf 139649520484396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362575901) (lf 7449960523) (lf 783720904101576748)) (node (node (lf 104464276177038) (lf 9371909876321398472788) (lf 104464276177038) (lf 104464276177038)) (lf 15503909063) (lf 140204310323383) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 7822239221555506102288) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 78074720927756) (lf 99517413499013) (lf 99517413499013)) (lf 14027366541) (lf 2089153)) (node (node (lf 24740957921293) (lf 7895918118056491204636) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 96768163708966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1108007568553853078) (lf 3375425)) (node (node (lf 792713258540826760) (lf 8264961087021922041886) (lf 792713258540826760) (lf 792713258540826760)) (lf 1098977826827436180) (lf 7047258181) (lf 3506559)) (node (node (lf 118208171548823) (lf 123156980039726) (lf 118208171548823) (lf 118208171548823)) (lf 4228309023) (lf 140203773452463) (lf 1144013272338382900))) (node (node (node (lf 1105927) (lf 6346382606463792283672) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 96766553096206) (lf 127005875364007) (lf 127005875364007)) (lf 130856783577286) (lf 3211535)) (node (node (lf 11610988677) (lf 95667980976156) (lf 11610988677) (lf 11610988677)) (lf 131403384971407) (lf 15101305045) (lf 3391835)) (node (node (lf 46730922074131) (lf 139648580960286) (lf 46730922074131) (lf 46730922074131)) (lf 135801968320663) (lf 7986815079) (lf 864780748853870616)) (node (node (lf 7896026205551422750854) (lf 9371900851529957670964) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1581121) (lf 13724904574675183108148) (lf 1008922871206674499))) (node (node (node (lf 13356032135) (lf 6641602569237720039448) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 1228822) (lf 3154485291) (lf 3154485291)) (lf 16309199059) (lf 3473693)) (node (node (lf 96216999387271) (lf 105563585773596) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 1827031) (lf 3260777)) (node (node (lf 86321931657349) (lf 100067101294636) (lf 86321931657349) (lf 86321931657349)) (lf 417835) (lf 15503777959) (lf 13087506460)) (node (node (lf 10478164998020038557708) (lf 9371900858127027437632) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 117111478853765) (lf 13798732086115580952630) (lf 1144037463741677664))) (node (node (node (lf 110511187435657) (lf 7896071238244798824472) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 130853695766576) (lf 59926672416781) (lf 59926672416781)) (lf 1098995421161226388) (lf 3457325)) (node (node (lf 44531361898509) (lf 6641602572536254922782) (lf 44531361898509) (lf 44531361898509)) (lf 16308953267) (lf 1892581) (lf 3309943)) (node (node (lf 1237015) (lf 8264961095818015064110) (lf 1237015) (lf 1237015)) (lf 499765) (lf 1941613) (lf 11544059948)) (node (node (lf 999903581552427150) (lf 139652339056726) (lf 999903581552427150) (lf 999903581552427150)) (lf 57729259987013) (lf 2007273) (lf 7822131135164449013776))))) (node (node (node (node (node (lf 1106053) (lf 7822194185559232315408) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 90169080578056) (lf 1351843) (lf 1351843)) (lf 57729259970569) (lf 2089087)) (node (node (lf 5033287691) (lf 109961363914776) (lf 5033287691) (lf 5033287691)) (node (lf 97318390292645) (lf 127556503011396) (lf 97318390292645) (lf 97318390292645)) (lf 12618104422856248672278) (lf 3195187)) (node (node (lf 44531361882121) (lf 6715398556030482104350) (lf 44531361882121) (lf 44531361882121)) (lf 64324987412501) (lf 1925351) (lf 3375485)) (node (node (lf 47832447000599) (lf 8265006131814288850990) (lf 47832447000599) (lf 47832447000599)) (lf 12953559213) (lf 15906676909) (lf 11677319203))) (node (node (node (lf 2483200005) (lf 8265006115321614434320) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 108861046964236) (lf 30239724199943) (lf 30239724199943)) (lf 120960239304844) (lf 3195139)) (node (node (lf 95118293049483) (lf 6641602571436743295004) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 134152230699056) (lf 26941189316623) (lf 26941189316623)) (lf 1827037) (lf 3260743)) (node (node (lf 936845489248239752) (lf 7896071241543333707806) (lf 936845489248239752) (lf 936845489248239752)) (lf 3691405335) (lf 15906709733) (lf 819744752043212816)) (node (node (lf 118208171532435) (lf 9371765743541136310324) (lf 118208171532435) (lf 118208171532435)) (lf 12953575607) (lf 7986896947) (lf 12214362166))) (node (node (node (lf 2617434119) (lf 7822122132363240767512) (lf 2617434119) (lf 2617434119)) (node (lf 15637733513) (lf 96766553096206) (lf 15637733513) (lf 15637733513)) (lf 1712209) (lf 3522833)) (node (node (lf 25839664226315) (lf 8264952078723155656732) (lf 25839664226315) (lf 25839664226315)) (lf 8781505959783715618958) (lf 1810589) (lf 3473761)) (node (node (lf 46732801155093) (lf 9371729710346070769708) (lf 46732801155093) (lf 46732801155093)) (lf 1107989974220062870) (lf 7986798631) (lf 10939990040)) (node (node (lf 84122774184073) (lf 105565330604086) (lf 84122774184073) (lf 84122774184073)) (lf 565315) (lf 16443416757) (lf 1144030862041055299))) (node (node (node (lf 84122371432583) (lf 7084333434206809341976) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 114360215797796) (lf 15772000427) (lf 15772000427)) (lf 8929188018558074372242) (lf 3440927)) (node (node (lf 96217938911371) (lf 7896161312436369653788) (lf 96217938911371) (lf 96217938911371)) (lf 12953460881) (lf 17114587295) (lf 3244399)) (node (node (lf 117110136316053) (lf 9371810775139363586092) (lf 117110136316053) (lf 117110136316053)) (lf 1564851) (lf 15638257865) (lf 1008895937332641822)) (node (node (lf 120958896808076) (lf 116561655005256) (lf 120958896808076) (lf 120958896808076)) (lf 8412670170696942895236) (lf 17114783959) (lf 7822104113566684741648)))) (node (node (node (node (lf 1597573) (lf 8264925050528321617936) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1114120) (lf 1351717) (lf 1351717)) (lf 1044949476249747652) (lf 17114783983)) (node (node (lf 93468018966667) (lf 9371909843336049639448) (lf 93468018966667) (lf 93468018966667)) (node (lf 103915728511141) (lf 1900648) (lf 103915728511141) (lf 103915728511141)) (lf 135804116164759) (lf 3277113)) (node (node (lf 10035389090457605750796) (lf 95668115193886) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 64324987297813) (lf 1990891) (lf 3473789)) (node (node (lf 47832447049751) (lf 109962840309806) (lf 47832447049751) (lf 47832447049751)) (lf 12684992669) (lf 69826438291503) (lf 819754099167117364))) (node (node (node (lf 13221568645) (lf 109960827043856) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 129751768203276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14966988999) (lf 3293443)) (node (node (lf 95117487743109) (lf 94568469331996) (lf 95117487743109) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 127557308317776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1810525) (lf 3391829)) (node (node (lf 10109185075051545919507) (lf 9371846796239801221150) (lf 10109185075051545919507) (lf 10109185075051545919507)) (lf 7986405399) (lf 16443613413) (lf 1008913528579162128)) (node (node (lf 118209782210711) (lf 9371810779537410097204) (lf 118209782210711) (lf 118209782210711)) (lf 12819292335) (lf 1108019665060905138) (lf 12885450816))) (node (node (node (lf 11208302727) (lf 9371648634557661675544) (lf 11208302727) (lf 11208302727)) (node (lf 15637815433) (lf 107762072190996) (lf 15637815433) (lf 15637815433)) (lf 1712273) (lf 3277079)) (node (node (lf 25840603750407) (lf 7896026204447548293148) (lf 25840603750407) (lf 25840603750407)) (lf 26941189365777) (lf 6510338079) (lf 3162467)) (node (node (lf 83418980840614172431630340) (lf 7896017206044386557996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4362510361) (lf 15638257863) (lf 819744752848519196)) (node (node (lf 84122707067016) (lf 117659958689846) (lf 84122707067016) (lf 84122707067016)) (lf 1614019) (lf 69826975260727) (lf 14362001475))) (node (node (node (lf 13490004103) (lf 7084360455804573614104) (lf 13490004103) (lf 13490004103)) (node (lf 1417261) (lf 1359910) (lf 1417261) (lf 1417261)) (lf 12544308438262509879316) (lf 3178789)) (node (node (lf 10671480967) (lf 8265105201110486532124) (lf 10671480967) (lf 10671480967)) (lf 3691405331) (lf 1585320401457348688) (lf 3482023)) (node (node (lf 117110136283269) (lf 117659287601196) (lf 117110136283269) (lf 117110136283269)) (lf 1548349) (lf 1908937) (lf 1144003926154002462)) (node (node (lf 1288081174635470870) (lf 123158724870216) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 12027736550504384708614) (lf 16577650871) (lf 6641530507245635469328)))) (node (node (node (node (lf 1204363) (lf 8264952072126085890064) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 114358336749576) (lf 15369347237) (lf 15369347237)) (lf 1044949476249731208) (lf 17114587327)) (node (node (lf 24740957888523) (lf 6715326497336932417564) (lf 24740957888523) (lf 24740957888523)) (node (lf 6936768500368374268044) (lf 2015350) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 999917328870719638) (lf 3506491)) (node (node (lf 97316511015049) (lf 98966650126366) (lf 97316511015049) (lf 97316511015049)) (lf 846776247694688404) (lf 1990819) (lf 3383707)) (node (node (lf 118207768879251) (lf 8265105211006091182126) (lf 118207768879251) (lf 118207768879251)) (lf 4362592287) (lf 140203773485231) (lf 1008913530995081268))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 9002803818478277361676) (lf 12282290311) (lf 12282290311)) (lf 16040730767) (lf 3514795)) (node (node (lf 11611021453) (lf 7822203199355556839452) (lf 11611021453) (lf 11611021453)) (lf 91277957943850287122137102) (lf 761941) (lf 3424599)) (node (node (lf 14161207443) (lf 9371909846634584522782) (lf 14161207443) (lf 14161207443)) (lf 65424633159703) (lf 16443547813) (lf 1144003925214478352)) (node (node (lf 7896026205551489900690) (lf 9371846808334429126708) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 17114325167) (lf 7852564565) (lf 13423370312))) (node (node (node (lf 13355835527) (lf 7895918115857467949080) (lf 13355835527) (lf 13355835527)) (node (lf 127555161342088) (lf 134150351650836) (lf 127555161342088) (lf 127555161342088)) (lf 5839167571) (lf 3375389)) (node (node (lf 96216999387275) (lf 7822284264148849655836) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783085) (lf 15101321431) (lf 3309923)) (node (node (lf 99516339626131) (lf 7084369473998944649260) (lf 99516339626131) (lf 99516339626131)) (lf 499755) (lf 16040911015) (lf 10469269532)) (node (node (lf 1279055281468375052) (lf 8265042170506912530496) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 14295834821) (lf 13798732086116386390102) (lf 15033172035))) (node (node (node (lf 110511187370117) (lf 100065759117336) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 114361021104176) (lf 59926403964941) (lf 59926403964941)) (lf 1098999269653364932) (lf 3326247)) (node (node (lf 1187857) (lf 9371954881531346681884) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 123709958095056) (lf 3228023)) (node (node (lf 7822230218758660702340) (lf 8264952088618760306734) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 532541) (lf 16040960235) (lf 810742501865848876)) (node (node (lf 122056462221454) (lf 123159530176596) (lf 122056462221454) (lf 122056462221454)) (lf 14430036103) (lf 140204310192311) (lf 9371648630159615164432)))) (node (node (node (node (lf 7158066364012550996100) (lf 8264961079325340647440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 81373255860236) (lf 125906229502117) (lf 125906229502117)) (lf 15906611409) (lf 1843393)) (node (node (lf 24740957888517) (lf 8264852999531353325596) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709974640019669132) (lf 9076590809066900946982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 778333) (lf 3408193)) (node (node (lf 936828446616682632) (lf 100066161770526) (lf 936828446616682632) (lf 936828446616682632)) (lf 9002857884217955877012) (lf 7047258149) (lf 3539327)) (node (node (lf 100615582834823) (lf 9371954891426951331886) (lf 100615582834823) (lf 100615582834823)) (lf 8523341879) (lf 16040911023) (lf 864791194952532022))) (node (node (node (lf 2617319431) (lf 6420169582758764707864) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 114358739402766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 122059750949006) (lf 3244303)) (node (node (lf 11611119757) (lf 9371729701549977747484) (lf 11611119757) (lf 11611119757)) (lf 7010555477762724118670) (lf 1843421) (lf 3318163)) (node (node (lf 29139004465171) (lf 6715398563727063498796) (lf 29139004465171) (lf 29139004465171)) (lf 855784546461073558) (lf 7047274535) (lf 864774695835664408)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (lf 1441187619047702576) (lf 16443662549) (lf 1008922877850550356))) (node (node (node (lf 1122313) (lf 6715389545532692463640) (lf 1122313) (lf 1122313)) (node (lf 7181033515) (lf 6494001593950499291158) (lf 7181033515) (lf 7181033515)) (lf 14295916691) (lf 3490077)) (node (node (lf 9731956871) (lf 9371810766343270563868) (lf 9731956871) (lf 9731956871)) (lf 106114751783057) (lf 17114587351) (lf 3309929)) (node (node (lf 99516339658901) (lf 9371765739143089799212) (lf 99516339658901) (lf 99516339658901)) (lf 1414164371881738282) (lf 9076870068535266164902) (lf 810737553727979550)) (node (node (lf 103914386137229) (lf 117660629778496) (lf 103914386137229) (lf 103914386137229)) (lf 125907571875973) (lf 17114783987) (lf 17046986878))) (node (node (node (lf 13490135177) (lf 105563317338136) (lf 13490135177) (lf 13490135177)) (node (lf 59926403915789) (lf 134152230699056) (lf 59926403915789) (lf 59926403915789)) (lf 1098999269653250196) (lf 3359023)) (node (node (lf 26939175854089) (lf 6715389548831227346974) (lf 26939175854089) (lf 26939175854089)) (lf 16308920467) (lf 1925349) (lf 3342711)) (node (node (lf 30238247673875) (lf 100067235512366) (lf 30238247673875) (lf 30238247673875)) (lf 4094009373) (lf 7315742765) (lf 810743601377476654)) (node (node (lf 303139) (lf 139653010145376) (lf 303139) (lf 303139)) (lf 40136939708425) (lf 16510779624) (lf 86871082516496))))) (node (node (node (node (node (lf 1138821) (lf 8264916043329066860560) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 107761266884616) (lf 1368227) (lf 1368227)) (lf 57729796874249) (lf 1720444884563640414)) (node (node (lf 9597722763) (lf 116558433779736) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 1622086) (lf 97318390292621) (lf 97318390292621)) (lf 12618104422856248573974) (lf 3277107)) (node (node (lf 44533509398541) (lf 7084333437505344225310) (lf 44533509398541) (lf 44533509398541)) (lf 3557072917) (lf 1990887) (lf 3391869)) (node (node (lf 30238650327059) (lf 105564793733166) (lf 30238650327059) (lf 30238650327059)) (lf 12953559197) (lf 130307833233580) (lf 11678277678))) (node (node (node (lf 4630814725) (lf 105562780467216) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 114358605185036) (lf 56628540203047) (lf 56628540203047)) (lf 129756332327052) (lf 3219847)) (node (node (lf 10537246859) (lf 6715389547731715719196) (lf 10537246859) (lf 10537246859)) (node (lf 61026184060943) (lf 135251742343216) (lf 61026184060943) (lf 61026184060943)) (lf 1810643) (lf 3293511)) (node (node (lf 1543675923) (lf 105563719991326) (lf 1543675923) (lf 1543675923)) (lf 4228309031) (lf 16443580645) (lf 864780748316999696)) (node (node (lf 118209782145171) (lf 7822284277342989189172) (lf 118209782145171) (lf 118209782145171)) (lf 12953575599) (lf 16443662547) (lf 1008911880586788928))) (node (node (node (lf 4765048839) (lf 7895909108658213191704) (lf 4765048839) (lf 4765048839)) (node (lf 11879620745) (lf 90169885884436) (lf 11879620745) (lf 11879620745)) (lf 53331750363153) (lf 3391763)) (node (node (lf 17043571204103) (lf 98966515908636) (lf 17043571204103) (lf 17043571204103)) (lf 8781505959233624260750) (lf 1826911) (lf 3490145)) (node (node (lf 29139004465157) (lf 6715425585324827770924) (lf 29139004465157) (lf 29139004465157)) (lf 4362526773) (lf 6912794663) (lf 10201096216)) (node (node (lf 84122707067016) (lf 109963377180726) (lf 84122707067016) (lf 84122707067016)) (lf 581699) (lf 1103514964915290292) (lf 1008923970718318659))) (node (node (node (lf 9731907719) (lf 8264925054926368129048) (lf 9731907719) (lf 9731907719)) (node (lf 11745452171) (lf 1343524) (lf 11745452171) (lf 11745452171)) (lf 1744981) (lf 3473695)) (node (node (lf 10671480971) (lf 8265096193911231774748) (lf 10671480971) (lf 10671480971)) (lf 864788446912544912) (lf 1843297) (lf 3260783)) (node (node (lf 99516339626117) (lf 116559775957036) (lf 99516339626117) (lf 99516339626117)) (lf 1564843) (lf 1908967) (lf 10603487262)) (node (node (lf 990895282651824268) (lf 9371900862525073948744) (lf 990895282651824268) (lf 990895282651824268)) (lf 1630279) (lf 17114783927) (lf 83572547584016)))) (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 127552476479496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 936859236700815496) (lf 17114783967)) (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 1933420) (lf 103915728511117) (lf 103915728511117)) (lf 135804653068487) (lf 3359035)) (node (node (lf 10035389090457605750792) (lf 9371729702649489375262) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 99517816152213) (lf 1925315) (lf 3506557)) (node (node (lf 84023517546404981246148614) (lf 7896161322331974303790) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564735) (lf 1648378493627318318) (lf 864790095440904244))) (node (node (node (lf 10000375941) (lf 116557896908816) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 134149814779916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16040730823) (lf 3326211)) (node (node (lf 9731940485) (lf 9371720694350722990108) (lf 9731940485) (lf 9731940485)) (lf 91277957943850287122169894) (lf 6510321749) (lf 3424597)) (node (node (lf 10134659219) (lf 116558836432926) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 15906676933) (lf 9663963152)) (node (node (lf 118209782145159) (lf 7822320306140008218676) (lf 118209782145159) (lf 118209782145159)) (lf 12819292319) (lf 2007157) (lf 1144019869408149568))) (node (node (node (lf 13355786375) (lf 6641539518842936737816) (lf 13355786375) (lf 13355786375)) (node (lf 96768164659336) (lf 108861583835156) (lf 96768164659336) (lf 96768164659336)) (lf 14027399313) (lf 3326231)) (node (node (lf 9961376916589078724614) (lf 8264961085922410414108) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 35737416622097) (lf 8523604055) (lf 3195235)) (node (node (lf 86321931657363) (lf 8264952087519248678956) (lf 86321931657363) (lf 86321931657363)) (lf 171527438237720) (lf 15638257831) (lf 864780749122306076)) (node (node (lf 10268885128) (lf 123157516910646) (lf 10268885128) (lf 10268885128)) (lf 1630403) (lf 69826975162455) (lf 1144031961552699459))) (node (node (node (lf 84122371432581) (lf 7379508360984463310872) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131661) (lf 129753513033766) (lf 26941055131661) (lf 26941055131661)) (lf 117112149942421) (lf 3195173)) (node (node (lf 11745222791) (lf 117658213859356) (lf 11745222791) (lf 11745222791)) (lf 7717969971) (lf 193520556818512) (lf 3277173)) (node (node (lf 6641530511650192507012) (lf 9371909854331165917228) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362575925) (lf 7449976939) (lf 1144001175226966046)) (node (node (lf 1288081174635470862) (lf 139651399532616) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 14430052551) (lf 140204310421687) (lf 7379400270195359711248)))) (node (node (node (node (lf 1335435) (lf 98965710602256) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 127552476479496) (lf 12148056197) (lf 12148056197)) (lf 1486246156182241290) (lf 1148553160883421374)) (node (node (lf 15944059559941) (lf 7084261378811794538524) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709976289488486564) (lf 134156257230956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1108007568553951382) (lf 3522875)) (node (node (lf 97316510998665) (lf 9371756724247253647390) (lf 97316510998665) (lf 97316510998665)) (lf 1098981675319574692) (lf 8929278100447367282850) (lf 3408255)) (node (node (lf 87421443301511) (lf 117659421818926) (lf 87421443301511) (lf 87421443301511)) (lf 8523358271) (lf 16040943791) (lf 12080021539))) (node (node (node (lf 13221666949) (lf 139647641436176) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 90169483231246) (lf 15503646887) (lf 15503646887)) (lf 14966907023) (lf 3547567)) (node (node (lf 95118293049477) (lf 7895990175650529263644) (lf 95118293049477) (lf 95118293049477)) (lf 97318524510375) (lf 6241820701) (lf 3490135)) (node (node (lf 945853788350218387) (lf 123155906297886) (lf 945853788350218387) (lf 945853788350218387)) (lf 100617327796375) (lf 15369543845) (lf 810737553325326360)) (node (node (lf 7896026202252887867526) (lf 7896161325630509187124) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 17114325151) (lf 7852564533) (lf 963886879429279828))) (node (node (node (lf 11208417415) (lf 86871619387416) (lf 11208417415) (lf 11208417415)) (node (lf 127555161325704) (lf 91269397528596) (lf 127555161325704) (lf 127555161325704)) (lf 5704933395) (lf 3391773)) (node (node (lf 9731956875) (lf 7896071240443822080028) (lf 9731956875) (lf 9731956875)) (lf 97318524526737) (lf 1843423) (lf 3342691)) (node (node (lf 117108525670547) (lf 7822239236948668891180) (lf 117108525670547) (lf 117108525670547)) (lf 516147) (lf 16577781959) (lf 10940022812)) (node (node (lf 1279072875734867988) (lf 109964048269376) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 15369576645) (lf 13798732086116386258998) (lf 15033983072))) (node (node (node (lf 13490004101) (lf 9371765728147973521432) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 1441840) (lf 26941055082509) (lf 26941055082509)) (lf 990909030104334484) (lf 3309867)) (node (node (lf 9346855575561) (lf 139648446742556) (lf 9346855575561) (lf 9346855575561)) (lf 16308936883) (lf 942183) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 98967723868206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094074925) (lf 16040943787) (lf 819749701120606252)) (node (node (lf 122058542669974) (lf 139652204838996) (lf 122058542669974) (lf 122058542669974)) (lf 8486466154191170060422) (lf 2023669) (lf 6346391609265000529936)))) (node (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 90169349013516) (lf 125906229436549) (lf 125906229436549)) (lf 14832771213) (lf 17047486656)) (node (node (lf 86321394720907) (lf 86871887822876) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709976289488437388) (lf 135251071254566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 761939) (lf 3506497)) (node (node (lf 7674638247921714299016) (lf 9371765731446508404766) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1098981675319459988) (lf 7852630117) (lf 774708755769425936)) (node (node (lf 118207768879239) (lf 139649654702126) (lf 118207768879239) (lf 118207768879239)) (lf 4228243487) (lf 17114718383) (lf 954863187500105782))) (node (node (node (lf 4764803079) (lf 6715317487938654404632) (lf 4764803079) (lf 4764803079)) (node (lf 11879637157) (lf 1163278) (lf 11879637157) (lf 11879637157)) (lf 130855843971214) (lf 3326223)) (node (node (lf 6346382602072256233604) (lf 7084360458003596869660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8781505959783715651750) (lf 15101304989) (lf 3375457)) (node (node (lf 46731190509587) (lf 7822203208151649861676) (lf 46731190509587) (lf 46731190509587)) (lf 1107989974220161190) (lf 7986864231) (lf 954852741401444376)) (node (node (lf 1677910037) (lf 9371909858729212428340) (lf 1677910037) (lf 1677910037)) (lf 12953575601) (lf 16443662517) (lf 14227767331))) (node (node (node (lf 13745036271623) (lf 7822194189957278826520) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 9076590800270807924758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16309215443) (lf 3522845)) (node (node (lf 96217938927759) (lf 7822320292945868685340) (lf 96217938927759) (lf 96217938927759)) (lf 12953460909) (lf 14967038111) (lf 3178861)) (node (node (lf 117108525703317) (lf 7822284272944942678060) (lf 117108525703317) (lf 117108525703317)) (lf 1564861) (lf 197919140266084) (lf 819744752982736926)) (node (node (lf 103364630315148) (lf 9371909865326282195008) (lf 103364630315148) (lf 103364630315148)) (lf 15369674949) (lf 16577880279) (lf 17046683715))) (node (node (node (lf 7379382255801213173892) (lf 9371810764144247308312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90671650296583557193433100) (lf 135251742343216) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1761367) (lf 3408175)) (node (node (lf 44531361898505) (lf 7895981169550786134046) (lf 44531361898505) (lf 44531361898505)) (lf 8929043885775664726162) (lf 1990885) (lf 3449251)) (node (node (lf 47830433718291) (lf 9371765740242601426990) (lf 47830433718291) (lf 47830433718291)) (lf 499757) (lf 7315693613) (lf 819750800632234030)) (node (node (lf 319523) (lf 76974940848136) (lf 319523) (lf 319523)) (lf 57729259986953) (lf 208914994790460) (lf 9371657637358869921808))))))
set_option maxRecDepth 524288 in
private def p23852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158628d85608da7154c1fb46d1938e22141a489b28d9312a421e46c7875a0cfa04fc09f00391af626c81f88d77138c1db81f88c931924001455b8ab60fda35cc54d07ed1aae25984ea8b4f2bac2d3410d86fa0432351c2071645083e2628af683fb07f4107422b83fe08aa1f6c3c707d9197e351865e8c8b1a8c32246998d921b1a317c6990c5d18fe34c863e8d0b1af4342462d8d7a18b2353c6bd0d4d190e37686428d0f1c2434346478e12191a096c7090259128e38a84a28c571ba431546a98dd21be220bc6f7082d0bc638182f08c431c0431044f98dae13e234ac6d509f11a4e36984f88d231b4427c44a38d72128a343c6bb0945105e35484168d0b1aac20b435d8d2a0d7233bc69306b9191e348835c85e31a14178462b8d0e0bc212fc67704bd04b6323812c800718ac00146298c52000a310c621000518b631680028c5f18bc0014b958a1a161a27ac4bf09e9151e023854696d308145b44b39874e2ce2135c20904d50886102822087ef0f3c1fb42ff84160bfa232c3d108c92b5e1c08ad696f313845bc4b878aae2e1a585c05b16152e4e1b48367067d0a7e0c8801c85330a641b1829e972304e40e54b8f894a10f2572c3ad15c9197632e835d0d921a5259bc4dd166d2e3626d849695b3131456c46ad8e121ab25c5c20704a5169e2d384ab026a11925b3c133095511c62388b66845f07fc1174b7d83fe14f45be423d80ae081c19d823c971303a400e422d8a7a08b25bcc59f166d123e2478b788ceb19d427c86990dad10de21b84aa970f0f3c02c849107ed1b3e2c784f90dc61c0c3674b85898211e259fc3970c9f132c59f40018a7e15bc2ec86f30dfa1c0c34c86cf0c9e13e4000818e8dcb1bdc372468f8e2a1a3c1ae422d83fe08b25c1c56d00fd11f62f6834288f711ec253847c970317b424c43e5879a0f925bfc4c303c12df6194822e96f715bc2c04b79891212aa5bbc5dd0a2d2dd638186cf09f11bc638086f08bb7195c33145d784d20daa27bc5db09ee175a2a3c1ff0a8e08ba116c2a504590a3e1db84e503ed0a1e147828706d52d3e28685a089370f3c2058b4e89331264254849a8c73116424b4533879a14ca1a2c6bd0c710d0e1a18365068914760fe851c8c7b1bdc31e4b73801200140d8464d800a06ca18fc6e90c9905b610b816d06370c7c1b0831a9293136c1f7849283730dd41bf8948836b06e400881b496e30e54266862696df29440df8a5a96db04bc0b74ad9802a029c56c467b8dda19ea5b5c25b05652da629b822096cf11bc2554b65810e02fa5b1c0e700392d861d6833c96bf04bc0d944fd89f613f42d04acf959e0aca5aec52f16052d6e04380f296b3136c255470786ba1c1c3824aed95da12aa2acc207047b156411e469786ba1a8c34b4b0d87662c3227ac4d909e92d5e10482630039184e30685a087d70f1c1f542b98572184c2d046ef8dd21bba5aac2f306d52d4e01b817096a3081c2aa85168dff01245a446d98d9a1b62234c4690e161abe37f86ae969f00b41f247078e2a1a3a318c7070c622d3636084ea8a770dd42ff43e98a760f1c1f4428985120daa5a5c4d709e9169e2d384aa8a3b0c1c28e8025041d19c61a786710e021a225a4c261011603ca5a3cb47020e03e451e4b47943204045134b45825e05c25a1c19b09be07ea569c3af15a5189e31384ea968313041ea8424965b0e4c596466586ea12c4264863389da189e1de86c70d921a7a0bcc4850c6619920b9c173001205e2312c0030c4e189259fc4ed167b182c59dc7130d7d2ce616a8af88ca71bfc3294b37876a185a59ac341092e0bcc22c8176966713042144b3185e60cfa597c03702e92cb61ba83bc965719bc345468d8dd21a32593c3cd164d2ca622c84aa964f11241f24b19898212aa216c42d091612aa337c7030cdd19ae109801c8c6f19ac27686370d95198658c8660964b16241614b23847a15542ac86169643081c11e4aa187de2a8258fc12f03612c7613082d305852c6e1c68ab296331c5435f4b1782d2055c00e4b1582a6058c00e4b1384c20b0a559c4c315652c462608476961f0e1416f83c2961b138c07881f89617081c2ad823c8c931ba432446e18dee1b82358c7150d612c2632b86c08cf31c2433c46b7958e1b0235ac6c90d6d18ce31986b4960f13141c381e4882b15b420a4ab7898a2ada582c26115dd2c0e2ba858696030b641e14aff84c20afa31ac6350e1d2bf6047857b15e52bee389870495f30e141e14af78172079257ac20904160daa579c26105352bc634e86578e12195a577c21107120a52576c13503ed2bae1e884aa95d311542424ae7827216bc23c4ae585e62b8e130838906d52b8625c81d695bf2b1c34e4add871605740f14adb84220a7256cc1e503c20e2c0ba4ad78972180256ac16503a12b4e0cc81f68a6714cc1f24ad18cda1b3638086708d4318dc35046238c461b3427c4acf8c162b3638c86818dda1a0233ec7150cf92b2e097801c9593116423c4ac78e121c1a562c69b15871c543304ac18e3619a636486688e271c543894abf811e0a6a55ec3c306c20cfa55dc38307852ae638987150d352ade05e838d03c92ad61c9837305960ef404d869f03b218d631a865c821b026c0ec810d0cae1c243204ab382be078a558c4b306e6075a557c4cd072a07b2278c07d03a113be278849d09dd) (q (ReplayFast.packedGroup 6 0x17be2f7851699cb13046724b1789862c5a67bc2650af133d6224842699e716bc6674ad18bce2de2117cad1045d33c626881ee99df11245a04ced889210a2675c0cb030207aa674c5950af1339e1d7836a99cb0f542114bd387162f4a671c18d19c313440f64cdf871205ac66ec0bd03cd336e0b2847a99b305ac6674cd78432095a66ac4b91885334e1798231067d33461eb8538999f0f5423d423b8a2e178411d833e999b0da414e4ccb85e62f922f5c5b116e917862f085eb0a2d332609c82e90631331e33e869a97370bcc5cd4cc58716078a661c21104ad3306130829699730fbc24c422d880208b256cc00715b132d62e28cb898e7132457443eb859e31ca01fc03f07d5308e1d88c22986f118461b4bd989a62f625f3c38b17cd2f561bc8bd497cb0e245f2462b840618aa178c20305e1097e100825e882f0f2420b468587921a12658c4d319692f361ce8bcc9927135c6584c918702324a309c4bd192115462a88612981712d46054bc9871a2f225e9c4c317a532fe1d486bc8ab70e1c559455789c6155a02dc05b0ab52da601c8b68997b0ea462b447383ce11cc2154b1783c607940438b16997705a40f34cb985e605ac18c4cb789a61c143888ac30e261a840f78c21054e2cb265ac3a30c112f861c084b90cae2b1c0eb8be115ad32ce25a81430702075a5b0c23116c12f362678bcc9963112c2204caf89a62b0c38981ed065a18222abc3b301e207ea244c55709120fda656c4cb09d514ce2998424995702c460d4ca981662dfa653c3af05e60664652c5e70681328e26486aa8df306b437c417982f207b2650c38b1565053604180230299327e268818303d932762718c9b81c207e264cc4eb16772cec3044bc5875a2f1264bc4a509522fc62e28bf0992b06641d7833c86c30da41b08211052d2f7615f82c3010e2f72649c4b903b132462258428990f321c2204c8f806e11c42974c8d898a0792645c38103b132261d589d6990f2d6c02a843a96ef178c5bb46d7876e1b5a594c4c1165132162608bac9907112421e47ed99061f8c0a187ec9907052c0a287e08c2715d430946b78d6e180a2c8c6e50b2132060d081ca87d70ff41f54c7f89a607ba324c4b90702180a0a6c649029931f620c829a98f70f3c21d4c77834231da63cc5030a22161a63bc5ed068131d6407882718e70b2c4044c718a4a161a189c035062531be01b8b6c98db15d45a84c6b840a081c1284c6984360a52633c05d049d31962668c4a98c705940e64c6189be17b40d6849698bf12cc5ea4c5d834a06ac00e4c39899612cc3434313862630e262dc3af09be06b40fb4c59875e06640f941f589be066c0fa4c5789be066c0fb4c55875e06a40f94c538966310a628c4b318862c242754c4f8966310c58484ec8c8b19143654c4d8172079a625c1ef189319842754c478e262b0c1d18c2103de16240608442988b136c2214c4386fa026c0ec4c4189961334494443f81ba0fd421f446d88aa11b261fc15d063530f62268424987714b42c3850d0b8d30e629a8220846708cc12742c589b60fd422142c18b3e0b141b382c0986f136c0ca849696ff057c5bf4c1b8716306a61ac5e516f130ce1188342984717d46114c31846230be5c982be985b067c0e74c2b897e2b7255ccab90c1130a605981e0984f19f41564b01874e2c02612c3f50879305e60b870a984706841a04c218746134c3054c1f874e0b741e14c1b82ba077a5f0c13917c12d3e1d38c1a8b53141c5a741318b5204c2592c0c116491a0e3348682983b02cc5834c1b85ba2aea60cc05d04a5305e357846c982b08e45b04c138c5a1a52608c3970c11303e1d283c2981b038c15e4c0b86f616e43004c098d6a1212603c21105ea0c52602c0ad01420072601c0d7011930061708211049d2ffe03c81d097fb0bcc18c452f8a5e0f925fdc17703a12fe62e4817b06852fde11a833c97eb2b7c3014bf3816a04925f8c16508f12fbe22e813697db01a40e74beb870212e45f4c57b0c052f9e0ae831897cb084418b4be388b212525f0c5af06312f7e0b2831897bb014c00e4bdb89b22b4a5ecc3a30c122f5e56081ee97ab05040eb4bd382d6078a5e8c2dd179f0e9c1614bcd8ba618225e5c0df05851ad635a871a979302c40f24bc782f617241a04bc584620af25e1c4bf03c92f06321866696572eec1848b2a95970144565413182620bfa36ec4df03ed19de15986810ced0d161a286dd0ac714f42b14bbd877e0daa29bc53717792efe26f81f880c715dc13540218042018a5dec03907c910ce21984aa88e700dc2394bbb861214840fe4bb985e60d02595cb2b069d2ede17983ad06812ed6252849697670e245794bb1832a04da5d7c3a715752eb622c8b58971b11645c64bab860e1474595835097530e141e18ba786ce0a6a5d2c4db08812e8e27181f6974305745cfc38b173b13140f1422d8a7a08b25cdc3af06812e6627586870d812e5e179831496fb09a428b40898aee02241354b2387620daa57bc657156115861b181e4808b01145be422d8ac208b238ac4e70c3d1c2627281f88e07056409b4629875e07ea068c62901a11c061c381e28df30ebc0f946f785ea04da376c81f031a20ca31ec4c503c118a631e86288dd3130421245338a5e10a2239c4730a651b5e27281fa8dab138c0fa45618db21582116c0430459) (ReplayFast.packedGroup 6 0x4ee0bd8ae8825b05f409d812c95b717b453ac1ad0681246e2618cfc91eb02f445cc4c50851227644e82c91a463304479826115de15ec1ba8d4e913b354c44e8ae5113a0cbc586891b1af61a746bb837517651a8e27283b70d4522761c4832f11ea29d4108889d05e6179c1d88be717ca0c541a0833f0b8a16fc097805702e206cc00684dd1a52185a44ec611065e35ec34d869d15860dd456d88491172233c675889c94eb0844197838909ca0edc0fb8af51afa29d417985e706d62f9c5f2831519fe0cfc13285c50b7e155428b800d02e129d61978a751af235ea6bec2f5025e0c526bdc3bd06e635da6bcc32f0d3a35dc1b98ada9aef21241a588ce9aeb0dd43004d738bea185a6b8c2c7047e0b0a6b7c19b039535b626d805a9ad717140b2831a9ad306445b14d678b86086418d4d65885633b429b4d6386aa0ab22bcc5930af134461f7840e9a07026c5114cc7842e0c6a476c04900a20722197cba1198e0bcc6888d03065e0dd41188b61192a05ec0d08937072a0ef434d869d1586195c0f684d111d9331e6888d0306ea273c1c88cc69ac332c46afcac103d92f1e6588bc703d93576253842a92d7195c1688d5a91db25ac4764d5b8d3a0ef26acc20b1a3934466888d538c0a187a2f1c3970bc52c966108b2518fd35460cd85569a2334444fe4bb385a62eca688c3891a2205744734d11865e09841ba8d11059233044798aef0af6353e25c8d39811e180c68fc635192134461978d1115a20e444e74d1982f60d02688c375077a1a741978d1111e62ece563865709723244301808f0af62eca688c2d3065d33c62cf8d1e865f0cbc30f4adb958e195c5708ad7027216bc29c48f5933a2cb434e8ac70cae0e241ba88f509722f84648860306d2023c2bd8ada99bb12b456e4be7871208742e18316932b354c3004941958619f468c868e8e13134c68845e3995e1c1214fc197053d0cbe2f1899505e60ec469183751a6e18441de869b0d3a2b0c33c8ac70e120e2c0ae8be706d60c542d78259041a1804256849d03ce023c49b827f03de032c4a041eb94ea0dd41de869b1586266c4e7893712e207ac12d832f184d331e1de87098d3a195c3844995974229d46918375077a1a7432b85e30e1325c466a88f28bc7178c6918ca705e6308c308838906ea0ef434d869d15862b1c5f0870902ba2f9c66e8d388e13354445c45e38e12178c485c9370196266a473c0bd03bd178e53a83891a460dd41de869d158e178c0ae8cdd0c0216bc1088c3e8bc7266c53a8d2306ea0ef434e86570e121a6c56184e10bc6162466388e702722b8444e88cf065207aa2f1ca751a460dd41de869d158e1a6c5618d4f0c0216bc6ac86170bca178c4ca8cf11215356653a8375077a1a741c4836517c223ca2f1c69d0cae1a6c56183750bca35442f18ae08e130e241db8af509ca1c240fc81f7183603b40738191016e1f5c00e4709876e0e2457a88e702a2058438487d716c5355e6998ae091cf29d46918375077a1a74563837511ce14e2663c393056a331c5964d55843a170c18d4d538b5e2f924b5ccd512d50cbe197868e96c703b45b14d51913a35044764cdd895a33726a7c49d097207bc44e4d4d8972180a6a5cbe11a930ba43474d47873e07ba5c4c0ef17112b8e17a8ae29a8b12e41c08d3f03ad341e0758d069a87086c0b0831a989b059c6264d4181960e7c6784d3f8c6a2b5a69ec67b0cb534ee02781cc9a7316bc3004d3789ca2b4a613c393165a096c613869a9a6b05540b3801c9a672bc41de4d318332155a697cac5077934b656281ee8c230e4c1ca890a8c1f31740fb460d8aea0a5a134c269138227f43068d2f0bce184430785e50bf234b211ec23d039d34b6691837514ea0ef434e86570d362b0c6968d3112e233544798ba119d134c6674807d0422094c351c6a300a61c22697ccff1a46266c49b8393165a032c34d8ac303d607bc0bd84d1197227e2696c99b126e273c4fc80cb1a1d348e167899a8c1b27f44e082690c1a348a695c4c519d934a62aa82070a2e349e132836a9a470dd44cd82cf165a1a7456385dd18f715b42fe45e3827214e22eec5af0b8a180425a89f48a73084418d42699a4627f44e08c7b16f217dc2fc85e70a7231ec2fb85e30bba179c1344d2586d20d8c18b4d0781ca007229ccd0306ea25c44e783d707220ef434e8657158e335468384b50c0615ec10c853884d3340c1ba897119a2273c13483910af20ef42bd869d1a2e2b1c68384b50c05348e2cf89fc9a430bdc2d64ce9939e0d2c4474cd18fa61f5c28b4c7b8b3e33442c1858518f53346668826119d231ee270844916f231ec2f18d2091cf16bc2e2860115ae12d44734d21876a346a68fc3b501e22c7259bc5e5166d347617a801c99a308742b485c319a1346e1c48ae315ea0bdc28b4d19855a0cbc0f54d1786fe12e466a86350c0517ce32b8cd48bdf17cc2f74d1582aa00725becaf516fa0daa48dc3950722246a5a3c2cf05a2250253ac3931a2928ee5a38a2314ea03ec51d4d15872225ea589c3b51625344e17b836a9a23032c0f74d0f831a07aa666cccd063934361b58af504ca145a685c015036d342602486d69a0f23cc66c89f49a0b02f44794d0385a225c2680c21b053133061c482c9059e266c1088cc099ff13941db861699fb05ac0f34cfb8b36145a67cc2cf1659))) (q (ReplayFast.packedGroup 6 0x2c926ebc0b903c1253e1b78371129d25ee0d685568ceb07fc33a822a92eb25d41a3897a9bab37442e34dd386ea180a6e8c5df08be124a6e7c4c3175935f65b18d7d00390d8612d83770c8d05d6003801502e90c0e1d682310746134c5b08361067d0a0633c864706060a026c9c6630cce191c34082e91b260ab22d5c2130b552b8615d8662861b0c345704dcd81520a726e5c017002603ca1adc3b109c217bc2c98616844f0d6c1748227055937262f286389b8f179c30b4dc58af60a626e1c39905d619722f7c4e10a2e17bc2cc86168563162415845ab81760a5217fc5ab08c20bfa6e0c2fb067d36fe1698231075a1c2a6dec4a50881118e23185ac9b7736c43054b839706093a6dcc5890c0d36de1c282df181d36965708ad7027236926dacd9f0c6a302a6d9c21300e6095a6d8c2bb0e2d36be10980bb05312be616f83a915f136b617c83409b5717d45bc4da9805207326b9c3b11ae5369e2b68254985f0eb411882d91b4e19a438d8cb1184217242c48c2e9b4f0b641d184d3065e07b4060817b1b47368c5e24da58b5e2b226d1c36916c10aee1c08da280c70aec0314abd84620b641d48abc856f0adc5c94b2595861c4c5e3836916490ad61308afd0e2e198c59242b1856a0d641584b8d83422e326d1c657158e2b846d0c30b15ad0c361868ad69b3f0de425b814b03ad2bf61c084b90cae2b1c57e4b2587462c92671c39b19c52bf66488afd0c0536760c882fe9b37195c0eb4d958b82145a6c1c371050133ee2ca8cfa9ac30c6401a831699d3134c1d181ec98ff0e8c657432f874631fa0f5c1eb161a07ac1978ad113fa0cbc0f583ad0462358449b432f9b060cbc67489e09b0707ac6c0c38316010cbe1978d8103d60b6455d4d8183d60e9c1974d3d8892137c1f780f10879345627280f10aae167c5bc8d098882110c2248b868a57099c053808c8a4f14ac293831a96230f54588421f8a5a161a0b3c167043e0c6a662c267011931361048207057d2f5e61083a309a62f5a613c2f30b8616fc11d459d8b2e167428b4b6580622d9260cc713183216246104c1987362b0c3898c7f0116030434782590585242e0d481a300390cce1cd8d4881170e742698cb1066607b2018c02f00620c6a031c08b00c51f6e684807e8fb313141c58c4c8faf195c621468388c212aa2eec3710779089e111833c83d71774113838b03d613941db8af504d334e469e870c83d71a0c134899b1b0217744b8890b13c2309c6ca81ea8e1b2f4c1c584c51742083c56c870c8d07186c2eec6830c3e0ea411384e303f2039c69c838b0bba1f643ed84c5041e1c3668a8cc48bbb266c1d082270d06187c1d4838b07860b246c1837f09c607e407380c11a72096c2628b07041e331404781550bba1f5c00e820504160c5a2eec2690bf60c4c2ee87050e1a19f43218c1888db16bc09c846c98330ab4084822318312b6e1d78ada9a7b131457549398b8a130c69e468384d2187c4b8899b1b360e944fe8d9b04b624e41668683126d366e4e7893913fa0dfc12d82cd126e032c3848bd90cc6199c323868106620ab2341c0cb0d052f1e26983a315861c4c5e34d99862a14d418c4d97875e0cfa673c059036d17fe1d785fe968f0bcc6734961968e25844c2417989a205e269ec16b15912f065e0810892c30b3c1668960850734f41414227844e23ca6cac3b1044628426c9c223067d36162988b02998f05846634227844e266c25c8ab51b05304e1cb83bc844f36144f04225844e08946094d8f80a206c26c2c99b070636141348d8f05e60c5c18c820d027236041c08ae10cb619ec4b8809b1b23096c13f4d8f93360e0c6c28d8304b6026c1be82691b02335432a865b0cf609fc10689cf062e0e646a44d8d95be0ef2197c32f13c129d61798a749b170ea40fc4d898982108a6c3c4e315a536166c185af1a7e23ca6c1c26912e1360616689708d07358438482230d0534fe69f8cd492730e7c1d089388d071a0c156454b8a92152a6bfc26105a60a5a10dc4b7043535f60cb86d49af712dc1b9821b8286075a0bec389043605f26bcc5550b41358626983a305e60cfc6a983618b9205ec6b0426984d20d844f04d639ac61802682cb630da928ce1c08ae086c328cc1b382df15de0d846824d7788be177c2df8d2082f311540bc4d5f8746134c6af8c208e170e8c3854d69887212626a9c2f3067934260258d089a9f138c69cc1f700a207e2694c38902ce02dc0ef4d2396c607ca1b0c21107120e041b08be5062a16bc09c8ad70c6a2b821b0c4b907020da41b08aef0af634e22a5c54b0c2d2d265a48b5b053534661f78cea99fb195c6484a3384d228cc1c483c313c133ae26d843a99bf130c66f4cc1800e03ca5fbc46509552ece26883a3179a06346af430f861e0daa57fc4e303ee35a40fc4ac18712086c0b38314946709a416f89e094230bcc2f3833e8c831904087499d80a22d22385c261057a2bfc06085890e1631fa4c5c3a9078522761d48aba90cf28cc50880f714890c7609c831c8e172b0461045ff83522fda134c3bb04d2098444e82d3017a2bba239c3d308d509a66a9889d07120cbc180826904222ecc1798be5062a04e4691837508e61c2c38886530d4233e41de8867133a262c1c780610bce34640e144738b5e18042ff84ad0af602f42394bb3865e33a20bec0b70529) (q (ReplayFast.packedGroup 6 0x1782602c00d18b92c560068b1496af00346024b51801a2d5a28bc00d16a1126e0068516803b003400e440b809e102c1fb8c8509351ade25884cb0d6d279e22a89b5896a305a471c8e3136a36d44f34e5d8056012c0e2807e9cb704cc576835f03c5356e1ca83730966076432b88671ab5323e2148c8f0849396667c8ac50e1119ae006829b052e021c33540af86d20d8c18a40ab801a028c057409f801a02ac04f4e57801a14c4636464d8012193272ac2c91649394e16885dc9ca30bc43474bcb84c22f2a727c4b1195937ee2588dfa95ef2bdc3604e4d84c20b5c1614e4b85920b0a5e5c3b3179539266258b71054e285a723c4df045d3916584821a9c870e945dc4e4181620a52580c37d04352bee1d18c9e8faf1f5c36046d9870e303a2b1c0df0df1143e3de8c4c845f037c117450195f63082279c393077908ae2b186d904550f361be827b03b1009e1c38b00801b0034013850f0a020f342794e3f870e0f0a71ec0df0d7538ee2588e1a9c7312cc1b98e2e9c6f12c41ba8e2e9a1b2c246264cdb875e06645dc4ca58b8a336a62bc2e5113930a626280b303cd2d2e1c18bfc95e30edc62b4aeb898a30a20e3c079038d283e17983b119490ff61fe8a0e95bf2b7c6054a5995e2075a508c2f3074a0cf23decb0909dd1ed61d08a168eb72a4c1848a668e831c1460544f3889213cc686472d8d8219865638c0a8a270ec450845098996304225ec4bd08962d2a279cab70b0d009e01387b489770ea45df404787860d9c14a4027808e009c5464047879a011c1fd8a8288ef007c5dd43cf95062a1c1fe8a0c848b13341cd8660801b00343ad422f876607e2006c477001a009c02383fb1519011e1e78a86804f0f3c543847707fa17e42fd8a0d15262a542a1824b048a299c5368027008e0cac1178bba88ef0f3454143d188ee28ca00dc2010406191a006c7b50a261cb41e884f30f7a36d425d85090f7a074c1e7801b001a0f34207807b0e8205c40a18a588a131cb427983d10f7a36d425d844f0f6913ce289850909e62a2a284c4d715d50f461e8872d0a11387e1c18cf585e62f823cac2e104220a62396c51309de1ed41e686c10cae2b1c6488649011e15ec67a45138a261ed231ac6590d5e11aa289c445079a0f3c2b6840c8a13143c28485010a26334225dc72d03d61e5223bc6350c910f461e683d10976387c23b8e358b5e04e46a24e1f879a0f4470f4e33811e347e68f864881fb29dc50680fd147d157e29e855e804310140104e318bd2124a717c395099a18ca716c69f1c571a643554e29828628cc713cb091945389626c83a903ed19c633885469c47009c5dd4e219a662ac255cc397099e2ae45d84e1f897611d259dc4cb1675387626084748c1f0ea43074e1b83020e6c6244ac989762b22666c3890422333270cca330bb607b270bcbd50bb6327a60bcc0b0b72305a687c37903ad33661d181f0998b0e8464c4cb78b8a336265ac39b1a1d317e1c58cb4989b0de462f446381d2331217ec2fd08c52f766268bdc988f134c6234b3d872632da50bc4cb167a13aa509c39707260e444bf44098a5210241f244019426100450b4e1586fe1802709c37d03b12e060d08b809c230dd45b84e0f86da180a35bc6b709d522a60a888a89c1b132c26684c91269382e25884ea8a1b032c2864d47899a2d325afc395193d2afe02b8b5e94372f846488369157d280e0658d46892b136c24a49ff80b20fda330c66109d9219e26686550cae2b0c36081ef020213b2081c86713fe280c0818a1a9c13132c3194e0786fa075a59dcb3b09d9381616782d11289380e1b2835f062d016e58586f900b53806099817098270814609491b8716246a381c45d0e052aa62028aa8807302ec01c84269bdb18dc1974d5986e60762609c209052d2ec61ba8c1291670e2c69a8d591bd922a62308bb0914722cc45482cf114522ce16882cd1165354e0d08d529bff12c46fa4dfd872e36326fdc4cb072e37d61ba8626807300e46fa4c99899632625fbc2f505ee2fda6fcc38b1ab20c6418b82051a6934362628422971705ec6244a01840a2e2a3b9c20514011c863b9872105961c7a3b9c2d1059e1dca057c0af00391c0e17a870297630bd45d84005800e00140794a3d89c233fc1db8b8703ed289e1c48d0c845b29dc5458a6d151a28fc1168a8294170d7c30b4a01840e093a4ffc0fd01f227fa07fca0101fe282c5134a19831a3122505c0f7141503fe07d80ff13fd198633081ec940328f450c8105140131262668c4903d92c8e1798b229bef05840a88b629beb0e240198037199934761c58af51a3a0daa6f9c3650c2d36361ba8d8d1ae932360598c8c9be313341ca8def89da19840f7450d873e3192135c50d04d537b60f3801d094e04da625c4cd072a312a685c00f1a15365607081f48b7b16f46ca4deb816a11345994de9875e32726f3c0e10d75371658a81d09a9b0e0432b8ac7192235340478dc49937138c1d48c9a981b08c46064afb95f6180a6f2c2eb06c1378e098836a99830124660807e9bc308c45c98bc49bbf015c5904d8f9bb6363a6eec0b702b6077a6edc015002203ca6ecc221006a074210bc21700e6093a6ebc4c502b6375a5efc5c517bd183e26f860e91cf0e3447342b5870a0e9c16a82b49977130c1c680b7197533b62608cec8e130e843844b25875a) (ReplayFast.packedGroup 6 0x3d4005801300fe06f4190810508660ebc1d6835f0a16082c10281c503420c541fb8a05147228745128a1f060e19c251cc00b002e2e7405f4a0581ea372c103820514c228e45028a48946f03d421983a5075a15b41738c6a8e43002c009801700fe2acc3904a2f85ce093a502c3070c7910ce21981dc8e4302fc5144433840e082c2fb833e83bb041407a800b0412004c1058205002e28bc53580bf15ce37143908a7d08660dac0ee8a55060e1dd4168878e8867081c53883af075a372c2198a428e43005c005801301ea041451780bf1b8a2b9c173820514d6082410583ad06d6077452a83070f3118f63ae80cb0ef910ce39082a50f0104163bd810518f2081407a800b002610cc03f8a8f04fa28143a280610f6109de31e8a6904ee29e231ec27d04f6298a219c09b011e34ac3ab4105820a026c3ab41059906023c5bf8207041606f404c80190a2a08141908b2b098a18f40f28a0506be03dc082833d146e29940d08465086518f6103820b098a18f40f281c506be0cf2641c08f1836140c28a8b7f0b8e14441028a6b04fa161c54b4ae7874a0e1c57a491b80a201645c742c38586305c15e410f821e1914276479589b60fbc641471d896a1a1a28dc395059e34bc501426987661af2084c39506e61c5c38d871d0cae19a435081d9065e03e41de407184d2271425e89cf0a36207c0848ae71346246c4e48e25123a133472f86cb0d421b0456384af00e225f46e98b2d0af60b2c3ca895a9c4b12f428d881f04d2379c30f4ae78a36207c0848e2510ea01e45bf89c90b7212f44e78109096209a44e2807112fa0e4c28d881f1b1a0b2408d8125018203842228ae69c4b09a41a689c491671134214407184d2271425e89cf161a24741ca810908c61e8c0388009002238944d1891b116627240bd84af1891389628d881f05b6038c13489c51cc201e47124e618212046a038c51b103e0b6c084846301c61e8c730801d00e2046a730c51b103e0b6c071810900ce113408f451b821209a44e28e6105920b3c168897d12b6098428d838d15de0a6c4e889a30af60dbc25e86b7139d398625e89cf096209a44e283751cc2247408484c51cc60ef45fa869f0af61a64214844509dd398e1cb839313a234544be4e6184d227141ca84bd139e04242588e3717ea11142bd88b89caf111c2774d1d83063122576c0e10da90426084891d097a09a43d184c50172187c27283b70d762bb45b14109811e12f44e78269138a133468e80b3103e0b3c0658a030cce1a040848ab712b534764be8ab71a3a02cc40f4e25869a21d268ec269138a256c1688d1d13a212f44e782691bf6271268ec95b04d227141688371097a273c2668395077a1a6c56181ef0182167c2708c9f8882111471b42699cae3474134861d139d09a6134891d193e156c4e484d31cbe09a448e84d31c49327e64f8e57983a207a64fc269123a21d430e89cf193e2734258818318920e8c68ec61b13a1327e134891d10ea18744e78d1d088a111c4e38c9f13a234642cf860f12f93476134891d0c3a273c2668d1d1c4b1afc5618a03004e25f26d2c645021d327e1d184cd088a111c4e38da503de327c06089cd09b60fbc21e4da5899a2b0c637c6bf1c15183e1cf80cb09623192134c7a318de273c30786c1158e36944e483a91816268c271826898df0e1c25f8bc318de078a6d2c3a9070e1e8c58b460f87520e1c3d1860f13922c5e27181f91a722c5a307cda5070e1e8c233820f15b2183c4e68de38992397a6d2c387156632f44e489cd1b4a13243608e5e9b4b2b1c1c38ab31392302c5d089a29a3b12c42764cbf88c2069424b4c67802a00446e2444b896632b2084c25b073e0acc2c482ad03d209b407a82a1138a0b9c08481ef098e13344e78a230896321a084c3710446198c33386790c8609fc084820d18cd31be712800d197d0a0e04d828318a52fd61ba8bf5077925ae1b9809b12d6384a5ddc4cb095e18c63188c0a96270fbc24a4ae79be2247254ec261057a2bcc72b829481d3098405280e90119146e130859f076a0b0c07780e9153a0ed4130838d0a36239a54ec17d1a39297e2cf8b1294bb195c5638da48de304e432b8a3288eb11e463784748cdb0b445d8464b87aa271a28dcde316f1141e32b8ac714662b9c3004505872e32620bcc18302f10a4e2cc859309350a2e145829306d50d165dd85a30cda1bc42ec432b865a0ca454e407594be0cac52e406b80ea01ac00e403d85222bd2010c51b007a0d14010400d810e00bc00644fb83f20d7c0f2423b8a0a0bcc28384fb04750bc62ba8553093504ae095832505e2192c0c74e5f895e13aa0a6ca33029a3242649c4d3192537e61ec80b9084913d622584f48c273244324808f0af6184a649c3a315861c4c197860b018216246494df788aa13242414acb89c2164c220400d801a2b2a307c00d0c1d37160068df8944f003451348b3801a22ca6bec00d1bed34d60068dc49a3b003468e4d23801a34d22dec00d0b79242e006890a9a3700346be429f801a0a7a2f7c00d0bdd0d6e006835a9a0b00346824c27801a309a2cec00d0b3933ee0068cfa8e1b00343864d07801a348a57fc00d15fd2e260068b8896c700345b14c6d801a341a62ec00d1a352df60068b7c962f003458b4bdd801a2f725bbc00d16ed305e0068c6c8477003411d45e1801a)))) (q (q (ReplayFast.packedGroup 6 0x289c173433d8d3e1a64705429189620ef434d8713179a19cc26587cb088a111c30587b1050f162468c42098776139c378861e80330eec27385110a16140c1c7839107261e8c3c3810518ba03cc19e40138de21d5c25c84bd06ea0b24104820500261ce45fa83bd093a15ec34e808f053a0e2415d879880271d5c39882c90a16140c00980190a2a082c38383b70d7613941478287144e0a4406087990d8e13045d68b19085210ac0db844508de074415d805d0c8103ce1c6861f0e0e03cc57a4a1d89622fd2502cbf919610ce622c84db07e638c219bc339066e0daa068c04101060342468c45b16311ee622c8c608f6f0b845f947a79c4e31323d0c397099636ea3cfc90b0aad1e6e1b986268f2317b45c6478f8b121d923c6c4c51bf11db61d6876c8f17137c65f47838012319a3bfc3a516611df62698cd88eef01c446843578b0633da140c377050108960ff8224844f0d5c113430d86f20c323bac3ad184d1db616d8c0c8bdf0ec42f74765889a2e923adc45916251d361ca8e5283bb1d340ee8385059208241028295017a0b24219c209040a0e1414a808f182615ec68f875683bb07743a687ab08661e1c167873088670b2410282090eca1d6c1c4876c83bb07743d584330e9907760ee874c8ee70ed41b541dd956e1d5c0ee876d8f320d1c25e87d3067a1e8a3b2c38d1c811d3616481130e991d7619782a718411d6e1048205016a0a523a6c0250ef11d261b98395099a38e41de80fb1a5910ce1d384328e7f0dcc710472b8eae314c3bd4673872e382230ac39707261e2a1dcc79d07321e02079c3bf01e60ec430f40f385920efc288850b05720b84339872b077218543d58013002e03cc64f87688e570efc1da861e8ce71e9c3d0872b03d60d1c3c8449d86e60ef434d869d1586195c0ec849d09661d943c18a030e55151e104820b17790cfe2db85b309f10cf63cc834d067e1e643ab8207067a151c1fb873f0e91151e1d88546867b081c105833d0bce1d6a19ec33f0eae12cc3cc83730a7a38346d8874d0e921db43ae83bd05760b2433186c103de13b4339810106791d761b982050d3a195c563830d14cd1d363cc8757067e1cfe6d885090b92081c15d83430cc605ec5578768867f1e643ab873f075e1bc419f85c9069a1d246d885088e8b1b04651433f840e082c19f46f18bce1d72363c7570d8e1bc43cc47379ad233fa378cdb50de21cda39fc2070416325239bc34d0e7d1bc66da820705760d1c360879f07ee328c3db46c7897a1d5c3c88db50f71171e2d7873684fb12e41b983bd04fa36320eec38903b90d16309869c84fb16bc34e86f1063507761058205062e38d418a41b38dc6163a0b8c00b002e02fc3a687251a061dda012c113004a19cc1958a76804b171c0b8802502260772012c1130032002c0b785110a16081c102832118d617ec2fc86c706861d7413e85a10366292c53d847f14c629f453f80250a7e0d120b8c5c7040e05c4635835f0bf22cc43d1834b0e89171e3b9838b191a171a3b9c799069a1d123afc39107261ce4152877e8ebb081c105875b87620cfa39dc4b11ae91ce61ca83910ebd1cde09c8ac8854b081c10483b305491ca6265860a8e4712c46c64707876e2bd2195c7ab0e421cc20eec1dd0f1a1e741a6873884fb1e1c3bd82cb0f55044e105820502260d7c13e83170bf631aa03ac32b00e909f608983a50f4609f408983a7071e1e1c25e877b0f320bac1bd85110a16140c28a825b0d2e1c446688477896238521b0c4cd140509f63bd879902260eac2dc87dd04fa1f0215ec25b0e0d09f608983a50f46044c1d3878705d60e3c1b08717179a32143e541138ef60f0c3b9811307060e1c0058019040a31ac2fd87990eae09f403c816f057a1d1213ec7570016081400b80bf0e6209f404d8476857b050415e427d8e4609f413d8a988e4728c413c8a34857b292c13c8a46854b037c15e411395ea1dcc1c383830a22081c0058209040a005c63587230bf631c405f811314f229a45378a97057a290418482a50ef91c8e2888c71040a28b453482770bf61dd41848a9688670824105838506d506ce10380130032082c0d98d97036d0c1e18384328e430b443bd46c7840e082c363467380f21dca338c079039d0cf61ca820704161c8c1a3872507ee1ca426881ed02f60cf41a183b10b9232c439a45718ae2097a309c657158e184a31ec39107261dfa2e3c2070016004c1028b8318d514f61ca83970ed91486217849888670c246a243f7834211f2115c4dd1b9107760ee8349068e1cea0eec73706961e3a0b8c00b0032082c1028317062a17140b8410581ea144428182070016004c1058205002e0c8408281dd0b5e0fdc2e3833d08660c5c6e2831b070602fc0e28a1f144201fc29083f90b0e28b43bd8279144609341738a2b054214f4115443388661e622e3c43307ee01740ee85af020a08141d283b1075e0eb4701878f0f361d7431e877d0eea0b445e087088a8f081c10585ed067d11de1848a1e886707742d782050eb50fde0ee80f5040a081c127825304160c842b683f705ce0eb45b0833f170e29b454382050a8e19cc3378a6708ee28321fbc20704160e942fc833e83bb03d4103820508660e941d68a2f146e04140ee843301ea0d7c281800b0026145400b807f07ee072c3908a29017e05742e343f7946e) (q (ReplayFast.packedGroup 6 0x1cf410d814307890f261e48561079608ac0d687070f5a0d2c3d243cb8e661dac32043c98f461ccc3b583c707021ccc25983cb0792128c32a86bf0e0a1f523d1c5610f461d1a3b5c4c90f9915862b0876a8edf1eac08247078c361d3c38385610ede32f43e38641878e190439947d59922180c276808f0af61f52383c61b0e0d1f7632b8ac70f8b32445198ad70c061d2e04781390b5e15ec66647078fba0f1c3a7874b0e0e1f123eec733078e12cc1e583c91732186c64287c68fa7112438f45618ac21cca320c4b30c821f4a294c52905251f562228b328fa71b0435547cf8af62cca3e5c0c117491f1e39984c909961f3a3e0c5c516950f1632c86af07891ef62f485df020912de25b83c68f77023c2bd88b28f67138c07087b1889a11023d7c5ed1c851eae22f8d208f47066c115479f87be0f841498735054a342467f479d87de112467543b9829e0ee2228c4c508a2136c3ca878d0956035c06e846100391e6626f84490f2a12ac3c6846104e51cae1d484df0e5612ea3c9c38d0162079a0fdc4df02e207ea3c4c44919c91cde39b86d6801b11643ca8b11001a2d023c3c0a7017200723c0c4c508921e543c68d1900a2007414980870a65040626684b106ea0e5427683bd020207ba278c13909e11dee0358c2d00391de66eb829081a72bac05984c51bae053c0694775841e138c2c381f88ed315ec50e4029810e0724476802900391d860ae88a91836027c0cf806503910a1e143860a8eb3137c22c84c309550f1e1e3874f8e6612c426583cb07922e621e2c3c5079612bc235473982f61df2395c00d03ed11a61db85f514e90f1e3ac874f0fbe0f1c30d87ac878f12f41e387d50ac21cac3b543c788d21f3425880f507760f1c2f28b790e721a7434f8ac70d32374c277857b088a111c3c488f50f660b3c1738aa08e7333e43c44469897a1f1c25e81eb0f2611a464287ba8def05740e541a588c206940aa86f68ac3133439c40d98326067404f40d383ca0d7c06981f3032e158414f40d381b2034c00e475f87520a42234c4b508d103ce11880f28eaf036462a474f8e66132439cc3cb079212c45cc473596321174139462989c603843144733897a1f52398c6bb087228f2395cde70e65171e56386571466171c56b44d589aa18e2234c3c50796302c2dc84688e4f00b4027807e8c6b053c21944b7878a0f2c25b81430c6a35ea392c2f315b51c861798c228e3f33942bd8e3316811c3637886028e0f12e41e283cb028618d465946f18af63392363c5e512911ae603d811c858f0e0c5aa42b784620eb46f082b7058d1a1e1798d9903ba2ee215fc3ad04620afc1b483028cd72b0c389875c8c830f241e586868c7b0eb46184615981626d438784a10d32397a2f7c32d14b5015602a86b88ac3027c2b0808c8bc3136423781f68b7b0e9416c8b61186608c41b485c91b720afa2cec35904ea09c469981d88b0f138c26282731cb612aa2a3c7bd196514f616786328a2b0dc433945118a221454421814b110114560a0814511bd1446460886f028626ba005c00b162d142e005879e801b002c006406b801601aa178c00b05e10a4e00582928477002c11d4503801619aa04fc00b013d02ae00580aa89af002c6be44a5801634d224ec00b1a45126e00585bc88df002c48544338016346a14fc00b053d0f9600585ee86b7002c1ad43b980163412195c00b0ee90c9e005859c860f002c67d42b980161c32152c00b1a0d0a460058afe84ef002c5c4427380162d8a105c00b18d908160058b7683bb002c2f041718016301208cc00b1629044e0058b56820b002c24d401d8016007205fc1df03c20d7c012c4a503ed005e2f28cfe80270e84567400b8016004c55b8017004a1eaa00bc013156e044a005c013001610cc089400b8eae1eac00583730026081400b83bd0d3a35340098024802f004c0ee826d0049002e08c8013020a002c1c8875f02e21c84392400b8026044c105800b002e1de43a7879d07360e743b087af1c7a09cc19580bf1a05082e31e83b8820b004c08981050de2082a139c01302261444281800b040a005c71e871f065602fc2c382771445082e009820b072e14f430a82a50e69082e00987270f5e0e8c1d08761054a1e0208cc38f00261d5c136850b0a061454105820503ba298c51383070f3104561c58c8c807b02cc26284e301c213ea009c01305c209cc3d582730026140c2888587022e1d5c1c0844d007a0b2408a84bd011e187c6f386f10e720ef467e869c822f113405988b8822b140c0058429084e13041f2856d140100f614882730026045c08a81190a22142c281846f064e10946de8587057200f2237c43d09c2135c30f43278a16140c20542918026045c08a81190a16140c214842708162e3a139c2e5002508262718440840f133428d40f38e262b0c2698a0503d900661c48b228027004c1ba837f0f560b7c3bd4013802612f43e9401380261eac00c83870a8d006600987ab0a8e1d5c00987ab0e62144428182070016081400b8383070a1e642c380bf020a1dec39587a3013619541758a2d143e288413983270d1d004e39882c900320eec27382090f460a443ee846f1c6e1da458682e701e6004a237c73109620b2400c83bd0d3a2b1c5fa857b0776142c28185150416111422387b119ca1f046058799067a13343b483b7161a) (ReplayFast.packedGroup 6 0x1cf41db86ef116e0e4c39185af0e8d1e361a28b7a840f265c10389328ef312c4477896b12d91cce2588375137a21bc6da8445088e27c438689e88e0f1c1c1c989968e0f0dd43918e210b5e04e44de8db513e21bc636a847a8ddf20cc4cb837519f20e4c34e8723143a38842d7857b02721cca36ac4e51632117446883b70f3d16963c38b0688670ea43bc429f80e6074209bc0a5094e10cc14f81368027004c4ee89f9106616945868027126625b44778687899a3142333c6850d2916961d3838505aa262c71f861b0f5a24ca12fc62d04bd13ee32b8a1a8663138c6eb84c50b0e1b5438384fa821b0e241798199075e316469384d70d0d004e4ee89f91066043430d893313f6134c1d184b10dde25b41bf89970f92032c1b0825b17b2198c33380130c8e2b1c340858d0b16169430182ad0afe0cc43ef46ef821a186c419826d126627ec55b88ef1b6e134c1d189970f922734065836117b2198c33485d10b9a2b1c38d8ad70c92182c28f85db96f615bc1a2428d9406176c629410d93f2086c1d4883309c60a4469c8dd711de0a341d484e303f20304258898b15760e144b6810d137a36d4378428d800e0b7c039896d094a34fc4f885af1b6a331c4de4285850a0a341b546e18bf215ac1498cfe826704cc597421b91160c743ba8833043623b437086190dde20cc16888df0bba1a6c4fd8c9312651bbe4b786ef11ea1e3434d48f597620d34168894d079623fa372c58f0dca1a42377c34b12b116ee28f85bb0dde1a4a476c7750dc20c7410d861913f624cc1a58dbf1399237e1cb839512691f7e2ec86a90d251f561ca87de8dc32c3410d43458dc21a4210dc99704360c743ba87d51065086e4198775063a086c1a28cf884370c7427a88ee81a3086c068433f84360cfa0a6c21b029917ae10d85ea8ceb086c33a422584360892001c21b000518be10d862e8c43086c310400184360002348c21b0d211a5610d86949183086c5ba44f9843613e2349c21b0d25188e10d86228c5b086c31646258436189245cc26308dd1f5649989971cb218644fd47cd86961dda3bac77513b91e3647f8c9312dd1dd630e831c8ed705040a189b68c830b7c36c40878716021a29dc4b917a90c7618e89f885032b1c140853a8ac30e34005431d863a222a28accf91762266222bc39112f10c7622b88330eea1dac28a8445088e27a4271878d0ac225b418e899701e2155c295846f069601c218ec2d1098a0dd4258839319f2096c6c68a1d0d3a1a7c2d7857b0cf21ab456386990852108c672808f07a627c413f8c0b1cbe08344de84a107162fdc18e846a8ac30dd425888f511ce1f342bd813913e2374c30a87110d6e26f435089fb0faa33e44cb451588ae1dac320883309620b4428a89fb1a2a1582320c4570ed6158407883b306ea12c445c896d13f609843208b3e917333c44b6486f932e27ec16786728ac320cc4cb8cf90d3e1a6427744578ac22772096c21b0b4616d434986950d5218b42ec845702591f561d98261071a0dac27284c519be2fda3e6c0bd19dd1f1e2fb8cfe8eeb1dd444547a585761b023bac76b161a265c419856111de27743ba838109620e4c1678cf9069a1c8c50e8e210d3a16bc2bd81390cae35640478ccd13791dd641984b112da2ad44cb456193f2186c2b046f1888a111c4b689f113d21bc468b45618ac21daa3a5c4450e3d158644583a910661d2c3ba83850f8e27ec3d285608f8f1f1c2228447137a23bc4f48db50fa91f1e25887cd11e226fc68687c68f9b132c27686c10cae26f462688ee8eeb20cc1d4896d0f9a0e1c3ba47a5937a1b045638c0b001627c23bfc3a11bc91d2e3a58445088e1e944fd89e909962adc477877f0d82397c3eac71f13e11dfe32b8ac7192232cc324808f0efe27c23d2c3a913f625b426582b90f491d2e1d4874b0573353c15c474b91de1f543e386c10cae2b1c6488a3315ae1d2c32447c789621f1c27647d592da1f363d287c7899627ea085c111054e042a3b5c9f90ed61f1c3ea87cd11162b441a589cc9087138422047df872224623eac76b0c3d1f363b589dc8d9f086c1bf83a3096213b432786bf0d821c4c5638cb11c2a180c2d1853f0a3e15f436747c7906624cc4ee8375040e265a3e1c375040d1d266ad87490f5703e40838df08ed727e430d876b1266009c3d587ad93f60ad447747ab899a20cc4b687a598a223ba3d1cafd0d811dae419861b126627ec4cb84b107461daa3bfc57b19d90bee5798295153a0bec14545618962132c2768e5f088a111c4f8856113d11dae0658c648e9f0e8c38480cb04b62f642e48d928e8f350c14846bd8b9217867218abf0efd082e1d9826903ee06441054087897e2f0c0f1802f075e178404386bc8e7b34a460d8087053d00966948add1836057425380a5053e00941b2813708651cce32b8c91011e3332385c2111a991c1e053829e8c8319cc2c48e4a8ac302f45a0452d85962cb2045c3a315861c4c045868e896f0e0c1e2c2f317c20f121e5c2f306050f2625c86550e0a0f34324431b85aa2eba0bec38d042235fc130817d15de057418d831506ca0bd417b852d0e16305c5ee43c786be2f1a1e2c6630e2e32c467485c902f6390a10dc74f0fbe0f243e1821b096e1d1c2b08af10795086e1e385610796179467f8381076e086c0cd8d691685086e3838733078e))) (q (ReplayFast.packedGroup 6 0x35dc21a80ff0a3a0bcc28840ff8bca137424c8779092e03fc700451d96e62d12288cbe706b513de22c849300b218e219bcb51163e0cdc289447189be171422c8b8508e2387221ac3890422359c18a82931be5039e656899e807335dc2f286bb19fe039c21a859905261f1c2e1828f007205c2279c2cf09e5126e2598748892312cc25788d4891717a424d43ff87fe20c21edc3db082103de64280f6885f06540cf80b716a237321ffc7f51b6a206207bc0f7156e0ff640b882f1b6a1fca1fcc7ef105636d440843e987d20fe41fd83fc87f32a242028a0887d32a0454283ff140d0f8e4d98db511c10a7613983dc84a71f1c05d84310872109c1ab83e3020903fe05d84db0f92125c0e4845f07c61f1c0828429085e0d5a07bc0f709ce03fc016c3f909321de426d83f9092e117c3e387c9186e0fd401683dd04ee10c421b8b5b085100b61fc877909b602ec01681c98f92125c215845f0f8d00b60168037039103fe27380f70336136c07f83ef0f2a11246e883e9016e02a430f86c70363129c20640ff89ce2adc07b819b033e065407f8253133a0fa413b8b5b02ee074430f84db1ba2179424984a7081a10d430b835f03620a746ae824b0482122a14ec295053a090c126848b8aba1f1a206c43b0a660a4a1f4c3e90009094e26d8443087a103430f40ff89ce2adc07b819f032a068426d849101fe01cc1ee84310872187c30b8a8b088e32244e38347136503fe248848b0336067c0ca81a117f60fcc26d83e901762c8400280ff085e0d5c10982530bf615ac082861f1be616b21fcc5e50c3d0fa661a861e81ef1c5455b80f70a220fbc1fc85f5152a136c6b98593064218140b9847f1ba213dc2b282930de61bec33786a70a3a294c1f48a4e8a3b17f429a8a8d0a3a299a216c1730859144655b851101ed16463f587f91b6a1fea288c173085a17d426d8d730b32144424b84990f92117c23083f5085e10e414987c707ba0f8c211451189b635cc2cc83b10bea316c6d581af034e1034288843916b637442498293094e14ca288c3dd087a02ec07f8a3b0e4e090c2138dc10f8d1036217843510ee0f7639980a9003903de07b83ef09b6179461a8cb91292374409a87951b1e33fc13984350b260a4c1ee8565081903de55b817301ee10b652882ab8fda1fc43f28141102506c629b852f053903de55b86d11182179454a8c350c0a136c23f80f7092e126422f8b0b07e61f1c52d8a8b14da2a3c218842f066a151451f8a9109ee15bc15585910de903de3688c350bca05cc26d8d8f16e628fc5458a510a2210b424981350362012c50683cf01ee106c514442d80b210b403f841f141a03dc51448c18bca1aec0738cff0e620a3c43b81708da3111c3684877817616642f284db1ba2124c14987c707c635723b9c2610ee514a61f78d191a2214a42094799898a1e62437c4cd1bdd219e1c78c891be228744904843859e21a23efc1af034e00723eac397195e1afa3e4c4a717691f1e2c2858302091cce399801c8f5b397c41747ab9b4a13ba3cfc5f706311d8e3b18877068e21ca24acc0b111110de1398461086e12522b2c5650ad204123bcc3f30bd212623b1c34b069a269230ac1450c29191627786450221126e22c849b0f7a0f7c70e473396a20232387c45f0b591c1e0d08bb684670b4c10880690465040660587050e1e1c4456186990d42040229ec1a118650ee61b7853c816f067c1dc40a5814a02da377c3750ce51b9622c84c117e118de1fa84988913013c24c43b9832a007218fc195029e072a10dc3ef0821063e0cd83b91add05f6266863706c102de05b801c821323c46cf89f2820f110422184490911000e0c7831f000503be09a8ce681d308441798b47015e17fc560826302aa0072009c013106603a4077861d0e6625b2077c0e90c3a03bc0748833161a0a844ee87c912662adc47784b90c3227ec6df8109139a32c461085e30b9a17446e98d750ade147c37240ef90661bbc00940e993f203a4419801301de05f410d82c9074e38fc083421b9066004c0778b0d02fb265c166896c81df27e455b80e9002620cc077810791de24cc083861b13f5041e26684b10746219c648810701f237b2077c3850592262a074c0130e0e03a441989dd13f212c447789330f56356a074c1d30e0e004c164821b10661bbc399896d13ba24cc07489fb02fa36fc4de83470eed03a607481d314be2b445bc80ef0eee17dc2fc8db3068e37144de47478a3e1e32399c2d113b91c1e4198013161a1bbe4cb82cf13b91b9e1bc81d88dc7170428ac2930f8d115e27f8b94840f15ec6ae4013897a081c1dd8012840f27e40098375040e0a8410d883309621bbc22b8e0d11be18cc50e8723077a1114223857b0d362b0c37189350a2a07bc5d080fb1ab623c2371c7130a3e142430585a30a7e15bc2c786e30dce230435482010ec6022c2ec44578dde004c22b82068ddf2c34103451593d633944df85b913e5115e22b8ad10fa9115e1ba83bd0d362b0c4998e37099a11140f780c10b3e210a103c9f9002620cc1ba8207002620cc10d85150c3e1394569845706621de222bc39308ad145600988330dde1c1c28a869d158e2adc39988ee8e0f1bbc009821b0e8e1c1c4774747876e0a4439ec38d1bb91bbe009821b0dde138c0128ad311de0844509827c8ddf004c10d828f0d76) (q (ReplayFast.packedGroup 6 0x37dc01f81c28ab30e8466286970b96173c2b0430f87120ebc1798bfd1ac20c5c6938be7061e07742ac45a9899213aa2cec16f18e91646568895a8aeb00641088d248a73171429c456787ce121a0a2c76b11860514472446d86e20dbc4a9431585e6084418a846d17c9019e05882e104222bbc0578263093a019c11a8c008acb0da41b183188ac318ac349455991722e6a2a8c3af0ac1153e1c48cf48a93174c604453184320772290c6250c75147617286d88a07326c4f144fb9936226a25dc3a31a39125e4c48929035f0e7c68e41a7872e059c1ba85e30116167432441678d360f242ee41058bda0eb41c5823b05e635dc5db81af0bae04140d3832b1b32059c00e831704ce0c3a0dfc4b3099a0e5427581bf189112263eb84ee88c32c9442e4169875a2d520abc16902ae035406d801c85f70eb41c6826101620b5c17d8e4c887330d46204435922e0d2448f442d8cba310a210c77f0cc504b609682ed0c5d107e30a8914883b132c49d441b989a22ea20cc3ef07f9104e1728c0e88232f84450404d87020132091c067024510161728aba87fb136c62343fb8182362a1fcc2cd12e50c4670d897c837f06fc57b41078952041a074c38d01d1084e0ad863482df084c07a816e80fb16a403e430f86220c3a1f1c389180d0b1e1d282c687bb001400943ab875a334a11dc3ad04750d9e1c08a5c86af147c2f5428386fa0a0a19cc393072e0e5448742ff87260e5448642f18e2e198c610832f0b121f2a14cc1411c310a5e1748340852b0b2c4304251859200420b8c17103ed08b60898aee842b12c43774213930e0b344b141c983f20d9c04641739aee170c082416f87d60b444a1407f8872005c30f407d89fa0bc2016c37b037100862028020800b00b459c800480a71b04008cac70021012670d882080232fac27d4005805a0b7c1c28c0f000a01fc01682df156e004403e816f1b4d00160168db7000a2adc03f8053009200b416f838507860d9c1d48b5b190a2bbc1fe405380fe2adc01682df000a0e141e18367075216ac642817300a62c2c1e78b49198614bc1f483f882e700b416f821480ff1e5403f416f96160b7c1c283cf0786104c2088367083631f203fc02d05be0e14607807f161600b416f838507862adc1c783ab188a05cc108816e82e7001425884db087a311464284450b12193c1ff407f805a0b7c002838509b60f0c55b84bb06ce0eac2d58c85045a0724108824b0a6e01fc03483dd08c2065424b85c9042501fe03f817305560fd45278a4d14a60fec1fc41c984a20a5414b842103921102116c02d05be0e141e18c8506ce16ac55b8215849e095410885f9000a10b461b8bfa842712c41ff8591074632620b7c16f1af107262ba85490b4105be132860c81fb031c061862c809f068402740a989ba35ca03bcd651a4901b60578aee809f136c6b985f50a4101361bd88c6800b00b459c8004808f192444f4005800a2adc01682df0ada011c03e82550f2a014c2a783ef06722e045904047805a0b7c0028ab7070a011c6078011805a013403b806d070a0b7c00882df0ada14c41288215042203041c284db07de32e4589877917c61ef425384611c020bfc2588265086e140c1c7855116de346442b844510dd01361c282df002215b412a8053181e14c2023c7950009005656186bf0d5500461e18c0f0752363a002c02d167200b416f8ab7070a00140088049002a32f437f8b4916b6136c642847d15de0a542c1824b0f7a10d421883e31515005616f838513163302008c005002201cc03483dd002a17e461b401580220014039806907ba065400a802d05be0e140238c0f039614c408c82510a6e136c341841f0459011e002801100e601a41ee8461005a0b7c51d8ba9083a2d62008c005005a0b7c1c280110bf617e42b3824b008e02ec244404785320a543e383690e1d0046002802d05be2adc30d8385008e02ec03f8011009e013402583c309761264128838f0bd2177c1088215020a05bc1ab8b6f0b12136c21e844509621472023c2df008e28ec5d485830b0a106426d87790f7a0722023c2df070a012c03f8213008d001601682df156e03f40548cbd1bb60014642854f0bf617e4028853517f50f8e22383e313c9153e65e80051bb60b7c6618bfa81530b7c1c2854f0bf617e42b585670ab204143e3826506ae36bc14d8439015201440b884988ab3117c2d683650785153e16f838504aa014c1e18c0f0752363c29840fd805a0b7c07e45358422349457745319616156424c451d8c9e21640be886a8a2314bc21244f782f61eba028cb5b00a218da23ec29b0a620a520d7c239035e11f221ac5fd0a6a10d217fc45f05fe349c082448980fe012c2444471816e2fb221acdd50bf90f3e58585f90a9e377c24c4337930e0d84493429f8d82195c115c8db13b232cc43e41b19c561c6a0cfce5f161232ca07fc68304ed00b638a8c35005903de0cd81f509ae072a016c02d0e2900e60b0829e805b03fc273802d01fe067c07b803915e21b9445485e509ba35dc2588389042210d40b08e5d085e02dc5a883dd0af616143e3852f0152030414983f3052a185c21d83cf0592111443340ff81ee179426e838901fe116423885c5045613dc5c2816d02b20cda01cc5e509ba35dc01c8795089232e436383ef00a22d6c0d840ff956e03dc01c85e509ba) (ReplayFast.packedGroup 6 0x11041f98589190a07fc23780b500fa13f4213840b05c2047a237c94b12a6216c265819e832f195c56386b481df00940c88025032e03bc08a88ba81df065c012852508de03bc27283b701c2113421e869507ce05ec4cb8ca30d7e1ac46fb899088df1a9c1d780e109c6113403e843d0c561a5422085531236068c4ff85a1015615dc2138c0307b211ba353c0e109c61b4a0acc70302b204d45c24525832e009437783b709be0454070844d087a11043688c850d2a2b2c1f983f50f1605cc6bb80ab0526359c35384270a4a17f2377cc5b09be0384369c44d0882162450984b3142e21ac1a5897e8da313941db80e1089a10f434a8795170d065e0128de7032d052616588ac81df0edc260814901dd1aee1b882cb1b2108ce3bb8bcd11dd02be17080ae832f009435d80b501c211341708120832303842718d9515da06440cb844d087a02ac22082330da51aee0128115004a1aec07084e3089a11042c488ad072614b434d87130e5223da35dc3750a43138c070839301ea07a422684410b1207fc159897283ff12cc1c982cb04b614b439f869b0d3a19f435d865716d63564041802303fd0ace2598a1683ff0abc15981ff0a411aee094868e8d6b0f342a4428392ce23a414189f68bff2b1c38645158ba62f3435a8c7288af1aec1db829109ae350c6aa85bf0a290a0e259839712d5084612d8282804b115c10889770bfe0434012838907ba22ec4be83910da20b2400887448da30dd4339c4b10992189a2ffc80f128612c45d088bb12d60e5c1c8899f194e25f2108c5ff07ba08443398816842317fc1ee839308ae0e2401286d10fe608446b5827d105e0b240298de284a31b0412886268da30b3c2ff83dd0d93132434fc3931bfd19ce2588393059e13246fa45ff8ce6205c33983750726115c1dd859d077a1a7c34c85ab15e2004c6f185ff105d1b1e4188bcd103519ce22b867312a212c455a8331118d19ce22b85ab17420b3c1c9837509e61a7434f86570d3219cc45684b11b1a1cfc2d7813915e2004c6f186f112cd19ce6298af10026378c47485ff8daa32922d5c3bb0e2911ce259879a88af115c25884e70b56203c4bb87250bfe0c7400c8a0f0a2613242d489430346015c3608c510d5a2b1c45d85490e76317c1c584c50f0e15ec2d7899108e62ff22d5c3750962139c1c98673102e1c9418e84c90b521b043138ac707d616ac39d4673872612c427382cf19f21a6c34f867d0d3216a4727831d07ba1c9437c84df12a2270c060844f0b122daa2ffc4b109ce0bcc392831d0b521b0432b86ad158e152439d857b0b5e147c1878673072e251466a85ff117a317c1c584c50f06264c5fe878708e7115409c8473085519ce26483750962189c70282d11932285c3b885cf0b96176a22bc45706ea12c436387e710d221d44218cf907321a7434f8ac70d3219cc3328de3088a111c443870d110919ce3f3884310d20e6467c869b0e2619cc44884b10776139c18e83dd1aee005c173886105262ad442587d90f321b843ed8cd68ce712c43f3837509ce132c5e6860b0ce60c742c484470f3a2212363c4b10696207c3bb897d19f22ad434f895b0d3216a41ee46b989820d9a22bc9a3069621c21adc4c50166045c22b835a8c2f0954127856b1bb117ae6a48bc686270c4c2fe40d385ca034a212cdeb11a21f1a069c0d313c10c362608b3316ba1092140c3b10bce08b60c98dac81a7034c4e0411d889a300c116811c81a70b8414082db069a0c34069888e861b25c44cd852d0d3a2b1c32b869b06de25c44cd88f30726096c56b85eb14650a0616482e105b60c341b78611077a1a744b8899b04b6045c2bd8280861b0dbc30883bd0d3a2b1c60586790cae0dbc4b8899b13ea23cc12d84c1061a185a31ac4c50c691aae26284508bf317e467f440188022852353c12f16a502b60568d008a43010c29080ce8cd319a43be465d8e2e198c3ae42f985f2054c5f741f3875e1d5c0f9865d02411a5607081f28c5b038c26d862c8d271dfc38b4149876e03840f98149035219760d180aa824711340928123015518ee14984408c6b1144614462d8eca12ac22f832680fb0384271844d088201f421e446381be1be42718557089a11040d481a3087a02ac3698463084a0f64285462b875e038427181f3089a11040d481a3087a02ac03e88b28c4b0f8421246179b061eec13f40ef89c603840f9844d095603bc3644149889a1b542124127824e0524068460d81821e3a001c13f000517ee27080e30bf5114626d80b3089a1144647435b889a14cc1ad45fb8b3e1ec2161c36905ee0b0a1f1c2db1b4508b606e801c82a308b40a883e28af306840e7426584ca15e229acb7f02be036606c81ca889f0ec46e3426380ca0072116c2d704c208b20b0c15102c20072119c44f0d7108b6119822c80db0b84108806c8407098c60142018402080c34745018b12140214ac29510f905c626f81708247037409145078702141a057c21115de14d471a80ae8bd70c1434745e98caa32422f1cce31115177e1a3883e829b049c0a645ad871a1dca26ac17b09a915d63cf8cfe8a9312c46e943e58bce0eaa00cc2f30aea00641328be70b7e0f9224fc4cb073a174c2a4849f193116ae2d7830e8a932f340c28548807f11542d486c10d5a11ac36186530d7e1ac466285c90b9e2ee434a817b0d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x171410c820f194201e4631817b03da2b0c4a181671175083e1ca8375099a167471b83bd088a1a6c5618b8503de116c060863a840f24341038987072a12c4107899703f707ec115cb8b141d083e4c387610e420e541ba84cd128622ec4be81671c5a2b0c2ee8aaf064a1a3c138826f1a3d081e4868987072a0dd4258859d1c6e0ef45fa8723088a1a6c2bd85af15862abc0bd8a0f006207ec00940318bca12642fe87c90852108c0188408824f12cc1ca84cd0d7e1b045618657024d07fe1ec801c824f2abc0f78ab1024e35620fdcc49031a25f20f4c15d07060e9417986d9050a2e5a0a6c041029a075a0dbc16103a106960f6817b038d000e1be8e13012a075c011800280af015c4bb412d88a2239a02bc01700ae21a430d812d121905ae67a88ba826b1b0435f8383074a0bcc67a8bc7117904b62588e1b099a12c427586bf1586267c1d18c9919d217240bd8e4312f9015e434801700ae24340968986825f33d4360412d837e22ea02bc0570e29040e2bd811680af005c08184b100ae133427586bf15860c44507817b155e261a02bc38b185205543ec8907069624145078b230a26179c02b8b5106b5040e55b804281d3183463240e781820b1c7218a110be2123c62284fd0aee145a01cc49b107900962588e10802f009400b80e712ee00e44c340e7804a005c0738c9b130d039e00b897701d2005c0968869101e016c1c180e7000a0f7408186c10d5a04bc16f8010825f22f424f84b111620c3c2e283151169039e27388bb0966039c360865718a6251467a812f127a127c18e412f8d82195c62989450996067c642893e825b186c07441039176328c4cb40e9802e00944c34081846e2cc200bc017193603a200bc081004a005c57c89aa8103005c40b808101d232f400b8013099210cc3af88c70206111422389b307b201cc20a4103989e2542074c017004a26aa040c017004a0204067c61b1355020600b8081156e0f7440b89c30456231a040c017004a26ac02d80cf002e00944d5887109c60202067c4491386231c4a8871f03fe0f4a044ce1515ae2292040c9b30102205c030808907f61eaa044c2cd12a10206223881680b7138c1c3820f0b0e362a00bc05b076e3274040805b08ae005a040c05b0c36005c02d82e7194e1a8c1db82170521005e02d8de7002d01f67228e5e802f016c30d801680c73244324808f040d006627586bf1a961b0200bc05b004a010c00b828f000a0edc2728d39003206dc09783dd099214e4248829f09d5010e173859d14ed005e27283b7002e0014074838b0fb2131405e88e719be12ac0aa8bf704e6119415284ff0b7e339c21e8b2708560a2c18b4017802e139402184c50716283c591844f18be169c69280891b0a3592021c01700861b542e2816b08f5010e27284c509561f641c583b717ee0dac02186d7054a018c0aa8574808704d4685826b08c9005e2ce82e7076e18140f4847f08d2005c0d287990bca1f6435185930b3209cc3ed817303f6291454d8aa7154a020405380430a8a168c2ea8103019e18fc37e405b80b6064403e410d979a271203ec05b0072016c01289e300fa0014009810d025a12cc4e285d3198901f62ce812d104e0e84265896304b6314c627807d0caa111422389c50e26275c5e68287002504b6096803980721d7a096cba111b501f61d082f318b2336c64a80c10b92088c3048acd0559016e012807d00b6326c08a88da80b701f402d40c5811e0264049808d003a00ec096403f874212c450b858b198a172c2d785b517fa04e401f405b8e2a016c205884a80b70ea415c846b00b61fcc392800508fe0e842658e0b0d7e1b043898ac70c121ca43bb8755115a17442e685890b16321425882cd06fe38543ce88e90d6e147c47084f900c2111c3d58645018a032404c812c80b711ac1d084cb07060ea470586bf0d821c4c33e8ac70c121ca411985c90b120bcc5988e43034612c4111805b018209cc1e18d61059216bc6b1405b89c61104221844900b511ae1d482b911ed102e1d482b887f31314380872b03c908464ec86b913b901f610880250a060e84259844d00fa162450b411180c2111c088422b874212cc50b8cc50b1616342e584cb18a2132c25984eb0d822b1c50b83810d6e180400d874684230094108822b096608440098ca30d82195c56383f912e60e043e243f998a620da115c3f9099612cc0e98013198a13ac2e986c10cae08ac1c1840b19ea21d2205c657196633d44e443f988ce0e8426584b30026285c66284eb0b1616342e586c1158e0e0435b8601003616ea1e9c129002508466428209800a07fc4b981ff112220dc00284b303a60fe469f821118a631442d789f70af6196425081430a8e1abc2358445088e0f4c4f7842716ca1e520ffc005099607fc4b3819f10c107fe26584b309d631443608657105e2c043f3400d889200343ad41298742096c1be84b31946285c66286b70d7e1b04365858b0ba615fc34786570036156409481d681df111c6274025804a03bc4bb411f8b121eca03ec0e104110096012819100fa379c012407d80fa03bc0128393007a0384271844d088223242c484b1142d01f6077802500fa0e4c07084e3089a11042c4811f056621cc4dd8e29137d047e27180e1089a10f4220855306e61094290407d89be0dcc077802501ea07a4070844d087a) (q (ReplayFast.packedGroup 6 0x331420886c0807f186c17983a5070611fc25885a90d822f8401f889f05e62f9c1d2838311ce349c0ee85e0807f24bc49d85a90d822b1c3b38901007e3852092c031002e000c074c61b00a5039e27084aa80a7247424f893a8063000c2648135002e00c4029887d0726039c128884a81cf21f41c9885709621f0c3f38c49031a019c038405380a62adc02484b10b521b2c3508b2d113e0b240954053956e12c40d785a9112e1b041c087dc8063000c09a80170062012414a8031004a21f2024c4b1035d00c625881fb0b521b2c3508b2d124d000e00b80310006012449980cd11de12c41ee82e3099a0e0c02984ea8093005c09a8031000624cc024839f099a033400984b112da23bc00a84ea8093005c0188003009224ca066cc1d00250126024896d002612cc26684eb0d82195c5638e131116023c0cf8649089a1f3c4f84077861a1102024c013183a23ba001c03100920314001401981d2285a00ac6c10cae1afc561837d034a075a001c135006200640248ba10c361b9400284cd00ee12c4002839f099a039c09288090e5e20dc00a81ef03da03340014125899a005450140e78a1a1fca03bc82f11d20a344b340498062006402481350962186c6428c1d073e01dc62480c102f61d942c487b5112212c42668e1b0f5e234c0cf89ca80ef0e7c1428c64809300c409a8c850962186c10484db073e13342868c6509d6312435f817b0fe6131458380e70d061e1c02483f5188d012602487e8803300c409a8017003201da062c8a9015f0b940574019818a1d8430d88a907061b94226893b00320b8c05a812504060146037826280330e8426580511202227c12d837f003103165d080050c36031203bc031026a005c03b861b183a24ec2658857113e067c087cc85125d01de30d84b1000a01dc062c93b09961ff44808c51113d01de26287d9127224ec2658005198a1ed4275876710ae1ff4480892f0a7e16242c586c10d8a0b341bf8ac70c861adc26d879d0c0215ec2bf892b0b5e168c1ab84f90d06111c03086f30216043c2ec808f018201dc06241cd870213346328c4909d62c240a6412b8712014a001c4cd033e0e0425884eb0466000c3604121898a045c0598510815f01e40914051896612bc44c4031826a005c018801313ba24cc02888ef024202bc4b64121899a38b4296405186ea12c41c98ba11116386c6248e49139a05ec50789fa807704ac3474031802e04d410e8031007601441ee84b1089a014405a8143165a0b2409080c11895050e266833c80a30e4c6bb837500a222a4258814307d60b2c0ff8e4903ca25ca0a1c4b106ea136c2668393165a38bc34d844515861c4c0f78aaf018205ec5d2843d0b120fd461081430156073471688f682871334716814280a308340288148841b133434f41438fe6071c4564051837e0a5201dc017026a0874028800507d601a401d4031843a0e4c145889f053e3214226892f0286215c45481ff041a00c420e8250841b0e4c0fd89010bba287413e869d0af6083429b867904a6109a0a1c39302860d2c39f8d45123a07ec2d78cca853f12cc00287fd156a2402145c051043a13141c58393000a1ff41f5890119f21c8c34e85af0cf200ec0ae8c3f03ce0834129c08f0d7500ee002893900750876493839f099a087446d84b304a600540f780c10f2a32143b289d90b12067c3da887d13c622a40f24253800a0a2c4b1421d924e014449c89d9095e143441341cd8bca0a4c3e4853280d322a426d838b098a057410e84ab03ce12343c38069039900ee273805105ce00ec30f421d91520e2c26287d902ba079c0538787016e18da0ffc44d03fd00c66bb88a9190a11341c482530b32164c14981730f8e08746a1842f0061094e05a8203089a1d9421f8ceb003a0fcc12941e58bca113426d8d77189231940bd80c10ef21f243b2826f159605cc14980ab0bfa323c2934051871618d201dc5e5152a18146bb838b098a078c56c81e5093a00ec1fa8a730a860fb435286a90baa168c53e85c305260144162428b899a209c14688da83ff0fbc03d8795081e037406b81fe850b12cc25788e884df136c2268c2483f7249c1658900838f0dc428d416b82f604e40e34135802225da001c6570005015e05a8aee8023015c00b816b03f604d41c1899f121a09bc65582e3117600443318ce902f619c2137c90d133e12c409a838307ba09bc1e28bb312f909be1ee8bb30746312464c817b0b92390c37b88b084d7111c2744135826a2432103c4470e3e263209ac943040e267c1c081d3099a12c411984eb026a25f20d2c1390349081e5d088ba83f7186c0b5c16b0b56261a0b5c057002e081c4868987071207ec655816b04d625f20b5ca0f02f62abc0b5866284d70e54258826b1432265a135c5e506420e542588c4902f60cb4194849916162a7a0fdc3dd09620e540fd40af816a02ba089c113015d09461ba838909620944705420780ae005c103871481b3057406c8c1a83130e541ba84b11bc62dc462486bf0d8206340c48ac7069e1cec2a4868b0b6209c47284237872a0dd426684b11c16312c62486b70a0a285c36087d5008215fc56380010b621cea119c4cd09621adc27586bf0d82022c32b82751921083e25884cd0746115435b8c9918ca2e642bf857d0b96173c0618666840f24342668987072a081c0b28c971ad6) (ReplayFast.packedGroup 6 0x2c3401d889f007600042588b0d0ffa2d3c4938053018e1b04656893a818f0df432b8ac71c26180c13d8dfb1275014e586803b000217ec3fe40419aee179459b859b0b2a0c1c0b985270bf900ee25884cd09d61b0456386bf15860004180803f037a0dfc70a860300a61fcc4748b4f0b62236c1ca8b7118962abc0c48271008200ea029c4cd09d61b04563837f0c06195c1e68b7100a620bc5a789d880a70dfc26684eb0d82195c5638603079a2dc470381391c2609d470a85af0d7e0c0409f80c7169e17ec4f183a31932285c1198052818f209c1c18b4b17c20ccc40f400181fe039426684b109d61afc5618001018e22bc1d18c9919d217240bd8bb70bde229a063c4cd09d61afc56180f5186a004c6718ad10eed000607f80e5099a12c427586c10d7e03d424d81550002004c06382f31c3e0eb45e38964818f133427586bf1586338c4ad40978a3e028a000c15501ca126c07f84b1007e0a8423f814312c60e0c26684eb0d822b1c32b86bf158600fc0de8ad70c920e046488be10a3e025c04882e901fa25744ab83a31932285c1978ce90b62031c00040fd899a13ac36086bf07363124632801b0d1e061c07e857082ab039424d80ff099a12c427586bf158603d461a801319c6186c568895481ff055407284cd096213ac36586a10e9a314435f8ac301ea03fc00988db19c60e9c3bb82f3178e23da07fc15501ca1334628803f028603fc2668c5109621ddc1d384cd18a213ac35f837f11ee0b6460c415581ca133425884eb0d961a843a68c510c36236a07fc8db11ee03fc3bb40e581ea03920a1c5ed0e0d0396586889f161a03940978c510996186c49d413b8cce30e2072cb0d007e04bc6298c510cae132434e80130872394c1c7839101ca2472097cb0d120103ae61a801281cb08c46a940d199d2034419740db850a13aa02bcca31bc622aa024c0e501d606da01fc049060200c401f82d704c2015a01fc3010062012418d80b5007e2adc42b887d0fce126c42540b580920c040188ae5060200c4024812f016a2adc06d40b5876a2b8c1c480b50ee5036e180803100920b4c01f8049000a06d41ee830100620c6c1c48b05011e036c095c18314b5036e25885a90d82195c06d8d590696225206dcafd112d02d61c4826105ae02d4046812b053611f406d801c825f0124180803106361c5207fc66d019b31fc34d40a389d61afc56186c10746285c64c832f19d2006c2b7853f0b9612043488b99010a105a029c53f158e2b5c2d18ac70702192456b801b0d1e147c2b785608093033402980a3009221f443080e9022a1f9a074c1430e9903360298b9f02aa01243ec838b03a60c0401884b11c361ddc1d682f30bae0cac0b4831704ce007411c85311661028e0248053183a028c07480cd09621f9c43080ff110e317c65b8875110a0634223824481ff0dfc3a1820f0c362242074c0a300a6307402484cd0fb2131418080310542186c3f3874310c222443678447110a03fc3ca40a38092014c01f80a3019a060c25884bb1a3a16a470d83530d7e1b0403886b1158e317c30d860113ee16bc63986bd1695028e029804903a60c0401881050962386c3bb404980a60e2c01f83010062028c5e98b9f10ae249c07482531266382c1a58071075a0bcc0b48267093a08e460a8b3102f6172402440e9807e215c1808031020a0d2c48e40a380a61f6401f83010062215c48084b1025e24cc2d486bf0d62028c074412f86fe12c401f8767060200c4150861b1272041449d892f123a132c72f86b7073a1b042be8a1719322b1c29f847706ae06ca051c4c9074e0e2c1798c5f0bae24bc1958b4b02d21e0c2f08267003a172409d8c1480a700fc180803100a6028c258885710c2212c43e839502ce2b0c557817b025e224450788750bc617941968a94825f0e540b381a7025e21d2051c053060200c405182510962098c47788db072a3472131c4b1037e277425d8e1b13c60f944e24251860200c401f805309ce249c1a5891d04620846289861e8147014c180803104c6084446d82510145084625884cd08fe06fc0cf82111699098e01f8301006230d41314253899238342fd8012825f0eb41798bc680a700fc30d805310ae2184425889106fe12dc119887480a700fc30d838304a6014c258812f11ee27ec6518e1b0d8233d44e8412f896212ec47784b71c362732029c89f1266328c097805284a700fc30d8263099a09f447b84b1033e094c4fb427d807e186c13183a3096209f470d8c4909ee1dda13ec4b1007e186c13184cd096e094c266819f0962386c4e442638962227c49d84cb033e24bc129c4c106ce2d32128c5ed075503564ee8bb313c5028e0df87cc811b099c06a80a30119036e06d82c2843b321400940ff89b603fa106c397056508266cd86c083ff16fc5be41e58a9615720d2c0df07660b5c1308389179602d46898a9c82570b5c130838918d100fe1808b0d0063005c09a8003006200fc30d81a5025630741c1885711220f1442541a58c36215c09583a505e6069432a86bf1bc6221c3e08c5f027228cc425412b90ae12c409541a595862f1c6a087e882570e7c624818d10e902ae26080dd01ae02ac312801c824b04e470c404989921afc3588ae9125d00fe0018135009200c400b81350006049430d82f3070611fc01f87c118be178425885c90b52))) (q (ReplayFast.packedGroup 6 0x275a094c8db008f06ec0948197099a00b4060839503de2b0c3318657156204e435f849b008e00044008347100632040da41bb832e04a4266802d01820e540f78ac302cd065e0a68197120106d66518012832f05340238129000206d43fe4047825200b402384cd01820e540f7866315861a6c0cb8395099a03040f78663057606ce0008950832f0e541b981970779064e0c982f8832f12cc0cb4047825200b40a680e303f6240407181b3036e113407184b3029a06ec34e8657158e35646cf808f125e1f3c02341bb889a0d1c2968905050236d40558908836712cc0a680010672177434e86571ab2023c48a822b09821da44594129805a03040008129037613341ca81ef15861a6c463836f077a22b416887f2825306ec266802d01820e540f78ac30d360004463836f077a038c094416b9842162415f402d82d6258c0d9816b005a08442668c51104d08460b5814d124d06ce46d816b82d606cc24d814d000206d448041d791f22b4447e41b589360dcc259809b18860b444b5865b06b219ec13f8915061234fa0d9c02d02d606cc0eb81ff036a0b242ce82c1046208061a3881e836b05ac0da81b283ff000440b41d78002205c41b8347036a0b242ce81d7103d06d61b984b316e106ce016818f829a1ff20b5c8ad02d603a40dd416b8fe600b60d9818f02d612cc26684eb0d822b1c32b8001098200b4645808f17d222ca068c3a3040203420b5c16b11b5063e0a6892702d712c40b5818f036605340fd889f05fe11cc2648c851265063e0da84b102d7133427586c1031e00040b588c6836b05340008915113e12cc2fd893b072e285c64c83470b12172415b891c836706cc0a68491000208444ec84cd09d61b0432b800111b6367c4d541b3836a07fc0d941d786060da45e2416b86e612cc35f86c11586195c557816b03ad07fe1b984b3072a133462484eb02f61b0432b8b9103ad06ce0da81ff036508ae19c873f029624ba0fdc1fb1219063e15d818e836b05340da81bb1b6a24ba108c897122236d449141ff8962063a0ddc14d113d06de0a681b4831f0e541b78b71189205ec1a3818e836b000448a41b38002231a0c7c12907c61dda0c4cb6702ed05360a6800702db139446886e3076e02fc1484163833236720aec16307c236a43744007829a138c38a83a90ebe34e40038073094902fe0b183e108f500a603c82e5047a185a004c1f50336063c004815b005202fa0a6c331029a05740b6861b13b105b6586815d0322259c41788e909662ad44c8415d82ba2bc40a6415d961a005c0c88169002505360ae816d0966053465e8b0d03660624265828312be26046298c4f0742195422284470e260a1c4e941898312276a0d9c16d161a005c1bc814d197a05740c8880b100a20c441183a10a5a096c1a3869d0c8e206c17483af18ed05360b6815d03222c3400b814d13ee004c6c381b312ae36c45e641b398a619543898bcd13910536586801702ba06444058833029a20120c4c969156a264a0b6c8e902bb05745868db5002d05760ae816d197a236a0b6cb0d002e2eec47881698e5a378a0aecb0d002e05741b783bb03221fcc4518adf077905761c98397117905661a389790a5a25620aac335055905366c3883110361a4c363414993ce277a09fcc0b07320bac15e4129829222ea02bc6bf0e262f3443a404b88ba039a00ac18d0a290006258805706020004008804b002a000c264801709d61b2c350852d124d015e0258015060200040018017002200fc30d8ba1113e04a449d404b802a0c0400080171201005601f8ba1096204fc00a805706020004008839f0006132423f8c4909d605ec3658a0f0d4214b4025413f8c360052072c6b70afe028a00ac715000200541d282f307060c0400880030992143427586bf0d822f1c2098cf50fe9005618080010006132427586c100220e7c624818d00ae00fc07280150eed015e180800100220e7c09f822b00ad03f62d78c7a80af04fc02b8301000203f40084143878e33d207ec39f12c60dd407e405785e60c0401f800100060e0c5ef8057074a0e0c17986bf0d822f1c67a88ae827f0c04000801100060e7c624818d12b5043608688dc824f2b1429640fd9c9225ca034c2cd0e9d012e35f8ac3138a338c4ee400189ce00fc58680010dca35ac2e2816500d2072c56a804b0482056410881ba80d300fc6b5821902ca17142b2816d07060e9c5ef82f705ea01a2072c6570eee314c40f4069864e09dc6b84001807e0004034815d15d501a60938b0d01ca00fc00080fd120201a4009812f1bc624ba097c6cb0d4204bc1c8891c825f394c3fe4127961a03946c0892681cb00fc000815d15d6000401f80e501fa01a400981d3096203fe1ca8c49031a1dda07ec15d07160bcc1d680fe81cb00fc000815d17fe00fc0008cdd02ba03f40208013024e074c0724127876a05741c582f301ff08ec5fe8d9903fd03f600080690026074c6c080fd1bc6276207ec6bf1586338c4f183cb0eed01a601f80690001039626684eb0d7e2b0c6718776818f0dc426684eb16e2031c72a86be818f133427587d50eed00ee26684eb0d7e2b0c6248ce90736272a000c03b025e00ec00088ac80a715ac66b4001800212c41508301007e06f40298395070213342758c4b18921b0432b801b024e0532029c03b000220245a789628077) (q (ReplayFast.packedGroup 6 0x542ad814d0962227c3fe892b088e1222022c89f0ffa24ec22384cb189d00d627084c1089a012c0558076804300b400a8bff02a602ba00ac01512ce0054016861b03662eec4b9401f86f2008200ac04500de007c01680350c360e1c00a84b10f7e27dc07484c51bae2c1c053844703c627940a7877b00d61e1c00981cf176606744e4406f803e05344974045803e00544174035803e00540a6882f125e133462888e8803f01bc0168035003e0054000861b00f60224022801281130dfc0b48797041e270a03dc1ff005a01ec4198045863e011203dc4f113cd01be0168035003e00540a681b718161c14389861b070e24ec2658027121a0e84262844903c60a1c09c8128808b375c58380a70ef500d6016861b006a01140378db5002a007c01a804500de23dc60581690e0a1064009406f899a000462888c6808b000400a8035102e0ddc01087f2806b00040a689151b6a227a010c4af029600a200fc02d003e008418f8dd7160e029c238878680430054016861b095e0534000801302d23834009891506fe03944e1401f805a12bc0a6801f0c3618c426584cd1275007e00a806f005a0eec0008021037a29dc1a8868b0d1a19bc36d803514ce09e400f8a8f00e630ec2978a931c462a0a01ac03500e60904125822114da2a3428c855e806b07440e78035032a05da010c3bb037a0d4434586890cde1b340108a67003e090c1268a6d151a01145d58a5b038a294200fc1d1039e28340ca801f02ee07f401b8523150500865b4823f048e09245418a6d141a0084546406f8002004c26488c718a2205a017c67117fe05ec0924029899a08242754015805a00bc01d80150002147417280790c2e2ffc01483cf0626095a017c015005a000403782e500f2185c3388bff032a05dc01780350236095c07183ce80df15e40d085ed07ee2e041d28c8100f601bc1168d6d166900ee1c38c1e802b00b460e802d025e022400a861b06ee1334258803b1b6a13ac3608ac70c02180c4fb89f10b6e028a01dc8e9099a302c3828713074a23dc1d186090b9208b40574015805a186c1bb84cd096200546da84eb00762724360818d0466195c08440158eee23dc474801511dd0226016861b025e1334258800106fe13ac3608ac70112180c4de89c3014616d44dc412f829a000448a889f126624bc08ec14b13cd040626484cd124903fe0b489d881d313340be86ce81ab0684338404f925e05a448a402d829a00b408e804f01aa03fc41384dd01d21314073845f02021a0c1f784490a521034053806a820312c449384cd04d6275a07fc0e901aa013c08e802d098a004c6f188271cae2764270804b13ae057c6778ccf0f1211243c385c1160606ea074c6bf15860354027814d01fe03a461a833681ff1afc56180d5009e04740a6801301d2249c671833715a2271206ac0d5009e258a079c5730b1e1a1437540d581e603a40a6804f1882047400080ff1356278c1bb84b109da111422389d701aa004c64282f10cc2276206ac04f09620474016814d1bc62ecc4ec89c502be1c345888b41199e1e2438284a90b822c0c06a8c8681ff03cc074814d009e310400086bf0d822b0c5638a0313c626ac3d486cf06ee12c46058445088e276438689d681e70534027892681d3013c08e882681ab0e8c079404f81d203fc1ba8101025e133428d8395005a057c02784c502d61a6c34e8ac3158e2abc0f7817b01821cec2d7894301aa11e20b5c00112a20d1c1ba83bd0b2205ba097c0e901fe0404233804f005a0534258812f190a23fc26481fb09d904be027814d01fe000447d81010d961a8467c834703ad03fe02780ff025e1334705412f829a240207fc6cb0d421afc080804f029a0dd427980ff00021b2c35086bf0e2623ec48188f9068e0e5c2848729176223f4083c5c90b120b2431e4101823a013c40440e9809e05340748901036604044b340ff809e000407f834712a103fe5618361072a1c4c027800101fe0dbc236894701e604d207fc395077a0b240b7897302d6256a074c04f023a05343fb8805099a397c000872d10010356270859f16f2110c69d8106809f013c07480d501fe137459480d501fe17940278395023a00b40008817105e16e439183470b3a14f403840ff823a013c06a802d0962004c0e9802501fe2b442ce40d5809e13341b8811d01aa04bc642801309620392097c0d5009e04740de812f046e20ba097c11d0002205c087c169105d035608e8836809f0354027818f023a00b40a681fb025e043c00941fb89c213142228447125e24ac0af804b03f504be26480d5031e0b4408e814d0962199427682ff15a204ba0fdc789199e33bc10f87870b2606ee1f8843a81ab013c0c7802d029a0b4406a8447125e24ec49584b102be33cc6fe40d585a2085449d404f836e063c168811d005a05340dd80d5002630d417381fb1256111c02741fb898a039c22f84e10d0617943c08cb8809f05342778aa3009e04ba06ac4af08ce0dc46f186c1158e03520ddc4af05a224ec2dc8dfc831f04740c7412993ce004a08ec02d191a0d8c575814f1bae02cc654844d18060474035812081ab0004300892f0b722452023c9db1b6a26b2016c129008e00b40a6800112c6249c4d584cd1b6a276406a8827189e1114223819681ab13040da81930096321406a89c4836b113405541978e3e) (ReplayFast.packedGroup 6 0x2b8c5bc859f0bee350c0524025804a17ec0024025804a00d4002804b002a21c40678d151229033e25883951a3a03aa025c035102e0094002804b118e126c6788914809700142d68b7915a204c44734025806a033a002c035002e001405a8031122a001405a8031006a04d40258393099a04040df88c709620dd40d7834b137a1ddc2f28dcf076226e472f80251896312434c82a302f60a5c1ae4101816a21c2002c035002e00140448915000a02240844005806a04d40258017000a046400a83dd09921ff455b8cf91c5a227a002c035026a012c3e18035026a012c0808109000a00d409a804b072612c4624817b141e1bb2084c04b006a04d43e1881682031334000801510b6071c3f1404b806a04d400b861b009602d4018891110da133425881af135213842f28c85134e067c45f86ab11ce04b2074c0891355012e01a8017042500d6025834d0069012e01a804b0f4e186c07480fb990a2772074c04b0602186c092404b806a0d340254071990a23ba01cc61511d100d601a8b0d007100d601c8de700e200e401a80e901f61e94080801307ba316c0f941019b6a12cc2648e5709da2214222871f110d03ee03887e681d301c401a884a80e300e4038816d01d202d400a83dd02d212c4678836f099201ac41781090f7e33e41c982cf0d361a743d286330e46287439f867d0cae395c22285b70b660c142bd8147027a1b9c4f2864704ca023c04880fb04ba109c2c083d70dbe0814310862319fe08a415840e9816a00541ee8169006a05b447440718072186c05a801507ba05b407f404b8c3600d446d40398072012c01a80b5109636d44438c851115012e01c804b02d202f42fd80b506de00d4422883d01d2065201cc03500961384038801307ba30d400a8b29007220e46da885280e301c4568804b02020d1c48e410180e22b4402580350602080424d81c480e301c402540398fce1f0c01c4071806a01c405e889e81cf1c7c4954071806a01c43e1849b117501c603880bd8f4a328a038c0350fe5012e30d804b00e20f7400a887c8097186c0258071816a21f2025c61b006a05a410983b516f2167c56885f700e221444918015017e012c052c277163901c646d80a5138901662228196806b01c40598035017a01c426280b3016a016418085fb09c2045c0738c3d0af6239c5ae8549025a113c38885e50d42056205ec071016600d40b48071098a01645e480bc80e301641a6810109ca01c40ef8101001e2adc02c81330d92345443440718202003c55b8059026612c40a58013110e16e41a38d8d00e20e4c0d6855710d1077e594801282b7003c3f3410180b22adc00a8101069a215a080c01500b20d340998024817b00541a6888680b302f46e780bd0bca137402c80b506020404096c4c50166045c0738c3d18522d745054101817a0164262812c817b01646f38059016600d430d8059016a12c4080830109d61b0456384c50166045c073857b1c1e30a202cc05902b6003c30d8dcf041e276202cc1df0986186c009815b001e209c43e84b106f616a468a86d500b21b04362859d158e190c301857b0f1210ac4eb808f0221016636a8d1509ca234402584c3076e02f42a88cbb08561a8c14e82a50b0a160c3e38059040a0a4c0f2400f801e00520adc61b040608441098ad102b621f2109c61b104e249c307898684232c6c00a420f8c2a21f2104cab70029080e30d81df186a001402141df8026186c07f41338fce0b4443040e7987a04cc07341578f26055c17d41c9802a0004438415b869201c20a7c9bd118e12cc0d740c987ba005202fc05f01921eaa09bc5ff110902965708ce2801f04dc0a7821302b6003c05241378e7a0a441b2838d03be04dc0f1415b89c6056c0a7821304e607220ffc48b0c7107f66218d9f12d107ee32b86e683e7212c430886910ea0de4629825b1b85075e1d486dc838b1ddc1a388c6806b03a401a41bb834a005c3d383491bd21dda0d2c0b5036e005c43881a5000106de01e84c9016a067442540df81be0b740f941b5869a125a0d9c7a703661e9c25d834d112d06ce1a688dc833b1e947054195872602d425884c910760b2c313418f90d61e8441e418d823e182a0bec5df108105de1548c2082df00fc438416b859205320afcbb310e905365d980c708c1052e0b48886825f05a443c4129961a215a08cc031002e213a032c1cb039e019408c412593b236d44d5412191520072084c1351b6a2642074c4e1089a012c0da84410b321092072c38917bd02d600a80af80f211343db40ab889a0482053c4e30e69012e260804a81430e1c1fc409781ba09ba035c26d00d502260de80b480630c0401840038602000a008c301002101ee050820280df134c367402d87263922010c44509da1b0432b8ac700dd0056010807b09660534016801500d60004642861b0026383465186c1158e02241c086030c02025c4b94089857623ea03dc015005a156c03588ac80df018c283406b80de00543e9806a80df00b400a855b00de000401680150ab6231c1bb806b0f1201de2bd86b680d701ac03b8687004220b403580770042005401684cd01de0df42598c850026039430d883680ef00b400a855b11c212c4016802100d600542ad87f30eaa111c074806f8c3623da035c02d002a156c0a6802100d6227c3fe8d170af61e22035c021005a)))) (q (q (ReplayFast.packedGroup 6 0x6e03180f5001600b41d084cb0006005c035801507ba12c40b48059059e009400d8dfd17ea2ae434d8445088e16cc2db857b0b9e1c4c022860b0b162dec36f86230ea233943a940598016018c001802d002e026425880f5002a0f7403584cb11b61ea401a8e5700b213b204cc0630006005c07a801501fe0f7201ac37b07421afc3608713158e182c01a860880c7002c01683a10006005c0318099036e1ecc2c487290e2e2b1c60580a50f42212a052c87b190a21e204cc003002e00b400580630fc201de3d2844a80c7018c05a8003002e005403b802d068e132c25887f3103e1e9462c8199032613b4076829d088a057203bc0b5002a0f74001810f002d018e05a88268017018c07a800300ee028400983870752005c007800b029501de03180f5005a0e842658003002e003c258837b00ee004c642887d09e60b3c00d869b1bfa111422387130b720a1c440407780c600b42588003002e0dec00784cb00ee21f4279801b0d3a1114223813680ef000c00b816900c600b40078879059e37ea031c003007a056a016c06301ea000c00b802d0c2a001403b8013190a27da03bc005005a000c03b80170f4e23da03bc00300b600b40018017000a0d344f1406380c601dc0018017005a18540028099077600140de8c9b190a1dd43d387f48133326c41840638006005c01680630006005c0168615013200140018017190a02941a689de814b06ec0014099800a026203bc005000600f441b4063800a0d34414402d805a018a038c4c1070a0ea4271875f11a207dc05d83e102c60a24215402d8006005457c8003002e00b402f807107260b3c1bd80b5002a19cc1ee4071816a00541ee8005017a1fd202fc00513c500c600288f6805b00b41088062805b000c00b8005041222240b48c0b111a1c4405086a110fe14b455b886280370e4c1dc40038036000c05a8031122a006c016807100be321444f87a7126500b600d8003016a00c448a8003024a00b2038c05f005a132c00d8003016a00c403880771226067c44940778c2a24ba038cc1d00e224441ba807680e3307430a834d1245017e00d8003016a215a016c01b000602d40188005122e216425886151262321449a87a7036a3074450401b8006006c0168071096204d405280eb00bd029622684b1074601c468e81350c2a0dec4c782f10cae2b1c5ea8603020622d2038c0b510d1017e64283a3026a347445b8c1d069a260a016c01b026a000c05a800510d612c41bd802d01ce22f2016c005003604d400180b510d630741a689888037000c05a8031018601c400d81d3005a3214075814e805b1134266819f096212ec0e9805f05e2195c5ea89b8803704246428467070212c41cf80a51a8e00b400d81cc814b02d4445402d870212c405a8bb3005a21d4052887c821302d40188871016a04066da888680e3030c0018101016a00c403888c7096212ec60e810906ea26aa038c4b109760464038812586f601de03b8116823318541bd84b1097604244744101816a00c4080837b096202d46a3884b02172b1c5f48116821311342588c1d022e15ec3018ac7167a0bc44ee40c3800602d401880c3012200144e180eb870212c4073c1410051030e2588003016a00c404881af000a030c46488f10c2a321447540c3800a3074067834d018632144ef40cf800a270a061c0050c2a02661a689da812302d4031c0051121017e0a289bd09660de4014404f800a1ffc42c8917189a185432b89310d821f4c72b892c808b0e8426482cf08e500463ce8880801b001425984af11d5000e002800300222434027805f113e018c0188857122a1e9c1ee893312020034022892a80c712c4260800512760e842658767002a0f7404884ed1676018c36085d3122a153c48e4091888a111c0734063870212c41d084cb09da193c59d86c10b1a162c2e58657158e141c0ec8ad708a602442db813a80bf12c42608005127624341d08767042232140188857126624542d4837b069a1b0436286c30f6a326435b8927158e190c329858d0b16172c2bd83870c021e242db833f1256188c22380610dbe042c2c0808f04f6026404981e700be04e4317817f0385013e00180051276132c4978063002a08241ee889f1bc6013c0d886c1071233d45e6891c80c700c420f8856804b0dbc27940118ffa000e0128001007e0e24008800301860d843318ac30cae2b1c35f8de31cae018c5d980cf17be3294179864a819f00fc1b08ac30d7e378c3318657158e395c0318bb300020e244e487c319ea27640f488e880c700fc000800513ee27bc0b28cdf07aa2c4403188f6818700940088003007e000400288371766207c17980c301ca20ba061c005106e2ecc40f82f31bc61afc365866b178e1a841d28b2d104d009601280cf01d61e1406183dd132e250c084806f088e00344c64109819e009407580c307ba005443481350c2a2642061c3a3026a030c4c884b11a3a21a410888bb021211141034109896213343d284ec81870e8c26684af08aa32646328a171732173c06180f281d7012c067c4b10a1a00964078817004a20cc1ee80150fce1854642882e804b00945d984b106f6207c0168827014b0e941cf84cd09d61ed463286bf055217aa016c37b096200b2025c005133d00d62e585cf0b16180430185b70f19009641b8005804a00fc0028001076a) (q (ReplayFast.packedGroup 6 0x3c5e6883f097600d444a4033801a00b400a803d0062015c019821c807b00b400a8005008e02f41ee87630079011e0078005109a234c1a588dc802b011c00a8007099212c427586bf0e262f343bb4015800e132400a800f0006001446984b109d61afc389834716720432016c059096600b4265804a805b0034012802d00b212cc02b8033002611642608c610a0e351c02740578006015c1ee4059801a000c01884cb096213ac35f8063164a016402f87b90025018e01282d900050166012802d06f6003401884b1099613ac3608ac700b212ec02f84c10c0216bc35f86b10e26132c001800f157a16f42e4817b090a114c23a405f801e227a02cc00f109500b6016802480971e942754047817a001a018c00f006100fe00588408067001426487a70fd23144431400d8962003426584eb0d820aec007800d177623a200bc00f00662102006c063001e000c00283ff0096005c01c8013007e003426686570cbe1b0438884ef00be111c21a8d3d11c5005e0258005000e016400b804680c712c403184cb09d61e9400788e91776018e002804b00c6001c08e89f680c7012c0018039002600fc00684cd0cbe1c4402f897b0035017e002849480b3012c0018015000e015e16a83850f46328a025c00f000a23ac30a8169000e2132022c34d0bbd00fe1ee8007001e12cc27586c10cae31346878d9f0556314442f400b872e0dbc265800b0005005e1a38016807300143d38038807b003c00288dd105225946288003000a2c34620400d87ba001c007800d000a31340fe87e880730474444402d80062ce400a4017801e0014469811d1395003e0168c1d001e022400b8ab7037212c401c8003008a132c1cb8505142e189c2e4858906960b2431e89a2807300b460e801701d2003a016c035002e003c0448005005a2adc01c895105a237ec4e14039807e00e2016c017001e02240168045122a12c401e800e808b005c0078089019d00fe2588017001e022400288190ff200f625d821c805b005c0078089019e00b40078089002e2452016c4cb0962005c00780890976004c4d589b91cbe00b435f4039801e022400b8ab7019e074c00187f91026200425780c68037001400d4017802e0d34007401b8c2a24c200bc017003500b626d84c507fa0fd434185a48037006c07d802d0996003c001837b0d6e15ec25884eb00361afc35883490976249c07884e30aae14ac58c88d102f6114c24183e708860c9c1ef8d5d0172142c4e2401b8036003a016c05f002f009c001400f841200b4007816f068e21d2007c0390392003c1048017005a03d40018875007a111c4428b0d10ae2ecc0098c8508321d04443403d841212c401c88610e86003c00b84cb10fa00b407a8003054201bc276885700ae02840094039801e03d41ee802d002e08240018875176604a2016c017041200fc00780f500720e5c0b78ab7026600b434e8ac7042a28746058445088e15ec4438ce5110900e6104801710fa000c5868c2f10ad00b62ee802d077900d65868002802f00141048890802300144ed81491359003e001800f016a005c00884c501662c3422685330c5a2152008c011006a005c00780b5007e000c258811701c615ec438888b06de14043b24035802e00440078c1d016a21ec64280b5007e21b45dd8878802f003c05a81a510ae003c00884c5016a074c00180170072057c0ab8375096200d201cc00f016a00fc60e886d09620dec0858d46802f003c00884c5016a30740e984b100722f241ba8017110d00e601f812f10d900d60018b71195a0b240a686be805b0dbc42d40178006378c35f816b16e10046002800f016a2242007c2090fcd002e2828627020e285a003c015016a0f72001c00b0022132c003800f006a32144cb8003000e003c005802d002d00d60058003002e00d43608657083500d60058e5f132100b63d388ba801f000c003805b0016000c00b834d130d001e0058869000600b464d800b000e0f740078385002e0c04038898a800f00140038868801f003c01a402d801e00b401c8003001603d46428013002e02f445d403981ea002c43480c9006b002c00180171322047445d402d801e002c001880f002e001405a87b310ca16240c7400f8016000c00788688023012c005c00b1c9e00b2005c00b000600e4642802500b6138c01680110742132c00b86bf0d821b143898657158e190c3058609189a1d54477858d0b16172c258837b0c06180401a857b0a3e0b343c488e11632044422980930cce2e6201cc003004a016c01680390996036a01cc0030016009402d80170d82195c626803880671b0432b8c4d069a185446a4025800a1c5200dc61513b10046005802d0996000c00b801100b6326c00d8833190a1fcc62686570d821eb200dc7a70fe50046005802d0996000c00b80110f4e31341a686570d82397c4ee8c8513b1004600880030016005c1a688da8023000c005803d002e0d34413400b8036004407a800b005a132c0018017004a321425880130e86212c01986c10be600d2019ce5709da1d2c44240258202212a008c0110006326c3f3801b802a000c57c8011801600b41d084cb0006005c27180630036016416780250d361a743898ac70c161624258821517ea302c222857b088200446c48b330066029a008c2cf042a111c07a884500220114009405990fa) (ReplayFast.packedGroup 6 0x3dc4194021804209a4039804881030294413839717620b2401187fd001a2f6c3f3834d007e021c39287f31066133c04085c90c121c5c389870b02ce2022040c3ab01021672011c00d0c3a008c05187e701060c0400b40a3801a028c30e882681470d34041c00d007e020c615802380461fca041c0a5104e00343f380a70c32020c41b817b030620cc2f68bb7101e2cf40518c930d35029e3f3881f014a0d2c4134083814a020c41340a58c3a0032041c083106e33a4561869b0cc62b1c35683bb014620cc0118bb10fe60e2c62f882f079612d418a859c81470eec179802306ea2ec43f98c5f020a20bc2ce84b51329020e30c800c8047003401180438c3220da011c4b90702003439783a30c3a209c021882f1b6a00fc05283bd17ea1a6c34e80a315861c4c32b881f19d20cbc6108c911466061c0c5808b034e020c2b780230552097a052c043105e36d401f882709720294404859d034e0f2c40f40a585920e8c269870b0e2e198c32e860919d2203c1968ae5103d010e41383a309a612e4006872f008620cc5d9881f014a00fc6d886091842172c053826d016602d432a87051b42343a05ac2c90cd62c9440740b39b62182429f84b91bfa2fd42db85da814f0e8c00688091926059a052c00d104e010c4198bb3103e028c5d882c9014a1f9c57d866315861c2c1e48808814b0bcc07280a481030bcc1d78389061e349c5f385bf03ba020451340a587961672051c2f30d36050c34e40a18746385a04cc2d90c3a0042049c2190edd000600080d2812300044ba408980021f42042c001119d01f600089f880ef00044ea40718002223a037c001109101ae000888280c700044b8405f8002236202cc0011189015e0008984809f0004479404b8002273a023c00113d9011600089b080870e8c26985c70e2e198c65881ed0b92135201fc001097a270201ec35f174d00e600080f511e6273c4fe8937138236d45d9821d13e900d600084bd1382000425e803511e636d44fa4035800212f40698bff00f2054c0914031899e0e5c25c816715861c4c674832f196230842e7848109460214079402d81821ce43384017897a000c25e8001000a004c55b80310012187c61a802d0c22373c00083bd0d3a2b1c00b89c0806710040198aad08062aaa019c407155100b6016800112c100c6000894e805b0004412880705962032013c001102a20941a3881c800b2e8425e80048043136410540058002270400280270042000c014c001068e273a012ce551bf90086002801995a2187a002c019185600144bb80190c3a0cc401080191856001401289151cb226aa012c0191856001440b4021803218646158005135a0cc41ba80190c32001461588190016245a00fc00103d5006e00089fc80330004002801903d6003200cc001138100161988004802f302c0034015899e3042002c005097a003e0008936800b003c0028b1b0776010a007c4bd001e0046000899a801f001400784d106f6146a007c00d105e12d42dc8005072a0eec007859d1b19003e22a84bf071a078c09c89b4800b003c30e8004801f000449b800113360004007855b13c1003e000800d019613441bd800f0006001c6058705158632d44e783a50db20b24000839f0e0a1c44561867d03e205ec113869704b625c2007c001001a032c001800718161c145618cb50c82273a006c0011069002e268851a800f00044fa4005897a000e4f08001800a0004001831b0049001600580111936003c00684cb0702001c03e80110016001400187b30b1208344d384c1190a118c4d4849f134100460028915000e0034265800f0966001425d819f137a32144dc4007800a001a005c00500220034265800f002a005c4a880ef001626ca00bc00f00ae009200ac005102d0046007800d099600144dc819f000f05bc00784b1001a132c27586c107021adc5638ad7000a147c35f87130006001c5e680a3134634c4008400f800a003c4634011800a2452006c005019d002e26084b307aa008438f4005800a01dc0028011001600340078003002a006400b849f0036391c44f401b801e13ea00bc00f1936225200ac00d016a002c00a8349001e05f200ac00f008a232a002c011001a000c00280310966005462686570d8213ac263822f1c1a321400d4015801a004405a8003000a21640db8e4711190046005800d002212c407a8017003e003c70d84bb002a233200fc0f5002e0e8c26680b5001e000c41f84b109d6285c632837b0d7e1f542c480c10116210412c8bd0802f133400182a109660de401484eb028e04f435f86c1002e07ea008c00b001a02d4007801109660de4014814101210046002884d1c76234a005c01109960674005401795860342005c00d0016005c64d805e803302d40078003107206dc7238846802f000c006800b05ba00442658b2518dd002e00b8c850032004400784b10016235a00cc019001a005c260800308c6003c00284b103650066008800d016a003c258803e802f0044265800d016a12c4005801709d500561d1801880230034001803109660044260801f0121004601883790966003405a8003007200540a0850f0052111400d80df0ac60d34008401f989a195c36084eb190a00142318e0c802b02d40028889111a007c2b18858801b00cc03b800d043a00b401984b1099613ac35f8713002a))) (q (q (ReplayFast.packedGroup 6 0x2bc007806300f2073c00b817b007e10843be40278032005400d802700c60b2c0018cbd00f2003c61081cf0e3605ec3344027803202bc00ac021059e005400140198036006430f8cbd17ae003a012c0af00c50026004800e8033006430f402380060dd4007800b00960e74027808b02cd006600d800d001e1624005804b073a0054057806304b6005c01f877f0e2e198c33f8cb102aa1df200bc8a9012e11345d280d702c200da00ac021003e0084006800b007200fc1bd800b0096156c55b8007027e018a009c03f0efe018a005c0230042004c0018027001e005401f836f002e01f400580190021005e0098023002a009400b81a109b617b43c885790f9232040158188804b005401f80130049008e00a803f0026008c012c05f00e1008e013800f0046134406a807c80470094011804f002a0004013800f0026000c1ca803f0bce0a0429a800718161c1456181ed03de05ec0608343046a01e404f811a804b008c02780130006009c0078015007e006c29a8007096a302c2dc8705167a00940084023804e003c0098003002a00fc0e9834d1b6a008c0388791000d004e013800f002a0e940098001009238fc008804f073e186c00d84d3006600bc0384033804e003c30d801b09a6004c0248011073e0e9400a80011c7e013c01f804502f60a62009c3a5004e003c00a803f004200cc038803d009e1b640028ab705920264009806301960e7c1bb806904b6006c61180a905d2162433b403d80420e94013800f002a00fc044861b003612e401e801101322c9415a86551886018a01ec3790e12032c034866317ae2b1c2c5858d0c922b5c28f8b7b0b660d12019c021004e003c00a803f0c36006c019804f0a7619546178ac30e120042019c0210c36006c00a803f06f60e94013800f006601a4320806280670e1c1d280990785009e019861b0006005401f80271a6e00ce0198d8700e100ce0198de90042316c023402380060e5403e803f009e00d425c8e1700e1005600f8021002a013c06c8071004637a40074015803e008402b800305e6005400783950046016c01e805d0036134c674832f1962182c0bd85c9176e2ee4008835f054e2f8434e8bb0802b007c010805700060bcc56d807d002a004402183970bf6006a021c01f0042015c00182f315b601f400a8011007a17ec1798adb00fa006c267818c802b007c010805700060bcc1c9803d008617242f380150035010e1d78b3104462e6c0d481a3003e008402b80030726044c03181670596096c33e811f055d00f638b871300b1008e00f802100ae00f402780230c3d00f600f802100ae000c1ca8c5f000e00f403e8b5f02f22b0c2e4869b00ce0eac031852d002100f600f802118be001c25a805700060dd4030801b0bda04140088b3d0086180c031857b01620b84056807b007a1f7c5dc4043820a004400f802100ae000c093801f0042018400d8ce902f6317c2f68cb9008501861c582f3164617d40548b930aaa15dc0b98093062d008e00f802100ae000c1ca805d05e6016c5af807d015235dc149859f17ce00446b3806302720b2c011405d803e008402b800305e601c469b872101b2003c03e804f072a283c0bd8ce100b7198c561805997c2059c1c4806280af186c00d80571936003a02bc4b700a330740274045807e00041bd8629001e01ac1d28e3f0092013c008853b073e186c32a801b008a2b0c38984d30bda07bc1a082e902ee1a3a023c07d003e015c030804700a2013c01f8141037a0c841a681c10006186c02c8d4507a20aec00d85c90b6e16cc38b86b3099e1824303848700b60e842b7854116da0cec33a8a5680a306f403e8051001e1934095405180ae0184023805d009e007c01f814100fa01440bd806f1b6a186c2b680590576001c00d85c907b61acc267856680df007c035c03f00bf0d34001405180ae013c028828f0c3d01460308047003e00fc0a0807d00b61c5c32b8d9f00a2001a02dc05b0b92186c00d84cf0b7a18241d0801080b7050402cc0fd1a89015e027801f007e05041a68003074a186c02282bb0ca22e8c0bd81c280a300fc1bc81d5011e33ba022c04f0036003c01f804500f901261d382dd07860d8c3b640458972028201bc05103a1003601b804900b6187c398804900b6187c2f2873703561e2c00684df0926129c3c381e0806f1e64024400d8092016c00683b70c3d00ce02d861e801b012402d84df00ae00ac01b800d07de086c6e885690c3e0a4c2fc400d80660024006804900b601ac022834d00ed00ce02b80370056017c019805907d1017e02f804900b601fc5df405f8092016c26f8dd10dc2187a02cc4df086207e202bc009001a015c0ba817080af1d64024cc5b0092002402b8c85000d015e6da806f06920212024c00d007d009e1a68070801b0024038800d01c21be464d80030696012a006c01f0019002625e81f50336072c26b800918b632f4013805f00b20d1c042402783ea066c0e584d718b6354465e80270122015a013c1f50336072c26b8d9518b632f401381f50336073c0e5802b086e12b409c807306e60122039ccbd0005012652c84f280871f64055402386ea355a010c0210d3a003401186130fe5008e006802309ea1ff2010c00d0086029441380230ffa00345d882c90102207c1a583470fce00fc61587f3004216743858717179a) (ReplayFast.packedGroup 5 0x8c127800d007e113400284e10432085c21e843b01ae03742c98293003a08142df82fc8047008400380030026013c00a8017001e003401f83750016012c1c88d330016012c111801106ea0e445198c910272023c036806304b6059c00cc0110016012c561867d1282338c15780c10f1e01f200bcde7000900560028de7000e004c007804f001a00fc001800500f2014c00a80110596009200ac00b0096054403183c91586338c03e8b371aee0c1a009c017001b001c001800b0051001e30d8005800e0084006800901320012004c00b0096005400140058036002403e8007000a008c00680110766002c0258021179a1c5c5638657009e2ebc59c83c3007e018c1b6809b09720064300400d8036002403e80230016012c5e687170c3e0034005804b131622741c280128047002c0258bb3001d00360038021001201f4002804f09720e04005804b00362f3438b8ac70c0216bc30f83bf078200345878062801b195c1ce825b01361dfc32381db199200fa003c00d001201f4005804b00360e745e687170cae2b1c0038011169e00ec59c803f009a013c03182eb0972192456b864704ea006618581da800f0094005804b0036002403e8bcd0e321a0438b8ac70cae0034267839d0112096c1bf8c1d009e12e43248ad70c8e1dfc2bf857d0b5e0ba417782ed007e0e0c18c813902ca076c003809504f6027422a82250e3a0abc2c68666801b006c005804b0006003400880af00c60d1c12d803f17420644011400d8036002403e84cf0016012c2e9800318221c5c006804f006a0064170870a8033006c004807d0006003402782a100c600c4586800e801b133c005804b0ba6304438b8ac7001a005e08a803e8013002430f400d981632a4003400980360024008800d1aa2003c269800b00960e745a780990076307c1b180170e0a2b0c389860b0b1200b45e74017809e00fc56b8c0b0b5e001c04680bf016e0192006c0090022002c025801b073a00840068d51001e134c00b800301320e9c71f804f03de198c32b82b519aa018a006c0c100420024008801b0016012c006800f00320b2407c801f007e187c1d38e3f009e0de460c85e880330034007800b00960e7400c8355004e000c06683bc804f0964006800f09b600840088099074e2f3c71f85890b2e013c6af801f02f600fc6da81ff000d006600780210022002c025839d002e000c04c83a71c7e013c00f803f05d60de415a84b9085a018a00bc00b0096005600f8347007d002600a80170042032c0044017802a030400d861f03ea003c3c780af00c6002c0258c210e2e1dfc062803e802b002c025801b003200540138589001a)) (q (ReplayFast.packedGroup 3 0x82002c00100e2002c025817b0302061400781d700f9000e005804b000201c41a5800280030034004802100020b6c0084001801200840068001000a379c0078007022a013a003c0090042003400382e10542018c12d800b0096000c1c8837f0592059c005804b0d1e0c8c00c4009800a186c004400d800e0024005804b000e000c1c8800500420dd4006803f0026013c00a8017001e00741de800b00961a6c34e8ac30cae338c519807d0272010200ec021002a008c006803f000a002c025844d003a01e412a854d09c2093c10c82171b4e009422080d701ba048402a40258b260a4c1028d7713fe01d200ec02100f2) (ReplayFast.packedGroup 1 0x25e800b0096000c000834900e1000e01f8003003e00840028007001e0e0c30d801b19d2198c202836517c20142003c01f18ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23852 : (runProg 6 (evenMask 217) (s23852,get4 s23852 0) p23852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h44 h56 h62 h64 h80 h84 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s23852 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z6733 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1830,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z194,Z5014,Z194,Z194⟩,⟨Z1117,(R (R Z7444 u16 16) u80 80),Z1117,Z1117⟩,Z2205,Z3540⟩,⟨⟨Z363,(R (R Z5218 u56 56) u120 120),Z363,Z363⟩,Z1307,(R u113 Z2509 113),Z3866⟩,⟨⟨Z518,Z5535,Z518,Z518⟩,(R u62 (R u29 Z1510 29) 62),(R (R Z2757 u38 38) u56 56),Z4378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R (R Z6933 u16 16) u80 80),Z934,Z934⟩,(R u102 Z1966 102),Z3317⟩,⟨⟨Z276,Z5072,Z276,Z276⟩,⟨Z1148,(R (R Z7653 u44 44) u108 108),Z1148,Z1148⟩,(R u45 Z2302 45),Z3619⟩,⟨⟨(R Z403 u80 80),Z5258,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1360,(R u49 Z2531 49),Z3994⟩,⟨⟨Z548,Z5587,Z548,Z548⟩,(R u29 Z1568 29),(R Z2835 u120 120),Z4494⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4910,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1018 84),(R (R Z7077 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u103 (R Z2027 u101 101) 103),Z3393⟩,⟨⟨Z300,Z5117,Z300,Z300⟩,Z1197,(R u109 (R u102 Z2360 102) 109),Z3759⟩,⟨⟨Z471,Z5426,Z471,Z471⟩,(R Z1409 u92 92),(R u49 Z2587 49),Z4104⟩,⟨⟨(R u28 Z573 28),(R (R Z5643 u56 56) u120 120),(R u28 Z573 28),(R u28 Z573 28)⟩,(R u128 Z1647 128),(R u124 Z2986 124),(R (R Z4658 u56 56) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z4962 u56 56) u120 120),Z159,Z159⟩,⟨(R u93 Z1070 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2122 109),Z3460⟩,⟨⟨(R u103 Z335 103),(R (R Z5153 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u84 Z1239 84),(R u109 (R u103 Z2422 103) 109),Z3813⟩,⟨⟨Z499,Z5459,Z499,Z499⟩,(R u93 Z1485 93),(R (R Z2651 u20 20) u56 56),Z4210⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5743 u56 56) u120 120),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u102 Z1756 102),(R u124 Z3029 124),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4809 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z6784 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1847,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z226 65),Z5041,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1125,(R (R Z7455 u16 16) u80 80),Z1125,Z1125⟩,Z2229,Z3581⟩,⟨⟨(R Z374 u16 16),Z5228,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u28 Z1322 28),(R u113 Z2513 113),Z3875⟩,⟨⟨Z525,Z5541,Z525,Z525⟩,(R u93 Z1531 93),Z2787,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z955,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z955,Z955⟩,(R u102 (R Z1974 u101 101) 102),Z3321⟩,⟨⟨(R u102 Z283 102),Z5091,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1164,(R (R Z7741 u44 44) u108 108),Z1164,Z1164⟩,(R u109 Z2318 109),Z3665⟩,⟨⟨(R u1 Z414 1),Z5267,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u28 Z1368 28),(R u113 Z2551 113),Z4026⟩,⟨⟨Z555,Z5602,Z555,Z555⟩,(R u93 Z1582 93),(R u113 Z2934 113),(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4916,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1028 84),(R (R Z7189 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u103 (R u102 Z2057 102) 103),Z3417⟩,⟨⟨Z306,Z5126,Z306,Z306⟩,Z1201,(R u45 Z2383 45),Z3763⟩,⟨⟨Z477,Z5432,Z477,Z477⟩,(R u28 Z1416 28),(R u113 Z2602 113),Z4118⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5689 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u49 (R u1 Z1678 1) 49),Z2999,(R (R Z4677 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4975 u56 56) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1083 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2157 u44 44),Z3465⟩,⟨⟨(R u103 Z342 103),(R (R Z5174 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1254,(R (R Z2457 u16 16) u44 44),Z3823⟩,⟨⟨Z503,Z5493,Z503,Z503⟩,(R u93 Z1493 93),(R u124 Z2668 124),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z724,(R (R Z5775 u56 56) u120 120),Z724,Z724⟩,(R Z1786 u39 39),(R u124 Z3033 124),Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z920 84),(R (R Z6822 u44 44) u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,(R Z1868 u108 108),(R u128 Z3244 128)⟩,⟨⟨Z249,(R (R Z5053 u56 56) u120 120),Z249,Z249⟩,⟨Z1136,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1136,Z1136⟩,Z2235,Z3591⟩,⟨⟨(R Z379 u16 16),Z5236,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1350,(R u113 Z2517 113),Z3879⟩,⟨⟨Z539,(R (R Z5568 u56 56) u120 120),Z539,Z539⟩,(R u29 Z1554 29),(R Z2813 u39 39),Z4450⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4888,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z967 84),Z6956,(R u84 Z967 84),(R u84 Z967 84)⟩,(R u103 Z2010 103),Z3331⟩,⟨⟨Z287,Z5103,Z287,Z287⟩,Z1171,(R u62 (R u45 Z2332 45) 62),Z3716⟩,⟨⟨(R u65 Z440 65),Z5297,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1375,(R u113 Z2555 113),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z559,Z5612,Z559,Z559⟩,(R u93 Z1592 93),(R u62 Z2952 62),(R (R Z4574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4926,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,(R u102 Z2069 102),Z3433⟩,⟨⟨(R Z323 u39 39),(R (R Z5134 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1215,(R u45 Z2395 45),Z3769⟩,⟨⟨Z488,(R (R Z5439 u56 56) u120 120),Z488,Z488⟩,(R (R u28 (R Z1439 u20 20) 28) u60 60),(R u113 Z2612 113),Z4149⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z5704 u56 56) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,(R u113 (R u65 Z1705 65) 113),Z3017,(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4987 u56 56) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1099,(R (R Z7420 u16 16) u80 80),Z1099,Z1099⟩,Z2180,Z3498⟩,⟨⟨(R u103 Z346 103),Z5182,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1278,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3850⟩,⟨⟨Z507,(R (R Z5499 u56 56) u120 120),Z507,Z507⟩,(R u29 Z1502 29),(R u49 Z2688 49),Z4313⟩,⟨⟨(R Z750 u13 13),(R (R Z5839 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,(R u103 Z1798 103),Z3041,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z924 84),(R (R Z6886 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u102 Z1962 102),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z259,Z5066,Z259,Z259⟩,⟨Z1144,Z7509,Z1144,Z1144⟩,(R Z2239 u108 108),Z3613⟩,⟨⟨Z398,Z5252,Z398,Z398⟩,(R Z1356 u92 92),Z2522,Z3884⟩,⟨⟨Z544,Z5576,Z544,Z544⟩,(R u29 Z1564 29),(R u103 Z2830 103),(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4904,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,(R (R Z7069 u16 16) u80 80),Z979,Z979⟩,(R u103 Z2022 103),Z3357⟩,⟨⟨(R u102 Z291 102),Z5110,(R u102 Z291 102),(R u102 Z291 102)⟩,Z1183,(R u62 (R u45 Z2339 45) 62),Z3733⟩,⟨⟨Z459,Z5306,Z459,Z459⟩,Z1403,Z2574,Z4074⟩,⟨⟨Z563,(R (R Z5634 u56 56) u120 120),Z563,Z563⟩,Z1604,(R u62 Z2965 62),Z4654⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4936,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,(R (R Z7265 u44 44) u108 108),Z1042,Z1042⟩,(R u109 Z2110 109),Z3454⟩,⟨⟨Z331,Z5143,Z331,Z331⟩,(R u84 Z1232 84),(R u109 Z2412 109),Z3793⟩,⟨⟨Z495,Z5448,Z495,Z495⟩,(R u29 Z1474 29),(R u113 Z2616 113),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5734 u56 56) u120 120),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u102 Z1751 102),(R Z3023 u60 60),Z4706⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5005,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1108,(R (R Z7429 u16 16) u80 80),Z1108,Z1108⟩,(R Z2185 u108 108),Z3528⟩,⟨⟨Z356,Z5208,Z356,Z356⟩,(R u93 Z1292 93),(R u49 Z2505 49),Z3855⟩,⟨⟨Z511,Z5526,Z511,Z511⟩,(R u29 Z1506 29),(R (R Z2731 u101 101) u125 125),Z4326⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5853 u56 56) u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1818,(R u128 (R u124 Z3083 124) 128),Z4771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z6741 u44 44) u108 108),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1831,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z195 1),Z5016,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1119,Z1119⟩,(R Z2211 u44 44),Z3542⟩,⟨⟨Z365,Z5221,Z365,Z365⟩,Z1316,(R u113 Z2510 113),Z3868⟩,⟨⟨Z519,Z5536,Z519,Z519⟩,(R u93 Z1527 93),(R u102 Z2770 102),Z4402⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4852,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R Z6934 u16 16) u80 80),Z936,Z936⟩,(R u102 (R Z1971 u101 101) 102),Z3318⟩,⟨⟨(R u102 Z277 102),Z5088,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1151,(R (R Z7660 u44 44) u108 108),Z1151,Z1151⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3620⟩,⟨⟨(R Z404 u80 80),Z5261,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u28 Z1362 28),(R u49 Z2532 49),Z3998⟩,⟨⟨Z550,(R (R Z5594 u56 56) u120 120),Z550,Z550⟩,(R u29 Z1569 29),(R u49 Z2895 49),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4911,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1021 84),(R (R Z7079 u16 16) u80 80),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u103 (R Z2029 u101 101) 103),Z3395⟩,⟨⟨Z302,Z5121,Z302,Z302⟩,Z1198,(R u109 Z2362 109),Z3760⟩,⟨⟨Z472,(R (R Z5427 u56 56) u120 120),Z472,Z472⟩,(R Z1410 u92 92),(R u49 Z2589 49),(R (R Z4105 u56 56) u120 120)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5649 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R (R Z1653 u80 80) u92 92),(R u124 Z2987 124),(R (R Z4659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4965,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z7399 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2128 109),Z3462⟩,⟨⟨(R u103 Z336 103),Z5156,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1241,(R u109 (R u103 Z2423 103) 109),Z3820⟩,⟨⟨Z500,(R (R Z5460 u56 56) u120 120),Z500,Z500⟩,(R u93 Z1486 93),(R (R Z2652 u20 20) u60 60),Z4229⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5749 u56 56) u120 120),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u102 Z1757 102),(R u124 Z3030 124),Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z6785 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1848,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z5043 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1128,Z1128⟩,Z2230,Z3582⟩,⟨⟨(R Z375 u16 16),Z5230,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u28 Z1323 28),(R u113 Z2514 113),Z3876⟩,⟨⟨Z529,Z5546,Z529,Z529⟩,(R u93 Z1532 93),Z2802,Z4418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),(R (R Z6940 u16 16) u80 80),(R Z958 u20 20),(R Z958 u20 20)⟩,(R u102 (R Z1975 u101 101) 102),Z3323⟩,⟨⟨Z284,Z5095,Z284,Z284⟩,⟨Z1167,(R (R Z7748 u44 44) u108 108),Z1167,Z1167⟩,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),Z3668⟩,⟨⟨(R u1 Z420 1),(R (R Z5273 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u28 Z1369 28),(R u113 Z2552 113),Z4030⟩,⟨⟨Z556,(R (R Z5604 u56 56) u120 120),Z556,Z556⟩,(R u93 Z1583 93),(R u113 Z2939 113),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4917 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1031 84),(R (R Z7190 u16 16) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u103 (R u102 Z2058 102) 103),Z3424⟩,⟨⟨Z308,Z5127,Z308,Z308⟩,Z1203,(R u45 Z2385 45),Z3764⟩,⟨⟨Z478,Z5436,Z478,Z478⟩,(R u28 Z1419 28),(R u113 Z2603 113),Z4119⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5692,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,(R u49 (R u1 Z1679 1) 49),Z3011,(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,Z4978,Z176,Z176⟩,⟨Z1091,(R (R Z7408 u16 16) u80 80),Z1091,Z1091⟩,(R Z2158 u44 44),Z3467⟩,⟨⟨Z343,Z5177,Z343,Z343⟩,(R u29 Z1255 29),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3824⟩,⟨⟨Z504,Z5494,Z504,Z504⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u124 (R u84 Z2669 84) 124),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5778,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R Z1788 u39 39),(R u124 Z3034 124),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z921 84),(R (R Z6841 u44 44) u108 108),(R u84 Z921 84),(R u84 Z921 84)⟩,(R Z1869 u108 108),(R u128 Z3246 128)⟩,⟨⟨Z250,Z5060,Z250,Z250⟩,⟨Z1139,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1139,Z1139⟩,(R Z2236 u108 108),Z3594⟩,⟨⟨Z380,Z5240,Z380,Z380⟩,Z1353,(R u113 Z2518 113),Z3880⟩,⟨⟨Z541,Z5571,Z541,Z541⟩,(R u29 Z1555 29),(R u103 Z2827 103),Z4451⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4890 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z968 84),(R (R Z6975 u44 44) u108 108),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u103 Z2012 103),Z3333⟩,⟨⟨(R u102 Z288 102),Z5104,(R u102 Z288 102),(R u102 Z288 102)⟩,Z1172,(R u45 Z2333 45),Z3718⟩,⟨⟨(R u65 Z441 65),(R (R Z5299 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1376,(R u113 Z2556 113),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨Z560,(R (R Z5613 u56 56) u120 120),Z560,Z560⟩,(R u93 Z1593 93),(R u62 Z2953 62),(R (R Z4575 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4930,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z7196 u16 16) u80 80),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,Z2083,Z3434⟩,⟨⟨Z328,Z5137,Z328,Z328⟩,(R u84 Z1228 84),(R u45 Z2398 45),Z3771⟩,⟨⟨Z489,Z5442,Z489,Z489⟩,(R u29 Z1468 29),(R u113 Z2613 113),Z4161⟩,⟨⟨Z671,Z5710,Z671,Z671⟩,Z1712,Z3018,(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4990,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1102,(R (R Z7425 u16 16) u80 80),Z1102,Z1102⟩,Z2182,Z3500⟩,⟨⟨Z347,(R (R Z5183 u56 56) u120 120),Z347,Z347⟩,(R u93 Z1281 93),(R u128 Z2475 128),Z3852⟩,⟨⟨Z508,(R (R Z5505 u56 56) u120 120),Z508,Z508⟩,(R u29 Z1503 29),(R u49 Z2693 49),Z4314⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5842,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u103 Z1808 103),Z3043,(R (R Z4764 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R Z6894 u44 44) u108 108),Z926,Z926⟩,(R u102 Z1963 102),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z261,Z5067,Z261,Z261⟩,⟨Z1145,(R (R Z7571 u44 44) u108 108),Z1145,Z1145⟩,(R Z2240 u108 108),Z3614⟩,⟨⟨(R Z400 u80 80),Z5253,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1357 u92 92),(R u49 Z2525 49),Z3885⟩,⟨⟨Z545,(R (R Z5577 u56 56) u120 120),Z545,Z545⟩,(R u29 Z1565 29),Z2831,Z4466⟩⟩,⟨⟨⟨Z88,Z4906,Z88,Z88⟩,⟨Z980,(R (R Z7070 u16 16) u80 80),Z980,Z980⟩,(R u103 (R Z2024 u101 101) 103),Z3384⟩,⟨⟨(R u102 Z292 102),(R (R Z5111 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1190,(R u109 Z2356 109),Z3735⟩,⟨⟨Z463,(R (R Z5309 u56 56) u120 120),Z463,Z463⟩,Z1406,(R u49 Z2577 49),Z4078⟩,⟨⟨Z564,Z5637,Z564,Z564⟩,Z1606,(R Z2970 u60 60),Z4655⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4953,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2115 109),Z3455⟩,⟨⟨Z332,(R (R Z5144 u56 56) u120 120),Z332,Z332⟩,(R u84 Z1233 84),(R u109 (R u103 Z2419 103) 109),Z3797⟩,⟨⟨Z496,(R (R Z5450 u56 56) u120 120),Z496,Z496⟩,(R u29 Z1477 29),(R u113 Z2617 113),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R Z696 u13 13),Z5737,(R Z696 u13 13),(R Z696 u13 13)⟩,Z1753,(R Z3024 u60 60),Z4708⟩⟩,⟨⟨⟨Z185,Z5006,Z185,Z185⟩,⟨Z1111,(R (R Z7430 u16 16) u80 80),Z1111,Z1111⟩,(R Z2186 u108 108),Z3531⟩,⟨⟨Z357,Z5209,Z357,Z357⟩,(R u93 Z1293 93),(R u113 Z2506 113),Z3856⟩,⟨⟨Z512,Z5527,Z512,Z512⟩,(R u62 (R u29 Z1507 29) 62),Z2734,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R Z776 u77 77),(R (R Z5859 u56 56) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,Z1821,(R u128 (R u124 Z3089 124) 128),Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1834,Z3211⟩,⟨⟨(R u1 Z207 1),(R (R Z5017 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1122,(R (R Z7447 u16 16) u80 80),Z1122,Z1122⟩,(R Z2212 u44 44),Z3555⟩,⟨⟨Z366,Z5223,Z366,Z366⟩,Z1317,(R u113 Z2511 113),Z3873⟩,⟨⟨Z522,Z5537,Z522,Z522⟩,(R u93 Z1528 93),(R u102 Z2779 102),(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z953,(R (R Z6937 u16 16) u80 80),Z953,Z953⟩,(R u102 (R Z1972 u101 101) 102),Z3319⟩,⟨⟨Z281,Z5089,Z281,Z281⟩,⟨Z1154,(R (R Z7670 u44 44) u108 108),Z1154,Z1154⟩,(R u109 Z2313 109),Z3647⟩,⟨⟨(R Z405 u80 80),Z5262,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u28 Z1363 28),(R u113 Z2549 113),Z4002⟩,⟨⟨Z551,Z5597,Z551,Z551⟩,(R u93 Z1580 93),(R u49 Z2908 49),(R (R Z4499 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4914,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1025 84),(R (R Z7111 u44 44) u108 108),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2030,Z3399⟩,⟨⟨Z303,Z5122,Z303,Z303⟩,Z1199,(R u109 (R u102 Z2364 102) 109),Z3761⟩,⟨⟨Z475,Z5430,Z475,Z475⟩,(R Z1411 u92 92),(R u49 Z2590 49),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨Z593,(R (R Z5659 u56 56) u120 120),Z593,Z593⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z2988 124),Z4671⟩⟩,⟨⟨⟨Z172,Z4968,Z172,Z172⟩,⟨(R u93 Z1077 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2133,Z3463⟩,⟨⟨Z340,Z5172,Z340,Z340⟩,(R u84 Z1244 84),(R u109 Z2424 109),Z3821⟩,⟨⟨Z501,Z5463,Z501,Z501⟩,(R u93 Z1489 93),(R u124 Z2662 124),Z4234⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5770 u56 56) u120 120),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1762,(R u124 Z3031 124),Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z883,Z883⟩,(R Z1865 u108 108),(R u128 Z3242 128)⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z5046,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1132,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1132,Z1132⟩,Z2231,Z3585⟩,⟨⟨(R Z377 u16 16),(R (R Z5231 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1327,(R u113 Z2515 113),Z3877⟩,⟨⟨Z531,(R (R Z5547 u56 56) u120 120),Z531,Z531⟩,(R u93 Z1534 93),Z2805,Z4422⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4864 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z959 u20 20),(R (R Z6941 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u103 Z2008 103),Z3325⟩,⟨⟨Z285,(R (R Z5098 u56 56) u120 120),Z285,Z285⟩,⟨Z1169,(R (R Z7797 u44 44) u108 108),Z1169,Z1169⟩,Z2329,Z3708⟩,⟨⟨(R Z429 u13 13),Z5276,(R Z429 u13 13),(R Z429 u13 13)⟩,(R u28 Z1370 28),(R u113 Z2553 113),Z4032⟩,⟨⟨Z557,Z5607,Z557,Z557⟩,(R u93 Z1590 93),(R Z2942 u125 125),(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4920,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1034 84),(R (R Z7192 u16 16) u80 80),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u103 (R u102 Z2060 102) 103),Z3427⟩,⟨⟨Z317,Z5132,Z317,Z317⟩,Z1204,(R u45 Z2386 45),Z3765⟩,⟨⟨Z483,Z5437,Z483,Z483⟩,(R u28 Z1425 28),(R u113 Z2604 113),Z4142⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5694 u56 56) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u113 (R u65 Z1695 65) 113),Z3012,(R (R Z4679 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4980,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1095,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1095,Z1095⟩,(R Z2159 u44 44),Z3488⟩,⟨⟨(R u103 Z344 103),Z5178,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u29 Z1266 29),(R (R Z2459 u16 16) u64 64),Z3830⟩,⟨⟨Z505,(R (R Z5495 u56 56) u120 120),Z505,Z505⟩,Z1500,(R u124 (R u84 Z2674 84) 124),Z4250⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5779 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R Z1791 u39 39),(R u124 Z3035 124),Z4755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),(R (R Z6856 u44 44) u108 108),(R u84 Z922 84),(R u84 Z922 84)⟩,(R Z1870 u108 108),(R u128 Z3247 128)⟩,⟨⟨Z255,Z5061,Z255,Z255⟩,⟨Z1142,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1142,Z1142⟩,(R Z2237 u108 108),Z3595⟩,⟨⟨Z385,(R (R Z5243 u56 56) u120 120),Z385,Z385⟩,(R Z1354 u92 92),(R u113 Z2519 113),Z3881⟩,⟨⟨Z542,Z5572,Z542,Z542⟩,(R u29 Z1556 29),Z2828,Z4452⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4894 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z6979,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u103 Z2013 103),Z3337⟩,⟨⟨(R u102 Z289 102),Z5108,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1173,(R u62 (R u45 Z2335 45) 62),Z3719⟩,⟨⟨(R u65 Z447 65),Z5302,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1380,(R u113 Z2557 113),Z4046⟩,⟨⟨Z561,Z5616,Z561,Z561⟩,(R u93 Z1594 93),(R u62 Z2963 62),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4931,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z7199 u16 16) u80 80),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,(R u45 Z2084 45),Z3451⟩,⟨⟨Z329,Z5141,Z329,Z329⟩,Z1229,(R u109 Z2409 109),Z3773⟩,⟨⟨Z491,Z5443,Z491,Z491⟩,(R u29 Z1470 29),(R u113 Z2614 113),(R (R Z4173 u56 56) u120 120)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5712,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u102 Z1749 102),(R Z3020 u60 60),(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R Z4998 u56 56) u120 120),Z182,Z182⟩,⟨Z1105,(R (R Z7426 u16 16) u80 80),Z1105,Z1105⟩,(R Z2183 u108 108),Z3506⟩,⟨⟨Z353,Z5186,Z353,Z353⟩,(R u93 Z1286 93),(R (R Z2483 u80 80) u108 108),Z3853⟩,⟨⟨Z509,Z5516,Z509,Z509⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2708 113),Z4318⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5843 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u103 Z1809 103),Z3044,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4844,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R (R Z6902 u16 16) u80 80),Z927,Z927⟩,(R u102 Z1964 102),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z264,Z5068,Z264,Z264⟩,⟨Z1146,Z7576,Z1146,Z1146⟩,(R u45 Z2297 45),Z3615⟩,⟨⟨(R Z401 u80 80),(R (R Z5254 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1358,(R u49 Z2526 49),Z3886⟩,⟨⟨Z546,Z5580,Z546,Z546⟩,(R u29 Z1566 29),(R u103 Z2832 103),Z4470⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4907,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,(R (R Z7074 u16 16) u80 80),Z988,Z988⟩,(R u103 (R Z2025 u101 101) 103),Z3385⟩,⟨⟨(R u102 Z293 102),Z5114,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1195,(R u109 (R u102 Z2357 102) 109),Z3756⟩,⟨⟨Z465,Z5419,Z465,Z465⟩,(R Z1407 u92 92),(R u49 Z2579 49),Z4079⟩,⟨⟨Z565,(R (R Z5639 u56 56) u120 120),Z565,Z565⟩,(R (R Z1630 u16 16) u64 64),(R u124 Z2975 124),Z4656⟩⟩,⟨⟨⟨Z141,Z4954,Z141,Z141⟩,⟨(R u29 Z1057 29),Z7320,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z2116 109),Z3456⟩,⟨⟨(R u103 Z333 103),Z5147,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1235,(R u109 Z2420 109),Z3799⟩,⟨⟨Z497,Z5453,Z497,Z497⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2626,Z4202⟩,⟨⟨Z714,(R (R Z5739 u56 56) u120 120),Z714,Z714⟩,Z1754,(R u124 Z3026 124),(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5008 u56 56) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1114,(R (R Z7431 u16 16) u80 80),Z1114,Z1114⟩,(R Z2188 u108 108),Z3536⟩,⟨⟨Z359,Z5210,Z359,Z359⟩,(R u93 Z1299 93),(R u113 Z2507 113),Z3857⟩,⟨⟨Z515,(R (R Z5528 u56 56) u120 120),Z515,Z515⟩,(R u29 Z1508 29),(R u62 Z2743 62),Z4370⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5865 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1822,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z4780 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4808,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z6783 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1837,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5038 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1124,Z1124⟩,(R Z2214 u44 44),Z3559⟩,⟨⟨Z369,Z5224,Z369,Z369⟩,(R u28 Z1321 28),(R u113 Z2512 113),Z3874⟩,⟨⟨Z524,(R (R Z5538 u56 56) u120 120),Z524,Z524⟩,(R u93 Z1529 93),(R (R Z2782 u120 120) u126 126),(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4855 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R Z6938 u16 16) u80 80),Z954,Z954⟩,(R u102 (R Z1973 u101 101) 102),Z3320⟩,⟨⟨(R u102 Z282 102),Z5090,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1158,(R (R Z7671 u44 44) u108 108),Z1158,Z1158⟩,(R u109 Z2314 109),Z3649⟩,⟨⟨(R u1 Z408 1),(R (R Z5264 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1365 28),(R u113 Z2550 113),Z4006⟩,⟨⟨Z554,Z5601,Z554,Z554⟩,(R u93 Z1581 93),(R u113 Z2927 113),Z4534⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4915,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1027 84),(R (R Z7188 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z2048,Z3403⟩,⟨⟨Z305,(R (R Z5123 u56 56) u120 120),Z305,Z305⟩,Z1200,Z2382,Z3762⟩,⟨⟨Z476,Z5431,Z476,Z476⟩,(R u28 Z1414 28),(R u49 Z2591 49),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5668 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u49 (R u1 Z1675 1) 49),(R Z2997 u126 126),Z4675⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4974,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2136,Z3464⟩,⟨⟨(R u103 Z341 103),Z5173,(R u103 Z341 103),(R u103 Z341 103)⟩,(R Z1251 u120 120),Z2435,Z3822⟩,⟨⟨Z502,(R (R Z5490 u56 56) u120 120),Z502,Z502⟩,(R u93 Z1490 93),(R u124 (R u84 Z2663 84) 124),(R (R Z4237 u56 56) u120 120)⟩,⟨⟨(R Z722 u77 77),Z5773,(R Z722 u77 77),(R Z722 u77 77)⟩,Z1765,(R u124 Z3032 124),(R (R Z4747 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4822 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),(R (R Z6787 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,(R Z1866 u108 108),(R u128 Z3243 128)⟩,⟨⟨Z247,(R (R Z5047 u56 56) u120 120),Z247,Z247⟩,⟨Z1135,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1135,Z1135⟩,Z2232,Z3589⟩,⟨⟨(R Z378 u16 16),Z5234,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1341,(R u113 Z2516 113),Z3878⟩,⟨⟨Z536,Z5566,Z536,Z536⟩,Z1553,(R (R Z2810 u39 39) u56 56),Z4426⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4885 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u20 20),(R (R Z6943 u16 16) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u103 Z2009 103),Z3327⟩,⟨⟨(R u102 Z286 102),Z5101,(R u102 Z286 102),(R u102 Z286 102)⟩,Z1170,(R u45 Z2330 45),Z3710⟩,⟨⟨(R u65 Z434 65),(R (R Z5294 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1374,(R u113 Z2554 113),(R (R Z4033 u56 56) u120 120)⟩,⟨⟨Z558,Z5610,Z558,Z558⟩,(R u93 Z1591 93),Z2946,Z4550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4924,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z7193 u16 16) u80 80),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,(R u103 Z2063 103),Z3430⟩,⟨⟨(R Z322 u39 39),Z5133,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1209,(R u45 Z2394 45),Z3767⟩,⟨⟨Z486,Z5438,Z486,Z486⟩,(R (R u28 (R Z1437 u20 20) 28) u60 60),(R u113 Z2605 113),Z4146⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z5698 u56 56) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,(R u113 (R u65 Z1701 65) 113),Z3016,Z4691⟩⟩,⟨⟨⟨Z178,Z4981,Z178,Z178⟩,⟨Z1098,(R (R Z7418 u16 16) u80 80),Z1098,Z1098⟩,Z2171,Z3489⟩,⟨⟨(R u103 Z345 103),(R (R Z5179 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u29 Z1267 29),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3847⟩,⟨⟨Z506,Z5498,Z506,Z506⟩,(R u29 Z1501 29),(R u49 Z2682 49),Z4251⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5785 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u103 Z1796 103),Z3038,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4834 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),(R (R Z6863 u44 44) u108 108),(R u84 Z923 84),(R u84 Z923 84)⟩,(R (R Z1894 u38 38) u39 39),(R Z3263 u125 125)⟩,⟨⟨Z258,Z5062,Z258,Z258⟩,⟨Z1143,(R (R Z7480 u16 16) u80 80),Z1143,Z1143⟩,(R Z2238 u108 108),Z3596⟩,⟨⟨Z391,Z5246,Z391,Z391⟩,(R Z1355 u92 92),(R u113 Z2521 113),Z3882⟩,⟨⟨Z543,(R (R Z5573 u56 56) u120 120),Z543,Z543⟩,(R u29 Z1557 29),(R u103 Z2829 103),(R (R Z4453 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4900 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z971 84),(R (R Z7068 u16 16) u80 80),(R u84 Z971 84),(R u84 Z971 84)⟩,(R u103 Z2021 103),Z3339⟩,⟨⟨Z290,Z5109,Z290,Z290⟩,Z1175,(R u45 Z2336 45),Z3722⟩,⟨⟨(R Z455 u77 77),(R (R Z5303 u56 56) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,Z1400,(R u113 Z2558 113),Z4070⟩,⟨⟨Z562,Z5632,Z562,Z562⟩,(R u93 Z1595 93),(R u62 Z2964 62),Z4650⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4933 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z7220 u44 44) u108 108),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,(R u45 Z2090 45),Z3452⟩,⟨⟨(R u103 Z330 103),Z5142,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1230,(R u109 (R u103 Z2410 103) 109),Z3774⟩,⟨⟨Z492,Z5447,Z492,Z492⟩,(R u29 Z1473 29),(R u113 Z2615 113),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5713 u56 56) u120 120),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u102 Z1750 102),(R Z3022 u60 60),(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5001,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1107,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1107,Z1107⟩,(R Z2184 u108 108),Z3524⟩,⟨⟨Z354,(R (R Z5189 u56 56) u120 120),Z354,Z354⟩,(R u93 Z1287 93),(R u49 Z2496 49),Z3854⟩,⟨⟨Z510,(R (R Z5517 u56 56) u120 120),Z510,Z510⟩,(R u29 Z1505 29),(R u113 Z2720 113),Z4322⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5849 u56 56) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1815,(R u128 (R u124 Z3079 124) 128),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4845 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,(R (R Z6932 u16 16) u80 80),Z929,Z929⟩,(R u102 Z1965 102),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z275,(R (R Z5069 u56 56) u120 120),Z275,Z275⟩,⟨Z1147,(R (R Z7616 u44 44) u108 108),Z1147,Z1147⟩,(R u45 Z2298 45),Z3618⟩,⟨⟨Z402,Z5257,Z402,Z402⟩,(R Z1359 u92 92),(R u49 Z2527 49),Z3990⟩,⟨⟨Z547,(R (R Z5583 u56 56) u120 120),Z547,Z547⟩,(R u29 Z1567 29),(R u103 Z2833 103),Z4486⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4909,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1016 84),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u103 (R Z2026 u101 101) 103),Z3390⟩,⟨⟨Z294,Z5116,Z294,Z294⟩,Z1196,(R u109 Z2359 109),Z3758⟩,⟨⟨Z466,Z5424,Z466,Z466⟩,(R Z1408 u92 92),(R u49 Z2586 49),Z4094⟩,⟨⟨(R u28 Z568 28),Z5642,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u128 Z1641 128),(R u124 Z2976 124),(R (R Z4657 u56 56) u120 120)⟩⟩,⟨⟨⟨Z146,Z4959,Z146,Z146⟩,⟨Z1065,Z7341,Z1065,Z1065⟩,(R u109 Z2121 109),Z3458⟩,⟨⟨Z334,Z5150,Z334,Z334⟩,(R u84 Z1238 84),(R u109 Z2421 109),Z3810⟩,⟨⟨Z498,Z5457,Z498,Z498⟩,(R u93 Z1484 93),(R (R (R Z2650 u20 20) u56 56) u60 60),Z4206⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5742,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u102 Z1755 102),(R u124 Z3028 124),(R (R Z4719 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,Z5011,Z189,Z189⟩,⟨Z1116,(R (R Z7432 u16 16) u80 80),Z1116,Z1116⟩,Z2189,Z3538⟩,⟨⟨Z360,Z5216,Z360,Z360⟩,Z1304,(R u113 Z2508 113),Z3861⟩,⟨⟨Z516,Z5531,Z516,Z516⟩,(R u62 (R u29 Z1509 29) 62),(R u62 Z2752 62),Z4374⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6716 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1828,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23852 ok23852)

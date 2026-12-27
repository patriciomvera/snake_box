import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s39906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 7231952416195958210572) (lf 57349)) (node (lf 8486322021408760414342) (lf 900825483422752832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 6715425585324827770924) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1130494775062216712) (lf 1876131) (lf 1876131))) (node (node (lf 13355901063) (lf 3490135) (lf 7674728321559367811092) (lf 13355901063)) (node (lf 1062944631225090188) (lf 1008922877850550356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 936859236700815496) (lf 7379517380278345973806) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108474212521) (lf 16845537300) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 663561) (lf 864777994370547742) (lf 130853024677926) (lf 663561)) (node (lf 134702859460757) (lf 9297969747952281223198) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206729) (lf 918833288486420532) (lf 15101206729) (lf 15101206729)) (node (lf 111830139851395719213236274) (lf 16845930564) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302559) (lf 963864889196724268) (lf 9076897076931306881104) (lf 1302559)) (node (lf 1564861) (lf 9297942731852075089960) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 105561572622400) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 6789041405042750504968) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335431) (lf 3391797) (lf 9002947933666353479692) (lf 1335431)) (node (lf 31338833158153) (lf 1135012670153392192) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 8264961094718503436332) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1107970729612066824) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3195235) (lf 7674674279463350894614) (lf 11476770955)) (node (lf 131403384938639) (lf 123156242088032) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 7896107279136445759534) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 882795697320525860) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12147925125) (lf 1134993975838007326) (lf 1153035866164822072) (lf 12147925125)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 7379562420672666271798) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576213) (lf 1130537660177088582) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 900815593925050414) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1008916274136858696) (lf 8389369933) (lf 8389369933)) (node (lf 17249050817) (lf 9002758780282980319240) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 7305658328797149446158) (lf 4630683653)) (node (lf 128105521160329) (lf 963880284506996808) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 900814491930394668) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1130533258238197772) (lf 15369543845) (lf 15369543845))) (node (node (lf 112159649513604) (lf 3309935) (lf 91270471270436) (lf 112159649513604)) (node (lf 532525) (lf 8264898036627138740254) (lf 532525) (lf 532525)) (node (lf 121509793800333) (lf 954858786970566702) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 1130504672680280102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 918841537642201128) (lf 9002947964452679057476) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 1134993975838097438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 9298077847537477845046) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523800663) (lf 15570526312) (lf 8523800663) (lf 8523800663))) (node (node (lf 95119098552453) (lf 900818892459933748) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091053) (lf 9298059825442386935848) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 9298113888429124780108) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 114358336749576) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 9076734911060837531662) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 1135019264605519939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1130512367651176462) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3359103) (lf 1153049058962374692) (lf 96217938911367)) (node (lf 64325255864341) (lf 6715398556030482104350) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 7527136372163099492404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248936169) (lf 1130512370469748792) (lf 17248936169) (lf 17248936169))) (node (node (lf 1237129) (lf 810742501865848876) (lf 127556637229126) (lf 1237129)) (node (lf 101717107974313) (lf 7527046293573482151976) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553853078) (lf 900825483825446976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852597305) (lf 1130537662727225452) (lf 7852597305) (lf 7852597305))) (node (node (lf 56628540153895) (lf 98964502765620) (lf 56628540153895) (lf 56628540153895)) (node (lf 12819292335) (lf 9298122875837170237480) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 9298167936022699835476) (lf 17248821471) (lf 17248821471)) (node (lf 3293463) (lf 7231790286609372577804) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 8707691942095406694412) (lf 548871)) (node (lf 31338833174565) (lf 105558351306816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 810742496161595436) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1130511267736879112) (lf 1892515) (lf 1892515))) (node (node (lf 4899282953) (lf 3473755) (lf 9002947938064399990804) (lf 4899282953)) (node (lf 1433647) (lf 116559172321364) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 7896026214343152943150) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742763) (lf 1130504671606538262) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 918821190502998046) (lf 1153049059096592422) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7527091324072197799966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718215763) (lf 1135006070466002996) (lf 7718215763) (lf 7718215763)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288081174635470862) (lf 1008913530458210348) (lf 134155988795496) (lf 1288081174635470862)) (node (lf 2056381) (lf 7379508369780556333096) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 954868682575216704) (lf 1728667) (lf 1728667)) (node (lf 141304224719069) (lf 1152999579059339272) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3424567) (lf 129751768203276) (lf 1597579)) (node (lf 7046897705) (lf 105561572532288) (lf 7046897705) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 1130484879725854732) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3211625) (lf 107762206408726) (lf 13624500363)) (node (lf 1071952929991475342) (lf 138546921832515) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344237589254090412032012) (lf 918829986730311726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944442740780) (lf 11007123492) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 954862087049461892) (lf 107212987940894) (lf 134152767569976) (lf 954862087049461892)) (node (lf 105015777091751) (lf 900806792127774750) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 7896071254737473241142) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 13959913552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351843) (lf 954870335063883822) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 7527136365566029725736) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 954873080621727816) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 8560117987306438590472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 7305739393590442262542) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 1135017070347386952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 963880284776317062) (lf 8265060173910305767468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 140754333827084) (lf 7986815079) (lf 7986815079))) (node (node (lf 112161729912964) (lf 3252619) (lf 101166076067876) (lf 112161729912964)) (node (lf 3691421747) (lf 6641602572536254922782) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 9298167915131978907694) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 936839992360697894) (lf 1957999) (lf 1957999))) (node (node (lf 14429642887) (lf 954870334661230632) (lf 129755526299716) (lf 14429642887)) (node (lf 35737953558581) (lf 954849990877544478) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248573974) (lf 1008906378532208694) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 65428660084791) (lf 16846274670) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125905424130181) (lf 98961281540148) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592303) (lf 7896125290236420390952) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 963882478899740748) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 9076734907762302648328) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 130851414065166) (lf 4764852231)) (node (lf 7315234859) (lf 116561319460942) (lf 7315234859) (lf 7315234859)) (node (lf 12101532530700077023240) (lf 1008900882987483180) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781959) (lf 1044920335231418382) (lf 16577781959) (lf 16577781959))) (node (node (lf 95668115988618) (lf 3473791) (lf 8560118003799113007142) (lf 95668115988618)) (node (lf 93091568025198314593337364) (lf 783713201815928862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 8265006135112823734324) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709713) (lf 1130531062167699512) (lf 15906709713) (lf 15906709713))) (node (node (lf 1515669) (lf 878307491996762156) (lf 135253218738246) (lf 1515669)) (node (lf 12416639145) (lf 8264916056523206393896) (lf 12416639145) (lf 12416639145)) (node (lf 761931) (lf 9298059838636526469184) (lf 761931) (lf 761931)) (node (lf 206716105719864) (lf 140754334679156) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 88859811120682653817520134) (lf 918841538581725238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592313) (lf 1134999473530830888) (lf 4362592313) (lf 4362592313)) (node (lf 1153045214564942032) (lf 1008923972731666518) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473693) (lf 7674521151578461880332) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 8560172032700990390284) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 954868679756505152) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115943860034904130) (lf 9297969755648862617644) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 1130517864806744072) (lf 1990851) (lf 1990851))) (node (node (lf 11342520453) (lf 3375457) (lf 130851816718356) (lf 11342520453)) (node (lf 7449600047) (lf 1135024764781297750) (lf 7449600047) (lf 7449600047)) (node (lf 15772262603) (lf 7527136368864564609070) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 16845553686) (lf 15906726059) (lf 15906726059))) (node (node (lf 3556941843) (lf 954852741804097566) (lf 1153029269094957112) (lf 3556941843)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 9298113875234985246772) (lf 14295916691) (lf 14295916691)) (node (lf 8389566579) (lf 936857584546742342) (lf 8389566579) (lf 8389566579))) (node (node (lf 14966579343) (lf 94568939765804) (lf 135255768875116) (lf 14966579343)) (node (lf 2056383) (lf 7896017203845363302440) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8560027915313891016712) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3391803) (lf 17181016076) (lf 1089541)) (node (lf 92919941079177) (lf 918844288233209928) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 882790748511567884) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020005387) (lf 3195245) (lf 1153035863883120662) (lf 3020005387)) (node (lf 3154485289) (lf 6641584558137745408030) (lf 3154485289) (lf 3154485289)) (node (lf 130305886871749) (lf 918829989951537198) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 1130533259848810532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10256632915856606773254) (lf 783718705078321192) (lf 1153055657374416952) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 918821190637289502) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 900819986267308086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513980596) (lf 1130533262801600592) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 499757) (lf 8265006128515753967656) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 1135017065716875336) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 9002893888271801679880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 1153022669206519822) (lf 13221601413)) (node (lf 3154485291) (lf 112155421147203) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 963864884029276204) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1130493675953225742) (lf 7449927751) (lf 7449927751))) (node (node (lf 2080497671) (lf 3219847) (lf 108862657576996) (lf 2080497671)) (node (lf 16308936883) (lf 7527046288075924013086) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 7379517383576880857140) (lf 61028331806791) (lf 61028331806791)) (node (lf 13503584176538450182222) (lf 1044926383417786406) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 118209782145171) (lf 1008913530189774888) (lf 17181474884) (lf 118209782145171)) (node (lf 4362543159) (lf 9298167906335885885470) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 9298113876334496874550) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928259798) (lf 2097307) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 125906229436549) (lf 963877534721294388) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309023) (lf 963862685006020648) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1135023662652096590) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 17180983304) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 1153056754067488782) (lf 9597689991)) (node (lf 59926403915789) (lf 123151745400899) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 7527082325669036064814) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1130537656418992142) (lf 1908841) (lf 1908841))) (node (node (lf 122893) (lf 756694358199435294) (lf 108862791794726) (lf 122893)) (node (lf 134702322573477) (lf 9297942726354516951070) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223439) (lf 900818886755680308) (lf 6510223439) (lf 6510223439)) (node (lf 140753462198504) (lf 1107986673805738040) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1302683) (lf 918828892922937388) (lf 129756331606096) (lf 1302683)) (node (lf 12953526441) (lf 6715398561528040243240) (lf 12953526441) (lf 12953526441)) (node (lf 12765696389844770111562) (lf 7896125303430559924288) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1040507) (lf 6789032397843495747592) (lf 1040507) (lf 1040507))) (node (node (lf 127005338443943) (lf 1008906378532118582) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559225) (lf 7379481350381815316524) (lf 12953559225) (lf 12953559225)) (node (lf 843811) (lf 1130480481410842632) (lf 843811) (lf 843811)) (node (lf 3408159) (lf 90169349013516) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 108861046964236) (lf 1335429)) (node (lf 57727112241161) (lf 963877535526600768) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 7527091331768779194412) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1130531058946473992) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3490145) (lf 1153055654958497812) (lf 1138699)) (node (lf 96218744414351) (lf 1135030259721961507) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 8265006131814288850990) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1130538756467507222) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 1008895937332641822) (lf 8560226100085774745656) (lf 10182981059645083369476)) (node (lf 65424767508519) (lf 7527136360068471586846) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 963869284760207412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566549) (lf 1130531063107223622) (lf 8389566549) (lf 8389566549))) (node (node (lf 1843359) (lf 819750800632234030) (lf 135256305746036) (lf 1843359)) (node (lf 1400987) (lf 7084369471799921393704) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 8265060189303468556360) (lf 794717) (lf 794717)) (node (lf 14093884496544902398014) (lf 6789149491433807593480) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 81373390077966) (lf 1409392645)) (node (lf 128104447402121) (lf 954873077803057219) (lf 128104447402121) (lf 128104447402121)) (node (lf 98530627489893313900199942) (lf 900814488709169196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 1130517865075179532) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167751181) (lf 3162479) (lf 134150485868566) (lf 5167751181)) (node (lf 385065) (lf 7527028273677414498334) (lf 385065) (lf 385065)) (node (lf 114912724033677) (lf 1135002771931119662) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 1130538757407031332) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044239291965446) (lf 864783498371137576) (lf 1153030369411907652) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 918821193858514974) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 918834384776822838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 1130537660848177232) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88255274378863047984037892) (lf 107214061682734) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 900812289685913640) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 1135019264605536332) (lf 6510338127) (lf 6510338127)) (node (lf 3449251) (lf 108860778528776) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 108861181181966) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 963882476215304259) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 7896161321232462676012) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1130504671069667342) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 3441021) (lf 134151425392676) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 8264916051025648255006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556239) (lf 7896026217641687826484) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407344877742) (lf 1130537658029604902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 92369916510248) (lf 8707800060372300988486) (lf 118209782145159)) (node (lf 3825639465) (lf 6641602578033813061672) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 9298167919530025418806) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1112522164304265398) (lf 1130537662458789992) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526037914533249156) (lf 1135006073083625524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341855) (lf 8265096200508301541416) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 117656200593486) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277077) (lf 78074720927756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 91269397528596) (lf 10134610055)) (node (lf 130304812884133) (lf 8456355907) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 8264952088618760306734) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 1130493676355878932) (lf 15638257865) (lf 15638257865))) (node (node (lf 663567) (lf 783715955963707422) (lf 9076734924254977064998) (lf 663567)) (node (lf 134702591025317) (lf 810734799580200990) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632502292552) (lf 918833285265195060) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140753327947984) (lf 1130512371275055172) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 156136825323532) (lf 107213927071788) (lf 17181573200) (lf 156136825323532)) (node (lf 516147) (lf 783718699374067752) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 954868679756595264) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 9002641686692668473352) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 100066497904694) (lf 127005875364007) (lf 127005875364007)) (node (lf 1597507) (lf 7895990184446622285868) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 1130485978969063432) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 7674593209172499939340) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 7674674273965792755724) (lf 155653)) (node (lf 8486322024707295297670) (lf 918839888039215168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 828747552714588168) (lf 1925351) (lf 1925351))) (node (node (lf 13356032135) (lf 3359067) (lf 107762072190996) (lf 13356032135)) (node (lf 1062952877763674252) (lf 1135023665269669972) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560226109437932765320) (lf 7527091332868290822190) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638012073) (lf 1130533258775068692) (lf 15638012073) (lf 15638012073))) (node (node (lf 1225023080049508360) (lf 878307491057238046) (lf 134151559610406) (lf 1225023080049508360)) (node (lf 134702322458773) (lf 810734802801426462) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 954862082686828596) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 1130531062973005892) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288063580368977934) (lf 963877534184423468) (lf 1153055658985029712) (lf 1288063580368977934)) (node (lf 1548467) (lf 783718702595293224) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 7896161332227578953792) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 7674485120582419595272) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597575) (lf 3424565) (lf 9076734909961325903884) (lf 1597575)) (node (lf 57728185999397) (lf 1135012667535679552) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377247941) (lf 9297978762848117375020) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 1130538755527983112) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3228003) (lf 101165136543766) (lf 13624254603)) (node (lf 131404458745999) (lf 123153758814275) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 8265042160611307880494) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590572) (lf 1130511269615927332) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295408773) (lf 1135014319085289502) (lf 127555697705016) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 9298023791147809767454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200348022960848916) (lf 7527136373262611120182) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576181) (lf 1107994370387132486) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 900827139535339566) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 8264961092519480180776) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 1135017065582280776) (lf 761933) (lf 761933)) (node (lf 17248821441) (lf 1153012773199069192) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 91268994875406) (lf 4630814725)) (node (lf 828755251310133384) (lf 1008916280780783688) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118210990497927) (lf 918828887218683948) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 1130534357749841932) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891447050372) (lf 3342703) (lf 8560036937906308562980) (lf 918828891447050372)) (node (lf 532521) (lf 9297915704756752678942) (lf 532521) (lf 532521)) (node (lf 130305886822541) (lf 8265105211006091182126) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1130511269750145062) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282224791) (lf 92364211552291) (lf 9076734940747651481668) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 86869874950174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 918834387998048310) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 16846225512) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692598437) (lf 900818886352986164) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135012671898681516) (lf 900812292907139112) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 954875279644983372) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 8560226073697495678984) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 1153035863346249742) (lf 4764803079)) (node (lf 1417261) (lf 112158642372675) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 9298122878036193493036) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 936833944174329870) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3383707) (lf 1153055656032239652) (lf 783713206178758790)) (node (lf 64324987297813) (lf 7084333437505344225310) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 864790089736650804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040927441) (lf 12349300792) (lf 16040927441) (lf 16040927441))) (node (node (lf 1515671) (lf 819749701120606252) (lf 129755660517446) (lf 1515671)) (node (lf 12416639157) (lf 774711500119310376) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 7822320312737077985344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716105818216) (lf 140754334613612) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 88858040197222780681601030) (lf 864791194952532022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 963862687690440744) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 1008922873220038740) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 7674512144379207122956) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 9076626823570268815372) (lf 548875)) (node (lf 22542605918217) (lf 107215269249088) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 891797947497889800) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152082650513412) (lf 3490139) (lf 1153035863748902932) (lf 9740205152082650513412)) (node (lf 3154468879) (lf 116556688949315) (lf 3154468879) (lf 3154468879)) (node (lf 1663051) (lf 8264961095818015064110) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1130511268676403222) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161191059) (lf 918841536971112478) (lf 7674728341350577111096) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 819741998834958366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718232147) (lf 98964502855732) (lf 7718232147) (lf 7718232147)) (node (lf 16577880243) (lf 1130538759554515012) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777367054) (lf 1135001675037114412) (lf 135255500439656) (lf 10551960982613777367054)) (node (lf 1564851) (lf 7527082322370501181480) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 8265105220901695832128) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 82472499068936) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3211577) (lf 130851279847436) (lf 1335443)) (node (lf 7046766601) (lf 107215269642304) (lf 7046766601) (lf 7046766601)) (node (lf 8412634141899923931268) (lf 864785691690139692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1130493675819008012) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 108861718052886) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 138551552360572) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947084) (lf 7822338317239982850094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484331) (lf 16845668388) (lf 16980484331) (lf 16980484331))) (node (node (lf 1237015) (lf 774711497837576227) (lf 135252279214136) (lf 1237015)) (node (lf 101717107859607) (lf 8265042151815214858270) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 8265006136212335362102) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 16846028880) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368227) (lf 963877534318641198) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 864783492666884136) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 963880279876485192) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 1153022668803866632) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 7674674275065304383502) (lf 13221568645)) (node (lf 1044936279962468488) (lf 109962102554696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035937878814244998) (lf 9298077842039919706156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 698139315632504846) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3424633) (lf 8560118002699601379364) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 6715389548831227346974) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132620) (lf 1008901982499110958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324303) (lf 1130517866820010022) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14429905047) (lf 963877533915988008) (lf 130855037943876) (lf 14429905047)) (node (lf 31339772813353) (lf 8265105202209998159902) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 1135007169977630774) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975031351) (lf 16846323828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 954862087988478004) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 8265060171711282511912) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 9298167931624653324364) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 1153035862943596552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 134149948997646) (lf 2617434119)) (node (lf 3020201997) (lf 117658683621454) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614661) (lf 1135001672554086444) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1130531059349127182) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115988614) (lf 3506559) (lf 9076626837863919976486) (lf 95668115988614)) (node (lf 101716973740197) (lf 7822203200455068467230) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 9298023803242437673012) (lf 5436465229) (lf 5436465229)) (node (lf 17248919761) (lf 1130533261190987832) (lf 17248919761) (lf 17248919761))) (node (node (lf 12416360585) (lf 900814494413422636) (lf 17181491270) (lf 12416360585)) (node (lf 106115288703145) (lf 9297933724652820332584) (lf 106115288703145) (lf 106115288703145)) (node (lf 778323) (lf 900825487046672448) (lf 778323) (lf 778323)) (node (lf 206715971502136) (lf 140754334695542) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 88859811120685952352403462) (lf 954870335600754742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 6641611587432091074604) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 1135024762298269782) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 82472767504396) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 9002893890470824935436) (lf 1106053)) (node (lf 7046766631) (lf 954870336271843392) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 810742499382820908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 10402988040) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3408225) (lf 134150351650836) (lf 13490004101)) (node (lf 7449468943) (lf 1135024762163740739) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 864786791201767470) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1130531059885998102) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704425491) (lf 954849988058832926) (lf 108863999754296) (lf 5704425491)) (node (lf 31339772796951) (lf 9297978755151535980574) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309215443) (lf 954862085505450036) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 1130517868967493702) (lf 7852679221) (lf 7852679221))) (node (node (lf 14966841503) (lf 107213927465004) (lf 17181802604) (lf 14966841503)) (node (lf 1466539) (lf 8264952085320225423400) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1008911878103760960) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 9002749773083725561864) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 9076842996352382992396) (lf 1409359877)) (node (lf 128104447402149) (lf 109962102161480) (lf 128104447402149) (lf 128104447402149)) (node (lf 47834058006599) (lf 9298023798844391161900) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 1130511268005314572) (lf 15638241477) (lf 15638241477))) (node (node (lf 368653) (lf 3244397) (lf 127553416003606) (lf 368653)) (node (lf 4362461229) (lf 6715371534432717832222) (lf 4362461229) (lf 4362461229)) (node (lf 112713566560397) (lf 954858784151945262) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1071946881670430756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256777031044682629126) (lf 878297596123529256) (lf 7674737355146901635140) (lf 10256777031044682629126)) (node (lf 135801968418983) (lf 7896125284738862252062) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 8265042165009354391606) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513849524) (lf 1071971070926241872) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 29140078370853) (lf 1135002774548742190) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 9298023796645367906344) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232471756) (lf 954875276826361932) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326211) (lf 9076680864566774104072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 7674728318260832927758) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 112163272900684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 1008900880974069804) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 747682759824424974) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301723143) (lf 3375485) (lf 114360215797796) (lf 5301723143)) (node (lf 12282388627) (lf 774706002561171486) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 7527091336166825705524) (lf 44535523106831) (lf 44535523106831)) (node (lf 13503516619794991923246) (lf 1130531060959739942) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488007) (lf 1134999476013858856) (lf 1153049061109858372) (lf 100615985488007)) (node (lf 3825655849) (lf 1008893186406088734) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 954863185017077814) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928259766) (lf 2097403) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6641602578041397330052) (lf 1008905283517022260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341879) (lf 1008898681950814248) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 116556688949326) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522833) (lf 1153049057083326472) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 82473304375316) (lf 10134560903)) (node (lf 95119232770189) (lf 123158389325902) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 810743595673223214) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258185) (lf 1130538755930636302) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435940877) (lf 774708756708950046) (lf 114360350015526) (lf 5435940877)) (node (lf 103916265447589) (lf 783713205037154334) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 8265042163909842763828) (lf 5436448841) (lf 5436448841)) (node (lf 130857723298000) (lf 1130538758749208632) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1269907) (lf 918841537910636588) (lf 130855843250256) (lf 1269907)) (node (lf 864792845495992488) (lf 7084333443002902364200) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827037) (lf 8265060184905422045248) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 7674476113383164837896) (lf 1007731) (lf 1007731))) (node (node (lf 100616656707719) (lf 1008913531129298998) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559293) (lf 7527055302971760164908) (lf 17248559293) (lf 17248559293)) (node (lf 876611) (lf 698136016694919176) (lf 876611) (lf 876611)) (node (lf 3440927) (lf 8707601870102859120652) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 114358605185036) (lf 1597573)) (node (lf 3825541157) (lf 1008911880586788928) (lf 3825541157) (lf 3825541157)) (node (lf 125907840344261) (lf 819749695416352812) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 1130533257969762312) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3514795) (lf 90170020102166) (lf 1006739467)) (node (lf 131403384971431) (lf 1135030262339436640) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162635) (lf 9298023799943902789678) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478797) (lf 747687708499165220) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12147925139) (lf 1008893184392585246) (lf 8707800052675719594040) (lf 12147925139)) (node (lf 65424767508503) (lf 864777995108745246) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 9298167918430513791028) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 1130533262130511942) (lf 8389566517) (lf 8389566517))) (node (node (lf 1843393) (lf 864786790262095907) (lf 17181868148) (lf 1843393)) (node (lf 2056363) (lf 7379517376979811090472) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 918844283602698312) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 7674593206973476683784) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 7674521152677973508110) (lf 2483134469)) (node (lf 101716168319113) (lf 954873085252239432) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 7896107278036934131756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 10403020812) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3211631) (lf 135249997512726) (lf 112711552835723)) (node (lf 532527) (lf 756691604051656734) (lf 532527) (lf 532527)) (node (lf 121510062301325) (lf 95665967972398) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 140748495478820) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 114362363281476) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 954849988058923038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 7822338321638029361206) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 1130538760359821392) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414891845003001860) (lf 819754099167117364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980123837) (lf 7822320299542938452008) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 112158642389068) (lf 8523620447) (lf 8523620447)) (node (lf 3482023) (lf 9002902895471056437256) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3457353) (lf 114358739402766) (lf 1105927)) (node (lf 11745452171) (lf 1008918477656555596) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 8265096202707324796972) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 882790748645785614) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794827) (lf 3473789) (lf 135250937036836) (lf 43432789794827)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 61029271330887) (lf 8264961099116549947444) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040960233) (lf 1130538757541249062) (lf 16040960233) (lf 16040960233))) (node (node (lf 7896026205551422750854) (lf 107213659029544) (lf 9002947965552190685254) (lf 7896026205551422750854)) (node (lf 4362543145) (lf 6715389554328785485864) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 1008906380545622070) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913385) (lf 1108013062084804712) (lf 7986913385) (lf 7986913385))) (node (node (lf 8412526040113556504708) (lf 1135006070465912884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 9298113868637915480104) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818512) (lf 1135030259721961550) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 9076437672385918910476) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 9002758786880050085908) (lf 11208351879)) (node (lf 130303739076749) (lf 13087260750) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 9297969756748374245422) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 1130504671472320532) (lf 15638257833) (lf 15638257833))) (node (node (lf 106505) (lf 810737553727979550) (lf 1153035864956862502) (lf 106505)) (node (lf 134702591025301) (lf 7822230222052832739358) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 7822338320538517733428) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 936856485035114564) (lf 7986913395) (lf 7986913395))) (node (node (lf 156136825651220) (lf 954857689941966892) (lf 8781713142954398154832) (lf 156136825651220)) (node (lf 1007679) (lf 7822203205952626606120) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 963875879145553984) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 9076428662987640897544) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 100064014393398) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 738675560167014408) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 91268860657676) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 101164465455116) (lf 548869)) (node (lf 1384489) (lf 918839882200670272) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 7379508371979579588652) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1130504670667014152) (lf 1990887) (lf 1990887))) (node (node (lf 7305658333200028598407) (lf 3391835) (lf 108861583835156) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 1135023662652096579) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 819750794927980590) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1049465172316979368) (lf 1130537656821645332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 900806791725080606) (lf 135251071254566) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 7084369466302363254814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 963869282075787316) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1130533261996294212) (lf 16443662547) (lf 16443662547))) (node (node (lf 1288081172555022350) (lf 1008900880973791267) (lf 129757942218856) (lf 1288081172555022350)) (node (lf 1548459) (lf 6715425583125804515368) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 8265096213702441074752) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 78074452492296) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1153035863212032012) (lf 1204363)) (node (lf 57727112224777) (lf 1135014321366990912) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 819749698637578284) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 140747891343368) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3342691) (lf 1153022669743390742) (lf 11476787339)) (node (lf 855780147877691534) (lf 123158389571680) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59929625468997) (lf 9298059828740921819182) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429720636300764741676) (lf 891802896575283236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295670933) (lf 89620801896478) (lf 129754720993336) (lf 14295670933)) (node (lf 93696104730989123407855638) (lf 864777998329970718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 864791189248278582) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134706483601589) (lf 1130538759688732742) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 352291) (lf 918829992434565166) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 9297978760649094119464) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 109959619133512) (lf 1024093) (lf 1024093)) (node (lf 141304157438144) (lf 7674674271766769500168) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 8560036925811680657422) (lf 9463472261)) (node (lf 1044936279962468516) (lf 1135017068199903304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023044231) (lf 7822338316140471222316) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 1130537656284774412) (lf 1892455) (lf 1892455))) (node (node (lf 112161729912970) (lf 3482023) (lf 9002758795676143108132) (lf 112161729912970)) (node (lf 1369129474180087848) (lf 756691607272882206) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8707854109071898132676) (lf 9298122879135705120814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 891803996086911014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429708439) (lf 92369916117032) (lf 1153035866970128452) (lf 14429708439)) (node (lf 9076653868811560468630) (lf 8265096195010743402526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 954863182198456374) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 15838961772) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517145063557) (lf 918833285130903604) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 918826688195428392) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 8265105227498765598796) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 8707800026287440527368) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3490125) (lf 127552879132686) (lf 1543626759)) (node (lf 3020251173) (lf 112163273293900) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874249) (lf 963864886713696300) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 10403037198) (lf 16040911047) (lf 16040911047))) (node (node (lf 86871016292486) (lf 3408255) (lf 7674674288259443916838) (lf 86871016292486)) (node (lf 93089501971846011145191444) (lf 7379481342685233922078) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929432590) (lf 7822284277342989189172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248936145) (lf 16845832248) (lf 17248936145) (lf 17248936145))) (node (node (lf 12416376969) (lf 864785690750451747) (lf 130855172161606) (lf 12416376969)) (node (lf 106115288719529) (lf 7822194198753371848744) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 7896107289032050409536) (lf 778333) (lf 778333)) (node (lf 1693418338862825528) (lf 1130537662861443182) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88859811120685952419553314) (lf 878307492667850806) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 9298167911833444024360) (lf 12819226783) (lf 12819226783)) (node (lf 17248821469) (lf 1135023662786642004) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 81373255860236) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 7674728317161321299980) (lf 286739)) (node (lf 57727112241189) (lf 954868679756480547) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 7896017206044386557996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 1130512367248523272) (lf 1925315) (lf 1925315))) (node (node (lf 11342520455) (lf 3539291) (lf 127553281785876) (lf 11342520455)) (node (lf 3154436111) (lf 116561319805012) (lf 3154436111) (lf 3154436111)) (node (lf 5302231115) (lf 819750798149206062) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1130512368188047382) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 86866653634590) (lf 107764488110136) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 7822239229252087496734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 7896161325630509187124) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 140750642962500) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546511) (lf 1135014320024813612) (lf 17181769832) (lf 10671546511)) (node (lf 1564843) (lf 810740297138339880) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9298122889031309770816) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131196) (lf 6789140484234552836104) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3277113) (lf 134149814779916) (lf 1597587)) (node (lf 57728185999369) (lf 918844286085726280) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 7822284272944942678060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1130494775330652172) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3309929) (lf 114359276273686) (lf 1155085)) (node (lf 1071961176664227982) (lf 6346436652957855711262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082885) (lf 7896125293534955274286) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 1044925283906158628) (lf 15906726093) (lf 15906726093))) (node (node (lf 30238650327059) (lf 774711505823563816) (lf 17181376568) (lf 30238650327059)) (node (lf 135802102669479) (lf 9298059819944828796958) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 9298023804341949300790) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 1044949473161969744) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1400995) (lf 1008901980485435427) (lf 1400995) (lf 1400995)) (node (lf 499765) (lf 7822284270745919422504) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 9298167929425630068808) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 7674728314962298044424) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 101164599672846) (lf 10000375941)) (node (lf 1044936279962452104) (lf 109959619084355) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8486466154191170060422) (lf 918828890439909420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130485979371716622) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080497675) (lf 3449251) (lf 9076626836764408348708) (lf 2080497675)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1135002772065714222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 11141341222) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 100615985488019) (lf 1008898686447255592) (lf 134153572876356) (lf 100615985488019)) (node (lf 3825655861) (lf 9298122870339612098590) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 100064014483510) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 16510050422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229502117) (lf 954870335466537012) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 9298077839840896450600) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 1008918475173527628) (lf 15101321375) (lf 15101321375)) (node (lf 3375377) (lf 127552476479496) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3539279) (lf 135249460641806) (lf 4764917767)) (node (lf 7315234853) (lf 117653516173379) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147973) (lf 7084360467899201519662) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1071941932995690510) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 3539327) (lf 1153022670817132582) (lf 783713206178758790)) (node (lf 134702591025331) (lf 7895990176750040891422) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412361) (lf 864790092957876276) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248886993) (lf 1130534360702631992) (lf 17248886993) (lf 17248886993))) (node (node (lf 1515657) (lf 900814488306475052) (lf 1153049061244076102) (lf 1515657)) (node (lf 12953526453) (lf 774711503340535848) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 918839882334961728) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 5239505895649074839560) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 963870386754863158) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575609) (lf 6715398563727063498796) (lf 12953575609) (lf 12953575609)) (node (lf 827459) (lf 1135030259856408672) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 8707538819708075819020) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1153029266142167052) (lf 1138821)) (node (lf 31338833174537) (lf 963875884313002048) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 7084369473998944649260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 16845438984) (lf 1597603) (lf 1597603))) (node (node (lf 13490266249) (lf 3440993) (lf 135249863294996) (lf 13490266249)) (node (lf 61026049810471) (lf 1135024766928781398) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772246155) (lf 7822284274044454305838) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1130534358420930582) (lf 16040943787) (lf 16040943787))) (node (node (lf 3556941829) (lf 963857187447791646) (lf 1153030368606601272) (lf 3556941829)) (node (lf 65424767508531) (lf 819742002056183838) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134419) (lf 8265105214304626065460) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415253) (lf 13288824902) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8191210140077751713934) (lf 810743601377476654) (lf 135255903092846) (lf 8191210140077751713934)) (node (lf 1466523) (lf 9297969753449839362088) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 1135012667670364224) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 9076536749378697986056) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 1153049057351761932) (lf 2483101701)) (node (lf 101716168335497) (lf 109956397858883) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435608825863) (lf 864785694911365164) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638241445) (lf 1130512367516958732) (lf 15638241445) (lf 15638241445))) (node (node (lf 630797) (lf 3309933) (lf 129752439291926) (lf 630797)) (node (lf 385069) (lf 7084306415907579953182) (lf 385069) (lf 385069)) (node (lf 130305886871693) (lf 963865983540903982) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484325) (lf 1130534359360454692) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777044239291965458) (lf 810740302842593320) (lf 108864805060676) (lf 10256777044239291965458)) (node (lf 105015642742935) (lf 8265060166213724373022) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 9298059833138968330294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1103514964915290292) (lf 1130534362313244752) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88253503491431971867082756) (lf 1135014320159031342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1024061) (lf 864783495888109608) (lf 1024061) (lf 1024061)) (node (lf 1826911) (lf 963882476215320652) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1153029265873731592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 107761669537806) (lf 13221666949)) (node (lf 11745468587) (lf 954875276826345539) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1135001672419491884) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1130494775464869902) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154370575) (lf 3391869) (lf 127554355527716) (lf 3154370575)) (node (lf 16308953267) (lf 7822194193255813709854) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 819754093462863924) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943791) (lf 1130533259983028262) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 1135014319756378152) (lf 114362497499206) (lf 118208171532423)) (node (lf 35737953542185) (lf 1134993975972691998) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 8265105215404137693238) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805928128694) (lf 1130533264412213352) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8412526040113757855906) (lf 1008905279020490804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 1134999473396236328) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 1008923970718318670) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178773) (lf 6789041407241773760524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 90169885884436) (lf 11208302727)) (node (lf 130303739125925) (lf 138546787237955) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 7822230230848925761582) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047028777) (lf 140747891392526) (lf 7047028777) (lf 7047028777))) (node (node (lf 122889) (lf 774706001822973982) (lf 8707800042780114944038) (lf 122889)) (node (lf 134702859493557) (lf 7084360459103108497438) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 9298059832039456702516) (lf 6510223437) (lf 6510223437)) (node (lf 140753462198480) (lf 140754334187576) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1269899) (lf 94568939372588) (lf 134154378182736) (lf 1269899)) (node (lf 516157) (lf 7379481348182792060968) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9298077853035035983936) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 76974940848136) (lf 2072827) (lf 2072827))) (node (node (lf 127005875314855) (lf 1135007172595253302) (lf 127005875314855) (lf 127005875314855)) (node (lf 17248559289) (lf 783720898397323308) (lf 17248559289) (lf 17248559289)) (node (lf 942147) (lf 1130481580922486792) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 9076536751577721241612) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 8560226075896518934540) (lf 1138823)) (node (lf 2751766537) (lf 1008911876090257472) (lf 2751766537) (lf 2751766537)) (node (lf 112713432342661) (lf 7822239236948668891180) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1130534357481406472) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 3539297) (lf 9076536757075279380502) (lf 5033287691)) (node (lf 131403384971407) (lf 1135030259721961539) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 864786794422992942) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429645) (lf 1130494776941264932) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14295408787) (lf 1008913529518686238) (lf 8781587028970692018232) (lf 14295408787)) (node (lf 65424633258007) (lf 7822284265248361283614) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 1008905281033994292) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 1071965573368102982) (lf 7852433461) (lf 7852433461))) (node (node (lf 15033958558) (lf 864786796906020910) (lf 17181884534) (lf 15033958558)) (node (lf 2056347) (lf 7527091329569755938856) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 954873077803106376) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 91268592222216) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 82472901722126) (lf 4630618117)) (node (lf 128105521160357) (lf 963880282359513160) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 8265042159511796252716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 16845471756) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3244399) (lf 17181098006) (lf 112711552835717)) (node (lf 4362444841) (lf 7822176178857304195102) (lf 4362444841) (lf 4362444841)) (node (lf 130306155323533) (lf 8265096203806836424750) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 140754334023716) (lf 16980484269) (lf 16980484269))) (node (node (lf 12282159251) (lf 900827139132686376) (lf 8560226106682844512324) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 963857187447881758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 7896125297933001785398) (lf 1761367) (lf 1761367)) (node (lf 8523800691) (lf 140751448268880) (lf 8523800691) (lf 8523800691))) (node (node (lf 88255274414894044026257412) (lf 864790088797028387) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 7896107275837910876200) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 7896161338824648720460) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 9076689871766028861448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 8560226076996030562318) (lf 1006706695)) (node (lf 15772016811) (lf 1008918473160097859) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 9298113870836938735660) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1130511268139532302) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3506557) (lf 17181212708) (lf 43433863667727)) (node (lf 31339638464533) (lf 774706005782396958) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 9297978767246163886132) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248936173) (lf 140754334040102) (lf 17248936173) (lf 17248936173))) (node (node (lf 1237141) (lf 783720904101576748) (lf 9076734941847163109446) (lf 1237141)) (node (lf 11511056563710617616424) (lf 7084324435803647606824) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1108007568553951382) (lf 1135007170112225334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913337) (lf 140754334580840) (lf 7986913337) (lf 7986913337))) (node (node (lf 1368103) (lf 1135014320561684532) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 954855488435683368) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802128) (lf 123153758814286) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211543) (lf 1152999579327774732) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 7674674278363839266836) (lf 13355835527)) (node (lf 846771849111306380) (lf 963886881576763476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 810743598894448686) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1130511268542185492) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435924489) (lf 819744752982736926) (lf 127554489745446) (lf 5435924489)) (node (lf 103915996881045) (lf 7896017198347805163550) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 7896125296833490157620) (lf 14027432137) (lf 14027432137)) (node (lf 7852679251) (lf 1130517868833275972) (lf 7852679251) (lf 7852679251))) (node (node (lf 156136825651212) (lf 954857684640227372) (lf 1153051260938453072) (lf 156136825651212)) (node (lf 417835) (lf 7895990182247599030312) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1008911876090347584) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 1152998479547695112) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486322024707362447522) (lf 107214598553654) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 9297942734051098345516) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1130493675550572552) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8560036924712169029644) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 8560117989505461846028) (lf 155655)) (node (lf 2751782949) (lf 918841539252813888) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 7527082324569524437036) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 882790748243132424) (lf 1892547) (lf 1892547))) (node (node (lf 1122313) (lf 3440987) (lf 114359142055956) (lf 1122313)) (node (lf 1062952877763625100) (lf 1135023667417153620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249747592) (lf 7822239238048180518958) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 1130494776001740822) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422740499) (lf 900827138461597726) (lf 17181229094) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 7379517371482252951582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1008905279020580916) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 1130534361507938372) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081174635470870) (lf 1008900885470511148) (lf 130857453863016) (lf 1288081174635470870)) (node (lf 1548443) (lf 7084360464600666636328) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9298113881832055013440) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 8559928836122088685576) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3408183) (lf 127552744914956) (lf 1335435)) (node (lf 3825541129) (lf 105564056043584) (lf 3825541129) (lf 3825541129)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 140754333794312) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3178857) (lf 7674728322658879438870) (lf 13624270987)) (node (lf 1071961176664260774) (lf 138549404876924) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 900815591442022446) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845393964) (lf 1130512369127571492) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117110136283269) (lf 86869874860062) (lf 130854232637496) (lf 117110136283269)) (node (lf 101717107957927) (lf 7527172388865490616350) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 7822284278442500816950) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 140754334302278) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 417827) (lf 107214061289518) (lf 417827) (lf 417827)) (node (lf 532541) (lf 819747499614322728) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 9298113886230101524552) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 101164197019656) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1153012773601722382) (lf 10000343173)) (node (lf 1044928033423917192) (lf 1135017065582231619) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575462789314) (lf 7896125292435443646508) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 1130538755796418572) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3359091) (lf 1153012775078117412) (lf 918828891447050372)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 963865986225324078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 1130512369261789222) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12282159239) (lf 107213658636328) (lf 127556503011396) (lf 12282159239)) (node (lf 1515577) (lf 9298113863140357341214) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 963870381587415094) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975260759) (lf 16846258284) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229469349) (lf 918841538447507508) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 7822338313941447966760) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 9298122895628379537484) (lf 6375989279) (lf 6375989279)) (node (lf 3260681) (lf 9002947931467330224136) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 129751902421006) (lf 2617368583)) (node (lf 3020251149) (lf 116553870327875) (lf 3020251149) (lf 3020251149)) (node (lf 12101424440460528091144) (lf 9298167914032467279916) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911015) (lf 16845488142) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667109314694) (lf 3441023) (lf 101166210285606) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 7527055295275178770462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 7896071253637961613364) (lf 1712209) (lf 1712209)) (node (lf 17248919785) (lf 1044936279022436408) (lf 17248919785) (lf 17248919785))) (node (node (lf 1220745) (lf 864785697394393132) (lf 134153707094086) (lf 1220745)) (node (lf 12953526455) (lf 7895981175048344272936) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 8265042170506912530496) (lf 761939) (lf 761939)) (node (lf 206716105818168) (lf 1130538762373087342) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 88859811084653856798556166) (lf 900827140072210486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 1008898683964227624) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 9298167937122211463254) (lf 17248821457) (lf 17248821457)) (node (lf 3440925) (lf 8707529812508821061644) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 107761535320076) (lf 548883)) (node (lf 3825541159) (lf 954868685058244672) (lf 3825541159) (lf 3825541159)) (node (lf 42336097181701) (lf 8264952087519248678956) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925283) (lf 936833943771676680) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 3318163) (lf 129752305074196) (lf 13490004103)) (node (lf 7449468967) (lf 1008923970718318659) (lf 7449468967) (lf 7449468967)) (node (lf 99740291179273090748661770) (lf 7379562416274619760686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 1130517865746268182) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 107212987547678) (lf 8707746009480191049784) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7896026205547059920926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 8265096207105371308084) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 140754334285892) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 94566456066083) (lf 130857722298476) (lf 12819095695)) (node (lf 1564827) (lf 7822230227550390878248) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 963875881829974080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345000124) (lf 90169080578056) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 135249326424076) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 918844280247222339) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 7896071249239915102252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1130504670935449612) (lf 15906709733) (lf 15906709733))) (node (node (lf 106507) (lf 3178861) (lf 9002947939163911618582) (lf 106507)) (node (lf 8781505959233624260750) (lf 6420223629252828135454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 8265060175009817395246) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 1130531060825522212) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447049751) (lf 878296496611885096) (lf 1153049060304551992) (lf 47832447049751)) (node (lf 135802102669463) (lf 900806795349000222) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 864791192469504054) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 1130531063778312272) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1466531) (lf 1008901980485607470) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 7896071247040891846696) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1008916276150272072) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 107761266884616) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 9076626824669780443150) (lf 11074117765)) (node (lf 1400875) (lf 109964250038344) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 954857684640317484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 738675560569667598) (lf 7986864231) (lf 7986864231))) (node (node (lf 5301723147) (lf 3187075) (lf 107763145932836) (lf 5301723147)) (node (lf 12148170899) (lf 7379472335485979164702) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 7084369478396991160372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 16845684774) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118208171532435) (lf 1008898681950724136) (lf 135253084520516) (lf 118208171532435)) (node (lf 35737953558569) (lf 963857190132301854) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 8265096208204882935862) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 16846340214) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125905692565637) (lf 963869287243235380) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309039) (lf 918826691416653864) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1135019264740130892) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 135249057988616) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 17181032462) (lf 4765048839)) (node (lf 7315234829) (lf 117660831105102) (lf 7315234829) (lf 7315234829)) (node (lf 110514274869385) (lf 7379508373079091216430) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1130534357884059662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739465) (lf 98966985793588) (lf 107763280150566) (lf 1006739465)) (node (lf 99517816152213) (lf 8264925058224903012382) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 7527172400960118521908) (lf 5436465225) (lf 5436465225)) (node (lf 1153052362330144976) (lf 1130537659237564472) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 101165137297544) (lf 900827139401121836) (lf 127557308317776) (lf 101165137297544)) (node (lf 12416622761) (lf 6641611585233067819048) (lf 12416622761) (lf 12416622761)) (node (lf 680011) (lf 7822338327135587500096) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 6124949611188743929864) (lf 1024123) (lf 1024123))) (node (node (lf 96218610196615) (lf 963877534855512118) (lf 96218610196615) (lf 96218610196615)) (node (lf 17248559295) (lf 7084333445201925619756) (lf 17248559295) (lf 17248559295)) (node (lf 843843) (lf 85221681618958) (lf 843843) (lf 843843)) (node (lf 3359007) (lf 6789140486433576091660) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 7674737324360576057356) (lf 1204357)) (node (lf 57728185999399) (lf 963875879145463872) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 7379517379178834346028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1044920334828765192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812293645844612) (lf 3473761) (lf 17181081620) (lf 900812293645844612)) (node (lf 61026049777679) (lf 117660831432790) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 7896071250339426730030) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1107970730551590934) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704687637) (lf 963877533244899358) (lf 114361557975096) (lf 5704687637)) (node (lf 31339772698647) (lf 7379562407478526738462) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 9298122882434240004148) (lf 16309182611) (lf 16309182611)) (node (lf 8389566565) (lf 16845946950) (lf 8389566565) (lf 8389566565))) (node (node (lf 1581215) (lf 819750793317302307) (lf 17181818990) (lf 1581215)) (node (lf 2056371) (lf 810740300359565352) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 918844280381472840) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529086) (lf 1153011673687425032) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1153051256375050252) (lf 4630585349)) (node (lf 128105521160359) (lf 109964249645128) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821735768226848834) (lf 7527172396562072010796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 936833944040112140) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 3342701) (lf 130851950936086) (lf 5167751181)) (node (lf 4362461225) (lf 7379454321087469649950) (lf 4362461225) (lf 4362461225)) (node (lf 130306155323589) (lf 1008901980485697582) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 1130537657895387172) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777044238822162438) (lf 819747502097350696) (lf 9002902928456405270596) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 9298077834343338311710) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 900819989488533558) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298262528114529304756) (lf 1098992666543030352) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274414894044227608610) (lf 95668451393582) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559221) (lf 7527172394363048755240) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1008918473160114252) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 7674737322161552801800) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 7674737325460087685134) (lf 13221798021)) (node (lf 11611234443) (lf 954875284275494988) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 94566456344620) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 828747553117241358) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301854223) (lf 3416479) (lf 129753378816036) (lf 5301854223)) (node (lf 16308920467) (lf 7895981169550786134046) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556295) (lf 7822239241346715402292) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 1130534359494672422) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 92367432777763) (lf 8560226107782356140102) (lf 118209782210711)) (node (lf 4362543157) (lf 6420241649148895789096) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 9298122883533751631926) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805122822326) (lf 1130534363923857512) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 8412490009117514285188) (lf 1008913530995081268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 92367433089064) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818524) (lf 1135024762163740750) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195157) (lf 7674485122781442850828) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 9002749779680795328532) (lf 13355786375)) (node (lf 103915460010125) (lf 138551552344142) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 7896017207143898185774) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 140754333843470) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435940873) (lf 878296495940796446) (lf 9002947947960004640806) (lf 5435940873)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 900818889976905780) (lf 6510223433) (lf 6510223433)) (node (lf 140753462165712) (lf 891820488761327684) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 156134677839884) (lf 94563235029036) (lf 135253889826896) (lf 156134677839884)) (node (lf 1007677) (lf 7527055300772736909352) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 918839885556187200) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 8559919828922833928200) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 1135014320695902262) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 7822203208151649861676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1130484879457419272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1153011673955860492) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 8707800028486463782924) (lf 1204359)) (node (lf 7046766629) (lf 1008913531800387648) (lf 7046766629) (lf 7046766629)) (node (lf 125908377215173) (lf 7896026213243641315372) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1130537656016338952) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3162467) (lf 91269531746326) (lf 9597722763)) (node (lf 105015105872015) (lf 1135030264486920288) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 900815588220796974) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 1130504672546062372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 1134996726899245086) (lf 9002947957855609290808) (lf 117110136283283)) (node (lf 34638307581975) (lf 7896071241543333707806) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135043605) (lf 1135006070600597556) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1335331) (lf 878307492130979886) (lf 1335331) (lf 1335331)) (node (lf 9224227824150015983770) (lf 819747496393097256) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 963880277192065096) (lf 761941) (lf 761941)) (node (lf 17249050849) (lf 8560036922513145774088) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 90169483231246) (lf 2483200005)) (node (lf 128104447385737) (lf 963880277192015939) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821735768159698950) (lf 9298059827641410191404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 1130531059214909452) (lf 16443547813) (lf 16443547813))) (node (node (lf 94567463469188) (lf 3285391) (lf 6789149506826970382372) (lf 94567463469188)) (node (lf 368681) (lf 7895963155152276619294) (lf 368681) (lf 368681)) (node (lf 130306960629957) (lf 9298113871936450363438) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 828753601303609382) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429642899) (lf 918826693899681832) (lf 8707800059272789360708) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1008893184392675358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 8265060179407863906358) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523800679) (lf 140754334384208) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413531813) (lf 864790095440904244) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 8265042157312772997160) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 8265096220299510841420) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1153030365385375752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 8707800029585975410702) (lf 1543577607)) (node (lf 15771984011) (lf 1008918479804039244) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874309) (lf 954857687458938924) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 891797947900542990) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3539325) (lf 9076843009546522525732) (lf 96217938911371)) (node (lf 64325255864357) (lf 6641611579735509680158) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 7379562419573154644020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960209) (lf 1130511270958104632) (lf 16040960209) (lf 16040960209))) (node (node (lf 10134659209) (lf 878297596391964716) (lf 1153035867104346182) (lf 10134659209)) (node (lf 106115288719541) (lf 7379472340983537303592) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 7527172407557188288576) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986815033) (lf 1130534364192292972) (lf 7986815033) (lf 7986815033))) (node (node (lf 30239724216359) (lf 98966986276916) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 8265105207707556298792) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 138546921832526) (lf 15101321425) (lf 15101321425)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 101165002326036) (lf 11208417415)) (node (lf 1062952877763674276) (lf 1008922871206674499) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044949476249747652) (lf 7084369475098456277038) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241449) (lf 1130517865612050452) (lf 15638241449) (lf 15638241449))) (node (node (lf 663565) (lf 864780749256523806) (lf 129753513033766) (lf 663565)) (node (lf 134702859460773) (lf 8264952079822667284510) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206733) (lf 8265060178308352278580) (lf 15101206733) (lf 15101206733)) (node (lf 7986896947) (lf 13154607172) (lf 7986896947) (lf 7986896947))) (node (node (lf 1279072875734794252) (lf 954870334929666092) (lf 1153052360450097232) (lf 1279072875734794252)) (node (lf 11585104751533025017898) (lf 8264925063722461151272) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827019) (lf 1135012667535769664) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 6124958618387998687240) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8486285992611741450374) (lf 900825489529700416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 783720901618548780) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 747682759421771784) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 8707610877302113878028) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p39906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c030865725854cd614786d2a6670cb4100533187f600dc20a532f8e061e1c397532d8fca1fc2995c25d073d4ab69568846a653068c32c81e8a4cf1984933532790ae4c8c0f3532580aa05ba991c88f101d4c862bf84c4a63f182c36c531d909e229a94bc28f03cd1586202846f252d157e2af857d0ac148ce0419232a63714342ae53198e0618f430b5315a62a04da44fc403113d4c5e02692cca6130c849845315a6022152989c6550a8610f2988c8ad0f93022c1a1c88f0f910d061a0838b06854c3e02292dea61b18c4342528d83424a32985c72f05a21cca984c1a326114ace0d1821503ce4acc04553098c9a01ac0f44447880a111a983c1a3020a0c5c0f49305826e4c0e4069301917e1f7a187c07d08950c2e187838306154bfe8d58186a41f020c90752fd828a173c2ae473981ae036455747338e7217f439952fb89f616a426752f98e361c746c352f78c82076a294c5290b1d4bd604f80bea5e71c0c39852f18e0618f439852ef8db21bca976c0b7203d4bae1f0833aa5d3184c01752e7a5ce4132971d2e322dd40169729004a5cf41943b0906aa5cb40b43b090268373068401d827103714b8e8ba8761222d4b8638191eca5bf027c06147578eea1e923aac7550c0a1d5a96ec1ab040719ac10152db87ba48a296cc0e704ae027c14252d78806169c2d4842ea5ab23b441ac37f108620d2969c8e71053233441452d184fe0a1c12b80c0a59f1d4c3a883390ab54b3604f80c0a59705d406052c98a1e1c32963c09f01c94b160d68257005d4b0e18c81e8a583008430b52bf8cb210ee1fe843aa57b46643b0912aa5770ff4037843ca5730b341cf52b78eba448a95ac1ab0cce185a959c0eb0f854ac61c3858ea55f03fc0808f7a8ffb1ff4956c8d10f894aae45588179192205a954c67703ce4a9e07588a690df213c43748e191c2238c43a5261803e4982952c46508b23832951c25505494a8677782dd1d094a7e08b929d8e323a1294dc5212533236443cc8cd10f14a5e025842c91ab185c3bb87090b1d1ede46a87b71126175a94ac3a707d5232e46c87670f731ee4465477d8b2e1df2209c3fb08253f8601d80431fc110de1fe8436909f233c427529386322e6a948c1a103711dfe3b7877e8e0b1ddc382528f87f6187c22f84128e0b1c142c7528d85ba188401f81baa517095405280e2a5131cac3c75287891a165425440c9828a173c0ca40c5818a005406452858b5a1064263528387aa03740c452818e4e1c8430b527f8ee21d043ca527d87661a7c3c1527b9132226c41f47918b621e4293cc7750f1e1e4438186370c2d49de0d480490c7e0be411d81d8a4eb015421452738a2a00b400f855d0ab619a422547ad804a007c2e780e48f5700443d687aaa4e31a4c24b526f814612bc061526d8bb21e6c935d1a9112149a63198426a4cf06ac19582370401499631081b88a57149c295858ea4c717440ce5261804a039292fc2d5073d49762d684caa4b70b3419e5259a22e45bc3af91769057490c4155257877e0f040ed5255a0da41943af904c905b22fc4165253880606a402b802ea4a314342c7524f8c7212fc213524d8c7212fc21747d791a21f5a45cc8cf1171492e1db819ca49339bc736858ea48f490c45452458c82015c215484b911e212a921c8d10ff9490623888058cbe48fa084c109073d1ed63da8804815705d40555209814e03923f7d2090fdd11262028448a47f1014225523d8cca48ee33682a6a46710149195239838200ba91bc5a50b32319a916d22d0fdd48d636482aaa37313843dd87f48f831f043f7477d8ede1df2435d1b910d548ce336844aa46319ac100522f8356080a433c867245b238c448522b823a048c017522984aa0aaa913c5ad0a6548962dc859909c21f04433444f880a113a911d20b0bb14886202866d089d487e0d5866d040548760cb8d90a437238c43347d9917e1f62459c8c911654866381872ea42f1aec35f8c66a42b16ac1df92138eea1e42908c8d1108d483e336820090fb238c43e520d8fca224a3ddc7bb10d51f063e088910bb1482e8d98892a413238c469488191362202903c7b910fd48162d884cca4070ee48f05201904623343f351ff908e234445451fd82e205d407251fb8e360ebc3c051f99046233446c51f784aa0a9a8fac2550d86070c13f51f38bf21d4a8f8c7bd11b947be056869923c147b63318752a3d7049c212853aa3d346a446951e7a36647561d691d4a3cb0d141c982aea3c706b40d7839ea3c309541414807900e233c42251df8926163a8eec385054d476e3ba83c10d8a1e4a8ddc76f237547660388097002a03928ebc07901c947563b785a50e361e028e9d1bd07d5474641d87e591ae1f928e7c1bf077a09f28e6c3a9074a30fa410c8d71041472e20384090b1d472628385248a8f141c2a351c7817a072c14251c5821e1c3c29a51c3859a470612a83bd073d46fe2d2817aa37b46cc41d51bb8b4a1e0244fc63d085921063fd80eb919e201a074c0e9003a03aa3dfc7bf10811ea63d4889f0bed46e646288e8a36f143429a51b5838a09228d9c8d711a946c603880e4a35f20e48d6c8e30fdd46ae47587f791361fda8d4c8e311c1469e0568282a34b0ef413f51a391c2238c41c47bd8f7a1faa8d0c599074e05ea8cfc5bd0796061a2eec4910989176e2ee85650bb5) (ReplayFast.packedGroup 6 0xcfa9efc8910bad4f761ed83f6a7b7175c9ecc81f11254f5e1668304a7ab19ac0ff53d384ba185a9e8c10d005d4f3e107889aa79b146c0208414a51f127c94753cb8b561e2a9e4c639085d4f1e332844ea6af01ac9ab53c590621f8a9e1c5a70a6549fe033927ea54f4a9c95b53c18e064e329dfc5a909894a2601e9288a77b18a420a53bb83d24c8c21e53b9851a079a9dbc38106894ed602593b38c6610aa9d8c65d0d09436e2a190daa07f40fc07c90d2a75f32d40978c84a75b08e403a8096a75719749b650c38356199c100802f05a6043285fd0c32196084c85f53a98a661614263487190e221229d2c09b0f554e4e297889ea6cf01dc224444d80ee11329adc65d26b5230e08288c2a69f124c05551e587c2479284ec31706324272993c7b1101d4c668ff92b2a54f4a9c9595313a566187c02088a924221052967c64b08754ade033828d0c9a079a959c61f0ced21ce4088872a5534c8c994528989424a3a93ed27d257d4a1e31c842aa4ff4ea432c828d24fb216440881e6a18708a410790c2a4cb199c0ff51fba1a2114c86751eb8fb20042471c687105d113632f844c91af19ac96748d180e248fa467c0612565233632692a89193186c9c948c78ca24c9a461c06f1185231620193a4917f100c98c48a580de4d3a451c3fd2625226e037936691331d6c95b488f83424992446c76f24f922263ba9288910f170493f488589d24a1a441c5ad23d51e163b78784836f06840db41bd834206f20dac1a1036906ee0d081ba88230fec208441787f6105a0f5c1a303d5078e0d181e2887b0ff421e41e78346079a0f2c1a303c91e5e3b887968f3b1dc43ce47998ee21e623cac7710f29210e3b791fa8f031dbc3c0443987fa10e221fc3fd087d1e0e3b787828f371dc43cd47f990861fe23f6c8430fd91f4e42187d290cb226c44c4837913621923d7c8370f5d1ece41b87b2903320dc40c47cb906e1f2a40ec88f10391ec644787b090af223c42b47e1911e1f82431c8c510c5216e462885a8fa323143e84823919a208a40fc8d7103d206e46b881a90c3235c430470191c61c02418c8e3106120964718824902722fc409448f9192123a438c8c910e10b2e46882ca902b233c40a47a7919e1e9a380c8c70e0117de45285f690bf228c2fb4571911a15c242ec8870ae120ce44485709063220c2b8481f910a15c2247c85d091d207642f848e86ff20cc1bf481b90620dfa165c81d0595205640d82ca9027207c16542539026094a3d7c81504a500463d780108f4f1e9c00847b18f6200423d9c7b300214ea632c806f09a610ea9d3c665088d4da60349368a65301bc994430f880a0c3a97bc1a925ed4b263bb92c88373189c0dc52bf80de4afa7f0c03f1fc103260b880c8a4e3101c93847918eea1e42941c5c725054a36111928ca4eb100c93a52578352495a927c403249d4936201924ca4d3100c934410d82e60432386c7770e1909860d6826083ff06ac0ff41fd835607f224bc407092d076e0d481da83b306a40ec41d5835207520ebc1a903ad07ee0d581fa8853100c214442f880610ba34bc7790d2d1e3e3ba878e8f1b1dd43c6478b8eea1e2a226c40508990b660d782d88a33102428c41d38352074a0cac17103291e4e3ba8792a3770ed48dd442b880610aa213c403084d48c603f9230a6fb19a49be526780fe499a90fc083243d49162019244a3b716c48ed53a5897210aa9d1c393071a0cf29d0c50d0ab10a1e09d802e85030a041c28286a73311bc91f488b8ae20dfc9cc888aa73f01dc91f52a984264aa29cec0772737199491f53498c724d228e1c3e123851fae3f5837f2733226c4195397831a038a9cac075046a4cca408c83710214e4e1148676a6af085c9ab53918926132a9c7c327073d4e363318750a553068c14792a8a7174a9c33b523183560ce4918531da63a19da9c4c1ab065a19ac0fe533383564cca9c3c521270b224c43bc8d710ed14b601b808a8217042c2c745298a5a14a29c1c1a3052e079a20ac3fb082907a60d181e8a6af068c3269356a7030efc1cf532783464da414b9326840701fc0d5833904054cbe31b932ea41f06ac907529783464a5a43fc5450ae221fc4668886a41f0cac907537f80fa113a9a2c61f0c8e19da999c66b2665488604192208aa7154c9a2537d880a02042ab844ca60f01ac983537b8b5a14d2936c5bb24d94de6296816ea6ef1a1c36948b191a222c245ec8c911794dd61378625094e4d529b9c063020a230a982c02501d9230e1908543260a4ca2417c6d3102220dc46147df91c620bc1bf47c78fbe22fc3e3537188a2025a9b7c3bd06194db63818750a6d70b8428f8118a6d3194426e843aa6cf0c5c994465780d6195c983444b880a197c23a844a8a7706ac90745378a6e15d429d442d880610b29b2c5850afe15629b1c39305494d861c282a4a6bf17f43a8535d8cc208e49adc47b26714d6609b88450fb7233c3ed5357862e07a29a4c40300a24d229aac6870d494d4e385839ea6a3041409b534f87fa0c84989932926474c8c42b534d831a4b1a423c84711a24d2e3e2808aa693130c215534780be022a260c4c10966163a9a2c54d0b1d4d0e14480e6a6830134060533f8322039299ec333066e0e7a450c8d1114217da100c1ab04014cee32f846d267318cc342533790ae1b4c44788c0a587)) (q (ReplayFast.packedGroup 6 0x382e094816e9c0f11449cd8e0708c63bfa703ce0b08aa381aac1c0f51cc55606ac0846308ca3beaac0ce0f08be381aabfc0f11cc948ee1cc838f02ea05c4076923b061d55f630586c6a883087ca20557b80c610f2abcc68d25694ba60b981750c224ba2abbc4b7085555d6110808aaae7085404555718f6a17daab7c319170955b63308684aad702d461b556982ea05c445ac2a101d9212e45a884b0825559e07282aaaacb16f4a8b55638cc207faab0c17502e203b2aafc3cb07d53a6e74d8207043a37fa74dce9b042237eaaaec46f08da091aaacc26b2ab1556e10f93fba7f6223aaacc0b512e5555e0f9824a911316bc1df8888aaab19b4041944c83ab0be40ea5553817205f2aa8c1ed06d2092aaa7c12506de05baaa6c6ad0d6e185aaa5c409080a156aaa4c1f10cdd551e414883caa8b1de4349858eaa8706b40d582a482ab13f420e8488829f053c0aa802eaa8313f435d85b10a1a1064a8e85310bba4a02a9fc50d0a6554f612d82aaaa77100c20384c48d6b165425546ab8d6a1aac30b55398e461ca430b55378b7651ec93585d6aa6b18142fc8734aa671224240865f089d54c635d84ccaa5f07b4975824b07261b84153552d8b32544aa3dc3d328f554ae2cc95132a5348342eb552789e216e4a92c5992a47544ca90d20d0bb1547e06b84f1031248b42ed47d38fa62272a8ec6792a37110423f55198b0a15fc2ae55178312545691685d6aa270ec4059817ca2af16ec2de8b24a27b44f47e1845722ad54460f682a8aa1f1a3c24b550da6160c12156c36903e6090a154c2ad071a0aa2a85c6bb098954260f68340aa0f07b4a82d3a3054d540e3a08546aa0346cca444da78e361c746d354ff8d9207741ee82a6a9fb19ac0fe54fb8b2e210aa7cc515021953de1dd9212a9eb15d42ae54f380f607eaa78c3d90b921e6aa77c63b03ad52ae08794aaa5ab1dc43a182c925aa1e62a76c26505c9232e46591baa46b032c91a54eba35251f2a74c1ed054d539e0ea863f0c761e4aa3dc5bb28f522362d0888ca9cb0df413282e6a9c707bc01744ab891a12aaa70c1f725d5537e35c86af0c2d53761e694b78b8252daa6dc3cd0f31536646f9488a9af0ebc38f878091c3141c3a0852511c21e62a3cc5c307b21d04a3c9488a9730f04a5c54d5881614c2a69c2cd061153462bf84caa99f18e421654cd8e7604ac1a054cb83e60ceaa64c5c928f9531e29a94c58b0a132aa61c1dd064547e61d791f90f01062e1e885c3025e1d140c58325298320a43f954b98b5652e2a5fc63d085552f633381fca97746a43cd45118a22043243dc7ed10f552e63cf94a4a96f1d043cc54b584fa52ce31d81d8a9630ed42d286990f051e1e0df94af0f0e09faa57c1bf060d52b6286855aa5a71e649698322a9571c3c18454a980f600baa53c08d0499529635e9212a94721942e954a187b21e64a4fd1ab031152763348446a93702b434c8282a9331b3c3cd51f9a3f20ba2a4bc8e5292b46cc42154938f3621ac2715491872609faa47c38d04fd52362ce87190f01522e2e2947ca9131c648dd5487a3d21e02a42c7670f72239aa41c8790a4152061ee82aa8a9310cc2a4547f8e961e62a3ec3d328f71d0c3cc5477a8ee12a20bfc11702fd51e68f48798a8ef218c3f44881910223aaa3ac669273d51ce39d8798906f20dc46e5471892e163a46dc8db10c612aaa37c05303a551b61ec818b0f3251ae095873b067d51a60f682a4a8cf1eec27054658c6a0752a31c081089151863e887f4a8bf18d4a2ec04903ad00ee10d803a889b11d4226545b8cb2079a9c0c7350e5e0b349c053e580f64f92982c18d00f24c140ad54598c4219daa2bc07d27354ef628f93bca77714f418893baa8ab1eec41953e380f64f8aa29c04f03ad06d616e81b4a8731904a1c542f80a650baa28c39f289f1c1c16c544d8c82015c9fb544b83fe470c100544980fe0cac100544780a618fc18181d8a88b014421454438aaa113aa20c621007550fe3208057085d49c605192708d2b20ec1f542618d2a0982a1ec60b0bf61cd2a1dc6210c8e4fec01d520f845e483aa1cc057085950de23588c4a623187c9888676a867187ca19531d8c8e134498e54358c6611dc462539380aa4e4a462c051118950ce20a84130b36141c255943190c620ca9fcc23327f15076319941ca52f194c94b542f847a18d4a16c2f703b118ae16f862aa857020440254298c5a104a238c65f08e118ae31581baa84f0494184542589221a5aa11c2cd067d508603c9342a72f01e49cb541f8cbe11b4986447188e20c3aa0ec46d0855506e33681fea833116433b531da63a10eaa0bc41323fe19daa0ac071013e4d0a01dc03b04d64a42a09c04105ba06eaa08c06b062e07a2a07c63f03b1503616683e1067d502e2b9855ca81317e491f5407877a4782a02c125236d500e09f810ca80308fc024807527f14ffe32d8684a7fb18d40eb53fba48622a433b53f98cc218d49fbc20103fe07648e181d6a7eb19040ec53f3871a0a0a9f8c04b08f2025a9f7c64103ad112e03b844aa7db01dc40253eb80ee11d404b53e9868e0d0418b8ba0a54f193495344cf8c9a08640f344c9899215dc267527d8cb201bc14784d124f94d0e32c806f01d64d0c0f353e78d7e1bca9f2c2a10cce48ba9f1c2a124c9436e86d909aa6334c6494453e187c6) (q (ReplayFast.packedGroup 6 0xec4aa955818b925602a3fc3d328fd3cce1da8f329d5301dc7545429808650a2a2dc06f28b5075631f81d4a9af1674a6b53bd80824ef295bc213256d228e03688a2a6ef1374328829326ed4af695e875b0ebe44a2764c63b1d91570620295c0a7df015c9f7545f847e517a9dac47b27694bde02b92f6a5631dd425b84ad2562484aae4c3d9235a46a42e49581030e1cec095855caaa7168caa9559b8b460fac8e89552ab0f49149a4827cab07172446991ad2352062414994f0ab030f643cc54ab876a16943f291b302f652ac8dd5569877e04943958308aac307b4975547f8b8251faa54c5a909fe17a2a34c59f2a2551362e491ad2352061c18d87989d9b168c76654338b76175aa09d38b0c2e1ddc16891c0a7f70b3c7bf538b83e21b5c8fb5369860a1b9c7c3534b8b6e16642eb4e3b9c7a38ec2c752c1871a49ae1c0827ea3d7026c01c91eaa3bb47741fb52498bae491e9358798a4770f84a34504582860f8c19d4f8787260e0c0df827e9eff0a9c155809f29513d161de9491060d3cf61d4948c9e6716940be4f2d871a0e0478ec6bf05053c4605a8d5e9def1b143c84ecd816a05f2764c04f04f6076a25fc4b1097e163a762c6372af1133e03084ce9d5311ccae14ea58c7609e40eb4ea188f64fb2736c0750cd65132734ce69045608448224e699efe084c7c34e6582e605d47324e63802648fa72fd38b03cd392e48380d7146d37ce07c8df280bb01747258e129cb70dc41214e579e2a3bfc2298f289ca705842ae48c780de231a725d57f1e8a01147254e4f808618b49484e4b82ea02fc703c6bf0181017602e8f452afe573c7034dfb80f64b1a6f7c1012b051f2601192c080bb004cacc804f00a200c402e8dfb1e8a0e641c78e691ca619847318ea11bde0aac0ff82371cbe018c72b8e4b1cb6022c3e487c3109e393a725c0132b3201347254e5781ea395a3e4c8cd0f92200a72fc0f51cbd398e02e86db1e89394e7318f4500ba1b6c009956101ea394a731ce691e8a01746fd8ea10dd21b6c0ee80132ac203d472f8e6324fa39b2750c0132b3201443748ea108ae11847884ea19dee116c77d4e6980ba004c9208e0780ba3d140808f3c919b18b4a09405d810e3d14abf805d08a24d24466845d08c6560477b8e690026381c91d8e5a9cd3573c7a24e658352013c017405d80ba2336abf8171119a004c07a92c71cd123367a281012b9e3cb202ec1012afe39947528ea12afe01740808e651d4a101446695c100a23b12466d57f00ba04047328ea51e8a05cc0ba8ec524a63aa48698f331d9218844664ec5a3fa396e07a8e5a9d5318e4a1b4ea59e8a4da400992ca9ccb040402e957f1e8a3994009807d2b9e560a732c1011cca3a8676691fd2b053996732861f23fa03d47298ea1119b01844664e6580ba1014abf95c1009e3994041808707320e3c8fe8ea49ccb020cab480f51cc9392e07a8e4a9d4b0aaca0d921f06d20932750c58d0b0615ec2c491fd249122d630f84db8c9a19da02ed57f09b601740188037006a04047a2817526d2031c13d8ea880bb37ec7a2817500ba040406095cf017e22d4131827b109a3a8486948b589323acc9b4405d9e8a37ec00988b5018a126402e92111d6604049b448b5809e004c6fd826300ba490c44780f52b3501769a5817502e2018c030805d1d8a22d472f4ea18f6a223a26dd57f1e8a16342c1857b0b1203d40808ea509b6492479995cf1bdf004c8fe44db8c9637ec7a284db26d24b2c062803100a2013c1318ea10c424fea26dc64b00c602b46fd8171006e4d1430f88a9114e48444278413087610f424c84db09ae4b2ca198013258e37ba752cdfb1e8a3c7478884bd2b9e57240628031009e3bdc1318ea5268a491c4475369897a130c77d4ee791d65322771c4991d67187c2094e4f9c9e4da47594ecd8dbe3d12712c46b1c493ab691187829c4b12dc9224dfb9e8a08147128dfb1d5a3aecacc95ab00f63b8a756c22b043a3ab26fdce251d9a0814abf8e171d76087c6fd4ee39c4a08ac07a8e689da308acac34e259c4a0814abf8ebb809e3b8a712cecd1c4a08743738eba9d7f3afc70b8dff042e380a75fced11dce086475f4ed1845a08547684ee38c7609ec0eb4ecdaba605b47718ecd00ea05d4acc95cd25953b361078eccaba7004c0229598aba311fc04b55cf897a4b2a9d7c29709ba4ebc574559582e605d4aca55cd8d7e02faae5cec904263cb2ae4c05109724b2aae3c399070e05d406080c5009e09faae2c4570875570e0228096ab8305cc0ba81ab010600baadfc27f0b1a15ec0ba80c5017e014426255bd85ee14d2addc5c9031156e630d82190ced56de03891fcab6b16941da87829d2f04bc3a58e96ab6746bc1f5541b8106506aad8c5a50f0556be999855cab5b05c40ce55ab842208ac76855a98fda237c3c155a786da0fdaad2c28d16ad568e19d820f062e2dc28f5d1eb0231568625b8282aaff38ecabf80fb1c2555feacc80712afd567e32c9306aaff55fc71d559d95da036459e559ba3fa393aaccce3b01e247f473255979dfe3d0422a8f14ab2b17fc300802eab2713744d355778c72012c23c9576ab23192c959558f816a2d82ac6c17302ea100c025802eaac30e641c795609e7b1b9c79e558b86de090aac4c14b02dd38963738e24ab0f089c7735561854e5582ac2c15d067d) (ReplayFast.packedGroup 6 0x1aa699696268d4f1aa42f586a6add31af47c356e7852a1e5ab72c125061557761de95dd06095b8e0df8280ad9f057cb6795df0f4a057cad683a705763324b718d59059a0d8c8e18ef506b60674b5d8be4adc70f341a8874307d620e48d496e2a7c30b341b193e0adc71e642e28ddaadc34144a7990ec8f0f09541df8786adbf4cb47665691ad222dfab6ed1cb24f15b6e0e28304adb3071418556d7984251a46a756d58eea37b2b5dc1ed2089577e0af95df2d755b4e04a8502ada346b4b0455dfabbe37b2b67c2c118cd577e35e95dead9b0aecb0a963d19920ef4b6396cb877e06fc35e92d11f0e5b260908304ad8f1aec3c856c18d7e09fab0cc3a71d9952662e2949882bf5b040af834707520f341f5883b06de58641d496af2c615b161f2819cad872e8ca458bd2ad83057c1b795c4ad7b0f2cb0456a3abfa23b29fdd6a318413eae0a484430abd1dfe1c5839327f5057e0af877f2d7a0f347d582cd07c20b04b1881ed2ac20cf4822812b0e762b642e49473a5fe5602a35d58128d6061a7d5c19d02be5af41608c21079a0ea47d587e510760d441f54fab8efe057ca3982c11e6603c407d8faaad7f50e4b1bc5750b0a13327d5cc21130e26243bd87a506a24144b1b8fab2d520244b3056bd82be5aee1608c68ad530494167813aa8e7057cb18437d835e59420afd6a90efe0b0c1e683bd07520df41669473037e07b4ab0830502be090aa39c3e1059a0954b5788e50fe251cc5609235a9e248d4add547387c2050ca398bd286fb09541de83a906fa06fc8e7827f015a1a64b58c5a52d615ae63de8f3286fb0f3414483a906fa5adeb3983eaa8e70cfc2e29472ad6b129c88556b3815a5ac63c191f11e655abe8d987e50b4a3ccc3c180ad2d5b1a64a0356ab8ae65342b54c3a90b4a577c34c86bf0f06373446e87bd1d995a1e35f92cca93746cc3f283bd0b4a52ac79987830726526ab15c70f23751dfeb1e962b059a0ea415d85a52c2a1dfca1d810f0e1e5a1ab53c77904b20e7ab15d62b2c795a96b0d95baad47532456c56278b92589ab50c0d516a50a1e0a082868eff06fc1de877f060a23747c387bd0d7e59fa1bec5a506f95a7e03880968eff0ef40df877ead3b19c4125568d85a20c12b15d62b0576322c2d283a906a20fac1bec83b06fa5a32b4dc3bd073e0c140e592c4ad33578c5fd413b82761442b4bc4ef08661382b4ac5030de91dfe182830b1f0e1c3c3bf5693837e0912b48cac12d0a2f7a3d7c0ad24b90df641d91b30fca0ef413191bb1e663b341be8717015e1a243d788b70d490df641d88390ede52ac16387de852b0df414a8322ad1f0f540c4568da3661e0ab45c173059e4702b44c5a5076a5a1eb41817aacc30384b3048378396048418540b7911a20dc05b5647ac8e30c2b42c0d507aa57dab41d1f1237559ce1ad9672ad033b3469f567f9d9a32bab3ec4fd27cd59ee0e592ccacf352ac3f8567780fe07fab22d6450fe159d63978308ace70d445d1567187260a9ab37c5ad2c15580e3419602acdb1064264566b86164fbc29b51afa35e06223bfc6990efd02de2d0869f016d59a628f9312accf0ef41c982ef04f9583e20d960eaccb0e4c1c2839927a5598e1c98385060d598606f802eacbf071c04a824cacbb046c017565b85a21c32b2cc2d12caf0c1c184805303ad59564c389890c2d594e12a83bd23ee0aaca03827f0356027c03d95c7037e072c9fb91c10c0e5946167802eac9f0ef48e091e305a2185ab26c5ad0832579c298564b98620ad464c5649ac921f8aad4c3b30b4a56a4af15649a35a0622b23c2bf176159163f295e2ac871c3c186564184b600ba6dfcdbf111a316ab1fc2a72c660aaa9e9d1e327a60e7ab1ec2bb05822feab1dc04f27f958e602792f4ac570f24b1556378752308462d83c723a63cf2b1ac07d090958ce03d8200ac630b0c1608b68ac5f326415c9610ac5b326415c8bb0ac570f1c645562985a20e7ab13c0d5031158967668dbeac475774186562191661ffab0fc39f23c6096430b5605877a5812b0dd61b196e035c577561d9d9a2f2ab0dc0d501b22cfa39cc73917a558661b79614ac2f0144217561585860aec5bf56138e12185ab08c36f1761583e244847f00ee113ab06c07503f5582e20c84c4ac13035c2e38188ac0f106429b560584fe0bae175839eac0707b404a824a816f02dc255c4eb0955580612c9424abff0f1c8e955fd8f7e0faaafdd1bb021e1c3c29b55f98d061bcaafbc5c3031157d63f28eccabe70f8c1cf55f1837e3e1c18255ef84b21a5aaecc6832bb157b609795eb8b86061aaf4c3bd037e3e1c18655e588325792af3c585098957960928536abc71694a8955e1859a050c19f55df85860aec1608be7199631a40df8255234957761c98284abb70b349f055d9812a575e0df824cabab0ef40e695d384aa09faae7c6d50dae185aae2c2c317cd49b63b8926ca56316c495851dd87ba4772736c2311cd956e632695b8aa3f16e4a8f557380c255caa72c3ab29c94c7622c931ca833192ca0c531988be4c62953c45f254d54c603195c4855b023415646b589d21ad2a57c5b12a6152862e494a0a8770ef4a5741b5807e06d29dcc21f28751dce03393b88e031dcc3804815834e2052409c1a710250b2e0d382ca8f5f06943d7448f87fe123a40ec3ff1039094e0d28252aaa7)))) (q (q (ReplayFast.packedGroup 6 0x4bfe39c83df078a0e2c90e83bd03be2bbc2e496d529560c84a7e4f5da08e083c8284ee79dce0ae46654ee781961ce41f783df07b63b9c1a996e09dcf032c0ef971515dd3b465bf8ac117ce59e4b134ebd837e5bdc12147398e720d8c97f491dab761fdc7734739923a5bac7688a1b143e1ce497f82cd03ee07e40f6969b26d22ec43ab81cd1eba3af297fc91d2dd6364c39c921d1a5635f42e2971911ca51f2768c91d033a5bac48e8a1f14361ce48fb81712de537ce1ec85c925fe53c248ec36d243a5c7c48e4aa182ce0932539c7411aa924760cb8739154206ac90e8df303ee07e4aea9369123a2a9453983d90b923b429b4d69b0eee1de430b4df38e72065c90e8df316a6356cb578ddc9da3035cb8c87f10311380e7688e170452380a6f9d21d0e72065c1de83f72e422a840d5825526d2008c03d807505561b8437296f31da237cc7075369877a080436b866b0cc24b6c06592c723c21bac35f9369167e2cd42759258a6d30f64add97190fe13ede2c485830ab52a861b68aa09d7f11547db4aa1877a0fdc9b483bd0e720fdc0cb8255054a47dcadb8aa10046008403886e12de63afc5f3572195822e8c5e996af87a20ed4b0496af0fe12a868fe8aa0ab6f095415291f72dae246448e8ac10dc25bccadb8ebeadaf0f64b6b571d9f46084c7e95719876a5abab08c2cd06752a865528aa12de51ce6b75971919320ae4b7597192c221ce2aefc3b52bbd5c661b68738ad7302b4b5c56b1890a140ab48c3b52d61586eb418f328f0b237c3c24e079c0e09f2838c8d3235251fa39cd6eb0e72586cb16907103ea06741de82cd02e25a9ca1d81bf2dd6286c50f969102860934b90833ea0e31ce40ce96eb0e723264695961b2c5a06fcb488d93049a1984917807b00fe06542e78d7d1b1603643a587a50eaa41c2b88c1610485586eb0d96b3837e090cb48c1bf243a0ef40b396b30609586eb75962d0e734874b8f9711243a065c39c54f39c0a08a470c4739877a53cc166961b067e1cec39c971d15dd1ce6a7982cd2c360cfc15c87389ebb0ef47ae47398e761ce456094a117cd586e16683bd0256052cb4882b915de330c66594ab0b860f64a7ec7f1030d53cea7e94f32e322dfc6458353209f332c3a1961b209d5c8e3978306ae230ef41fb971126d306fc121936904895c8638186310c2d5c7e0df83bd076a5acca1d83050e1e043c8dd91f1237d5ace2d283b507263e1c8e786992d654da60df83bd02ce4da2b8dc67b0c2d5c4690e9711059a0cf439d971b032e2bbc16683bd2e3b52ac472958119955c6eb88921d032e0b3419d83bd02960ae4b48d6792d215c4690e81972e36322c5778ccb0e865324b8894a0ae37065cb8cc2b917461ce4b8bcac117ce5c563a194a0ae27065c074571191ca03c4b87c7e51e6508361068fa29ebb073431883069d7b3bd47ae82231d795c3632e8752a9b30ed48df87ed29b15c2e28c858eae13170c1ec947f025e4bfab7fc3d7296d5bd6177839eadab1e64a5588e4a9370ed4a4d5585808a09f290ed6eb1b220db4ac28be5153e2a6cb758d912dea0f6c90e96ff03ee07e4b4d87770ef2575430b569ba3865a2c0ba805d2afe00bc34c80bd2b8d4876b758d912dea0f6c166921d16a20cf4b6a969b19915b5639d8255054a032ca508decad375bd416696eb1b220f6c19e873b067648745a88a9f077a0354a5096d502ba04f40a383052d365c1e732957ead370ef41cf969b02424b12b6bc255054a47dc06586c92dae56eab82d63f2e0719841535701839a3d12b7fc2b919915bf603a93d4adf70aac15286672df301d410056f3abaa1b5436b96f32b9d56166f681bf077a5bd416683052dd636441ed921d16a2590c66480d529421cecac256f782ce0c12b7ad21d2de32d44b788d58ade71ddcb2756f19bda1d0ca5080d71bb54876b75921caddf1f940bc56ed849a091403a92dcadd70f9c0af56d7a35653c2a65d2c502a7054ca6556cf87ca4702aeac6b92ba95b360ab833ead6f16842518782ace705842ad5653a9fa487c0fd807f0abd08367cb820d1fa5590e1f08255077a06fc1b081ed04fe47dc36d8244abbf46fc8dd810f2c8555a608796eaa98f16b4a6354a787521e023bfcad92c4e2fea2a3c255077e1af43c982f904fd057eb6795df02be1dfc160963d2c620dbc1d383cd294e312476687e30fca21f441d83eb06a2308416683e12ac207b4ab4812b02960cf462d8c610e7617042a354a786de261c4c483bf0b62485c3c9872b0e461ca4ae794a7059a0f84ab081ed2a22050c19e80cb15b21ceca5054a7874e0f34610835107d620e441d91a90fca5b5cb7695130e861e643c3c5c518a51dfeb6783bf2bbe0f34161877f068e0dbcb0a82550d7a0e9c13f83eb05f220ec8ed87e52c391dfe16196cf077e1dd4aef815f0d7a1dfc77b878d2d9a5b2c391872912a22534ae796c52ca51dfe35e82c3077e1dd41e6877f2d9658545e58255280e0e9c766827f009e4b2c3f291c310765ada3bfc6bd05760efc8ed877f037e5ba4b71827f060a1e1c05e80bb035a096408d89b12a7200bc33d94a68eff476c39487230e561af416183bf079a58544a8894d17b20954a0395cf074e167ca12827f015a013c3bf817d2a721f8c3f291a9107652dc1f58bdf2ce6052c0fc92eaaddb15942cf87990e86353ab75c0ad02ed) (q (ReplayFast.packedGroup 6 0x1aa463383b5246e1e1c3f1817d01e25cbc0cb967e8f0f31a43c38c209ef70edc25583dd07ee2a84abf870f2daa5cd47bd86e50dba4b848c8826d04de3fd4723902305e203e41cf829d1fb553ae2e294ea9ef71c3cb6a81972d5e032c0788f7aad5f5a0c957d6af1ab13dee0cb83b709560f741fb870f2daa0afcb9997351542550c15582a9072609740f88f7b060a059c092824d2e4a1bb495790229ef71c3c15f97332e6a18fc1189683153e356430b96af0e0603d47bd56d58d52319c6348c212376234c3c3d1a90f0e51f2550c6a9076e12ac1ee83f72daa5b6c97a80bf2e5a550c014817504b654f4b1486e12b9e071c550830aac531ddcb1456db809a013c18556d5815a0edc25586a90e1e5cc4b0d97352db65cdcb6a56db8726096c05f804d2db55b5606283b707ba0fdcb6a824d04861b9c33d867f0dc206ac155942525ea006c026968d0c2d5b561ee83b703520bc431f81c525ea02fc155802902ea5b54ae75737876e0f741fb804502ce4bd405f825b2a7a0a9437286dd04620c1416891ed232209b481f5735ad0635643a18decac37586c6335731876e12ac1ee86a92e5a004c026804f060a0e4c0cb9730ae675a0c5f2573189560f74963972aae2f5c5c5d1572f98d25c54610572bae560aaab96d2f5017e007412d953d2e570a94b94c667040149462d6925084c3029413044ab8d5258f41b684aaae4f1f94a8957258e0647cc397572191021512b8fc5150b1d5b3616683e32d995c66382872e94b7296c52f802ea8a75a64a298304add746cca46546b8b920f64a3556d58eee0e7aa35d1ad235251aab4cc3050c7e0c220a9c3e302a557ce16695f286ff0dfcb13563dac7a592a1bfc7f706fd5896183863b2cad4bfe475879c97f716c45fd44aba5fe12acb6a52ff89565c625fdc6bb0f251dfe8d4958089572fec15a8bfb2d324bfc1df87a10f1e16443c686992d8e1aa463483d709561fc40cb877e89571aa462480b510c212ac6294bfbad324bfc1df87a10f1e16443c686992d8e22243548bfb195e02ccb1287e910c612ac65b56d982425b62b73c0950d06092a97fd6eb25fd5a6e1e791a9104a5b9c3ef567980a24bd29fdc5cf03294bfe35492ff2c95316e087812529b2316a97fc3b725fe065cb4d82b50d5259e416693faa5ff1aa40cb92feae33057c64c56d5856a1aa40af8c30ad335a64b6a56f380264bd2b70d1bd23755b56354815f2c955b2e2d684c4ad8b173c0ab8194ad4b19a43a95699832e5a64b6282b52d4958961d894692c495a96b62872b197a51a43f191ad15de332c1ec96a4ad8b1aa41db87a117f62b641ea83f707b64feab59c66b0ea55a660cb9698ad431ef44755699876e5a64b4d96b3059a5a82b41d6832bc55aceb4c86a92d360ad49fd56af9bda5c545a853fb98d21dfc8d593faad430ad4b3cc6a918ce31a4b3c877ead331c3c35496988f0b1fb43c2569999925a0cb4c569b87aa0f5c5a95681a3da157ab3fc0b315b158ae2b98532ac3b161c2bc8532a5ff332c57783d925fd3e0607e8f80a9971f8c1eb91ad2c4d4bfe6648ccb15de4bfcb4c48378d7a574a3c8d1d107d51aa641b81bf0d520ef4b0e86c52ba61aa4b0e8791033a057c50f88370d8a0dbc0df83bd2dd25b8c182827f2c5602f408d838d29955876354883706de5b2aa39c6790de520deb0e8791106e1aa412a86bd2d8a51caa49c5c5292558be0388075054924760a394e0906f1e440af8a1b143e58743548775123a5a2c12a962f106e0674ad696612de60aaab17d61d123a1e4412a86a90eea0ef4ad691c105e21af413f491dac3a1e441f283e102be34ac6c9891d164158b61c982f104fd5856b0a962cac3b1e440af962c8f230ef4354879106d606fcb0e562b837e0ef47c3827f1e8a0c1412c87230e52059c121824d0cc21f24917561d8f421af4adbd48f07ed51ce3ba83bd2c0a09fc2bd82f90f251e461b686a9077a1e4475ec3dd0f420fda3c8c1970f222bbc15c8ac08f231e4475e53898b920f64166833d2c22487639d812b28e53af635483bd0f420fdc1ed8c8b05722e8a3c8c6a907a21e445bf8be72c4e17243fb88eb129a25441de87a10d7a5b1c1fb878d29ee0e3439187290aee1d0c3ce86c91d791e463c886a8a09f02d40bc479186220ef43d086bd0f22484c1fb878d0aee0e34391872904fe0a0c0d481cb01824b3401482b906a63af48f6904e9d7b1bd437886970c2e19e4281491d8e863af4a504739876a3b32354c6a92dd61ce41e283dd07ca2c841f08d2b1b263af448e50ed844e08ac10890e89d7b035c6be46a98e725bac3548ebd21da0ca41b78d2b2712364c3d28743233943b639c838b243a0ef487681bf287653f618293699dce1fb446f962aa1db5bac354962c9ebb1d04a504ee7821e3b461da91be9d7b5bac354962f0d525bacb59962c8d531ce41f6873907b63af41c6838b077a1aa40df91cf04fe0c1435f9341003a48bc0b3866104991aa639c921d077a0f7c1e2838d21da0ae45608be70d523d7275ec73907160ef475e873907be0f6c1e2838d243a0ef47688c8b1622356cb1387f10fca0ed47998ee72d0143b66658aef21da4bfe3f191ad2d4943b61da8f331dce59fa7aec3b51e665874773c0ad1e393b4639c83df07de0f141c5921d077a3b447738f5d21da5a8466550ed8e720fbc97f835321d9) (ReplayFast.packedGroup 6 0xda482257e383860a02bf0c1c304895c6e33f971aafbb0eb4bee57df8c7a4e02beed2012e855f6e3a28766afb3009400f80e6afaf109402c57d587725de2be9d2f10a695f4638e8de0af9f1a6414057cd8e0e1cc2be5c2c90fd55f2631b84ccaf8f02f413e57c587821b14b9a91daaf871af4b9a878caea30f741dc9750af831d0c35457bfaf7e33a41a88cdaaf7f0d5c1a68d2aaf7b07b41f096d6af770b2417357b983da5ede1f091f6a00f0f3480357b5af5e03fc0808f7caf67418cbd8c0f51f955ebe81280fb1f955eb60b68246af571ddc16b839eaf530b64bd3c025002e0302bd2d1ad235248d2bd1c5c10b8a3752b4dc3a32f151e1e2e08786852b0a543ce413985925a6a09ac8af0fb6001e09c800702695e860a185b102e2173c286931b0e9e163c2489280af3f1a0c378579d8a1a4deabcdd74323e2535abcac3b52f295e660e0809104995e5e8f88738af2b239447695fda37e57f2bc9c1a903560912bc8c48d09d6138a900c11724015e3e0e080bd05015e3602280c0ad371dc43a1969aaf170f34bc4c35707d55e1e41c91a9296d530e3a194c2a64f0ff49935785878e0f346ad5783812a05babc0c403080e5b54a57577f870a37eaa61c3d3069a0b242e4958129424b5447380cb049e20a4a6182a4aefb1c0c3a9577b87ba5de61b883f6aeef0f6c1b283f6aeeb197c30b57738d061064244574f8e1e5d3abb8c01301cd5b161f196c4aedf1c0ca9a8752a64f01bc993945aaedb0f840f683652eda1fdc475958129e21cec3649504aedb0d941ec85c92b76061cbb5c0cb02565d9ebb3923aaed30a9c1b4976787265582bb2c5cf02ae4c6a8dfc3b5237d5d8e169956084c30a741305761819648ea3d9c111022a1eca8eec3230f3a077436491dcaeab18ecbaa575f83ee0a92baec25523c25d6e13f9759809e5d5e31a81d8aeab01240ec5753a35a46a4a35839324695d4612a91ef11ca1fc491a574f83620b9aba6d1d523d252daba5c63505011fbe3f78842acdb13f4b365749a14a161494257478fda237c8ea574583620a02ba1c3ad0b3e045c0bd5741878e0faa8f7c3b50b4a1f948d991eea46b0f6491a55ed87a257b2b9fc71b2d055cf638c9682ae7717e439851ef9e6647bc3c154978b4a525ca6454c180ae4fd2172c7e710460b928dfc7e5236646fc17091ba864b04bc2e183252982061ab9cc6310e610d2e1a58cdb06aa34aa1a5c34b069e33a2b9bc3dd07ed480690082e8a3f316948fc47858b4a0ed43c28f32ae6b0a0c13f9733809e503ab98c02700320302b96d0bf2e5a5cbe10f821d1f515cb610d90beae2f10242018530ac37013c026830494e74cac5398d5aa6571d0c3a28de88eff4cb4aa946a98efe20e2255d0031f4a03bc82542698e8652120a6d61b09560674995814d02bf0dbc134414dac36057c3548c31029a0efc695972d17f635ccb8b9552ae5b05343548c310e563614a3497179afa1f8c8d49716a657586c354932aae2f522c6c956f3a58e01f40388482ade30c240298306adb706448e59660adab00a400d80bead930714b64544d87a651343f156c38b920f640c356bb877e1cac2d78792ad5f4cb4a34567fade64b1ab20c1672a5d56ee1ec95baac3712ac1ee814d077e1e84ad35543884a049c913553d8b5a13342c28538aa5f3de40248304a9c71144a14549f8fc646a4a64546d8882121a9e0c6350c620c2a9c4c3cd0b8a0fac8d1947ca65758c4b23414da6560534354815f06de591a995c36d02994abe36480cb055148de28690a58832489a819c1d10615402e3a180d72941401eb51879a9feb06b40d582a69fdf096c0724fdba9e20f642e4949e9bf70aac6fd82a69ef70394aa14f79860a5a640eb4dbf80e24b1a62dc1f105511e1e3a5879c863b1de499543158a1a16b420c853082a75cac03f82a4829b12ac354814d033a057c61882bf1762054c6958269859a5aea0a9c6a902be30c46c895e30fc60ecc3b795a904d235f43d291a91b260f4ca3f85c50fbe362c3cc8315063a0514852414d8f0e0b341db84ab07ba316c15f8f7915362a7c5f28ded03da55849c48b511b7e054c0c6814d06120c1c91d80532c813de61db84ab07ba3de41fb4dbf8e1e5ccc0f695611b7e0cf40ab93c09ef30b3425583dd076e5a0c387830902ba059c092952f1fb5316e3548c5b18d136feab0818d2a21316e16686a918ce0edca5587f111ca12ac1ee819718b62b6418485c928da1c3c078961a95430f44b044787876e12ac1ee83f70f0e02cc6df86e10dca0afc7bd8aa1032e3fbcb78957f076e12ac1ee8f791fea58a48f690072066402a803c75d0eb6401a7fac39305360c240b3824a9fdf5abc07c90209ef32f9cb6196a12bc536fe3c382bf1ef60edc25583dd07ee2a8435481971ef248dc0659717255e3fd4ad495e30d3209b43f688df1b7e0f74153875d0eb63fbc11990069feb0edc25583dd07ee0afc0cb80cb2e2e1aa4ad495e30d321fb446f8ff51b7f0e4cb318299061207140e38167024a092c34186ed085a132438c8dbe9feb55fc1db84ab07ba58a415381f10ea6402cad4826d1fea08cc819c761206548de1db83dd2a860aac154953d07260c2408781210236049491b8a9f29c62f9291bcfdb03de00bca6c8a809fb71c645ec4f79857e12ac1ee97332d5e032c07a82ab05523de411896628f0f))) (q (ReplayFast.packedGroup 6 0x643e1368e4e900f201c0f5511fa1a6447cc86c2e320f95a8eb5194dab21716eca5194dab213169c29859078b0a15dc29859058ae614c2c81c5cb295964062be85e8a48f16ec92351838b5a14c2890d0d323060b7c89055b7877256dac7fc5a9264217a2c7ec3bb0f1946de2d391b6ac470ef40df9622b1f70ea4a198fa9112622748d987bf31f3529c3ae83eab1ef0b341b19426b1eb0eec3d096c6b1e71d048bb58f18cbe111aa12c5db24f65e2a358c6b1284963be1ec94b6b1db0e8cbc458eb8b6e175ac74c3ad02f5639e1eb8fa8a09f168c827560386d2580a953c213254d628e1d398a2aec70da4bb157a38b765e8ab6cc36f2db104ee08e813aa9330f5ca4c58e58732017434c838705053dfe7fa8f7e91c3170447052d587a64b529f4c12b27d13ab62cb8eacb1c70f4c63f4791874e1e42bd5c1732f555c063189700ab070f24ac154bb8b7652ec2eb58e1976a2e64b848ab4b1bf0f341e483c71919623e20281ab311d6376c4a985b31b73ebc22f8fccae3316ccb8c58d9860e4e4c182582fb05e410c1479068b1af0ecc3c058d5876205f2c69c5bb0b7a2b12c51c3b13145634661a953718291e463c8817ca807046ca0158cf8b7616f42db8b4eb03b0354c0e51f1a3e22232c66d4ab1e660e4c8d3529587964a52b47c0d52d1d632ec2e8684b19303d407880f91ee53db608080ff1ed9631e00e8013017d6146c2885d8b18b19b430b58c38b7a1f8c3f291ad1126062407c85d8b1830f6493658b7b16e3e1407d8fd8ac2f130cb0b58bfa4621562c5ec25f0d2d60d6c1a98bb02023e12c23d847085162eec1a905ab1736254c4bcfaf312e3f32c3dd87b1f9a084c7ce58b781e203d47ba58b58b0a15dc29a58b3877e1e4aa51d4a311d5491e92385d8a97752ec44858b1856a30d2c57c5bb29b562b61c58381060d62ae103821d1f3562a61eb926cb13306a4c4c567b877a09fcb3d8282b14f0f3493658a587260b34b1f58a3876a30cac50d21f0495524606081cb2922586a9dcc4652771627e231913aabe705c4af9559b8762566aa79c6bd2d7524eea79822704563ba2499c93b057624cac4ec7c12b75626e1d3817cb12b62548a3845722c162660d6827eb12f11547dc589588ba118c89a583b8b2a164c6b7581fb03e0b0cc1d58938c761b1aa01c51528051f1e3e38132b1230aec5f9588f8cda5532c46d47b18d5622e13690d2b113052cb08588784da09ac80f5885b10a089c1148fccb10b3e9c11591229c7b38f407d8e14b107616437958818cf648bac3fc6310c6a0c1ac3ec5932a6d61ee108822b21f961e6319842cb0ef02d46bb5875a4161e02c39d0a322560c84873587187b60f7490f584780ae611ab16cf7101fe3e92924c3bd2c5924e649682c1127143b61df95390f253ea62dd92489f3343b47d4821304523e627d4d0ed1f3e083c7d4586f8b621312b85c2cf2e1555f62fe957cae170e5c168970ab0db61b47ce82071f1d61b610e8211218161760d4985cb0d70b0415d895c8c1f180430786c6b0d318eca2e5403859e500aa8ac5bd2a2a0612c33c72d060d61969f78533060614c2c31c0150026038ac30c4f51abd617e31c86f2ac3f0ef4b0f56b5ad6a446ab2ec04d2cb961760d58242b0b745548b7845d1f81616631c8426ac2f18e4b0b585787160e04186581bb0360d6c1a88ab2b0ab01dcc29c049012d61469168186b09f16f4a8a8186a35f0f2c8d742f380925a7a175c2f305d56136a958c14b09706340b758498c7a1cbac23c3bd00a20154b115833b04a60cac22c393070a0c32c21c3bd039a18c413f8f45072605a41865841828a156ac1fc635276160f603c807b2c2160ee1608aacb0730ad464b5831b02660c2c1bc5970b2a35d2b28d1e32ca20e7a234c67508d15a4e1b79692b06b03d407c8fc0b0672b3415a8ae2b06360c415c82b516b960c65f782bf16e560be149828d220160b630285f90e5d5c8e0d481af2e4560ae03c807102dd1dae33a876aab1706fcac55829b0520aec1618aaeb0532b8c15c8ab4ae47184c3009722b04f3cf41d491d2b04b0b0415d8ac6b04716f41e598218bb248b40c4581f956a0afc566581d87aa5592c0dcab506a62c12c0cc5970b2a164c6e055178b7a0f2ca8b581786121c0cb3ad6992ce9605643285dab0270b0415d82c316ad60462db8544a46b46a48d6825507c248d2c07c01f002604a2be7c6110bfe1cd2172c11705ca5d0aad8c3b50fca46cc79995b1015a5f3ac06c71d2fb90c9e1cf83270549602e0fa824aafa318fc3984d0f9a1e5f4468d4d0f8e36343ac04c63b03b5601e97b81db0c7613121a5c34b17462e4c1a48bb0aee30054bb85805802a004c0725613a396584c2c7580385b20e7ac00c36707ed5ffe1b781c50122090abfec70b05b15fee164832587a20c92bf6c5c501b25fb2bfcc5af242505fe1d6859f02fd5d8e09e9762afef058c98d5303a60607aaa61c3ad29851e1e1e98786ac4f0f5cb1357f58b9e4c6aba9c3e12ea5343e38c8d0e85d30e8c17443a587460e9460757f387521e0abf8c5130b1d235633488d49ab70f441ec8d5aafdf09441d5881aafdb1b3cbc857eb8c0a4c7abf4c3ab298548761f081ed07b21724ab0921d06793bde1e08ef6aa8f0b241e397412a8e0c8abe3c1c12f8d5b7eb6f96089ef7009c0108f7aafcf0f041cf57e583da) (q (ReplayFast.packedGroup 6 0x64c433b44c3a776136c40780eb114e14b422e8857257614f407d95b90b1616042bc858709863d1c7648e3a8987651421893bb119e08f4102836109861d5430e875b0cde50648c886df1e7514b626d80eb114e203c1a193bb0c9a233c10287770eea389429694210c82100c0d48e3d0c3a3d2a712ce250a5b01842968f009c4b1ddc3ba9421256e389478b52b7a56e114423595b91e354ade320839b071215e42c39439118a14d414199649c7b38f423286769c7b1de42c5839d0b0215e47898f3911aa1d6c79d44db80c24eec10284db08c6117471e527d9e421d6c7924e3da52e656a26dc8cf0eee1dd4a10820500c24eec71e84db115a0d0c2968061040a4eec71e80fb114e4a5c95b84cf05123c1c72e8e33013e659c9848e8b00f249f49a18ef8b2cf3c1c3bc99471e15136ec98820509b54c163bb877528413a3e03e80e69c7b018410292971c7a3a3c0808f349d1f38f49dd9945119e1ddc3ba866301f665a474795b90eb6130c9828ec92fa23912982c7770eea5f447b044c38c821de43ba82f9037e3d8472284c30d8d3a3e9dd8205119e193403081e91c7a65143319967099e0a24cb493090622229c42792bb0a7a4eec747930532653a3e0808e8eb2d3040479d5967b28a198c33287770eea3c943ad8f2128430be4be84e3d840a018494b93bb256e6514267828901f63d2433286631c7a39847928e352612027c9cb8e8c9c7b651410293bb00c24a5ccb388a71e92198c0f192b71e9e38f47339309013e50847485967840a018494b99452776233c11e99670cc63d22cb3d5b900c24a5cca299690cca659acb4d9450cde38947af5967b28a19bc37286df2b723d8a520ca411c31659617b92f6a4ff3b4c3bc839b07220a9473586d924fe658e3328f18a7774eec467543786de4bda9ddc23d1e854b0e32080fb1c7e50dc520c1011e5d233e0f1824b0cf6233a4d1c5e71e55233e0d486352eea4eec4d18a4103c61de43bb99450c2e233c77c803725865a762308f132ae71bb479352c3840a1ddccb18ec71e4a4b0c40783432ae5233eb4e803708ae6594467839707220cf43418a4f13cf1d0c4f348cf9db619644678f6b051e1b847b359658eee658e3a8814b0ea55a7610287771d861964b4e8f0b0ea21d4c29e831132824ca4991957aad3b3b0c32c820507220e5c39d92c306320cf4407885713fa018c3a08f0f087a116c3768efca7775a744d181e30352386431a867b328a382420597751c1a38043bc87770c2e658c71199410cb201bc10287770ea24eec3a959639c020e441cb873b06320cf4cb1868313cd658e70684531c2265863768e26aeeb1de43bb84052ee94cc63bc858b073a16042bc8f0b1df2101446a4847908e4cc2cafc7611e95268e4d18edf328a5a7433d8ee89347078c12581e31c0a657c7708457035218d433d8ec10ef20e6c3bb83910c2e65841538eed051e268acb0c6e11de9268e34189a2b2bf1de43bb81a9080a5a7477486352ee95a760f1969cb2bb22b41a1852cb2b73c5c7808f490cca6512296c4630a5965667a1845d1c2929060f1824b0cf62902cabc39b07220a9c7638f1f06320a3ccaacc890e823232ca8cf271d333c3c22b8e26948306a41cb83910676078c12586352e1a1de43bb99450c2e092c2c08587080a158c1cb839106761a0c5208e9932a2388c79284571e1565464f7831906423a2274cce011d8e115c76149ef93fa1d044f74a418b02161c2028563072e0e4419d89e71482293c3a58ef31db60c5c74c59419c2a3c5c22b8f00ae1b1ddcb8641e3846208ec0f1845102c26504a3a9950b2a73c0422f8f2ab2a30e5c1c8833b0b02161cca7c55b0ea96506ca0823b326d653678b84551e01652e31f872ea4fb1de4ca541e3847e08c411d994d040a49f40758ee91da6078c0b08e9283c71de40359411062e4a5c32281e332763d5aca6d27d01d608ec102877902c265343268e9100d6504498481e7252e3bb47798289328d65361188eceb297199436c59498ebe3b9293ec23f0462081411d88a724fa3d0aca3c6630db165163bc87770352100c3208616b28308fc7a1593b85121b6293ec7790b160e742c08579035249f420288b50c822354c9b48b5b2763b0445a8edeb27710143bc858b0eee0e742c08579035264ec46a86170cca6504ca1c75f1e1565069a2875f1ecd64fe7af93451e0964ee31d863f327619343b08ed8b2772324c9cc7611ec149f693e9939327a64ec9598edeb27b192c3268ec6b27723249598f050dba3c3ac9cc7790eee06a420186410c2e198cc9bcee5326b1d7c7a7527d9e2e3d2432593450cee186cc9a8ec31e0a49f478786eb1df964d6767927d1e8e55dc79559339d9e4adc73359318c3e1874784592fa87213eca1f48418cb2081c3b988411c9d64b6109806f1cbd64ae0338213051a397ac94c4ff018a1b948184ff184da3fc2c93c075009208c404b59258c7a46da72fc64d1cbd4bfe2e483d725061b3c3fb92feb1f70f342cb98fab247164ca1959218d7e1bd2756c5bd1d59647e06b84f1304564761a89740b23700dc3128414ae670be4b995311806e08b43259310b227644c8b547fd8ffa18aac8cc395071e0ceac8bc317137564567e8916b08b645e2c88d91122d5426616e82df2131644e7e8845722a164468a8845322f14aee32c92ba9097129c01e884b26e9) (ReplayFast.packedGroup 6 0x1b9c7244eeb820237c2742c4a1093e0724a238e851dd638bc72287611c7d3bae0e494471d763bacc9c8f549d0b0724a23831b086219bc3ba88a305ee18ec7b0847f252539fe38f831b1db6072473f8bc69d073d942688bc49cff072418d8edb0eea2f342ce8bcf128219bc5db84310ef21ddc2c08391072e161c0d4847f0c6a50bc30b86610cba0cf42ac8b9d0e322f241e988e08e3f0c6c76d81c91cfe38f4b0e871f178e07243ba8bcd260a4a7271ec1c9093e12847418ebb1c511c7e18d8edb1cfe1c7c3bb87750e5e0c6c73f81c907120e5c18481d90092013c6fb80fd1c511c7e0e483890af21dd41cb85870c7618fcb4c8e831d0a14e424f8bc7179a1c7c5c5432b8456386a18dc32b1e3a38f418d8f42a4cf213c07587790eee24f45e186170cd6198c7618f07257e1b3ca2d4f1d9e963a2631f8e889d331ddc335832d0ea50cae195831b08623d0c7a7864b260a3d2c7808f430cde499c74c8f1d1d024a9470a4e998eee16042c38e9911ae3b3a952c66f039215e43ba8587288e0bdc2988f4b04564a4e5e08bbb0e3e2e2278ecf010cde3c72933cf011e8619bc2428f1da4ee4e547a58ecf02d63a0474cc51f04264c4a195c31b08623c741958f431d3212127b5c14d17250cae78e873b063610c433781c90b02161c7a185591d3238541958e910a8608ac5de432b9e020c6c7a18f1d1d32385433781c904561604218873b0b0e156432a92b317862ef4453874b01d64ca45cd832b1d9d3c7618d99491e853bb65e1850117cd3ba619e821525253a6693b875b1e95228e029942c86370c6c31a866f039215e42c38e991d1214c47808f4b11463a04a17875d1dc9228e32a80630a3e4ef4422884f114610f47488ee90e822f72774c211044e3b3c9338ee49d33161c31a831b086207243bc839b0eee0e242c0839103523a6432e87530ea2235c30b954b0dc61bb419782a707ee3b3c10889329d331bb47b54e8983921ddc3ba94472c3a1cba743c2111db920361478b748637658431a843103921de41cd87770b020e442c3804908fa1b8c179809700e6649c15787c90cba0c6a337c451101a3a1c74492450cde3a343768e989d1b3a3422d84571df93a3670884531c1119be40684511d1249143378e871c1a5a7477c4e899d0e203433784511d1250e47468edb8392162c2bc84c71d761312744ce891d0e072402981252ead3a4e74a8f169d133a1c0e485790b0e3a24bac8e93286a14d47438451039218d4342865b0cba1984406866f0b020e441cb858705f20cf42ac8e951e4a655c7704e959c2a116c7954e939d0e07247448ebb101a19bc2c58579098a3a3637699509d1307242c585791d124fbc26386e909993a261cd83891e393a1e743880d0cde656478c4e87901a19bc70a845d1e2d32269528e1108ba3c4a406c66f03920124406975729823224ca68f189913072440694c100925d5c3378c89329a3c0a644c4551e8520361c892df00e21604039819500ea008c337877907361ddc1cb81a9101a39847638e8d19123c6431a8617054a197414683451e4a0c8464280d715c1322696f80730cde3a3403a8ec700e239840e4858107220e5c7438195068e085c18b833b105b2acc06b8b9e901b4b7c16d839100e201cc03a81c907360e5c6448e87068e0cec76782171d22226c18b880d105a0a941ae82bb16e13a1e33784510af2161cca68ee5287249dcade4c89a5be0e44038858100e601d433781c90736161c15293091d26197432d831b8ac605b41c88397068a16040ca831b1d0e3a547448e4d051a13741078b7886370c6c72a8e591dd239ca18dceed1d823b6c76b854306360a4c6444eeda75e3bb47b38ee9841e150c9f44e9387220e6c1528e6b1da60a340b68e931da60e441cb95a31dd14c2696f80230ef21ddc0d486170c6a3d0a96fc4510392614a961c1a3264d38967808f1708a63caa337c4510cde38940f192df1e06078c96152df9c4a3c0496f875b32924c147a552df8b0210140d485790ef2162c1ce8641256f23547a74f218ebe1d6c76f93051e113bce3ad8f649c4b0c0c23184510cdf38540e498548987084c98343039e86078e0d486352ee907260e48303098608cc78c822f1dc2078c33795d70eee1dd43b097d11e4119be0e483030cde03ec71a804f01ea4bd473041c98cde130c117823303521d6431f81c30392389407d80f51c7e4bd47354e2581f603d47128e3d8ec23b92712ce4525ea39c2702ce45269a39c2467d95f1dc91f2e95a86f28eb31de43bb8405318919be18184c3045e08cc0f187790eee06a470c8e051c1a101433686170c7e1d8470f430383c60c0c70a43398cce1de426986d9054237d2181c4c304663d0c2618303328a19acc9a84c306066514335822f32923bca181c45d0c96130c11782050cde0c0c76f8eef067207140df92b3006e22a49088eb3093203ec07a8e2f25be3962181c30308ba018c98843398eee1dd4be843038cde3c2422e864b00c6081418183392af50c0e42c88570f9622b404580fb119200cc7198f051cfa0c0c76443398a7a130c22e88cf1d16650c3bb866b06721d62467c53d0eee228c2968f0a8cdf130c117866f0ec23b7a337c20508ba018ccae95908c3b1ddc296c66b0ea1130e2618ece89b71ddcb5244c383c6385446793052776136c07588a70a5a117410284c30c9a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4343861b00b607243b680371d66127425280f5099e255c36887a91dda16e4270850928a9133e0e4866f1e5600c49a288a9242200dc759832b01ea129424e88a707f6191c343861b00b6133c1cd839117721b243679233054e2dd2267c7750a0219542e284e1099e1eec5f288970bb119563b6894317a61ea42dd85d90a124f62267c5c509c221a43dd91b3112e535c2ec8f6a8657016c78b431ba72a49dc93e403180b600c478d86eb1e4d00c60e481e300623d5475d8e3f01f6073c70c4031880a1de43bb81a90062199430b863b0dca3d8a018c1a900620c6c3ac863b246611cc195431b8392084c1158e01039f11ccc2a4031899e073c0e480311ebe3aecc348e4301f63872018c66f268a22a49088f470cde0724a77831b00623b8a267c05b03523c1431d8f212661073e202866f0ef2162c1ce85810af206a40e7993f268a18ec3ac88d5116a3d9c9828ef2839f3d2420287770352073c33494df1e8d073e45380eb099e10140e4839b0eee0e242c083910b0e06a4a0d866d0a76020c3ac94df039e113c1418f7f02a21572267c1c907360e241c882a70caa1bac1418ed51d520a3c2678e1a8cab19bc0e48edd051e133c5ba84731c4d0c6e3bc87753125016e78e871f0392016c18d86e101f239dc9f18e871dba389c107816d1de90c6e02d871f063610c40e4865501f239ac9f18ed30422386423f82f28cab016c07f871f0caa03e4034822b045237d472c939524ee39cc3ad8e708cab1c7c18d843103924f8c32a804f10a608ac3a48e0090a7084c38f474980e2574232ac2131c5901a673582131ca9016e0e4806900b63d7c75d80ff1c85016e034805b0202387202dc05b093e1a64034831b1db61bcc337877907361ddc1c481a90c6a517c21c84d31cde0a0c21bc049259901a618d8edb00b610c403484d10e3e19bc0e487790eee15e43ba8587035210dc75d863b0d8e17ac32a94df146e294c24184a1045238bc45192770a7238f4722851f14d1195602d81c91d7617ac38f8655094208a411582131c5e37c471692770cd639143ad8e468cab134418d8edb086219bc23f8d968bd703fc71f443786363b6c02d86f300d31344328866f03921de43bb81a90c6a195430b87c914f6294c24f84a100d21d240ff82890bd610dc29e87410c3a46422f5c49f0392006c0ec866f0eee1dd44288853242222f436985eb127a3d84a23872f279a38f249ec77514ee19bc9de87191c7a0494534474987360e4476a82a7051e269a32ac4d10cc218d4337877907361ddc1c881a90cf210e424f84a100d23b54153828f193d01a60e48e4880b724f4781805b1e0a1b9c787405b86363bf43a48f0709a21d247838651063601a449e8f030c6a3bf476d866f03921de43bb81a90872195425188c11c66215c04f92bf08763b0c02d806d0cc258cc745814301c91d2603481c927c63b0c38f8211041e1d2232ac93d1e0618d418d8edb0cde07243bc8777035210e432a86450cb619847838ec30d0e4cd232ac7790eee1dd430b87c914ee1a6c78786e11e0e19443698289051e558c76144399b2e294c94e4069927a3c0c18d8efd0cde39742698069128e214a034c0690eee10ec21c86450caa14f43a88f0a928f22f49bb8f070dc23c3a49ec71f039208a411582131dbe3824761807526663a123a4cedf02da382238fc31b1db619bc0e4871f1dfa1d2473e9447128e3c0c3259931127a38cc33b88a7109e2edc98b8e5c976f01a426992ce927b02b44a381c90e3e1d2473e8053063619bc49e826304de53bc782493d87360e247878bb7127a2d7c36e8282976f10c423f474986361c7c77e81c90e923c1475d80ff1c6524f673f8efc8e93043c18d871f1db619bc0e487790eee1dd40d48699128e3c0c325861b0cee229c741893d17822edc34f8b5f0de63c2493392b51e161d247614f098cde07242bc87750b0e18fc0e6853925263c22742cf211e151d2642780eb07fa068c99492bb0e921d2c3d48be90d362f3a741c431063611fc4a3c71f063619bc0e481a90c6a251c77e87790eee24f430b865b1cff3c1c2688bb8928f3bf43bc87770cf23c3c30b86e11e0e13444a3471f86363b6c33781c90ef21ddc0d48e7f1d0618d49528e830c6a1c7c087831b0cde07240d48e852c3a1ddc3ba872e9d0b043c3bc87770af2161c29c8f391e7e147c4a4929c9d0739fc38f8041021e0c6c76d866f039215e42c38e830c7e14e4742864b1eae59a479c4f57a51e47fcac84e859e5e3d6424f851f178d3a0e73f86250e3e010418d866f0eee1dd4742864b0cee4c4c454851b0a3e48449478e829d0b39fc31286990e3e010418d8edb086219bc0e4877907361ddc1c48f2f093e2edc4a084130906211442480491166075c13193551eae4ad4141927f282a3b4a73fc71f063619bc3bb87751cfe3cc431d8e851e5e192c989851b0a3e3a0e3978f389cff3a2438f810f2c3a0c6c218866f039239fc338847f1776147c7a54e7f8e3e043cb0e831b1db619bc0e48e7f25be147c5dd89491e8e07243bc877703523aec31d929d1c7d39fe0e484a1178e147c7b08e830db63d6238fc1c90af2161c38f94470a6239fa96fc1c91ec23aec72252a5893e2edc4a0929d8cf2185a79fc77517761c645e04e7f9cfe3c7618d8f2a9d0b1b9c79f4e7f83921c7c73f849f09423a147a38e499d76) (q (ReplayFast.packedGroup 6 0x1dec2ff86110806228c0a6979b10861cc454088dd0a6e1ef4773476d8e324502284c4fb0a111b46368849c88732a0421c8a5e8da31b443b648ab879a0faa368c5eb0da20ed4a46885391ba1ef407f8f328da3006c01484e70a1203042018a57016a1b4480a8e310bc2214a3b6c4e708061db43bd85ff005a008c00d861100522294540843914b61b4445180c1016a053438d873120252296bcd88a28a1316a428448a3829a275a429c403202a38cc42948698bc2214e2f291ca8edb139c201876d0f96224c3f291b30e3e1d6479991bb2b6a02b434c84c90e32295a3b6c4e70806101424085b50eda205e2dc85b714dd1f2e2d285d68edb0584aa54759876a1f948d996b71e651d2627884f514a51c7e3f291b32bf63b4232ac5cf3081127624e8a430caa13c451b4655893a290c2ed83b50806224c3f291b31da246ec087870f0a6e1952368c4a1093e5a42337c7e523663b4428f91ba8bd7100c20485a70bd64da4299449d8cde28c42d485090bce16a42848f511ea61272337c3b51d9a1fb446f91bb0e1e17ac32ad48d147517ae20184093211142620384032a76131c34c84cf815a5a42252c4031e1a3c3c24ec5df239510e62038403081216b429896cb098e1c3c34c80ad0f09105e28f841686530ca49c7443780be00d4aba43438a1a58aca5643039f9a087c7c742878e5663da116c533297e14d20e4c21f0391078e10d911883ab188410f94188393086c891408b80861052031c26d04364a4202dc669117d00ce02b80312b825552018c05b1e56072401893ef03c607240ea94471d0200c4a6082f91dca6514322866f248a11e423b846b1c2a3d0c78b8033045a018c0458343115a19dc30d8f470dd63d4a0eac1c900624fbc0ea8641114615e42c38535287e078e25c84b70605075601881c927de0e6c1c481d5287e12e4ad041d5839200c4a608389072e509a02dc05b006265140f1866b0cd210dc0ea41e380b664dc1434069876a474cada405b80d207540188641039215e42c3927700b501a6018943f00d207240f193ee8637084c1148ec0850f0754018828708f63d0a143c069006207249f7924503c71afc7a341d5820238520e7c0fd1c7d01a62738031328a1a6408081cf00d20c6c70681c900624fbc34c839b07120a0c33784030c82651408081cf00d2386430d81d5013e191421881e31c0210e4109992d0cc60a2471188a5272e37e20f1c1cf00621a64273864108061de43bb87ca83ab386427387790eee37d4c9587cb1c0101a60e781c900624fbc34c839b07120a0cca2866f050e075433381e300d2398478c8ec70c3664aa034c1d5039200c49f7869907360e2414181e3328a199c0e786450cde12742698e6b00d2186c33b88a701d664ca24ec031328a0754331866703924fbc34c839b07120a0c0f1816107220e6c1528397068a127407c8e551c9a0c84739449d990a0ae45cf41d58d32073c0ea41e3839200c4a60805708060e5c2c381a903c50a1e0e4803108de61520f1c071013e4b1c92982872cba04320e7c1c900620404ca2864500ae19bc2c08391072e078c32d865d0cc210e423d9439012e0bcc039931b032a0d1424e81cf09a61344737449d9b3e36946989709165110e67068e1d1c021a1c268828f266e4afa21bc58107220e5c2c381610676653a18dc6650de50c0e1cd83890505016e45185348063016c080803080b700c42738edb00b619bc3bc839b0eee0e240d483030c6a078c77c8e0d28be0c6c78d8283093e127478f8439086e133a24ec6e11e4d0c6e02d81e30dce3c9a181c05b06063834018805b1df23c6418d8f1b0092139c76d866f0392127471a84a51d8e4a9c9668e60894b016c0188f190636139c25286f2899f135473044a580b6072401893e301f2398224ec61f109603c424e8f1f27c6398218dc05b1df200c433781c91d7638d49449211115203c4730849d27c63c7c9a2822906363b8224ecec7327a133a181c303094a1272267c2132631129674484050ef2162c1ce85810af206a47a38f4b0c761d6c95b449d860600c40e48f551d7617aa181c3031c2a3d0c78081a9093a1d6431f8031039212947b293e301f239c2252c1a9093a1d6431f85870af214c4018849f09ce3b6c03b84a50a3e059c74044a5839219b45e3844f094a08a477244a5839216042c3920f2b5d1276018869909ce19bc3798ecf04261934332861b0ef219dc4549211251e0004c9d8e5e865709bc35243038d321b2401881d589ce1bca0e7c1cf1e3d00c60188f2b00b6075478c805b2ae50bde7708391072e19743308f251dd23b1a0eac303006300c47958f490dca3d4a0e7c0490d9219bc0e4839b0b020e44c93969f012e3b1c73082af00e60a5c64f819501ae2b92018cf2b03920cac0e78f011e560cac018849d1c2a19bc30d884b080a1a640e483970b0e06a401b822b268a22a49088eb309320754027973301ea0bdc738807d013e4c5c70293d085ef19bc01b8eb309324ef474093171ccd075633781c907360e2414181d51c8a4ef471482f728dd127624e866f0ce224ec9a288ab102e22a49088f2b0656191c01886c90c3607242bc87750b0e1044c8d9313094a37dca2385310d322f6c5dd869f0de2140416283e70f491276338893b093a3852252c289051e506c700449d8cde4d1445388b9115248441fd8f2b0c8e) (ReplayFast.packedGroup 6 0x3ac44d8161215906de8868453222d018e0db89730bd6018c11f90dd047610d403781b712e6018c4008205080645448c9990f0ff603ac94b86e3232d10d60db85eb12e6018c11c9106836f1bb4031c801047625cc10285eb080606dc21a914720ca461431284390dca461c328868709ba0a4c9bb866f177622ec87e840f248608d4118912300c6435221cd18d086b06dc400823b0806115482a9149086a100c11d845512e617ac32581b720aa20048a4861b0872433c350877321de08d488687ff251a1ed23b9c973040a17ac20187731012490c948803f0f6b059c84146a18476115420185eb12e606dc82a8801229210e413690ce8873192c102823121de1dcc4058435917a4ddc21c914a86bb17342c741b7804617ac400823b12e60814201802906ba126427f80e501ce0a2421a84552292186c21c86f122961a8411a8231221a433c1369355116e1ed440c81b706ae0b12350d14b0d0e186c3258289040a43bc03781e71012065c45886a10ef61e9221cc6e522a110d6014802301ce08ec21a86510cb2461c15090fc886b2004014802306ba039c07284350dca463221ac403228e4614312828907ca126400d84510bd608ec4b98205230e2eec21a8439324e43f48fb81e7101222c497a9375204d10e68c2862521aa255c21c8e4e9777461434382050cde1b4c87e88bb046222c44ab93548cdf1944337435d86ba114420184052b2e20bc28148cd804600a499f482ba05e150c7f548018dd21bac8c68403047611548a8435d880a100cca68f428477101420191350bd625cc11d90f10472458422f9155046243443168043046a444c102801b00520d74a20888f00c640641318bba86bb10142f58403226a25cc11d90f1046a444c11890d10472458440087d90ffe22cc22f91550c5a010c8b586e50dd605840b3916522c642ac842826d26aa0b74082840d023108ee20285eb047605b4889423b847625cc2f58347080a43440ee8403226a0814122835d058245ac72786e102c21fec8b290ab01d6194ca08435d82c2059c8559085062e233416e882b06b92eee06184bd22c508ee20289730bd608fc8b0864d0476444c10286070c2205840b390ab210a4c1c29e875f0ea245a2543c20f21e5271e3739910934f101420191fb21a525ce00d802326e217aa4abd0d504da46124a3c26b2051235646a913b08aa45ba46ac45908a6451a434d17308a6452a2f5c403080a21a4c4a88d50bd5148e9c2852291ab1bb4c8948698bd62354376886891ab100c2029912914b2a1c38e89dc90d310142019896905f101c204882e8bd7101420185eb1f5e3ee42298fc08bd7101420185eb08b6118489a45eb880a100c89d845722a914262de83d130a106e62f581b9080a100c284886912ae395a284c40508063894273850890d310142038403081221a4c88882f8bc6177c2c7466f80de0a3c4179296887358849aa41b98bd606e427b88b48373251c33788d5037210e40568f330fda237c2d28bba909b118c75f4439914a19bc46a85eb0c1a181c2ff84050c2210e442687ed11be56d44468699094e595480b845708aa0a047b9823f203921363378739087106e610284030bb6224c3f291b3134e3b4479991bb2b6a00e405686290d32132420b884d0f6a06e4869871b138e06fc1378972928f19bc201913b080a100c89a88d50cde17ac22c845b040a101420199111f5e451c11c90ef00de196437086e722964524268828f11c64a5a46ac66f0bd6114430385ff080a100c46a913b226a1164342914691ab114430385ff080a2354229845f0d0a458246ac4510c0e17fc202915508aa1a148b7466f91aa251c5408bc70cde297a5e3c9470b4a5e5c5ddc843114529a616d88a294af47c4aa94a5386c662224a3c4e711aa294c4a388930fca3ccc05691b32b6a1a64768810f080646ec387953d2bc625fc2f584510c0e17fc011801b14ae025c4a480890d0a19d47e64a57ab6a1a642d296e310862732529c5eb08a2140a51dc1a5034e206a46ac4e7076a22942ed96eb112517ae25285eb093a229454046d18a3a20c224ec6d1093a178c2f29178893b235424e49a381ae56ea4abc5e71ea114264d18f52893b006c014849d0a1203042f586d114ae02d42808e37204a38e42f091ca91ab18443bd85eb0bfe1cbc36887192336179c8ba45eb8bd6129445a466f8806102491393690ed9129636885a511aa1294337849d0806224c3f291b31e6656d4056869909fa1322252c4a512ae224c4d3c7e523663ccc25395b492af1b444a3c5a511ab176438fc5b50b7a16dc2dc840508122352337c6d10bb6129420188930cde1c7a4a1c0b528ed1db62d69716894b1b4425288b50eda3ccc45cc7e51126176a3b6c0ad11721b4424e877b0bfe101c3088403016a250c52992850e5e1db453449438da2129445a88b9015a02d420183b50b4a16e42ec8893236656d4a46869909921c7e38f8a56917322e436884a5116a169420284091e661f9444985d90b6a16f42db85b911ab243cc208a6e917302b445c86eb016a127427e86d1094a22d446a877b080616cc2ed871f112523562038403099a235408794d91da2295c3f688df23761c3cb8b48d591aa24f6c0a88dc91ab0ed4201840923765234387853914ad22e62019150894b22e42f385e3094922e620191451dfa3bec43448b58b4a))) (q (ReplayFast.packedGroup 6 0x240c1e583c9078e24a44dc89fd02e2095455291c2920728ac1d3817d07d602b41ad96e312b514fe53295531325142627385d889bf166427386c9318216ec3b881db094a166427386c9314e49b42ec8a0712060f4c448889313ca46a490d87951416123427184df103e032c29f96c51431076e05c84a50dca1b7c2cc84e70d92076c28485bb24da17641ba83d3112657d44f4450983b6181c30889a712521d4c28449a7876e0f7cad3450983b627f420284090a122a7c095812f29ee2a5c2b9856283b70edc4d340b9894a1b9436f80b90d92129427381db1217065c48541db8b32139c36481db145616ec93685d907b2224448191a9110e1e5450c873b0b9e29da0edc6c9094a139c37286df0b32629c05cca9f14ca17fc00d802913e6031c0ed8993017240dc6cfc26d1fed2f1e2dd8794944b174428144a5894a20bc37289d6894b12943648a2497773ed45dd8fbe944b2a7c2cc81b924da28941ec8197122d229630f8043043e505a252c4e7105e06e42524819903222925ddc4551fa527be4f787430e8a2a5a552c03104fd2a7e0dc8aaa944b2894c538aaa950300c41cd838904fd242e2cc85bb24da17641ba83d9112657d44854a77880a10242ac49b5837226d2537c45d1f5929a693d83ea94b754b44c64a438b72175a50fd5f5112527ce1e0823b0d7a5fe4be749d79dee5e024d8c4e90bb126260dc8a7683c7087c0f149578ba62546a4a889292475c4419d49178372248a466c03127ed22d61f195e09147167c38e91c884770f0435e878c83bf0f04a52402d805a008c00d802903be287c1d388a30476296c45a8ecc8477228c0ef8a1f074e08ec4668407080652bc0568177116b1f94552883b2f1520be2d8882e8edb5d0c43d852483ff1ceca1141df93120ee445a8a690bfe1014016801b0806077c094816b06e2018c52f81d914861db424284810dd24b420efc989116a245c4d88a6913ae2334303802303fe27cc917837114be25444ab81df20f507fe4eb88cd0c0e17fc011801b06ca25440ec81ff12ae297c83d820720ed297e2ff86110e621cd451bc5af14271e8435e94f6931322d448b83711311255e20184090e1e1c6c38e8a9f12ae2a024c4c98913620ac44a848b5916a2a7c1dd8a6914261e8435e878d29ee16bcbe74a139312245c4d88251116a2a7c1dd8a6913ae0eb43d098f507ee297c55283c507b6554c3b897cb13e5245e11d891707ba0eec509977912a1284e1dd891714d2275c46685ff003600a410281d931ea5cdc52f88371312031c0d980b902d23f7a4e6c7a11111271e8de955e92670f3449949a786be4f724bcc1d70615202e1db880a92e70efc18449578b5e14e2499c3a32f0e5e2a48bc7a104750c96164834d0e8a0c92483c74306a6077c87548eda18a08447c948d58a8642e2466c10f0bfe184420188a3029a045c54085370e6222ee2018409116f16bc299489b9f0e50ea434d1d102f5206638c871b1399204e8a284a72049202e166835f06111e26166835f0dff0f6c19d4615837e0c2a2e6ca31017225ba252c4f114ed12761eb94ba87f30f347d4435daf22486c3f142bd912646cca6b41b789ea1762076c0db143e018c2528a250b5e284c2d88a070036100c01480c109ea02d42ed9031201e224c3c487e5205a147c82740db893a140400d8407080600a406d85a9098a573426340db893a036c0cd8501003600a40608a07016a406c2758a0a81b7127420284030a0212042e6868301da202c06d85ab0bca06e44aa835b02da44b206dc49d079a17343418405081206e41d380db14ee25542e2835b07d620e48d494db296e1cec40c8a9481b70e9c24e8501079a101420184810b9a1a0c30385ff0046006c01494b90f3e0d740eb85e90b6a172c41780c7036e1b6c30a88cd207e0aa4100831107c20aac1278393070a1e3cbe781672a5e0d1c1f582bd1072036c8d494b7122d0af6497959b1281036e16d81a1074e0f343b883f9080654bc7f0834707d620e48d691a90fbe061c0c494db020e1bfc0328813057a004406d89788c2b127420284030a02185424041b78f3e127420284030a0212042ff861124261e2c0b383bf036e1cd2417c4070806542a405c95b03722aaca5c82bd132503b624e84050806140424085cd0d06008c014880b0b561e7c1ae85e901da16d42e583a7105e29ec494895b137203741ad816d20a120be1e683e7105e23b43df83eb06b624ca417d4b70f3626ac3678a6e9017173424e86830372255415b89b48f6b08fc0ec435d8b561dd4203840906b918560b381b68b9b1ed424ec0630b9a1854405882f0eea1274524480b82e2392a30ac0630b9a18542f38e750c2a179c73b882e8c2b178c30a802d0046006c01480e723fa0394b6d877510011736031880b093a2924a5c879f0bd21734483896f146e008c01480e52daa035c0598fdc9033172c2ac480b8b5620060dc8a4886bb05c41ae47ffa3d23cf23dac4050806140423f4773843e081c87e46a18b96156a2f5c1b9144913761ee92a2847706e454f41b7880610249e140638bd610142018973040a08ec03188d5047206dc87799112276235437086e710d2452426886870cdd10e62d584358b9617a20dbc23b08a6018c0db91710806235420289c6836f08ec03185eb12e6100c46a823908a643cc12081b7047e269c102990f0ff6) (q (ReplayFast.packedGroup 6 0x1867a980610dc21bb445586e726764fb4197c39b07220a9c018838904fe212c7a4832f1e56118470a432f917624bc136832f101a3b5245dcb5f065e24ba455c03107360e241c882410dce0a9c13f8f49117600c48698ecb11563cc245dc031020238046fe8e1b11570a3c136895d0cfe5dd2425cefd105f0404704432f840e087470040619ea61b847a9832f00c22064120839b07220a9c00d87790eee1bb433d867f1d2a185c5258a3313421b3c7a448198b0e16042ac803107360e241c886e10dce0a9c13f8ecf103220bc425828f16ea2de42198b7c909700c475a826d1ebd20be018882e903300c440c882f840e3aaa40ccb6316be10cc5b3406180620e6c1c483911d4e3b1c03086e10dce0a9c78f827f1e360a3c136820716ad01860188ea7040a0904706803500c21b9c78d862704da4a443fd80eb252e1b8478f432f8b02161cb868819065e156a40cc777102f19743a8480181ae32123bfcb8506a22e1a3a4c5f90ea117361e583a70b32630c0be44df8a1a14c2204c01b050609fc04f9238880f006c1f08255059a470cb45817531ca586c017983d2ebd10161c983850609100e02b93ef280e4fd20dcc01b2e0d05960b281b92036127c80741b98946129c89d4165a2e240a4250914881db52648d5928281b70e8ca12402d86c6503200dc0db005a006c0ce40b982c2157a016c4df01da06e41d38599080e224444e91a90f7e00b455585cd0c0e62bcbc583e302860d1c39d942313b900b60768599005a101c44987e52342043c45d402d83321014201802d0b3203b4a1988930fca22448d4881702e206e405c97430812274454a952b05760b0c3ba89831356252cb7496ce8173205c07680b902ca54ac15d82c312fe26a4bdc8948881306642028403005a16640769433112246a440b8192880700b42cc8a97005a100c906934a880b10142048654880703b41d3840302f91c7e3df8611874e6472306c3e30286120e1b1942283271d04a6d40ed803628ac05c84830eea036c01685990b7618342ec819d1122224c0b891a90fca54b44b480ed239606440c98a0b293248a44cf460d8036139c27a882f140d17ae38c859d11c1120e00d85ea880f1c7c2eb4403815a101c2018a9f295e120a303c599286649ec1bfc3a7115500a61ed837e80470f748fb401b8036181c0cb8917153e26d4b1387f711d652644c4401b803602e4011802912164b6a303c01b00521af4c7a87a10476297c1dc836d29224fcc1fb45ff8b7606da2e6caab28f627da1bfc35f2845030e106820b044a4422031c3f50499006e0cd802d0b32006c0cd802d032e23dca93890e8037065c00d84e7033600b41bf801b09ce066c01685bd0bb2224c3f28891235a018cb1380c307ba46b4add80cb0172181c01197a505520e4c100836728d50dfe4c989290b7a548a0edd0bf0436087c10390e882cb2a3453e947f13d5030ea89895e80c7059403183df033600b400d84e70185018e011860700c605941ed922f03360dc400d87a113ae5b9c281416586e2006c273819b005a065c0b283f70776030a0b2c01b09ce066c01687a10187245c2de80c2818f1dc41ec837e818716640dc952114b5018e00d80630dda008c1b883dd017200a4061406386e20f7405c80230052018c061d737070a065cab340638f42030c04a806281871014201848500c7018c400401b833600b438f952b003663d40dc898c8037066c016816503b6006a01dc77f2b75006e0b286070bfe255434284030c1a006c89f840522b225540b286070c2200ec12083651f8a1d4c22b8a4f13ce464201dc4030c1a006c89f840522b225540b2803b0472030a01dc60d0036446c201913f018e434c3168205017245ec202915921ea01bc2e6828f252e2024921803b203e4c3c82f82a92b25173612180c78c1a006c2029159080644fc4aa816528be030e7e284570185006e4aa81650dce018c00d8029018e173481240c3946225bc00d802901864bb2306c69902ca02e437a87a100c6240a252c5bb2a5505964aa81650f42006c3a485ff0d06075c869801b0052031caac902482cb006c01480c70e9211444d389550d06517c86981650c1a17fc36384a51095059630385ff080a1844201816506ce0db40b587530e6214dc2af881913de4602425c0b90806446c801911d2216189c42544a58c1a17fc3639171043612924d3c405080612024adcfcb041643ea3a4c19b0e9200b24aac0b90c1a17fc37b86f30f421b1a4a0c3d70d9e0364a49492f80623aaa485c19701c9240e518896f0d3e29223dbc7b70f05204e018988a8a7f0e6c5524509b156434a274c21d040e087c7cf44e3806209f205cc0b909bf036c01644a59282255434f892e81731b2405c84df0b32629c36484a50172137c2718599140e16ec93685d906ea287a271c4df01721294364890a89bf12943a441db89ea13dc51840b9817228ac0ed87a1153d120e05a8a648173137c05c81db0dc210142018483058602544ad44df80c6293a0edc4a514ca076c2748a7a83b7076c2528a650b2a02e436485d91122224c90d886114f6123427184df0df21a6407886b489bf1b242528a6514f612340ed85950bb2224490d84e30172100c36d917d10265ec4014978c8173137c05c81db8b7229ea05cc4a509be076c51580b90dbe16642848893113a1f943df853f077a) (ReplayFast.packedGroup 6 0x5262000c06101fa000411a87770b02161c46b9936846b48cc030c0fd0ce200047a980310636136c124853900c23b3c77282351c2a00c41cd858b071216042bc83970b0e118c7558f4b1e0218f49c986eb118a0c147408f47050a38ec16e827116b108d6018867104923854018839707121c3c183831b08ba3aac78b8035065e18ac11a87fb26fa03ac9ab8e908a7303f4000803109b61dd47a98389072e64dc467853927260c149784539806238547558ecf1e02193429c81011e8e1bac795462786925d02310c64d260d136e00080fd02c20e441cb833b326e11362c0858709b6653a19cc73325e214ca197cee505be3d2a11ac39707220cf47728ecf1e9e0824ab740fd9e8603f411a42f780366174b8d42359ea6000411a867f0eea1ddc17b9739046a18cc31786e10dda0ce4919832e867300c41cd838904fe65042c385790a6200c47a38eab0eea09b46028b5f1b4e086c777423580361de43bb823485ef006c3bc877707120e5cc3f8235846a5dd430b86610cba1bb4749867b10320bdc70642358c12632a07ecf43000216041c883970b0e05840b38235008a4eb419d970d0aba11340188e811d563c5c7488ecf1e9e03f4461423580620e5c0008389060a3d4c1cd858b0af2161c13e86e705f608d419c93b50a66189c3188621180a302c2068f008c4300c431046278b0e15e4299877500620e5c1c483050eee1cdc37686270c43188474f8eb705c239e2313cc0512c25dd47124621a5420b7c1718e7a867315e42c3858b07360e24018827d072e00041828f530eea0bec11a93b51896301c299979b188908d637684ca83ab36c467b979b1b51073e33082392df103f610d82071d8100060008f5307ea179c3ab40619c2a119479540438b4a1e42000c16d008605ac0308f53006208d431380fd0002434c7578eb11bfa3a9c232861b045650645af86f3114e091c4278bb70c923942000c0311482322410f862118822d7c12381cf1152229c921884f111e000401a8e111c1a4c7496783391c39073e10f81cf1e26192ca2c41cf843e0754a2c873f1d323c9207ec62702d61de43ba863926921b1c36e80fd1e5e073c70c40fd803603f401887771912087c4b58c4116be30e4aa682470c8a07c4a2c8bf111521b3c92194411c8503f601880fc8c4f00c431393490df603f68698dfd01fa38aa37dc26b1dd638e2313c62702021bea324c7790cce104615086d8846b010c0308f53046a104432486fb806237f41368e1a8c933d4c0308043046a1044080862790263cc2208cf2b046a1044a2b86f288232904018816b082237f410f92331bea00c41cd8391048e0a94ad28e00882300c4232822b16be48cc12342fb80620bec4558eb085f709b41358e40846b05ac01887790eee1dd431c93490d8e1b74c478247148208d470880fb1c7108d61cd8391054e0bec109823485f700c47008e9d1dae4ee47164235806208d417d8dfd01f638aa17dc26b1dd508d65af8b5708ca0a3c70e416b80620e6c1c4827d269214fa021c0611e8605ac7a980310ef21dd411a90d31dfa010c316821f0dba3cd432382fb32a64d1445288a90932484492186c7011606ec31b851b1b4e3ce217dc03121a6087c77e804304c6223c92188a932a64d1211ac16d1ea605ac11a845f02020bec36e8e1c85f700c46fe821f0086187c3bc87750c8e4d1445288a909324844921808b1c9e06ec13186c70c6e1c7470f423582da20ba0b5c06100620e6c2c583890af21dd413f84c502d63bf47518f031e0a0684313826d043e104461f8c41186e25b45af869b094638cc11a82471c123a6401a8f0b111e192439e9570846b08d417d4411b2a63c0a17dd30f1d8664ac72e416b8af2162c2628061006205ac17d864308223cac00d86fb00621de43bb849f08be14e451686f31d6e185c331875b1d711bee00d803107360e2413f87790eee3abc797826d093e30dc4b884530de6658c30b4411803615e42c584c500620e6c1c4827f0ef21ddc322861708223abc797826d093e25c2208c1ab0c9a654c765849f14590bee030816b0af2162c262803107360e2413f841105f6192432699530df6127c61b826d1d723a6474e46fb9e763a64765441180c23d0a17dc5790b161314018839b071209fcca98625006214e4869849f186e0afc01887750cee505c4548041242239e420882fb0a361cca29cc625008609b4aad416b80621dd47988eb11eaa010c316821f08be05ac29c92b311524844921808b0376146c16d87328a73192432691911d323b520b5c01b1eaa00c43bc87770c863d840b586450c9a185c0d58ed482d700c4758862d00864acc45492112486022c38e81ba80c3006c7a980310ef20e6c2c58777071215e403081ab0cc208dc30b86e7261a18cc37086ed04fe1314406816b1e023d1c0188eab04da2d7c61b821d093e129c708930f1c7105ae2bc858b098a14e477e8f050df64c3c0b584a31c651bee74692331df114e600d85790b1613143bb87790356185c30c8e990a723cc479c8f3b0df63cd401890d303420fec343864f0f5222bc3fd9375321e38e410e930f1c2114e622984610a72386c4688f1a8a73127c70a816b806215e42c3816b261e14e4425826d115709bc715484b80620e5c1c4830d0eea3114625929f180d203603082371ea60e6c37083910556558c03a86ed3069)))) (q (q (ReplayFast.packedGroup 6 0x46a4a3e896287e709ac1c48775035e06a41b683f1860a0494b91426b835a06bc13583bb124509ae13581ad004206bc1f88a4484d727a413583b713161804309873114320edc4b081a907e65a2489890e3021e4262135c26b13d129161cf89f32b3109ae1f9826b13e606a41378d9e93e7006401380be93d306b40d7892394f60e7a478c8f113b21c7454148f18e361c644e548ed94ca23b23c2d0c10426435237fc45f282d09ae02e91e304d61e1437f819713e51e160d581a91cb51bfe49682b51262065c7bd426b876e06ac0d4826b07e21bfc0ed89e9126a254c38d87848dff00640108097004e02fc23e816702c2066c0cb86ff13e627a44a98937129a23c453e8f3307a216f407c964884d709ac1f8979284d72a341db83a10352248c07f90d304d6066c0cb8a949247006401380bf048206ac0d781a9012a248c0cd816102ce29f45228a9b14ee1e12522c4f7148a27043c24a7d835606a48698ff920063fa453e8fe2951b006401380bf076e0e840d581af0352139c54683f102c2059c491819b032e2a5c7f98fff20123fb453e8fe6952f02cc54ac98b130e3ab44794a8d8dd20dc4bc94a7d85ba645a53dc0190042009c05f959894ef274c38d8a9a94cb08741038fa094bf0ee400c81ad0352009c703989894b7066449246ff835606bc37f4a4f8b82536cad888e4949313ec2f44a418b5652a427f86bb29a128ce15f89669463436c8684a2d833223ea515c6832f2527064e0871b148928664b0871b1315282e2de85c90b8e3772503d1ad2c1225d24fec1ab035a5e4c36d82a693ef0e0419d49f3857e0b0c15c896712ba0f747bd49e9816624b2453c3492ff5223e04881c1048514fe395940485df07b492d42c5b1923db47c180fb1fad047e14483e704c614fcc72811f07ba5a2c12a83b7072a586c45583f705de0c2418281bf0dc2229cb1789e90352101c97082c51c0623244478ba70e8a2f8a464c5830b121562447d2e102e2223c3a18ab2858b380c02e8e211eb63c8c778845d0c96232495582c4911f1b242c185891be653c409588eb0ac61fdc4478e9713462e7a447c9a317a114fe08f83dd2d1609541db91e32c52223c29f91a5039a013c41788aa8a7f0f741db83f705de223c13d830b04aa58a431b89eb0dba14fc0cb92c693d70aac45282a4911f047c12a83b7280e09f444789eb039618ec1ee93f900461a3432d88c293d70f741db825504fa473c0e5811f2382223c8e1972b13d6066c04b91e32d16233c17894070c7658a41fb87a1105e59f437592e3029a13c427a8b311b765d446dc49eb823e0f741db91e304aa09f40e5968b239e470c447972b119e501c31d83f713d614ec3758487310a1bac06589f30d7e10acc6e49f397862e6cb8a8ab693d70f741db940707ee1b74011488f876e0f74a0383f70dba14fe96d807b00450bbe12a811f076e0f74177966731ca0e7a177c11f07ba5a2c12a83b707ee013445586e107ba095429f91a5076e047c177839f114e27a4026968b11560fdc372888e93d301f404182a4911f095429f91a5076e0f7408f82ef073e229c2bd888f0b1a1314b1781cd009a121c092842c911f0f7412a853f234a0edc08f82ef073e05d4a4847a98f52223c11482271f21223e3d490cb04563e323d4c21b2e5d14fe1ee811f04aa0edc026968b11561b741fb411f876e0e5c3ba877700620c1c3d4853f0c6e1cbc1db839700620c141ee839b0f5209f4b0d83f7023e27a23d4c3b7072e00c418283070ef20e6c2c587770af20f741fb89eb0636031415582a50f52223c31e86e5098927be1558ff5119d27ae1db839700620c14087830700021ddc3ba8167024a1cbcc3f86372cbe24ec17d8b6b29b22d924f4c031073614fc13e86dd1155279e00e801301812796ad9818693bb0b34a7049d784625be24e8c125236d26e61668363061126d62d180b50f2126ae219916893531dbc2ce881e86bb0d7476644e58b7e13bc21984e4934f0e9c47288eb0fca1fdc0be80f12b751ac612e86b09343123427587d110c61eec08184a909c2021c20584310909267e31892189327268c9168a42931b16dc4944989815a040a4c1d4b712ff468c1bf49718b7a5a3a434c3a710d20dfa4b7c34706fd25b63f291b31da247143c0476d8b3e045c3b6427984ea09e41cf49698cba1c2c30b495f8126023c017486f88b213e443792ce92ab4fbcc3484c892970c2c9f7953c9293095493591f6811718b407e92ad011524be03e844886271a3433286168597041c18982cb0fba04da494c5930bad245e46988dd235a1ef40c4890f9da247ac799490b8b964e82481c68f0146125a00dc01b2c3d23de00d90ec86fb006c1be48e18036594246bc01b2cb9234600d97a0919f006cb3048c38036593a45dc01b27a522be00d96649157006c7bf48a98036504a453c01b1cc9229600d9578911f006c762484b8036537a417c01b2b9d053e00d814e9033006c91546ab80361aaa409c01b2a81203600d954c8f8f006ca9c47b78036430a3dac01b25891ea600d92b48df7006c9404649803649e230bc01b0c2d00be00d802e847b08f4c1f4645a47e180c24b462b80be04143e380fc8b0301dc9cc453980921ed226dc5970b763ea42eb837530e90cbe2cb85bb0f6d0c6e02692f4846b012c21441fba7aa0cfc0fd40fd806a4d1a030c8d32352) (q (ReplayFast.packedGroup 6 0x5ce44b39121226229dc27b89c08043254c4ac894d128a169427898a680330064015802707ce18243008613035e5f943a987a50e621824010818d032205a40b6931b2c0e14dc22784b9322a292c4998a3c80d306a43b283a7035606b4b98828104fa1a641c082a7054a3dec36486db019623c41a397ad12a625641e6806891e30604478979311e624fc2e2835c91e70f944fe894491e3256449283e513f923be496955e906f168c3c84765878220da39bc26b07821af4c4c469582d214ca307c59f07e7045c1ab886887bf0eb4766426b87be09ac49c82c314650fc636f82a8833f26fc015c9d90056259c4dd83c712d500ae0158369126a06ac0d4816d30d900ae01581ab035e4112015c0190a36009c4e989d9005616640cf802713a6006428d89d900560fcc1e5896a833f1d741fc89de8057166447783a7033e5a2441e88d311ba237c8d688650f7e63acc8e89cf137600ac47d83cb0b7a06248cf8065020a245a015c1ab035e0f8c0ab89df12de0cea00cc0270032274c4ec98fb13bd00660158019025223c430086130e6e0fc41ab83a715061fac1e68a8887e3045c849433d8e1e183a132d4f50bd1009e13286090c26009c19e836307e21d4c2e597f687e30994013833d06c60fc41a383a70c02184c3978695150616941f5883b0fca05ec0878961120d1a5630086130e5e0994013833d06c60fc41a383a70b3e0fac41d87e502f6043c4b086950582262a34ac265004e0cf41a38363304e0fc60cc8764867b0d1c30086130e62246447883a7067a2a0c3f583cb11e50cf61d3833d13b25d0cc0687e506f21a5219ec3a70fd65e6c1e58a2c804f1804309833d0e6209941f8891f12d6009c8dd968911ba043c3de91b71e6602b44ba979b13be23e40d681a904fa0e040cc8f7b132a560c47d497586ae272a013c265067a247c30086130e62172c00c81a9004e23c42d3850d09be46dc0878ed10fda237cada8699058228641409899070e0e2426080c092d716941d381a907d61fac0348791107609bcad88a1892cf0d5c1a889ba923f27641ab83f10b960e9c1f5883910761f94ba18a830a1a2a9c0cc95c9123d0fc61e583cd14b50cf61f8838103320cf24b1d5b10fe125860d781a926dd2576283876c85df0d8417749318db21bba19ec3bd1ef661aa142d4fd060d09961328285079a184c3048751035606bc498834706ae0d0419e812b07020f8c1f888fb139e52dc8d596c287e306bc0d483f092630a141e6893113062a42498c285079a0e9c0d485a5126e1fac434870f0e36043c49889ce926f0f344c149118f7e0dfa142c6130c121d445538285035606bc0d4834706ae0cf448889de850b16940d681a90582264449b87e523663cccada8843015a1a6414289de926f0e9c41d955f14b524c61b1830a84cb0e9c0d781a904ca2a9c4fc8931078e18443f5883b0e1e1c6c3f289df1da2043c18683bd2bc62642132c3cd04ca0dfc41c91a9296e27b4a458a6a84cb0d1c0d4835106b627d44f689370e82293c132493186a227e2496c839235a46a43b44285877a0a12491c3a92bfe1e0248cc169236d24461c083f091ff0ea41ab89c7108523f690598ea907b165ca5347ebadc20faa3b4d5bb255e53c23b2c3cb078e23f2307c10f236d0b8e83990b905c6426a1efc26506de0f7c132834704d6058c3078967137e278c164980d141e1d9450d952d0fc646a4a3d8a268ecb278c4df86090c26066447f8325142a172c3a9931a8c1f06ac0d4826507be05b4123816902c60d1c30786710ed21fac308883b107a1f943dc88f9120e143416089870b9646dc2ae870f0e761d92483c2c112f523e6ba1946912c11da63b487ea91e7066448847eb8582258a3b4c611107a1ee43b482c113011da63a287688c1f0f7c16089630c22166441f8865148625d21efc36904cb06bcbc9985d02c2025413283df2ac261aa1efc2c112d6258c1a883df130e066447983c70c22281c41c43df89ee445c376912c84cb617404a86090352059cbc9826b0c2606bc4b389ff07be278c30787eb11fe3dec1c083050ea6289c4df85c904c91fae1358967003206b4015819907ca27bc4f98a1b0dc602cc27b901a8c1f0ad44ce43dfb0ba05840d581af208a0d04ab088ff0e76267406a94a1144d0a4e354837e84d709ac1ee860f05260db4135861307b618243a983df07ba06ac3f588f9056a241c49648f9835606a4498874306a643ac10390cc8fd7617414981a904d60e040d796f687bf0a4c13583db070206bc0d4896307be24dc1b5830502ce61721efc3db07ba0ac44cc429384d60f7c14983dd11f223cc47d825107560f6c47e83c5059224943b8819b12321faca96429384d60f74149860f93220ad44db429384d617241ed83c50526066c30789232c4e0b243b887f10fee5fbc475947b130d248e15a89628c1f0ad44b0429384d60f744ae899507b60f744cc86090c2606a43a98743069a0a4c0d9893106e20992149c3ed21990a3e149828f208d09963a183ab069a4b5413290cc87e71c6c47d42fb89fa582a135c26b07e6248c00086010c261dd4398858b0032009c05f82fb0166183c72284fd250a23c2491c3f30c02184c13587750e6228647b487a303520fcc300861304d61dd43988a191d6e06ac76c8207125a262c4c8800112c2261c2cb85bb0d06210cbc988d306ca) (ReplayFast.packedGroup 6 0xfac3c0875d29b521b61e6876f08020ffc2e0881f11ca52da41ac4eb121917d60cd85f4902b171448645f580160c7e0cc890080170c7c00585f48feb0fec1ff96190b46250a0c1c3fd07fe171c40a400b863e29e41e585c703060c7c00580d72c121fc43fa87e50f7620d4531879f29525b1c35d89250afe0efcb3780ad13c205fc5454183863e0ff41ff84e7030629e406b8815a372582218fc00b0f3e21b42e483fd07fe0c7c27384fb14a2035c40a431f90da17241ec877112fa271418f8a50938b25f400585c90ee210041ff8ef7138a25dc4edc59f278a51a24e2c97d0b920f643b8831fac121fc42cf831e92fb002c4e28ef70b5617a42e5857f0afa066c4e4897d058228424e4c419214a4a140b398c72a652716005886d0b5617a42e58a5914aa066c4448a0512662712436c5c90ee2002c20083ff297221b406b89770b464f14a89486d8b921dc4add87f10b460c7a41ac3fd07fe13ac270481589c221b43fc95ba8fb350c425442678752557a005c2670306002c1e5876f08020ffc2d28831103e1f8c3f8989b01e206223eac5a91491002e00585f5833628a2005c3d90b921dbc20083ff033628242d2800a84cf29d420083ff0b8e099c554877107b2066c2ef8a232c120e9c3f896df0fca207c530859f127e2a12133c2671526171c0cd8a2301ae0f2c0c487f711d663bc554426784ce2a142cf85c708020ffc0cd8a2301ae0f2c0c487f1103e1dc4554426784ce1064530819b14460f2c145c3a72dbd099e2d384df2a7e04944ed83ad0336059c0ae8a2326360f2c48196df091213ec530425388020ffc2b887f90fda0624079817c8307171c2e48a788233066c50b400f862e43c2005c5710ff25822002c0050e1e1c6c53689d1139100161e583a90ede17d4007800b001200142f991bb2d121fac46988dd11be0d441ab91ad0f7a046479987d50fb21f6c40a8137106a060c133828b04a527e6249881893eb1dbc20083ff141216942b887f9134628a24f9d467106522061fd84010e32167494d8f3c837706ec44098ee93db0ea41e598f890bb16741fd840107fe1dbc38c948310b927a62e794ac93c70edc95c49df8cd216023c2c1c30cfe09323b9c7730f092766b62875093a71c9430b49cf919e06524b9c25507060b4c13f91e1009e00ba427c84f22a6115c8b6484f88c6117489c47c59bc637b4bcd8d1c8f870b344b94569938e15a44a045ff937e16fe90683de8b4306fcb7645678b4217fa18fc3ff0802207a128c3e12a0d06ee2b385650e82151207ec5ad2d1246ec08788dd2d724ea2045d8ad2c2100de32c862d006e022c07e87c50f86484492180eb109e50a472781bb2652516cabd95310b360eac12882c9063e16fa25bc4b730b10d961f083652a0d272e2dd85bd1691271e1eb84f10d9e49b24e0c6bf240526fe2ca85fe93771af437a49b7829a33ca4d9c209213926964d28fa7041643224d2c209042a3e3a4cec0532ead26660b1855e932b0114966495f8c6e1a3c30b40198032257a189c0190625101e00c840688130064204405b8032016a4c8c0192ee923de00c88f693170064b0948d78032235a468c01911a1233e00c88ce91e3006447848a9803222a2425c019109520be00c882e930f0064ac6414f8032053a40cc01910311aae00c86aa90270064409480d803220323e3c0190f8d22fe00c88be8df7006437d46498032192230bc0190c2d00be00c802e93070bec2c290a4930308747d1497b84223e5a4bac5cb089d08662cb85b909da255a106c3bf0e69030e061820d218e0864870496f8b4e14042f4496b8b2e290a4b0d1a9235a17244b0818692d3165c91194d692cf521cc774961a99a56024acc3e50355254e0e195d2929b4fbc029853692933b346e749458a7662fa466c5b10f251a3637b868d0df10df60e5837c9117092c0248244866b01d4024863f11990cc619a8331073d1e9e08280650f4d1ff616994f88b7f141c2df848d111510de21b82210ff924fe2bf857d250a55a485249398c6218bc3c54847806e211a49ac27704e64cf20f1c1e321a524b608b8868915f0e8c45742fb8b5a0bea13cc03104f124963cf8a40832716ec0c948a3822e228a48fc1712d9d105e0208416909b117c4264919806239b248bc03127f110d62d38434835f06bc4b4490787725cda26fc5a709bd0a1e1df8286920718c497941a9871a06a247dc031280112d625a89028a7318d429c48f98d665802479c473273923c63ba96dc91535754454432787c20c9a468c77511a122be1a495468e6f6164c234613872a5c2a304c38b314918063179842874316fcb4b42eb8c5e5c02135c03105d506b61b796c883530e6c457419f85aa1c32034ca690bad0186169813d25d5008603091d4803309ac52f801904d606b40d4802131320a048d283c1015a067c034802b144101a60cf80ad057600ac4d94021803209ac034802083571dd4bf340698d321af435f806905762692034c2bb1366009e05a96908043009c135401984d6006401081ad03521cdc51080270502469405689bf0057169479987ed11be210a013c1ad03521a6435f8a03004e5cc413e40278e6e28842d083a12f2e1e0a010ca5f04d5006613582c3035606b430981af03521d9401380690d7e2524c4c8281234a1b241c0802b1ef60a9401097e500325e4c51586e10dc6))) (q (ReplayFast.packedGroup 6 0x1eae00287aa865331944d18c50846f56ec66392831bb1008e34c805d0c5e0ee4483825525b6008c35782370cc258cc30b8777065127ce24584ca93e303b46bd49e187ca05c435f83bd04aa5754a039629150202f4417968b13dd275606a80d719692726add89c3a8c2040a4d7c5e722a12506521894092ff24846eb49779a0a2f444b9c3bd115206fc35795d290d75fb4435949892c347bc449896a929f13c427a8db4823304647684943908634124a0c5d90b763762493c4f11bad2486278856892370f8469445cd8b9a03c407f982292270b04c1c490da3de224a457c2b9157d22064218c7690ff212c4b947f9a91a47a4a3d4285877a06fc16682848feb06fcad847d9a91a482c49447c38bb2272444e471f8e1e4dea291c743115d1006166836124390ffe1d4947d234664721fdc25507c2470cb6b9629150207e4425433d877606ea08ad6c3022a56ea0ddc7a106da5cda08fc36d023d060e2d183d9106e5134c4d4115800a1c6c03291d52d12237408281150f7a04dc79993a50fb900163fa80050fb21fd419e818314522a2c4408aa9121a2784002859907f6100449485230376224c087834706a221dc4fd87c30a410cf63fa887f067a060c51483a7000a166420083ff27b6175c0dd889d06f60d443df87f8867b060c3fa8a29074e00142cc840107fe2aa43b7833d14c61c7c43fc7f50fb2001219ec7f5155200143ec833c8e3f20c43f1889111a63cccb5b85d8867b0ed43b780050b3210041ff8831067a1f8c44888d3021e3ccc2ec91bb0f0602b4273870f0d32531a129c71f1139060e0c187f504a5060e3fa8182902b18f42134183830629e23e1c70f0f851fe63fa8a2913f65e2414389e0830700142cc84f103051fd6002859908020ffc3b885bb27b517be33e86f8800b001455187f5000a1fe450e8aa3074e0f342f78347102a27941bf9007025620e436491ad235221fcadd94db296e167c2d285a301961cec3a18a8f14fe2a7452e89f10abe29c494189af23ca204c91948158bde0d1c00287f9143a244c55145ef800a1fe450e8aa30bde253c1ad88151227244c41c837e9227001448d87f9143a2a8c1e6877108020ffc8d4883129b652dc2cf873b0e862a3c53f976513e1205600287f9143a17bc4a7835b15460e9c1e689e506fe401c09588390d9246a443f94db296e167c2d285a30e761d0c5478a7f153a29744f889610abe48cca0d866d062a1ac437d45ef800a17bc4d780050ff20aec50e45ef800a20544f887f9143a2a8c1d383e103da05344ea85ef06ae246c80397e50d9259c22f7c1ed000a1fe450e8aa3074e487447782cd0bdd205600287f9143a2a8c1a8874312fe536a19ec40107fe0cf23fcc0050ff2169454e85a331ea29723fcc00507fe10045518771122615c43fc8197102a246a489c0050fea2a8a486c4010ed924261d3812f0b862792482c3cb0f212406347921291fb0b241a6980c91eb0f2cc13487f88020ffc3b888f490db0244bb1808d005d21762e7814f032920d612c825728e120ce31b87348a470fec20085930a4624a240ac9a314e11fd62e28a708fb316e453c45f38b7213822f7c35713a906ee20083ff0bae06ec4488377106107fe1a381fe87fb165c47e8842863f1c3c8ed41bb88020ffc034837b27b5002e23d9160800b00140cd8a29000a002c0cd85ef063e0ff40dd4119821e202a005c00b000a04622f7c00b000a285c3b8840107fa0ffc2e0874110fd002e0cd8005001628a20c1c40107fa0ffc0c180d70b8e0dec4f9400b833600142f98a050ee200140058a010332240427985c90b4617ba2f9c005033628242e285cb29521e7c511819913ea24022f7c3fb08020ffc05a87d88bdb124430b433d9da216949e24253832e249a0f3d1b30fca3b4419e91ba800b002c0028a4d0ee20f340cc89050b920e9c0f38a390b3e094c4fe41e7800a002c52681e7147e21b44998a4713860cae3cf888883cf001400583a70fea28bc5268199120a17241e6877109fe10d44fe879f04a61694523400583320012004d8c70891001641984ef0016000400287f5121213fc41983fb001217bc2f685f307fa0ffc8bc8f292276455449385e10f3e48cc40a8835124243cc42e89130a1a130425f901b22e224348b786751282079c40488b1065524364028ea100fa62da419c00503322432002c943141e001453a879f1dee0b044bb4005910216945338833000928462e5931a941f1fd44a18a50940f206401784250a65280e028889e90670ea43b783fb08020ff41ff83cb0b86094c4198831103e216c3f187f108ce3ccc0778188928713bc4a149ff8f3e52a24fec905128628d24edc447089217e4009842a92fb10ac26f47f580161fd44be8a3493931efcb4d48158b9220524a1c3cb03052456334830e8307035c0c147f589e61fd247ac5c9106120d64a189148beb109cc2c863d0f15002e280800a899f1e7c2f4400b899e002c20083ff033224842d589270ee217d4484879f0bd23bdc2be857f0b6a172c47a89c913b6244a2fac5f5001620d24e2c4212a7d25f627587f492870f344a1476d8e3a1db24a1c40107fa17043a09721296d20d641a87f4899f250c0058199124d03f620c80fd0e1e5934c838699099e4a12436c5a510d9250e00581990b4a20542fa83cd07521dbc20083ff1062207c41c88d311ca) (q (ReplayFast.packedGroup 6 0x1f940bf4913985e2c7c6bd8d831b1e2446b5789a28e2f04ec12885ab0f3e00ec35d878b09fe52e449298ff00a218f4216872112260a2e41786f4807704ec12894b90d6a00ec1608717188e2b5c1458c5080772c7c6bd80d71ae230bc58f803b1b1d1fbe0fb91e48d6b0664128c2511b1604ec0a68d150fde375435a8b4b079658248d688392d3637a235ac2bb19861c1c35a47ef84a2362c6e28de92c321f9441d814d2d36345235ac2c118c1147648b82a884a31ad428e87ef079a244c16082c318a22d9c27883a70b322504c538891113a1b248d487bf315e0fac39d834704a21fd2457d66d05f6260cc6389f88fdf28ac35ac13b0d6a14743f7870703391fbe2cc87ef0d760aec4578cb51486224c44e87e50f7e626cb4d80ad2dc631da383d1db0eca18fc1e086bb23c2013c12a817113c20f94a0781ab27161c1c41788ef91f2185a35ac51d0d6a23bc2cc8a05122226fc44987e5313524461608c4691df147409d83c10d7a16644a7894111261f9447791e1015a626a477c2bb2c3232b2447d47b19b11ad628e8599129e1ad228ec13b0a3a35c44888d8f0d7616641e08d7b1242290c64b8891112647848d687e5015a268c0be8b1f075a278467346b59b9258643f288931281147609d8d7b0b32290c44888930fca218428e46a9820a0ba228ec5b90b3202d476683df209e1ad4442848d06ee339c34c88312d7614746c142e9826e00469808010846f1c3c08782e8827704ec11b86a918c6223ca9687e3235a2802354c237033604ec11b86a9023e345c12a83dd1bce37ac2dd8197169a16641d697a507b2630c0be889112c11aa6354888f8336379a354c97f198908de09d8d8d05820aec1618c63198a2f8411b8deb0d5206641f081ed2dae2d32354cdeb1aae1d0c0cc8b4d06931aa43084237827636341608c630576331412a82c317c237ac11b8d572ec60da491d81ed2f7a223c4678b4c846f04ec6c68deb079a379c2dd82bb198a0b04631819d0b320e9c49385d9112622743f287bf1d9a0fac6e3834913c2345a09dc13b046e066c4898943123627540cc836903da27b41d482c118ca2b5c20088ef06ae30324f6cc2f1b1e2c7caf197530fc527560cc89d5058231943fa888115ad27566178d8f1a522c7ca4f95e292c7363c3a18d2892870b0c15f8c2e92372d9c1608bae9227244c51f42378276066c09d823712360b0c4a1871704aa16944b18abf17c6269c44094f12992285c3648ba117920f842d484ff0d7e5b5c1558dfb03ee482426549638b4a1c5c4ea8963134e2204bde94c91a8e58243f891ad236620e44f649638e2e27f43f88963236606fc8ea8d1893ab2d3c50a883b0c225a6c587964315f9246e11b82551b1e250c58f891b0fc6234c79991d52b6a02b4b568ce6923717248d497a528fa246a440c5a5134e560211bc8af128616943f789f105762bb44ea82370fe2258c8d98880942f1694b0c89b50fda1d7446f94a693e327c464b4943833204ea457c8af175e0aec5be48af85860ae464b47ef9b1e0aec663413b8fde04ec630814d2e7e345209dc13b0fde065cc67952b15ae283c63247f5942e31923f7c13b0fde1fd45138cc28feb065c5a58de92c4e05343f891e71a291fbe2cb813b07721fbc08f8197319e250c51147ef8276065c3f788af0fe91fbe0cb85971442283c3f74a21967a2bb44e38b4e915f22bc15c8a20915f283c5f147f5915e2bb23f7ccc712e21fbc3fa87f09443331c507c5bd0b2e0f64c618f3301fe03c4c4e49ef941e0ae45d0874317c504ee09d819c92ef0ea48df955e92c303fc2ec415f8a061bca09dca3d0276258416082c318c22d9c628896b112622748d987bf23aa1844606815f145125866c58911985e549c6bd413b94420b0c09d8bdf1bd205341e697a31a2a5e543cd94db0d925ee49958d54827709541f2817112c225dc35f89112f1e29044b58893236647bcad8883d0706070c3878a2d2fca04ec3aa89ef259220ba520d8fb1bb124465c88be317a225ac449889d237e24424bbc597129e2504449889d0fca1efc39c8dc919fa46fc1bf496185b60ef44b089769443362c6bd85971486224c3f28739144235c251ec913147a28fe5fc82bb185d28f651e82bb0586330c5be85a5196a290c44991b3110256c251ecc97057228f45d745678e7248342b34a3d9b1635ec2cb8a43112646ccad881bf23aa339a500cdeb032e28045a64a39875a05f20dbc971235a22442de8595036d25fe4bf8dea946b18f4a864a3393ce4b1a517c6992c6d27c64f88b1e945b1c6c38c8d0c94573194a938dd890db19fc43695509453351ca938c1e944f065c5a597511bd1250e27884f51b6a27040568f330fda237c4a14a238b2e24342ec4a218b2e27846bd8ce712a325445214a1d8b2e1764905888c94370f5c2cb80d52ac91fbe2cb8b4f1a321fbc4b84a198fca633250bc743183d22060df8880942b46ccad891d5037e2bf24eac9d52b39283e663874332a92826a658738940b02d40598c468f8316f43e089709403268c6eb44fb89f65932194c32915ad22f636988bd10bd27f65a796091bb127ee2e2900693eb1ddc92f4717879a0f2c5a747118d961b3438b87110d4b1a943d3c8b310bd001600287a6921f001448747b3800a1eca008c0050021217e002885e9143001445045f7800a17da3d8c0050f61) (ReplayFast.packedGroup 6 0x58648d0810f127a48dc50b86270f8663b41618d4307922f3cb018cb0942f173c3088cd302ae285c98d493d8b3222e452188930fca626c0569619113a1efc003893d2e86051454989ed2d36370a549c7e52e8646cc2cc87c323aa379249ec5991172290c44987e5313602b48d988912352001c49e814513da24b454949ed8d8a16c48ed9535287a13f426584c9117e546249ec5d10f4a1ccc49e94891162181c55b919a927b344cc7d8d10917305c4003893d117227b445c85990f86377c8ea8a5b11ba28146dd48b98b321f0c45c8dd28f8716ec3e148b991725d0a502c7bd07bd24f62cc8d0b0b76629c2ec82bb05861b24448889d18e62e348d487bf2f722812480c93d291123c648088f094ef10c42f94a5b862a4da491b4a3d9bbe5e6c6e94a178e7662bc6804a0395f22c0c2b48ade931316642e640078ba2001c0ce46a7963a264c6bc414f81aa324a003c00102e2173c003850d1312139c2788a3f09ee33c42d686bf0d4e16642c78493029e214c6d191db0e0e292a429c85310852626003850d0b9e05c400085d1140605145a792fd13d25b1433494750f4a48fcbbe801d002626242e8850301820b12501c17113db1af42d783c10f2605144968a4a931316b48c1858f098212b407746a7884a02f42644007800e13c427b8cf11ac20d5c3038a50826b3624ba18cec81b7289c2b48a5a800f036c2ed88930fca2d9c44b87d1000e05141e086bd030227b48ed9535287a04d477b86ed142e22fcbb7874d1546032c5a7830f170a62544c4413589321dec131853d215a45c450186a7062204d24f6c9ed161d036e003892d01b5253e7d280f5209524b61e083e50e0e1d944fc8abf0191036e2e8800707821af406d850323b654d450b976f0e9a2a8c39a97d92ee218fc09492d9055a60ac1a382c30576253c5bd8b830b3224b250bd535028a4bf42af8513061e1cd4064863f291d036e003814507821af406d96c5169e15d428987930e6a54d4a1e863125dd036e50185db142e2244449889d23521f943df80db140a15a451e4a03a3b616c4bb7951930de280c26548b19a3e5d0c6f240078e6617440038a750f4a466a003c1450e6616640c082630a7a17445d0850309321afc5cd87a50bb6464c8cd90bd1126227431191b30f7e29dc18880070fba22c435393551e7a0aecc538cc0974317443d291789737051435f85cf07ca03245a79273170a02f44e74b91b01e05ba5c2d6bf05012df62fd92ee96cf358cba18cde969f05142e792fd122a156a5a5c42d0bb92a5e6b08a970ad2323a4acc25512b12bf633f86f2957f013c9664a3dac3231c24f6ca3d0bb6225c3e888930fca166458f89ec9527285c2ed889301b61f9457e4a178b322a4c50b8abf167b175c2b5876c963f0f7cc7481171add27b651e8cdf13da3384b628157016a413c0658103021e021c044816f06d22e1a587cd7707be33b257ed619057631c255fc8930fca2a4cba18a16956f1d74c574a77b1be29dc79e98ed0c22337253bca770c22354253bca77294d2aae27a87c0955335bc2b38d86954f10842424aa580964a1a551d6c50ea52a7e1c093f2953b05ccb8f4a9ba68205ba54bcd6b152b0aec6534a939b120aec6604a41948202ec0174a9186de5762547d0f3062e445a190d0ad0abe45dc190923321e52a361e598ec95173e9410890e495131bb47cc4a858b7a6082541c2d729f129fe7e080fb203529f681880fb1fa129ee0df91a494f33f4407a906e94ef210c1d48719323a335a53ad2f919d61c646724a7185b218141004a6f8aea502a361c6970c2d1ace36186b30c2d2906520802e94db1b6437847c98e9e1d343e44a6b85860ae464e4a69859a1d3c00d4a679b02036464e4a65aa321a5a531c7190a49231e831917f22be231c87d4a6180fa157a52fc0312de92976375828294b751ec63f484da27a2134537913294b30f341eb98e294ab1ed40554a5189ee13c46d24a4f99823cf46664a4d89e213d46dd49cf87ca273a525c7750b9e1434bfa89e90e42163c33487530df65b1424a8e8e949319142c74a4794863602427c84f177503be7e5906301de4092522d54511f129063da934e947f13dc27884f51b2d28f627b9860945b173c06f8a2d119d1c36289870c945b1454a384a2b857632ea514c2c317ad289ea3d8d24944751ec6a54a21829600b250bc2bb18f92856c768d08940b0f34c76947b19a9189e1d18626928705244a14a01857631ca4fec921167527e635e91e093e30b4c0d549ef892e182c301875293db3394c3e8cce93ab6064a9b8d2c937f095413e49819ada271c648497f871653e24b0c4f109ea35b24a7cb9716de24845c64943827e00ba4a0c07d005d246e4c090c68e2f223c09d803b07761af411d891b124e1c5c8f097372e661d92493c3db30011c5e09d803b142616bc4478ef70e2e223c09d891b124e00ec2cc83bb06da0fdc1e289ef1f51249e66382b917c5246e09d803b142616bc44786bd1dee0eecbbb97d5071a09fc0df8717923613d438b491b9a7a33f447e8dbc8e2f1c5c2ed491787a2244e1d696de911f04ec3d0803a8e2f224444991a90fca0f7c4478d188d6b20bc0fc82a886d703a4162432987da0daca284251a03603c482d403b82760944a5c879f00761aec27f96c7077e1ad438b892531fe02b420c891305820ca46068c590fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1664190865503be176c2ba889111261f94430893d13da639c39d92fc8d4f36244808d948cab16644c08d811b2a35dc521920d0e710c8600385d1064253cc3d243218642001c2e8865513c2067232ac32104aa07fc00383bd0ba216643ab87a50eca27e435e81bf13ce571cb3d91c32e560f141f2915712c217644488893235a46a43f2886113da289c353960906ee2c622d0c6eb2a3a212a222c5cf028a273a190c007064253cc2e887a4864317443d286bd0eae001c19085b123b61c8c3948445033a13f4a018171104620fcbbe86690f86195400c85850176132a222c1ff138e176c44a87b9112246a42e887a5000e0c848ed87290e461c3c3ab819d2b5a111439d883f2efa036c32e8d6b0ec61d9c33a83470b422ed2222c1450f4a476c39185b10abe546422243218ba21e9435e81ff000e16644b083210bb6224444991a90fca218449e873713da036cc73814b0e761f9a496c3771aed1cde4b086c90dc262a4502432183fe25840038737152e176c44888930fca218449e85d10a06166489d819d06421cecc738d89081a35da190c14506424f8449649c789e213dc6b0498192c216642dd89810bb2224444987e510c224f44e387391afd28166bb98771b02299c2dc8a431342225a4f6cd891aee0ddc6c0493d992632541bb8c908a7f16bc29f492d9a4e348c2068d20829f24b40a78b1a925b035c06c8ae2925311fc02584868a3b09541de940704fe59ec37889e70396147245cc5752bcd05660ac8151148122a60929236910b096430b4877890e1214375943f05020144968483f87c629a2222c4450f49208e0a28a6f2a321afc27e8fab0996208c43b4445a3b61ca435f883f088a21dcbb880e7085a02ec9024877a8060ef40648a41071a471a41fc6bf0c2e48fc47c80130dca2d2a411c0bb01cd204e1de95f08fcf29bca8c855f0f4a62cc22095ef0f8d1f0e334865d090d1cde213863d0e6d1abe9cd88050de516ce4f3828283ff001c2e881ff00b616ca040c50d0ab2020498d405b8b5a143402d819c8b6717440ce800703fe14341de81710b9e16cc12a95d507ca58a441782ab054e59ec303c84b0cd619b42ac45b383fe03be00394f30a1a1744092814525fa27a42b5941b0f4a03bc2d982cd06c641122d9c669077a1d4cbbe860b05a20c3429b86d90396507423586f681df4bf433485d10a0628fc5a7923f28ea279c077405b82e2173c522850d024a051497e922726f6016c4f4456baa9e0254a3a41ff8ba207fc0ce4483879a0f1c58a41ff8b32001c1de85d102e2120c52188930fca626c05681ff04aa0f94b1489e12baa47844fc89bf0d5e27ac2d98031039628b2290c37d04f907fe1d385990906290c44e87bf0576224c3f2989b015a586444891a9000e0ef40ff86bf2dc614848ed82c305060a041c6825703960be4c8e885d01ce60f45b845218b32290c44e87bf0576224c8d983bd149e0dfc1a382c30a4107fe1d38cb10f860dfcc5783e302ae07fa290ca191701120e0b88599000e0ef4241825507ca2784aea9629105e0aacb3d86bd0d5e22a43038a29112650ca241c3a70b32001c3f388130d7a120c1f582bb068e32ecc8e8fa9190a1cecb6644838eea05c441c883b107e46a43f2887710ca586441191db0e1e1ca4391852110a60f8c0ab8a69090514862cc989b015a24a42ed856b09ce148420584c890a7374ca3d8d44904736ecc918db290270aec65d98fb19711f9e1e683c919751f0ec8e8c828c0f1f948d996191b663cf46dc45cd8cbe157a11bc5b111ed04d63039742800f001c11b81350b9a1f0c3f385991486224c3f283df31d2043c91b8b19132635da3f3cb1b0b7a16643f387e5112617644b08a5b102635fa3f3c3df31d235b408792368f87001c2e6850d026a08dc0b885cf0f8613c42cc8a4311261f948d983df31d2043c91b865525fa10c433491d51aea1dd42d7858f0a6a122c390922501962a8a3e1c237000e04d42e687c31afe36042ff88131ad91f0e8ea8a5b11ba28146b645cd826a08dc2e687c30b32290c44987e52e861a9c6c447c39af22c6c368d7430b7a181e3f288931251173609a8237000e17342cc83ad1486224c3f291b32e862c7c0be80ad23aa05144f68d8685cf5d1417345cd9af215a62c997430fca224c59e4135846e001c67184f10b7216642ec8891112646b48d4921b0fca04d42e68ceb0eea16bc2b48af5134633b22b4c50d19c605c42e7858f091633b4a3d8ccf2d8a055c0658a7713d104d611b8ce309e216642dc85d911261f9444891ad19ca15a457a89a3026915a611b8ce309e2240467585990b72176444888930fca21841bb8ce119da15a43838c6c8b9b296c39c8ce086ef16642dc8ecd016a123482783770da2221211bc7c309e2166411b85cd15f20d5c3038b42846f001c3e18599117224f41ab8853125a1f9c3f2882310765a6cc768379149a0c5411b9236925b14340b884f509e2468408792371b7216bc0a2892d149614d249ec59909ea13c41ab8853127a1f9441d98ed06f20f24c068cb31b661c1c6e8493d8b32626cba180ad1b6637440a289ec9173001c3e184f109ea166467c86bf127a20ec45c87e51a06626c056966c927b1f0c27884f519f2342c1e698fb142a1c1c50048b9907e2194c918d0a8f8717440ce80070b3222e45218891112622748d487e50f7e) (ReplayFast.packedGroup 6 0x18a340c5db0fa6040a101c74f0681056647c81ae8213144c3a9406382b2018c084850d107e001c3d086bf2f1e02340b08167149629043f3937b102653e407797cc82b3018c084883f02b202540b0850d0122059c10185730459080e52294ac82b3018c084883f0a1a0254048808d02c2059c3f380ef085614cc29b834314de19a4bbe40478096011c29940db80e601dca5640638212001c1f7883f0772018c06d86bf0f0a5e3c0ac8a4f0e9a1d3c5518617050623e405d86e102de555c40c40db8212018c2d6850d107e001c3d087850d02036c376824b2bae487c10184b90176250c29892f30abd080e0318007107e042406d86ed2bae092c27386bf0d021e143d083ef07720a0c12b885d04051ff64b88a0329f62d044908b548407487c2868203295a157c2da92f326f6030608785990bb2030444987e51da263a463d40db800e20fc08480630d021e841f782c5017621744a1816f024a20643fe868301b51ff6c5d81ff89e213dc5288da3165233c4a4b8d30818317643e088930fca1ff2031c109000e0fbc41f83b90ba203043d08785110a1a0c031824b006207040fa81f3037207fc54986eb0dca2a8c4fa933d14ca185a549c1b900625b14162893524b2283e27884f5149a36e45078b30910b221428182c4910b052c0008785152607d491994ad0abe160c3a6888526792a4e3c296110682092c1218a3d06764bcc373924504e606bcc838696818304242868007107e03043d087850d06092caeb921f090e139c10194ad0abe27a42b985b50e764bcc29a810f0b321764448889323521f948d987fd0f822a4a3fed8e914051856a508dce8407487c286820300fe156491785730c0a0574398853481831744281883f0f0a001c340842b0002042428683ef07720b14965861513ce0304373802504ae29ec1cf97fd100a513cc8285588d03004c0e080633102090a084c6810ffa0424525c14b0122292a084c7fd0d02042400383ef107e052c35f86ed0dca1e14bc7824b11f2293c0fa8a968ffb1ff4340810909ce001c1dc8091011a05840b38a41280653e41c987a114ba16640568aa98bb6224c3f28f33147222c4684892118f51ff63408109000e0fbc41f83b90f421bb4aeb824b0d7e5e3c3fe8a5d04ae250c5c887e6944b3ccc51c8b008d030424003883f0ba22894b69814b07de0ee428186ed0f0a21dc3408a5d08822a8e1c98259067e2a5e3a68616833f144c0cf4a2582121744b698007021220fc1dc8a250dda628443b4a25944a0422549d581199a475463e4a778406156a527c341067e0b4c0f98a408c2b279c12582d70c0a48ba16bc3ef07725e6403195d72596030413980253005042600383ef107e0ee43d086150d7e5e3c53b80bb12860b5c0848a4b811a292a084c0070d7e5e3c53b80bb12862a043d083ef077205bc0878a4f15221a0c094810900c5293e52784f109ee368ca6c8d9c85af1afcbc780bb12861ff404a808d02ce290440994f907260b5c13f85390de64e6cb4047fdaf1e02ec4a1816f0ffa603c0df95d72b163d1490f8a8b933e157a53bc2c50502132404a94388c2b001c3d083ef107e0ee454580ad032e18540a58681010e011404a978d2596000412b80a313ea28fc2ed89a5112216ec8d48a450abe1cec3a7933d0f2a212c07786c90d852916919947506811a0652286e704f6018a30aca8b000e279c3d083ef107e0ee43408045012a05840b3978d259600043f3802504ae03bc1cf930b147e29dc2af86152ff91a06545883f0d0228fcc5d46818d0662843404a8b858a025451f825094ef0254a3a880524b11ff605e8a410fce090c018810984e60422340c481090e0144340842e82a305443fe4a4f858a02b405e80bb0b32250c2ed816f1126043cb774a4b82ce1ff4520419f8e9a067a522c3b9029605bc026934125a200940df8128947b1b841254a2d9e6605f41d68d1e94531ed42044a27947a342a19cc3390a69285e9018abf04fd285627884f717720ae464f49a58642040c3e687cf0fca21847998de51b9e0ddc6ef4321934a035419049a596860364579484f909e166493689a5150a2cba4d2cda501b2329a3bec77d24da2e0a359c025002e5f6442e46a7aeb60a0a32aca8b044e1a9a110c7770d662a0210ac9a50caa088410a90c0934b26948734a05a22e082487949eda85615624eac255077252d4901498181d2254e0cb8006927b0954b1780970092561241fc3f5000d04260b98108904706fcb3191ce8fcf487c96e855e8efb1f04562828f87ae0a3a3b3c6f70d1a1b622ead8d30baa224490d87c115762ae4bf68ac4851f0a3c93647579eee084c7b747378e6e3e2407d8fdc8e6f03d40788f7c8d4f083c7cd4655934a3e72303c20f1f450cc64fa86b28643035c65d41ff82a21ed419840ef8cfe5f8206dc443090d016e35c85fb0bf2254c536400781b6001c2e8805b0ba2067406d850d0642001c1de81710b9e03bc12a95d507ca58a4417851d0c0e47da077c0ef01b717440ce83210caa3bdc2cc86bf03fe001c4f0873701b613c46c095371a49036e2cc86a70b76528c06d4737877a0b340ab83e32d8a0d8c529983d03f606fc96c46558ba206740ff89610b320c8400383bd02e2195412a95d507ca58a4417851d23ee1a6435e884b0d4e07e42dd8aa90bb2224c8d989d50e321df232ac1ff12c2)) (q (ReplayFast.packedGroup 6 0x3a41b887b1147e0fb23d8c0950d065e7c39b827b04990fb610285d10a060fb437b823927da4ed4c8888c68efb1bd413d82c48b674bc4a9f43ed8ba228fc28183ec821304242af43ed85b25ebcbb892cc80b7260402d40b98cfe185a02dc063000e0ee4493805b0cb61b6c3c686d90dc60964141827f009e1f4c16c93eb0171016e00383b900c6249c02d81610f1a1ec42af405b800e0ee4031892700b652f40cb86c907da0fdc7cc83c50b320b64273877c87db001c03183b9124e0a443c683ed2fd60db41dc892702c6157c33286d910960964b5397a90505016e1dc892706e20fdc1c6878d2fd6016c2d987850f6202e22d9c667114a16cc917484d95020ee4b0283f68fa708fc16c47b191e619943b3478da3da198c98f478987b627d216cd7b3020203e47c440d181a203343d842d7a4261e342d7953483df0b7cc864063800e018c12a83dd032e0b5c4e08dfb05ae001c03189c1017602f44a183b904aa1afc13f8a81015a1e840f7811f032e0f7415086e50dc24984963962f00fa1e140ec94c10bfa09ccb7982d906ce3e642cc98d31406176442688932e1e2f0216cc25523da0b642ae8589073d1e161b8824a83df047c1ee825507724b6c26e86670442270435f80bd017609fc0f781d90bfa1e140fec1f703fa06e41cf4785ae5614ec00f82d923da23241cf41ef84aa47d40f7882f2f56290216bc00700c60f7412a83b905220b5c1b3814b13ea21fc3c2884b0ff91e1603182d7000e0d9c12a83b9023e065c96d923b0f421b9437086dd2e6a1e1216bc0070772018c148811f04aa0f740cb83f505ae1ff43d086b90dce1bac519827d04f25f343c2ca0f25c50b5e00383f500c60a4408f819707ba09541dc92db09ba199c3d086e50dc21b743c49203150209fc4f389d72e561e1416b97cd0e16283c4a787d30ebe1d848c0487f83f2080a43bc017038229c23fec2550772285a3c4c3dd04aa0ee41cf86dd15010a4602e957f04371a64ae341fd85aa07e443f41cd8e3a2d1a055c0d91575018e0fe84e7039a018c00383b90ba20fbc10d819701d21e8427e8877010e11e4239816702c2023c055855f068602b439d93d50bb6269444888930b7646b48d487e523661ff4ac08bc70f321e241488a2490ef13f437683f507722a243d4941b2ca621dcb58814b298204940b7421b800e07f42738063032e1e84375821a916f143445b41fd930207f2442c62f2e95214e220865d0abd09ce2b9932083fb0734031800707720fd41f787a1110a065c0fe84f1126a1afc13981610126023c0b38a410a2a500c525827f03b214e42fc85fb0db24f9a139c6bf15020b1405680bb017a250c0b7810f14361b8433e867911f2185c28988d70902157c2ad84190e1648643a685830b320e7cb2982731e8a23b451381790fc646a442987191445235ea0d844311ae5d6410a4a1b9f32506c243493589ea13c45268ca91b72286c59841fd800e065c44287a107de0fd40e68063077207f4049808f02ce058449a8a410d7e1454a0185db149622444498283235a1f948d980ad0ff924d60038063039a0fd41f7888503fa05840b383b9015624d4373827b03c524d6bc680a304ae073404992cb000e018c1dc8a8125a20e7c49a8a2d0abe1c2c52786e10cfa1a5c0d74a4f8de611fc8f68a53298128b6049844108ea1bcc36c85fb03b2492497140ab811e024cabf8a2d149609f41418031296609e4b1482f111c2168405598b5287d292e1c9810d0f6907f60fe8def1c1d278e543911683fb0ee4162894f0caa08a43e9867d0cf21b9cb3b81fd15022a8c4f1975a910b001c3d08063110a13c45bc8bd717aa065c50d8aba910b001c3d080630b320fd40cb821b31a6221437385d90f8249644488ac50e7646a41eb8798945b023c04985850a2a295400c483f8a2612fa0e6c0072e2607322eac5fd23e5086e1dc883f06da292a0e6c063039a293c37680070f42139c0cb83b907ea0fbc0b085d5145a02b4ae180750b32176c10d889111261e248d687e523661ff2516c5d10dda140c35f8a5d05020e4cc93833b0b32086e15c821b14ca28b433a80d720c92996570953715e522162cc8884949f001c3d0800700c607340b083ef07ea065c1dc8a69149e2992534c6e727da157c32e86850bfa18d43a9827f050201141c993ad067529960038063039a065c1fa8a6502c20fbc00081e330aa0124c93855f2b962adc9f386630db2182c2fd875314d2076255bc063039a001c0cb83f514ca078c0248097003a5e341284a9385061bcc12c994694cb0ee43d085d5940616644428a4b0d7e175210dcc9f194e264c57241cd8002018c00383b90ba20fd41f7821b09ce140c35f87a10dda1b9447c819714962a243d48e03039a02f405d8943126928b665d9537190928965748ae129162bca3fec5990ffa289451689a31e6632e249ad41b2ca624d42af41cd85060e4cb29814b067e07ec0b787c9288e0734320980f2c6e460a525c59931a620fc44285d90f82224c50c8ac28437001c1fa80630f42065c525821b149f13c427b8a51193e368c50d8b288437086c4a74a4bb176280e27884f7177122165bc8b8313262aba10dc65504521f4c33086850c6a086c869485d9d526154140483fb1a616642ec8893236620fca7d8b810f822b0a41fcb6f0f822ac23e9cfc301ea4172031c0072e26) (q (ReplayFast.packedGroup 6 0xd44669472b877e1caa134c35104d1286e3fa8745184925ae6e487451a85095e12b934e907b0aec41e8c7d057620f41608beb0e2e064c47588651736176a45ad52718e51cae3958bfa907b0aec41e88b50e2e1af42cc934b1122224c8d487e50326626c16180ad2dc62e0a480c741321522d61608bff17ea0f342788599248e604c39d874306de22d45f6483d857620f450d8716907b2ee42cb83a705822fd4278896b1202224c44b8bf70fca46cc42d81251d9a626c52a883d05862fcc05686990e1e2d5ca9e95e508162fc407d856b08ce10cc09d4bb997fa549c65c4a1b877a4d2c4488893113a46a43df8193058618446668b83191a06fc50d43f98e820fe25dbc7411f51254e2dd89528ad714340a289e90ad64bf25d7d52d18a92e86a968c6a90cf290c43384e4973713c46394b9194863532503c5ad140d1d5e3ab821104563ff25c2c6370de11ebe34c87ae96f746b4afb45ed8992497421185ec96e30e0c9db4b6f802e004c0ad4b4bb1b63f0259ec05508551a560b497d30d292c7e687913083f707ec19d4b15871a0e4c1b4833a961f1d54bbe866913d1289651288e485ef185c17b980a95fb16bc390885c8f2716bc3c94ae986d207d49d14ae595ca364a4fbc5af0f161bd43938721105d27ce53b923e91470e0c4fb42d385a60474288487b8b3e21ec4518507015a21d44f9883087570eac41094ed10352b960768d7c884b2e4c1648ba285d313242658425092600ba089c11305d12afe1ab8abe8d831b0411b4345a6c60d12512c8211036093c51249eb8e825214b7f48db87160e4c16889ea8e7b00bc40c88da85971dc48d487df2b021cf4165417f875a05fc38e920090f705fc43d88a2944b0f04512411b8236048401748d786a2235a3b6c5070ed92afe1ad8b92834f06940d387de875f1c6c1d7896694c7141c5314ab7839600ba3ffc3cd0ffe52da4d4c507135126ee2e4877113765722554c5a70a691e1e3c395ec87f70ef41fd4aa389ca00ea4b6c3b512d9208e0df91cf10464da42024a878e9600ea497c92f088d284ec2c92690df12136355921286531d643f8432784aa0f741dc87750f42284c35e88c704765cdc2bd87fd109a5e9cb9a8327065129e6be0969a86931d0c1a4479387821e4cb5d9734925f24bc53b49f184aa0f844f84a778cca48cc154427584ea1012534c105121d29961a3826694bf1c6c1ab87ea94bb04ac5084a558b2e5fca527c4f11b6529060598c18945b096c01747878fee23ac3c34a2786c25842512c27f2e9e1e4a50dc2cd1435288e1ba8ecc943b087486e4a1ba3661f94aef491f84b62602271c3bd04aa138c48f4a1987260e1418445478eea470c203857b0a8d285ebdc8b94942b554c5fc4a0fa8fe5bfc57049f98b6e16e46ec49f58e82639a400c801323927961e383cb161104568ea88d3235a04524ebc4f11b71271662695271b751fe61d987f89377141441849b18dae316a4d2c1ed049126061f092b891db1b5c476497fa2ae175a0fec03103f909a6134947a8f2b16eca51879492a716e462b494f87661f622b6c5950ad924d62dc85bb1685049e39681272065242653b855891db19e437b48db8b5e2712464c5b9119121de009887680471b9c01148d787a22422464c59513611ea6020936a886f0fd43d443358d722bf217ec2fd14bd002e237800a806b00d421b423184620cd2241c3cb0905231e1e089f88e2f001c38b48a584aa48ea177c3e105dd105e31484168dff187c37f47eb874e1faa446c3cb13c9101e1de840690bb0f0435e8792909f0f241e683cb15e520068d1947a8fa716641d380688f63554c61a469f8b722ba22b6ca1d111a1a7c2b688da8efb0ad46154655892a62f2310d8a302f9181e97b848483fb09540fe421b80ba086cc7245b5812a1a0c3c244dd9126018e8d9806289772a2432a44af876a1f62147d2bd2311089e11386068443012c21740c1a11a085c83c4063a962286202dd2452b0e09fa003c00700c6016c060828f138208840cb92c700fa12ba147c0c1000e018c02d829112a60a3c25d44bd8456084488444bb920e0f7412a83b925b6137436b9449124e14ec2af844d26a65aca257c90702c60ee4493811f07ba09542af844d24c212ba110c90707ba09541dc92db09ba199ca248221023e249cb95853b0abe007c257d7fd1f6e0e7a147d8051466047c4ea40c180b6001c03183b92ef5016e003819701d2016c060800700c60a3c1dc8093011e05b40b08167148225fc1fb40c1851e030402d8063000e12bc35f885d0772249c77b816d02c2059c1fb95b70abe0e2c1c6878d05061bc425c85390686605a257c063018228548bc428f92a603a40318a7883ff085c31040c180c6016c00380c1032e03a41dc837107ee0e34be380951dee1cdc16c80ad017612f427389432b6e05bc0e181bf0fa60c5440c92f31f55030600383b900c65ddc02d8ef7032e0dc407483f707160e341c783912f8e0a3c35f8f2d2b6e29ec05d89430f6223e43be86f1095e12ec17b85130b1e16d40ff80c102dd1f4e2cc8aa88f63065c0ff86c9078a0b6437184b90f0a61c4427428f82c2059c046828e87db05840b3828fa9f2290202dc007032e018c02d828f09ce26ec49a428f80c6016c003819707da03a41dc89272ca6166483783210b760a3c2ec8891235251ec4008a2487db) (ReplayFast.packedGroup 6 0x217e27386ed0ee6150225dc6f30cc212ea134c8930fca54b413447478d820efc5fd8723105e0f9406480e101be046c0a287472d660a9c1c9964102dd1d1e1df8bfb0e461b0441786b10c2e0f9406480e101be046c0a2816f0abe54bc1c9923c8a8309a42ed84d991261f94a96426996ba2db41348b5a891f02d4520409d8bae22448d6889307b252ec7d495bb2d8628ec343864f0e8e150442f93db09b20274247494f9aa6253c6124c599326306a5fed51315b916e62dc8ad282f31664a94817897f3434c10e8fca97e7087c11590dd28ba3f425f6c53b2df22fae335855e8d8317e42fd86c097bf1d045d34981859a2604018830693f316ec4fc4b7388b64582599cfcf1f16150c7dc4aed8aea531225ec4bd2e392b9e1c9838515bf61fcb2b4ac7843a28c250ec57330c917be50e8fd0851713f4476880d0bde0a2a516ca2d2e552aae856854322a9274e1c98bdf035123de1db86e129020aa41c9825d0cc261fc30b4729877e1aec5fd85b10e521c8c41786b10de619ec47b4127ade2049c4e94a698e82286a0e4c1c9146128568a7854321511f1e1f28171063a1f1c184495b83f24db2252c4f709e229442528c388c57434c84590b112b618ac7e548e181c2037c1f28171049a23841254a0f8b762f5a470c299038a23823e5c85324820426084855a836f1434aa140dd8e2e06dc06e84dd003604ecc7a8599319e1f2cb478aab0fe25c9c62347cb95ae2eec59941b781ba06dc3e549fdaa6e308a4e3c9c718d506de00d84dd036e27f4003869f0b762eec2b38ada93fb12643d08007139b031405a90308f97137449a87ca939754ac62149c7895e317a49ac59930391f2e06e84dd00361f2a3fccad316161fe459d47cb800e27344e385990f9522d6b41952b0e32272a3e5c007126a22d42eb83b311261f648d987cb31ae1434092871e938f63d44e349cd856a2b424e3c007132f1f0456d41198766635c3ec870f02322c3245acad312422b723e0d5271681037606e803a8d3f2d5452b8adc893b526c47240dd893a037445a869f0f8213724bfc3b50b7a5594c2785d7241a044a3e0c53f306e25843e048b581ba137434f983b30391a7e00d869e82f71f4c1a3817a8d3f001cc19449d8576137206ec4dd0576127426e801b0ba21a7c3d280e9303a41bc2cb80dd1afd1a7e395869f0b26607234fcd7901da362224ec01b09ba00ec34f849d1646165c45a850d0b5a25b4449897e916b0ed458e91570fb1127634f849c8f9727f45a4469f800e609224ec6bb2d762c745928593093a2c943678b1a8ba7165c2c98b468a5b16b44b644dd8052006c56f84dd17d61c5c2cc85d3112246a4c778c7c89bb00a445a417b877a13743e540b1824205ba014c02902f602c438b859731d6018e449836d076e018a058c01b005205ec296836d076e1a7c4cb83b5024a16f42cb85d71122224c8d687e5236652ac7668781059a2fcc387979d0161265e296880b8b7a54aa34fc5bd0d3e12bc5fb469f8b7a0ecc3ec8c588a5b0db41db85970a5a1a7ca95452d958e1c5c26e98ea82f7006c931411380ca29a40bd40298036044c2968029199a0f642de85992a562edc38b8bfc805327343d098f50b3216f42eb88930fca22448d491ad076e00a440589270e2e57b4c778c8c901716f44e398ef142902c62de952b17f257b45f640298b3216f42eb88930fca22448d6853d000e271c1ec95371f5256ecb61873b00ca04ac0148c87132e02c45f6452d95e22b9c57685b70b320db4c758891112646a443e87e515e62edc50783c506ea0a1c0bd8aeb021e540c405812b0e4600a4296961095cf001c57984a5158d044e00d811315ce2dcc4c48c5a942b28546564c5b992e316c44898eb131a165464a872b1921316e8d498ef19392b9e5718af115da213c5738bb715e52b9e2ca859315ce1cac57541138036316c0898b7396e6326a089c01b131214fc64a8c9d0b260f640a7956481630ec4c6a80b102f600e40894c5b95c6001c1608ac696e70f2c5b94bef86c6052c3a783410cda157a5b9d51f1971271ea958bfe907b0efcb63477d89e2324a00dc77d107a006c0cb8c6c8ba7290c639401b832e32742dd801b192213d42ca89c7000e00ec2e98891112646a43f28a23296d271e64e85bb0036324427a952517dd006e0cb801b19360ed42cc8c5b17de1c5c2db98eb0fb2224c44b8c950fca46cc42d81251e6646ecada80ad0e1e1a64af296231926271c6478b7308d30224219846898b7549c649401b8b3205c43ba8c9d0b7654aca9b8bef18fe476c1f182cd06c6183482287290e4619ac00d4c59aa4e32ca5fac6052e751df63be883d032e2fd2628c0b50166301a60fd5271a153036a958c1091170914445980897eb338c4908cec97c7224c4c64be18cfa583a5efc1c730cd28be79995b5015a28ba2f7c4fd0bdd258ea958c4e925b1d044b1477d907a065c3be8bdf0e2e1664c75889310c21f9444883bd02e236045338be11a5e0f8c16683630286576cb0896a7295619ac6ca94f30d7a08dc4968d8897c321f490d874505722ed45488d6b08660e842b7981097bf62c43bec3d70efa1c5c5e8c599176d2f262cc9536951f2a3c856477d92421df24a5d1b30fca0ed47998ed10f0602b4087869912952f1e3a28d5c977713d4a924bb989fa03f2352c6230d492e6e3a0879496af)))) (q (q (ReplayFast.packedGroup 6 0x4db44ec81c9046e0c3c150804b06864e044cf8b84806b0164166836302864bac0fc97e50c1a06540cb85d10f4a02c40b792210ea24db409281210bfa075c8968fd1217a466c86e803508a210b4c89405980b2065402f819701c202542e885030f4a0322070c19500be03140cb85d10f4a29f2058c1450162072202cc195032e17443d2805f04d2058c0b6816904e6016409996a90a6e03844e7857d0ae614d2070c5d10842140c064ca3f22f101660cb8195018a17443d283e5019207240e8805901c214342108b4e81c3072406285d1032a065c3d283e50192074402c80e10a06284a070c1c9018a17440ca81970f4a0f9406481d100b203841308a0f032a065c2e887a517f2089a130c5d10f4a139c23b846b044e157c99980c283a303842e783e502e209ac0e8825d04c21b1c37a86f10f96140a139c26902d205b40b1805f032e0f940b8870f05da0be417a831d04e6072414542738e1e065c0ca80c50ba2005402c84970c7a09cc145c03b06060a2c2a0427382e2173cb8c8b0f263509a602f8195032e09a413981c902660494b35413393f200ec09985cd051712942ed42738b3204841858049129a05bc0a2803b13f204cc145426980be09cc0e48195032e17443d2826900be09cc0e48197007627e420b4273832a065c2e887a500be0f940908273007627e41348197082f1664273828b8bb212942e642738b9e05140648237169e1434c16850884d300ec375917882833544a3f8de480bf017c0ca819702825b640e4875506de17443d2919b233a1d7489641c9a80611120a0c19500be05044fc8755032e00ec38785d10f4a16642eb88930fca46cc8ce874123762e820a0c36f07ca173c0a280c9280615ac2229725305a048404881c5046e0c3c2b185130e5e4f04126405f828206540cb827300be0a2c099c9f90eaa00ec2e887a50b3209a42eb919b233a224c3f287190e822e8202fc273028206540cb85d10f4a12641f281810a7a05140649403088a04840e4816d00be04cc50142f3858230e202fc145280611140ca81210a7a065c2e887a509320604228841d026617443d2919b212e42f47e8915100be18a428f884684e70504139828bad520494441937b0a6e15f49f789cf02c65b92139c195032e17443d2859904e600ec3aa89f90bb2224c3f2919d0e821d144a78ba084e706540a081970ba21e9424c83e5030214f40a280c92806111409081c902da089c099d097217a3f448cd810500be04cc3ee9211082e45449f785ee844f16643b98746839304840b7823705e60c2a0a0c195032e17443d2814109ce0724b5481250e5a089c1398a030976280c2e887a50c5509ce20c90a52e9215f4c63953302c2024c4e741c982821c3c0ca81970b325c94c16828b007627e42eb81c9112a1ee4139428b89ce0f940b885cf028a0324a0184450242142417682f514de157c2ae9519061e161c289841d117618dc2624141832a065c2e887a50282089c4fc85cd0976065c0ca8141044e27e42e687250e5a17443d2828b0c5744b45f9820f231a55b488345cd8b321dcc2ec4227ad5206dc22241418e1e06540cb85d10f4a5c94c1685cd0076150425d917909fa111c896919d22d6150c85e814102c2080411345cd832a60b4b9281970ba21e941f281810a7a173c0a280c92806037c0709633088a046c284816d05f2157c187845109fa18aa284c237061e042225dc16d05f217ba11bc09302dd06563ba83bf032a0b340a18363123a57cc975825b03f2046c3e342259aee51fc6914195832e065425d803b0eaa16dc11b85090ba2065425d8755046e03142e685db11261f940cb803b044a0bc48bb82c1143517361b783bf0eea140c04a868311c262da11bc3bf107a2fec36086bb0e521c8c41784fd0dda1ac44979549046d12ee1b783e50b9e05140649403139e0484048984a832b065c2e6803b032a12ec375c5b70a1313d427889ca860700ec2db85990bae2244449877323521f9427a830328fe54b460c44bb832a17340cb803b0bb61dcc252c8930fca22448d485b7060651fc161984c86070b0c178c7b11aed089644891a9044909ce2db82c3309a0d4cbed42258b6e51fc0c9984c832b065c2e6803b0b6e0efc5fd85b10e561aec387819509ce09a4112840b09921314c638493017e011420584e72a661292134c4f112c508962c9898d0a0e4e1a0e4c269269506560cb85cd0d760efc5fd87230d8220bc35882370e1e20f43aa803b07ca15040e4816302da0be41788fc122ee42b48698509044a150c0ca916f22aa507c13942f189fa1bb44978ac70605072625d816102ce54bc17881c922ee42b48698543140a48848aa41c989fa1bb449781c8897712ec37698848b9b065c2e686eb141f258427a84f110bf0b0462146eb8dd616640cb8a0f10bd14261df877507ca05c417682f9073e0a642844a0f818a406c161848f179261da3b9c893113a1f943df952d16ba18445ad46eb8b32500c1f280c901c2037c08d81450b9e065c2e884e70a061f2c00c816f0ee6217c062814514fa1bacc598a6f266661ea3b9c4e7077e1dd40cb83e502e20bb417c839f05321dcc2cc885f8e8e224c3f2952d16ba58645b047478bb2290c50745cd87ca03240a283bf0eea065c0b8883d17f61b0435d870f0e4620bc35886170e8e0bb417c839f0532217c379865d0b99) (q (ReplayFast.packedGroup 6 0x4ca032c5990b7a175c024836f037616f444891ad2352019409d80b1059a0f840f69763123a0cecbff802f0256096cbb08184816357b4c778c2480cb22448d481bb0b32012416d802d03ae080428d80b111261f9444891a9235a16f41e8947b030e06244c78065025a243a100d88d184506966198739185104ce4e98725143104665898b5528fe2d32058cc591849026e2cb859318b900b601a8119005a2b7408c802d006a04cc19e8acd079a1664a9b8bb7159602c456b402d823204cc2de85990bae22743df88930fca22448d682db067a0efc100826107960e9ca8b919f2342626c94a825300ca04ac08781050072026c1a381a5005a2edc6124261986a30bc10ac3d9176d08062de85990bae22743df88930fca22448d682db067a14f405898d107960e9ca8b919f2342626c94a825300ca041401c809b034b04dc3ee87ab034a0b2c4c74119826600d4160811881630efc1b1877504d226e439182cd2d324f5c48e83e1029621fc0584119867a0462016c2cd07c226e4016895b0675075e1f082008267075c4058132840307b452941338b32075c2de85d7112646cc02489c7080254dc09989fc83af00d40eb88b50f81075e56a8adb076a16e43ec4049809206ee1df80350376498a0dbc5bd2a4a13dca9395251b4613d44548db880ff1c3cb41899680b3224c5218ad280930164092807f009200d40db83b706da54bc16682010b7a075ca958c2307a2547c62a41d78b7a165c2eb8893024a0edc1b6952f059a0e4c1ee81d707a2559406596fa83af46cc3f28f332376075c2474201806a080456182bf15b5080601a8059024a01fc0db836d040259ac3879682840300d42cc804900b2049403f81b7076e0db4a9782cd159654dc56e41d78e1e252a0dbc599036e16f40a9952b0b7a175c44991b30fca146c16d896512fe1ce48dd83d118521c3cc268363129506de5668119a2ae54aa02cc0590b7a54ac03f80590b7a04640a9804906da0edcb2080590b7a04642cc85d7112246b444987e5059a308c5508bae82a754ac619411980b216f42cc85d7112646cc03f80490232054c1b683b72c8216641e8956501960c441ee83932df5054e1ee836d0b7a16642eb889323662244a95815282bf0c1c018826882a716f409982cd28d6271a099d48918390466a9580c9a91230b202cc04900fe032409d8087006a607c1db836d07ba05840b380592a5e0e4c16682d12c5e5bec0ca80cb054e47b42af951914de23cca2b8475258e131c0908681204e3fec109826a819300d42e985b70bae224444991a90fca46cc0648b4728d22b6a064c5b7006a174c09983b706da2ff40b0816728fe032408c8aca8267522458e407f80fe049c2cc991e824f0b0c1608b6280ff0f9c03f4121816a02cc568404980920db411340e189e2035c542407f806a607a02fc53b0402198424340498092174401a924b1d7a067202cd3ef146a0c2a024c22707ba01642e8803524965cdc02f8049024a04840ae80e1053a3e6454486e105420aa4b928a6100fd03863aa813b01c214ecc42826127fa28c2070cf9927fa085203fc3dd023647f412d82fd086e1b84b824049a4965cdc1ee816f00fe0524a0180e12cd61cb4392882f024e054c51682a911ee09740db853b154e0122093c3dd300a03947bc81d704b61824b81843681c3049c7cc86e101c23fbc154405f844e174401a924b2e6e0f7402c859900be04cca01815f024a04840ae8273145a631c14e828b05890a7629d855f2e4a5acc2fe965884e70574092805f0b32174401a924b063609cc03d807d0abe5c9414582a10dae47b414e81090b0658a2150c2a707262b9cb1286f28517634c27386e50bb20a9c4498393295509ce01a811b23fa482412d9629032a0a9c37286e123da1b7453784cb24b209ae27884f51789065629d8beb0401057e2e880352496016411383dd0266017cc69859902de057c286966b0e5a1c94417819502a60aa42028a1d128906560a480e5032a096c15341958a1a052429d8201128a19842b9819509ce121c50141958bb225b4449415f806a17449258059044e0f74b9b813302de0524093815f02a60aa41c986e528a60b120afc03502de04ac02f85990196545445a8aac826700d4099807f02dd04ce2cc805f006a043c092815f318e62dc03d8ed10fc61f948d691a9112604cc3b48a430ff1057e09d803531a6046c12d8194824f057c10083930dae038203fcb6f1ef20e2c167807e80b3089c2e8803524965cdc02c810f024a0574134802d073a0e6c4c0870f133e24ecb44805e80b30b3448e83e1006a26e49eb816f2d323de49f781b90296601418e98cf00b21c9435a812680b360b4227826b310a0162135c6ed09021a1202cd8b9090a0162134c2cd123a072408d4261843a2cca03fcb6f02b63de4c15807f26c5089e2e880350339057e7bc815f06110746c3f8684839305d448f41958b32175c44891ad235204cca3f97a51565057ec168013040104ce5628ba715422f5a070d63f055617e4c16980512f103261f082cd005a247497581f913724f5cb4c8703006202c60dc88ba80bf2f54a938b6a80b354ac5af40498d8e057a01ac059032a065c01a82cd2fca0d8cb208389070a059c0a192eb03f218342e887a500be0c2c024945d03924d7a02fc167059a0d8c0a192eb03f218341f281710e06) (ReplayFast.packedGroup 6 0x2740eb813b0a1a08642cc89530bae224444991ad12da04c210cc02915922b6c10c8ad2813b126401a80590052075c04e8ac907fa2b6a098cc55134631aa08ad497022902769a58893236622448d485bd0b320b4c3b783b50f061e04311809d026213b462b42d3b1de31aa098c0290262304a0ebd8f503ad016640580588367581c852850f0e610696517896c8223621c869409b8d9222aa02cc2ed0b32016417c884280b3016401a899680b300b402c81d700520eec3d085af0f1e53dc39086ab0cf2026c1b885b5012a19b4303824c8137075c016803531ea02cc06287a1034a16bc1dd802929ce3fdc0d98ac50bfe2ae202cc03505ea00a401a809b05a6166408884f700b10446421811111b9016602c8b5485eb549c59442ed806a0692088c0350b321ef4432811109ee176204dcb0301362bda088c5650b762ff204dc4f700b316eca92402d805a0164088809b18ba00a46058951189d0446016803500b22b542de80291816075cc7a8c450b2a044202cc02d00b20bb4014856905e90bb60eb98f500b2164c06286d103ae0bb4c0e84dc83e313d4a90415383e2054a17ac5bd095e304202cc02d00b106ee1ac876a80b300d40148ac90b265d0c3f28058805b0bd40eb8035005200b40dd95271ba25cfc68141bbb1ea16f40dd952485f323743de952c85eb0b4c2b480352e7a00a458085bd18190bb63d083bb1d7a05b453e42d383ae63d406287a1016640c2167c7c9068109be167826f1fe10b3e4a390d6859743bc8a3935721510af688691290a3e41fa159c07b00bd0a86bd293de853b18dc39840698b7601a2145c68b0da620744604273857a2632034c3cd00d109ae1c0977e84c336546c4979b19d9094e1ec83d5193904f609e82d2822313d408841d7806a498a0d2c0291592549c57c418b85920d340c5418589ba0d5c3e9412382ea048a085c12902e6042a09ad637244d048e2d6858f0926281a01ac197026a00d401d85cf028a4c6c0c281d70246283c2cc873b0b761764c8588930fca54940d24123826a00d401d81850245089e28685cf028a156c98d866902e21dd492884910df60c548c18b4f097e4fec1c088cc83af065c0c28035007604d4526822703ae048e2e78145263614342ad81710eea16bc2a981232d8a0b4c5a7807d014e1cf2091c5cf028a4c6c0b8850d0ab616bc3ba85530cd2031458787530a6a14c42fe860b024610ac4ef849708d6029c162422792a6054a0ebd527016627142b68dde830b065c09a80350b5a00a401d85cf028a14342ad931b030a5b141698b4f00fa10648528315140e0c6c46892f309265f220c2c135006a00ec2e78145263614342ad85ad02e22c3c22683152306154c5a79475098212b41624035806a06140eb84f509e2310a0f8c4f51899075e0c280352a4e13d416081971ad9064e3f2889331d506160cb81f1006a16dc0148153030a24cc0eb41858b32240460141538b3200a46268c13022316fc2ec4035826a00a401a811109ce13dc2788c09032e054c62a86bb115e309c4998c4082a703f461c4111832e0442098c5b712ae31aa088c5990b6e176444e87bf11261f94448887d243646a401a8135030200a40c998e91472044401c80af030a51fc3a0893302620ff40a9413192ca16dc35d88af1856309c2a48433302215bc2f980d30261061629e8c350c220b0c15d98ed184a2db45ff83c502865f940f68185162a1c2c3a886d7054d064e60981931805080607d846683e316dca924131802204c20ebc029185217fc60141bb89ea293a0dbc5f917c104d609a8197036e06ec0f882008377075c6c441b7837605140cb8135036e08042cc80290582302c62784f11486642c44e873b05861efc5b28627030a30720ddc1bb026a065c100cc2d2a4e35e20ddc3e7037600ea0f8c2c117ee248462741d798be0acc66041bb8b3204d41fc81b798be549c6e94135837606dc2dd81350052065c601952719c506de01481b70fca224c2c98197148d06ee0dd801b2e861f9441d969b00365d0c3f288930b26290c51541bb8b2606ec0a181d707e6164c01482c1181213c4c85873b058606145ac41d78b2600a40db87e51126290c1608c568377164c0dd83f3074e00a41608801180106ee2c98029036e1f9441d88930376189c5c841bb8052307c60941b7ae8651a4609418586d2542203fd45d061501960d4869680931c644b3402daa4e2cea014c59905b600b406e801b005201249a588930fca27d45fe404985b600b449a8028806b16dca95402d805a0f9c113402d805a06ec09d85b72a5600b40dd813b0b3201241b78065006a2b6c56698eb076e224c3f294ab059a2b2ca9b8bfc805b00b429f850d00ca049401a8185036e01fc9bd41b7830a01240eb802d0a7e019401a81b70b761a7c59c41b797762c2459c952d2d4251f20c2c5990092075c016853f0a1a019401a8adb15962b742dd947d0ace23942968ad0825b234c46e91ad0f7a04b2099c7e5016104b60c380b1a35a1dbc0c481a7022501962cc81bb00ca04ec09698ea80cb00d42e8819d0b320edc016850d025a0194024836f0b7a04942ec84e702660ecc05888d331ae1e0c38786992dca0c2429b937b038e0b44922882f2bf102c6024836f005a04940588a4d246e2942099c02d037606da096c4d900c902c61ee83b7235246b4bd2876903e2))) (q (ReplayFast.packedGroup 6 0x22448d480dd01c20f7404e97a50231038620e83fd083a4d2c44891a901ba51fc44e87bf2d3634b206ec41d269622448d491ad005a001c06e809d1aba57b408c40dd883a4d2c44e87bf07fa36543138d5c813b006c38b83b9121a4d2a034c06900360f8404d802d083a09541dc81970b320eb49a588930fca47bc51c80ad240602740bd85ff0d7e2cda04ec01b24061afc4a4406981ba1074499841d07fa0374034809b0bfe10749a5889710b6224c3f2889123521664016801b1aea221c04e86c91ad25ee427b8d7f08d22eca06ec069013610749a588930fca00b4003801b0ba21e9420e8599075a0ff46ca894906ae0b0c04e8be91b6224bc6ef83690866445204dc01b005a166420e934b11261f9451c80ad118d01a600d809b0b3201a406e85bb0bae2244449889d23521f943df83ad083a28e4ba1947f015a0504016832f237e1a641bf92031a4d01a604d859901ba16ec2eb88930fca5d0c1d6801b005a05e407083cd00d252ec15083550d925ee45ed4179803600b412a85990b76175c44983e1077205ec8f78197168d038604d859901ba16ec2eb88930fca5d0c8d991d51b0d037604d841d090a0ff46f2409b883a16642db85d711261f9404d801b005a0f0412a86c5086d026e00d84450b32026c09d85b70bae224c3f280dd005a03841d183cd00d252ec1aa86c902f25ee418d4179890a0a845ed40e181361664222813b0b6e175c44987e501c205e208cc197023105e6222813b01ba121418f40e1888a04ec3f280dd003600b41dc91ef0bfe12146e040dd916209cc0dd409b81ba107449980dd0b3216ec2eb88912352224c3f2841d28fe03842cc80dd0b76175c20e8891235200b400d83e104aa095c4638765009e026c44340e188ce006c01682550b3216ec2eb889107ba5e948d4947f032e17fc58440dd8b32006c016841d0b6e175c44e87bf01ba03843138185118e1d9402782c3259a22940bc4185890a354a0bcc48517b9037601682d30035034e50b8cdc80c71c3c4c0401b883a018c0cb818500c6006c499802d030a037403181790036324c1d9859914861afc4488893112a486c43e87e50f7228e4c748477015e034c1fe8c9a81a7324c219859907661df44cd85b723b61c3c3a08b9b0ec6151436686cb0ce615bc28585f70742034c3d9418580c605e400d8c9d005a0f540bc80630036166465d8a4311261f941ef8cb1147202b435f8821074616dc8ed81850e1e0d5c1bc82e681bb018c0bc801b0b320d0c01680dd079e0ddc24283cd196632fc1508a42879f0d0c0bc80630036476c3878933079d03761a1817900c6037400d43b38bfe32421bbc77d1936129464a434382f2018c00d8485198105e60bc802d09761c5a18fc5ff1add05e6031801b06ee05e20ddc77b088a04ec2db8597006a370a0bcc1790576018c18f8197005a1c5c2db8063003636542cc83c10d8a476c387934b1122224c44a8d8114ce486c43e87e50f7228e4056966d1ad6219c21981bb07421b245da856f11f2151437d82830e762ba4193431f80c6006c1a1802d0e2e365418f83b282f30aec0bc4485890a5d0a1a1c19700c505e601687170b6e018c00d819730ee35dc2cc81f1147103862db8d8930ee045c0bc406380c603841a18af109ba0dde01683fd0e2d0d0e01680e100c62bcc26e871712662b8c51b98f501bb17fc1a14063805a1c5c1bb859713ea0ddc070802d0e2e165c3bd83fd31d603740318b0289b316dc3ec4377805a1c5c1bb84bb87ae2f421bbc71701c22d541bb8b3931ea12ea1bbc5990b6e13d415d85d9164a22444498a370fca21845a483771685038626c802d0e2e038429683d917a114b626e83d587fa3332070c02d0e2e13644b887f711d663bc4b891ad11220f54070859731d503862cc80e11bbd136626c8935083a14b451b802c8a5b094c5e889891939142632788bc89db63d40ce44d98b3200b438b8935042a13743688cc089770aec59244af877a0d8c0e48269059a4f5c48e8ab6894b16dc4b444858fca2f8a23bcc8f0b3263a451c8419021e02b409a446787be348a222c007005910de1d691a702f90cc612a83b924066394198441d8e2e00b220bc0b51851101655096bd1a5d0fe606b89c315410fce05689c0879f257464a43b392ba36221ced0612076150c82b43438eda32aa19ec4f513ad0c9e3a087451a5d0c7652c8c9d079e34ba18dc893113a0a843f287bf2e86189c6a842a1875a224cafe889c826704cc41d417b8b76166415040dd960605ec2db80dc82f72c945aa8b03109e05ea18ac363080d048e0918a0684d30d8c13442e98b5a0ba2172c3ad05c90c0e1f0950485f3167453141318afe04c217ac1cb10ed008e36d802284a70f2c12942ed87763af2169d8f5064d095e0b989f0843305c44ac41d789ba31e202cc26300b1037616d80dc836702ec12b41a5a3c22a4a01bc457006d054e1e097c2826315dc478403589ea548439c402d806a16f402c802d02a60f642cc802901c2310c2ff8c08806b00b401a805900522b245688ad3075a287c464409d883263a451c810f015a06ccb038637026900b616981d7013a16640168059043210642de85990262176452184e701fa3152098c5ad1122224c8d687e52366069409842d383ae0274016803500b22b6c5dc8ace843330e44c98c40813b00b42d6803500b2) (q (ReplayFast.packedGroup 6 0x1c9e3a28bde8e47443c88d84a120111b5e1b1958887330e6441a46038a2e1cba2ffc7410af70f34b5144e580a24eca26cc92d064e363a1facd81296e35ea1cbc55113de163a0afc2cd02be534a1b6cbb3170e5e6c5d6433f89fe1be20dcc19b072e0dc41b3836d0af6017434c83f502da53dc19f81b909b10cfe1cb836727ca13920dcce9b067e004c0dc44e5873205d40b883dd054e01ee03d80e489b305c43914397872e47f2223d59903720e641c3805d0d3256fa1cbc399070e05c41ee807b00e25cdc3d182a70dc228f47cc957f0a7e158cb6b98c6867f3a6cbab95ab1c2e084c6ff42fb872e00c418242f785720afc21b82d3083909663a1860683770ee4b60402bb1ea270425280ad005601642ec4143b1ea008636085d908d2129438d91bb11a646a4a4c84d8800f047c0108059000e0d1c0ce802905760d5c0eb4021804201640dd40218042047e02c86d680430d1c010819d00530f840f681432fca5d9c58a82d501be53a4436882e8043016426d8029023e050c1f1847707ae16ec1d68347067e13d406c85c50d9e0d742e8802123b6526447288e90fca1eec12c97430e4e187212cd1db0d7e2a0427a82590e6a180c46882f70bfe025427285cc84b3476c35f84f507c605c423b861711f20964349938111a20bec2ff8751088e17343a089aa804311dc01085d2867f0b5419f874d0bfe0b3c3b68afd0c391ca602a842e875f16941d747238ac615042b58549292e14fa390d2830b251c5e23d804b0859001e0038abe884b001c2124711800e1f12386c007136d1bee003886e8697001c1a546f1800e343a375c0071ab51b9600397848daf001cbdf46d3800e485a368c00713091b160038a988d83001c57746b5800e3322358c00713591a9e0038dca8d3f001c6db468b800e322a340c00719b519ce0038d3e8c9f001c699463f800e34aa315c0071ab118a60038b448c47001c6a7461d800e3612306c007197918260038de08c0f001c6f145ff800e362a2fbc0071bcd17ce0038b2a8bdf001c59a45db800e2c422ecc00715fd175e0038b208ba7001c6c845d1800e35ca2e6c0071acd16fe0038c0e8b7b001c67f45bb800e33a22dcc0071a3516de0038d1c8b33001c6104597800e319a2cac00715b1164e0038c528adf001c624456d800e30c22b5c007172515a60038b7e8acf001c5b44563800e2b022a4c007174515160038bb08a83001c5f2453f800e2f9a296c00717b1148e0038bca8a43001c5df44f9800e13e2285c0071bb513de0038d4889eb001c6be44f1800e2f4a271c007195d13760038cb689b7001c64c44d9800e2cfa25dc0071a0d12960038b50890b001c6d64477800e364a234c00716a5119e0038dcc888b001c6f64437800e332a20ec00718d1102e0038dae87fb001c6d043d5800e36621e7c00719450ece0038c3c874b0f642e481e711ca1fc4ac081870e7629721d0c59f134d0dde038963486ab179c244421d843e087470c43438e661c3219ec6b92fc5010e1e68042865f279cae1431f8eee1de430b431b8166563a173ca7b2d0e473a167c0071b265d346c84133879616941d39295111a04cc41c42ab90724a5205bc0b7164507360e68afb0e322c020e6c71b03990a3e147870f11324af48c5427384e607c2150c00719e62cac6998a791b5d09ce003963084af2d2c12b916f08c2451a12bc465313d08960038733163d085600382c1181e30842918c688417001cae24201800e0e920f8c0072c8d06ee0038abf19d20d645d84193800e58f20c5c0071ace0d5c6794185830a2f6c38d8b8e830b1c6438e8b9482f71b9c3534179800e58520a6d5ef0c2d050639886b92e6904e6156836903e618fc167411f800e32645728b20816f2c6458d80b71599046606b818a81df035c7ae40e1af7207b41b480ef105d034e0f69768813b3cf494c82f8813741c43c04069800e0aec6744059800e053201bc34d027100d61058036805b001c5394029800e592a00dcddd000f006c0168029077a095420e85b700b205c41f296292baa278441791f7055601ecb3d80df0d321af42cc8007006a02b4b48989b067a548201ac255077a14842714007806a00b402c801b0052278412a83e502e20ef4b1495d5105e0aacb3d86bd0b32001c034841d0b6e047c4b085d9112246a4a3f82250ace34b201ac02d00b2006c01489e104aa0f940b883bd2c52575441782ab2cf61af42cc8699083a16dc52685d9112646cc01a8a55074e026a01ac02d083a16dc02c801b0052278412a83e502e20ef4b1495d5105e0aacb3d86bd0b3229342ec88912352001c034811f044a00d46ca4069877a57cc0a183630c1a1874b084059805a00a400d811f24c500b600d802d083a166402c82d301a6065c04e8069042a2c02069c059003600b41698069013a347a02cc059083a03840698567076a1664c7d8069137a338c3a084f1065e136c388879481a703842cc841d005a01a400d811919d6342427898a732161b243a582c301a504662cc841d0326006c01688c7015a03842cc841d02fa0dd45db40e18b32006c016841d00d233b41d38d0b09e2290c44988970fca46cc42d989b23425864056810f1a02231c35f8d1f23761c3c0708d132cda54f467b840b08660802070c4d9083903761618bc08137373c0f8894880d3026c034801b005a107400382552696) (ReplayFast.packedGroup 6 0x6c01b81d70d82026e35887a1013500de01b801b01c2065c02c8145028603b4b1387f10f42051e25d80bda36647542854037803603840a2819700b21e84042803703ae1ac404dc1150d6902162ec84a50bde5d1c1ef4037ac4e1fc43f291b3006e16e41ef86a6806f1694421809a803701640a285b70036119c1ef87ed11be1e848ea84448037065c01b80e1086e065c23480590b6e05141f780e9003606cc94187f10fca5d0c303813d0b5a021401788190122070405e97d6810b0dc40a3808d03e60ab41a0833b0f0a021401881c30e160e5432e81af0ea223e4349855281c30ee412a8189247606e43c480e0828b0ee449381888137176450485bc804700dc04d819700b21a0431f86e514be008a04dc0590312001c0f0802301361c6c2db85bb271212ea04dc18900461dec3d2805903c2001c01b81f1042a051401d85a51246026c23b41458b9e051410042158ef60164388874707fe15944914201a63614342ea869525e644c20f8c77b0b22248c3e24189832e00de02c81890bb211a42ed802307a60eb48ea8a5f11a6175c3a183d30ee20d3416491a9104a00dc3ef879706461b0412794fe8313016437581890d0213dc1009608831307c4b8a80590b6e1bac505818904031fc48d991d5004507c601180d700b207c406b88d32352532400d41f1a3aa12ea0bfc3bb124d054e3a08292822b0ebc08a40c78f3e10e2027c07d278d00b60a5874d05aa4c6c1a14023804600b4063805902fe0f0435e804f0f4228dc16998fd02a61c3c1c683f7068e07c415c856b084a5f7429641f18d161dac0eb404f804600b4063805902fe1af41e0834b02f2231c3b28255015a279cbd3804f0f265cd49668a2d10ba0f142c887910ec507861d683a70b7505fe139805902fe15bc2df8599032e16541e889130b2505fe15f80590ace148c0f885490ad6065c2b183d1122613c2063c023005a13b4c7a827331ea1c1c0bc402d8046031c0f0805931ea08ac38382010476001c0bf802d044e1d8c37283eb10761f94a3482590c4505fec7a822b0e0e080411d82c131ea08ac3838201042a077411d83e5000e18fc27a84770b760b242e280b307a61e6496a817f11d2093c30e87bb054a0a9c10d822701961b2455185cc840308041d685ba842b001c10a863f09ea11dc2dd82c90b8a0f4c969423b800e15b42cc859327121072115d8f5000e1aec2d8822b0792016411d863f09ea11dc26d85bb05920eb43b88a25293108ee02c800700d20aec1d1868b09ba4e2421b422bb1ea064a0f0c02309da031e01180c700b206743d083bb06e20bb41fb838d03c228dc35e82830476279c16b943d245e1b642da969483c306741b880c50fa603a40f0821d0f963f5210ec595056a1b020f0c1e1056a16641a685be83c31a2c1a681d6818f065c06381e10c7e174427a87c90fc646a4a45847683c3001c37281e1074626d434f938908cd078637289b50ce5031e0cb800700b21a042de85bb078e26d2011c023018e01642dc40c78ba618ac06381e10949086e27e80952ee507862e983a305920f1c00382c10576165c35a83e504aa189c3ca8839054e20940ee83230e861112063c62b14f21112011c0230c560dc40cb84a507a2078402c85b9075a23f4164834d064a18242fb850d018e241c2cb84450ee61d0c2e4821b11ca209c8ee421b80b216e41d687e51042206c1d58ecd29ca043c38f86a6818f01642dc834d0592129435a844507a21d0c2e49627018e1fcc3fb882911d60a520f0c62b032e12941e887b30e8617243cc88eb0fee0784b1386b483c30f7402c94c30b71008e02c87f90a8218ac1a985b9059211143a182b104c60ee440083dd04aa1b4c0bf86090436078413f89bf0376008c35c89e72e56027c4ca92cd1032014410e92f30a6d087686f822b1f2907863fc85b90c5611143a182b11002098c1dc82550da60b242a0835304360f741d683d30ee61b1410e8ec9009e076430c85f90baa58fc8c886c90a1617143ce88e511ce208440d88292f761a2419187130d4607843d3421d87ba639490189d504f2008cbaa82f50ead086e12a83dd077206c413f89bf0376008cbd389e704365cac4ca821d073e29c4274480190021502158c5410b2e0ac422287f90c560f740cb84a50b725fa42cb42b185621ad2400c2b90d691fe62a082c30ba51fd654f82a48fb302a41cf40d989ea036426d47d3816a02cc2b746d38b2e02b405a82830da61a9a3e5c0d501ae13723e4c05907be16ea3e3c719119512a624684eb09511f162e987470b5a1f042e8474780b21d1a3e0c3b500b23b34ba385ba8e6b29dc9cf472db0b61cb439a8fb88f731d045e3474994d21fd225ec5fd0e91081e25e94651236081c4bd47b38f4611121a2c3e106891ec602c85d30b720e8c003879505820b0c2cb97b90a811e56364844513f6142a0f8c263058207c23c7d26931051e0e3bc897c8efb194c9c144178166105a3bcc4df00aa46da3bbd01922c6129c89a41cbac36072caee40b98cf602e21e4c3c909b60f5c23b43c9879a0f2421b406980d2075a3b9c7710ede1112306c1d72e8618323b5c8fd0c191d8e2dd863f11fa1872112c7a504491d76bc68a9a8e8f16ec30e979b0ba51d1602593248e7b49d4214804b02dd1cd622c8fcc8e5b11945b9472ba1e244142a1909e8e5350fc18686390e51))))) (q (q (q (ReplayFast.packedGroup 6 0x2f40a18cdf065635a40b881e71ac105c606e81450b9a02f40a18cdf065635a40b880ad1e661f8c10a81c282e303740a2814319be04bc38780bd02e217342d384cb024a62d20b8c14501ba173405e814319be0cac6b486992b52009c61386bf1abd050e0c0814501ba35840a280dd03e235a4097870f017a2c5c0a18d5f23b6309c05983ad0b9a05c43f887e502ee043c9bd857d13fd07c638d812e83cf17142d2812f0e1e03740a285cd017a169c3b88d5f1e221ce424687e90fda15c4431850529aa12a20abc1572d8a27a448a97f4825f060406e8145025e35a42e6879f01ba051405e812f1ad22c5c0a18d5f07b2173477b8c271ac20ec405981710fe21fdc3f288eb02ee043c0ea94b71ac9077e27f86bb13ed07562e5850d086a4ac445b412f828a03748dd88d3235a060409740bd828a03742e680bd0387066458b418181ba05140cc85cc817b051406e8d630b9a172405e8d650b9606046b4871900025224bcd968311a6337c61391ad23525724b13947d0b1208ac6474181828a037405e8d650b9a06040e0c5cb13fd060606e81450b9a16ac1ec8d5f0f3e077c61383b103f902f60a280dd030202f43f8812f82e2358205ec14501ba358c09780bd0b3e1f94a898b67184e1d04a3c94a11ad203542a38c8e83731afc27f98fe825f141c2e4814501ba167c3b8874b2bda04bc3c387f10fe6207c903854b09ae3582070c5cb23da03820a2c19b028a02cc1d881b90fe21f947998ecd090a63d41ea41b98336102c0cd819703e217ca0c5c3d12dbd05c606e89a3162d051601083b281bb051406e8a94828b0b0406e8c41040203740c58b2f028a52e406e81b9031636c40ea81e70fe205c20a2c0dd04022cbc0c581b90002500c25780bd028a52e46d84145879603740dc818b0c220d4441d9827028905c6b5e8da4828b079c6d440dd828a03740b894a101ae0bca0b8c20101ba07020a2c2010e7605c40a280dd239a0f340c583e70b4a0b0461c8acf01ae268cb6f8fdb0fe246b461b86c90fca46cc41c85a909fe1884ada91bb12ee02b434c870f058630142658aed2cb61bcc5af8491017105c60a280dd058230fa06ec0dd028a08ec67a8171165a0aec6528349038505c60a2823b02e2037467a82bb058632945e083e512e508ee11d80bd0b4a0ea41e6818b07ce0d441ff87eb10d2609c9c485c10e1e043c01d91b71b3908ee11d824f00020b0c15d831516e9093e11d80dd05862e2211dc1bb01ba062c15d8c6f03325ef457b41bb86c20a1206ec3cd14be051406e8201165903760a282bb194a29e405e97bd01b905161d3818b297208040a281bb03830b0456741bb86920aec16080bd17e210041618b5e828b062ca5c81c104020f340a281bb047633c20ddc3cd06ae5a6c41b81bb107108ee57b96df19dd07060c594b90f3e20f427f80c707ce0b040e0422ba38602f2100c19903170b0402c870d07ce0ecc100848508160f340c5969b136a20e41ea91ad23520ff4b0494990be61c1c1e7420184020f34205420194be1c320fcd19b231a1d6c8ce41c1984e30144998c3a8287080424c8143017a1d0cb849581007623ac2e5850d0fee5b0c0958a110ab61754334977d0f05050e100814301aa528439d87410076052c50841438382050c64741c1840207e410a87e300020f84115961919be0704613422b840208543f183de842b17241ec91ad23525b0c3cc98ef02561cec508803a840307e40c083b30e1a0b6c01085cd151a0a8415d8839246a0f3a0fcc1f911ca1fc410085c92d1e0f3ca648769017a07b415f8520840307e43f896c3025623942e483d931de1e64a78873b0e861b2450880bd00765a3c65082bf06ca2ef20fed6df1ac107e63f2955283e3268c1fe41c3817a0f8400081c1ad1612ba0ddd1ad07aa06ec0cc8b2683775af46cb41b9881606646d581b91ad62cbc0dd88d7017906ee0dc8d6b165e0f2c6d582c317860da415d8ca703764cb40e041bb837235ac6d58b2f081606ec1618bc306d2070c1ab8cf7059a13fc0f6976305de590cab0891d2ffe12f46208161088e00bcaf195510486096c6d893ab24ae26020e1cd6b07960aec65381c1235a0aaa0e0d5eb2ed657da0ddc3a70796366cb6f8da48373066c20540b187520f341f588390b92223441d87e5304e169452f80b0835f15d4c8041898b9609920a3d63f30610516059956a82870e9c1e596df0576327a076d43931b1038648580812735034e0e782a8817b02f4690819b0c9d02f60698b07017a34da069c1990c9d02f669880ed1902193c1e696090fe246b441c82c1182e52e469a826723de46fc1de8cd0813710acc928428810b227c31e88bf0a561244215403787c2034a015c02b0d8210dc35881148057065c26d83c914bd008601180370056008417b8444804300ac02c85b70042475446e87bd07be3ccc1f984668057008412a8145032e0f6c02c83b900565b5c0fc87a1010a0a443c4884b0ffa4b6c3648fdb29e2035c47291ef0a1502160fc825507b60ee40dd8331017607f2015c02b0f420212010c145032e016404d87a10041026e01b809b057210da04dc1450f42016404d80ed2c4e051c3f8409b8136075a01bc197003614fc02c856b028a158c01b80ed2c4e1fc43d080bc806f15ac2b483dd04aa5d44bd285410fc65f141ef8522803701640a2819701c2) (q (ReplayFast.packedGroup 6 0x1ad421b83c907565a6c01d89b51076138c3f282270c190366014819700b201a40bc81930576036401d876d0c3a001c1e48477059e16bc42e870f13d5036602c81e1000e036427a802308ee0f8c1b496c50b8a1b3c359977106ba174435f81570ba60f0411391db145250f409c41578ef6089452d8156836309e40eb4029833200a209ac4d905821d22014c1350052008a09ac19704e6082c003813507ce151209ac059032e09cc0118255000e0b0c2dd81350d7a1d9410c879303620b1c172861c826b01642dd87b10e8e475438d87c111ba5a242e887bd021e1afc79980ad026a0a02105c20b08ed0f9e02c856b04aa0f340118a5f136a1ec4be28522808f58bc04b8745008a58dc0234135a98204d2033c4d50ca6019c14b88e286ff172c92842c9835e1a82145c87106e90856b3a860503a102be6268215015e15bc1d3969b323a0b0c6038c1905922d840cc840115a102be622856f0b3e20e441d91a90fca5374c4d8c47015e172c145819915a10a2e8d491ad079a0aecb04958129e226ec39f828a842b100c16b8c0706ae15bc1f3819915a20dfc10a8838880715bc625819915a20e94440874102750ffe85191130a8644aa1fec34709390fde3f891ad293620e453243e587ca459a1f9c501018d01262ce804887df124c05f422f8daa08ba15bc1bb056e2c720ddc2c115aa06ec5a4434f8b9613fc373829f08ea22e4b3942b7833618a20ddc62929722d1c1f78b4703762c341f988df237656d43878699069e010c05696e3280e2af415b8aea869f0d1c1a7889b15790fce3df87ed06fe3ccc1a3834f015a208c55e43ef95f60f3452f41bb968e06ec1618abc872b4aa41ca43e591aa46621efcab117160f1c5c643dd8e1e46dc0c243db816a2c621eac17502e600621e7c57514de51d435043c7816a035c27581030f9a1f3c8d687e5144658221ddc2a930610ee68b3917505f64532116c5a7045906462e5819129590ece50a9134875717042ff43a388a219da1cfc45108290e6e22884128733114421e439588a210ea1bac45109f102f623180bc8113022405e436589e602f21a6c4ef01790d2e23080bc8687117c05e4331881e02f2195c45d01790c9622d80bc8647116405e431d88ae02f217ec45501790bee22980bc85f3119405e42f78cea02f209cc14902710bd64d1840481ab03548b04293a47a0a4a0e5c3bd03950bce1a8938885df0e6c1cc41b789fa06da0afc36302bd04c62c6813080cf019c3be42dbb1be0c720c0c18100b10b5e195805885a70e2417d429f8c661c5a096c5a50259044e1da811285330c7c4c5422f863e230a106d36731e2095a0f6c633167906462d385cb142214348db86690a6648fc0098084831f4c6c28689ec831b48cc121411fa42608343c540e7911e00eca7b813a81bf1434040931b027e048a06ad0b30a86462a055c0d501562aba06ac0d501ae2de2053c5eb05f21c642ce837510f223643c040a5aa1e163a041caed2d56132c2ae8491152d013e2a78555097d00ce2a9828e803700c402b95c1246611ac019822f0c8219b42c08083009e0b14052842f01be006c90f813d005e029c08f80e726f2063208fc057014a1904217866d0b0248cc235804f023e0b120c6c58f032203a200dd5c10cda020c08f80e702de047440c88cf014e14a416a801b0339039e0ae818d01ce169c010819c81cf14d4a2180e6823f14349bf40df814a190402b842f006257043368581246611ac019804f058a020c97b954f00b2063416a80df01cf482429540df93a24dfa052c0310c82015cae0866d0b0248cc235804f058a020c08f92f700b24b5c16a80a50b1e113c24884932412185c01780e7031e0634541829905f902960188057246611ac320866d0b02013c08f92f700b24b5c16a82c50b0a029454e937e814b047c97b80570cda1604919846b009e0b14019822f010600bc052818f031a037c227921f0a9a508a052c0572b8219b42c0923308d6013c1628083005e029408f92f7006608bc0f682fd053e03a20f6c2c502de153c9bf411f8062015cae09233083219b42c0846b006608bc02781e7058a06fc08f8025014a029c09481ed0d7e2bb20f6c46b058a19b404182d303da15540b741ed897e163c20485a90772612c0ce411f8cda160423582c50106039407381ed023d0b4e235937f0589013e02b95c10cda020c320803105a6027c01792cd2c72013c26087ad089d013e28a8517009e23ba16ac66d010625d2169c66d0b0248cc235983481ef12ac07b8f811fa90b26160989085730ac45b082c117510ac615f82c318510ab628693650b1d0aae429951a84af095c24480bc8543128cb5a42958b560162149d22126fe0a92142c433017909e601586b484cb1c6438d8d12845708ac22442598dc24f1c0bb424f8dce52a2100c6b70402203211dc199004508ae9e39473089d080618f97f083fb1a0c04a817683e320fc406411f8332065c08f41e7ac5a040407d90028387100c14040f781ee03cc7b84181877e05f63cf96c682ef121c39680bc80530da401441718e46400424f9002828b62e405e4143881a02f2097c0a7128103762d685a5076a1f948d9896d02fa56d42c287ae817b03740a28d6b01ba05140a18cdf025e1c3c2e680bd065635a40b88d6103ce52a42be812526f505c60a280dd0b9a179c06e81450b9a) (ReplayFast.packedGroup 6 0x73e010800701e20314a5c817b07d2040a0e1c23b01c906c6151822e824f607c06b812717560afc615418b831603e400380f1003e023c963816d0e1e41bc973844b003e11ec047816d0e1e0084011816102ce17942f0853701b20c2cb1d827706120df405186130cf204220c5c00701e2007c04792c702da1c3c010802302ce4b8c23d853701b22864185963b04ee0c241c596fb029e416a078c0070042008c00f850101e2062c49281b10386607c0e78bab17662d74b2282f4839f0b045ad834916d9062e15f82c301e2001c0108023003e14040d881c3303e30ac61a8c1503160bd20e1c6bf03864bea0d8c021000e60c407486bf058a06cc97d828115da023c0b08167003253041be810c81e3001c07882c30906040c5598abb158a05e61d382f282070b0c1d38103178a2e741798bce82070e9c16180b52dbe2e7c0c18bd681e300840038023003e140408180f102f62eac5d483f3297213ac05a81350eaa408a081d81f160a2c6c58c8b25297202d45918f3329d61f8a078c0210046007c28080891aee348c8058d6c81130afc05a80891a4a360461594b91afe527c7994089816a035c27583c7010e08447eb82b31ff1016e08080ff1ee9007e02d801f011203c407dd01b02023dd2078c0ff01f63f02044c05b003e001c04091d91fb203fc128408181f203c480d405b80b6008400f85e714f9016e00391d90042008c00f805b09fe0204c18981f01121cd402181cf063603860bf90268103008427f800723b205b4011801f00b60204a5c80e10dbe1ba40bc821f2c1a053c0ed810282f31ba48ec9855324e0fc40a7821881c30084a5c800723b205b41409855324e06c40a7816704320a0429c83bd05060e4c10a405b80b647640eb405b89fe0384c0f804302f216ac3cf805b0be9038607084ff05024a1cc0298b6843f26fc1c0922883af55dc9f8807501120a04070c4ff24890226c18981f055213fc021831b32510206044801f316e03840408089003e008c01099272df2073c335890b02c200ec06a8a3102fe087c078872720d9040e7ec817b057602d45bb40e18372020401085a700460384081803b0a66057435041b989fe0082081c0230a1a00ec01084ff01c3020404484e7003e0084011800700b60384078814f055206c4c9440e1803e00840118007020603840b698b683630fc412a87f481c30b0c7ec80e1050a02d46b640e1a082083c82440818112139c0108023000e14ec0409831029e13fca5c80e10a1a4d9cc788e69020503860108023003e02240409831297213fc003814f0a76169c27385330a62511c14086e90206059c73440818a7627cc49782a90b96137c040870301c1022606584e7003e0084011800709fe476402d8103058602247ba80b530ee2c646b68d232b76062e3fb88eb2915040e0bd848302062ae45ce8bcf179a22041d28a8682070e9cb0c80b50b461f8c3f491ad24361f44431810303162aec562848d0952171418e84e083175b7cadd8bd682f72eac55a8bb317322ea41da818a82f3607c0bc8bab17322ea4c51818a82f30b042418127074e5b7c5b0405b85ae52e4c0f804302f2016c1608483024e244c5b0405b97562e6448b8ba880870b0c15f82b101120f1c615401f800e016c519805b000e601401084ff0042016c97a8007258e01f41128177003e1afc0dc86f50c664ffa00fc05b000e0084963807d044a05dc97a801f01d2095403c86e104d622ac1c5804302de05ec0d8855f301e19740e8417b82de008c01d81770eaa05ec11381250e4e61e40eb404380b6001c0108225258e007c03e80e900464bd412a81770dc222ac1e28079019602b41a38373297257549d889990076089c39398e10086075c13f987880872b140218ac284ff57dca5087f101ba2fa2113c03b01122cca112c0452d3d016e010800700b605b4022809713ce01d403984ff044a03e41134279958a2b0cc0d8042844f2a3c4f1882c844b01cc03a905b2086413481e834d041e0c5c5cf421da0b6416419190648433415482c82fd20c9016e10c80210046001c02d89e709fe60d202dc14f01ea27ccc1a84ff0522031412a805b2e560e047d78fb905fa179c7e686e30dd21474bae414f81560b0c0a7421980423e14080905b09fe279c10c9055017a0c74832880520b10866a1a88c50bf248fc832832b20b1016e12a84b900b6279c1c0972a83630524c81417fa01e0bf480c402383360086011821d044a016409c802102fe06c4113976d04321114b41841c844f04e402c821d02fe08940108227057e15acb9f8540844f016436885bf0b2e045420e422580b204e401080070b2a1b042ec82bf0ac60dc4176973f0949087609c8021000e0a2410e82b50e421fc415a8139004201642df83ad0fca46cc766856f31ea47542cb417f8f4205fa10cc5b70e3611120c9c0070325082e02881e1b00a0b120ebc1d702023ecc17d8fbc83af450c8ae831d1f91065e1de968c832703a416c415f9f760bec7e34157877a057a06cc0d902ae05e40c9871d1759064ea5c82c116ca183c5b64179970e0b04a5c8b5882af036416182bf02ae1c74a5c8c0282af0afc16194b9185904e6003819c825f0314bda40d9830a0b0c53a40698f6a09fa015c25b04aa02fa003c199000d00a62d3850d295a04bc2c740078052065c02c800703c201a406c84db0056))) (q (ReplayFast.packedGroup 6 0x3b4092819081db0504c0b80ed03e662b44cf816702bd07ce0e381bf0c2e059c0af85e70dce1774062836a83670d8cb7341ad8e9a1d3c0a08363059a052c0d681032f061a0c04a812506aa05dc00d9849060d06b6a0182cd035a07cc0178175066e1d343a781410b960d8c0008059267a06cc12f850d0a9a02e4c0b80ed02ce05120a0c79f04e104ae062814101ae02ccc94802304e604ac6158c57009254440c18c1a8257008c13985a30282040cc6a87e3235a01241608735055254446c08d2504725b0caf6812b007602442e594ad1af210a40a1817f202109ce42f8d6c816702d40598c4284e316ac426426ba25e444417e911484d301bc1ca41f5901a07d4445423b885e095a0f3d15103ce3f42117c73322cd08869da985f0441089ea0d8908844b16a49c8421fa2e2452417d9162843309c40574215a292435c8b19067108243fa108c3172179083e7e889af03cf0c748b541dfa58e482426641d7a2763f0418e9154815f02bc61441cf967a14a40e4c5f9033a007491f41c38b3e35ba0e0cf2905f23d020afc5e704ad00d60af803521a506de0ba802e83671f642c740359e6e42bc7e3915b21ee00d48a0415f82be44dc1928fb082bf0d2c0af41718e460a840b8419d8bf6108c24b4195836615d42d38195033906ce93481b1a2a245e41a58fd0832b2d3cb62418b86c208fc18540598aea052c2b9855b246601642d38575029615cc2ae82950bc616a41b1873d0316095c4cf85e517de0b34529838103a250ec097418b80b2052c1e74139859a04e434283b706be61fa0bed743301a1f8c1bc96d082f746bc94a415982ee179c7e8916b065646320a7d1bb2b6a578c352414d87024d820a0c1030a05049e34388a0821b212c0a641038a02008207ac0f501f23f22064c52b309101260038273303e010c0698049020630d461589a30fe246cc1d280c88207034c02180070206607a024c0d30086001cc0f804902070afc5da83d92bc6040c3f1404981a6010c003981f04e630d41da8049021a0ae427f8c2b134603743f8410d87b20432024c007303e034c02183b5186a00ec0248c2c821b5b7c6154103a35a58245d540d380860b041618b6d000e607c1e5983100e222042d2873b134e24ac08a94b716b2288401d4043800e607c139804305820b0c1e58b6d16d62d8c1d380d72dbe3d7415c81c10075010e0218007303e09ccc18807102060afc5d68bb517660f64143879f170e034c5d541038086001cc0f8273306201c461a8c33185a0f64143879f180630ac069c91303be0ae2021c007303e09ccc18807101a60afc61a8c330eea30ac4d187f10fca5d0c60182cd06c60efc0c081c9123a09a402180c501ca54bc28082c481a7001cc0f8b5d176a24445d5409f8b4e16cc8db407980f203e4044caab22ed01e6836903d0a864162038c0d30112027c010801f0eaa172c038807881e30b748444079800e049a038c75500e201e403e87c30211034e0108501003d0226010801f0a02022400f9835004260c4a5c8007029e60a404f873b05b61d542ea878d01e2040c069817a81e304d40ac967c8113007cc1a8093011e0f54078809f004200acb9587550baa0e2c2e5810d0552198c36a80890b5204d41f782988113027c00f9835011e00843aa810d05520fcc04980f100565cac1e280ad000e02240bd810304f104d6049808f07d904369188194811360d404f816d003e062c04786632e525df40449117041e43da04fc10d013e001c03c8127a58e03c2086c01f0042140404f81613069027e0108007003e140404f80e9029e60d40b6925508ea157c01d839d07fe0084c1894b9000e60a410a81cf01a75284535409f803e008428080f1000e027c0f392c7007601c403e821502ee19e410881d722ed027e04f8021003e14040788007306a034c0628127021a04d4836410d82da00842e5931b069e4952069c01f00421404c1a808f01e2024c015972b07020e2c0b6809f0f3e034c01d85cb0abe4c6c2ae81670896144cb3a81018e660a3a069c01f00421404c1a808f01e2024c015972b0716062c04f879f0a7a17842f2816702020f9406997a7021a14440db860281a7024c047802f0146034a080c53b278e0aa2069c3d5011e5cac1c8858f0a7a0e0428083e50e0a050428c95d50a5620bc069847e813f008400f850101e2001c47681af031200ec10a809f306a05b404780930316059cb7c844f00560f941ff972b30360e2c1c083c5021a00bc08080c5020652e40bd8219041e03e487c4101836642940be8f790e65027e010801f0a02062401d88ed01e2001c04f8a33300a4b1c930937f017e1f540db8071020206c40e18e0a843300ec10a80f1000e28cc83642158e4e0b0c19341e7800e079c04f80f0842300ecc1a8007258e4dfc03c810182d2007cc1a82b31666040484390f322ee42b48aa821126e506c62c185e1036264820f3cfab01c9070e20c848100fa027c0e141d781e200840808fa709ce60d4003967f2972001cc0d84e7306a007c1598101039e083c7ce41cf81f2075a044c0f909ce02240e780f1132a41320e7c007306a28cc0f340898042001c07c981b039e0b0c10a82c309ce007ca5c82b9018a022210ac3531a5e348c69683292b75073e00381cf3035075e0eb8b992e2a2ed20ebc0f905820d5c1a8877f16b62e945d383f72b75) (q (ReplayFast.packedGroup 6 0x9740b78adf301e07ea045c6e70dc21954081844308da112c07285e50bba1d741624053806a040c3cf80530336021404586f281871794081879f08fe0d54321855302ce0b4c399408b829600d406183410e9e1d34406884b018a022a061c0930e8a057a045c14b06824cbc3a6874f109620340cd94ef01164f24061405382960d043a7874d1146646401a810301da014c1668a532cea0e4436c86930bca059c2a9817681db172c28685a72a8a1b62029c14b0682646407680350336040c494805281db1d3c2e5854d0db21794aa24053829600d43d2808501da0d043a788a33232014c2e599030d4215d42c285870a2a042c0b7808f0032047c09586dd03b60db40349812825700d408187a50b96052c04280ed068264643a786a10aea161428a99030b0e042c0b78019023e11fc01686f3101a088208fc67d0dce1b8432a829881db172ca0d82273206157c2ba85850b0e5bf4085816e80a7021401a814b01da014c11b40eda982052c01a8103055652ccbab8b7d03b1030e0cc8035020603a426f80d9225241ac97180f325c9021601a8683012a092c01a87a502061a0c04a815f02ee006e00d824c806f09bc0b280ae806b008401b85e7006900de01b8021006a02140a58a1132061de426f874f246604c491f9919003a0164256800106fd016626f91b70ef2172c000812a806f02140cf814b004206642e5819b006e05b40f98a450abe1cec3a794a9010e016405ed19b00fb073453a807d1102099203ec07d1a121c746e8407d81ae0f1c30a4037806a052c01b80bd00fa0564107874530f102f601b8035010a052c1b480bd02b248fc3a781f8817b49042af820f0c664ec203ed233040648fa01bc035033202140a58013006e05a4c078bef13ba178c03e804d02b264bc919808a80fb000407482cd30f2083c91983413232228c045855303a206fc9378736806f004c01a808502961b5c0b78369006e01f4bab84ff0dd2279c14093cb041e466c919820707b901f600980370099016635593ca809b3f444d780bd231900dec9784b730f24f2c0ac9233018606148cd4035829600d401180210b9610d40c482c90bd21d3ca3a85a900b248fc0ca8013301e026c12b4035806a052c03e855f023e05dc37386e10e9e02140cf850d295a15cc2bf85310a6a015431981ed0c2e04342f68655017d00d60a5807d0abe047c0bb86e70dc20004042819f006a04e405c8037004206642e586a10bca16140748697070a03b4085804d316d04e60a5807d0abe047c0bb874f010a1a1431983b9033a066c3d081390de106760a5855f0e9e1a1401080d90c02012201ac14b00fa157c08f8177010a1b5c0b78369065a4ec411e8633006a61b40c281418f3e008208fc14b00fa02140cf816d023e02440468021079e640c35081f302ce066c2c28515028200ba0bfd1230646444a0a0c79f02824b8c0bf82fb0646451c8c49123211a08d4a678a7505c2132c05d834d058230220bfd113028b459c3b0916082831b8437386550171047e010816d029601f4042819932061a840f9819b023e01d404b87450281047e451811f028303641dc411fa3b20a7c11a804b2982087404b94cf15da631c0ed80ab07c224f203ec14b00fa05b4522407d8042052c08f807d04ae066450881410bf2082c2164141942248cc187923f002610b4a6785fb0de60d1436c407d829648cc08f834106d20d9ca8c8a6f0dc2201432f868526761b9c03e87ef098a279c4429830825749d4215819d0a51047e3a780e1861e60d2042c14b023e000401085cb0bce038450881ad295a1d343a79475247e004c042879f2e71021612b80850243070470940e1823e00843cf811f0042179c0cd85cb033200040a58733305a0b341b1812102ce4e7c0d986a10abe0e1c1de82ff0b0a144c90c932f133e03242fd821f1172031409591d9043a059407080f30432434a095d56125dd04863998363023e00842f3814b02de4e4c12b812b1515047e010814b0b96048408f85a7086a4c6ca56874d0e9e48cc91f801d002604c40b781251146050439885fb323200042a984ff092d04c628685cb02964c6c2d383630d2a05a40ea822c823f04840a5811f06c60da4a1e9535261a04c42af88bf028904c639985ab2a6a50f42e59233026215745b885131066484a098d23f003a16ac3ba85cb0c920e1c0bf8552823f04842e5814b02de4e4c08f814504ae48cc2f183410e9e48fc00e980f060258441c783910aa604c490c85fb02ff52a424b411f823e04ac37482c8825748cc402865f0682603c3a6825f133d047e2e5811f246620141a0980f242a267a08fc6310abe156c3a6899f0aea047a090c5cb02960f3c2f4816d148a157cc81874d0256048449c86e9023d04862e594a90256052c0b68a450abe1d3c3a699030b960f3c2f481990e7a097c3558141297250f41c180c514da55848ec812102fd04ae0a585cb02da29142ad85890b0e16142af874f0e9a640c0cd83cf0bd2059c90c899f01921ccc2fd8637059a59d427f83bd14da55841354121824204ac837426b818a09ac0bf831b06b6105a0bfc17f2069097e1df814083e70d8c0b389b906160e04c938a5283670d8c16681ad02961b5c9eb85e7324e0d040639816835b172c1b1814b024a52b452286d681db06643a7874d06c60b340a581ad144e0e3c1c881b300b2) (ReplayFast.packedGroup 6 0x5df40c740598052031c01981cd02ce057498d827f0cd211b40704033839a0804101815d024a240c98d4029805208040b38256805300a42868033018e02ac02c8161014902ae0e68163263619a4bbe836325e10166014863d0a5e143401981c1039a05bc0a4813f0aae0164018925300ae037c0ba822d0b1e110424a86170e4a006c0ec409f838208b4090801514910166014824d0a5e05bc0a5807080531434019802d040607ec0b4816700520a1c01a801b00e100a60fd81670a1a00cc01488190886048402c402983f605742868033039a4c6c334811d02ce08dc10181c1003a05d491f841f063e00a42a980a3058901fe0af817523bd01760e681610896156a027c1cd28ea394a019c27102c205da016c04f02c200b4373844b04f100b60d8804f033e031c04f802303e2025423f8185005a1ae4024402d8dba067404a80930d3201740b38201063e01fc39994b3005a185c3478032805b059c1008733011e02540b08087000e008c0e68513150600b4729858f00325be439d84932412076c03e82a9015641aa03fc0950126059c10081cd00fe144c729874d043101fe10085a10e5e01fa10cd32f0ea60c2c3858ea5302d061602781f1012a06c4011868d030a185c0978070830b1ae40638023009e059c0cf8201013e05840c482190c760c2c1e181cd035a15e40f681f1012a06c434c805d010e001c2ea876702a2006412d933d03b606141ef91292132438a10cc63724310806286826a83e306c40278161039a00d49cf81088363013c0b080c7013e07340d8931b0312157c37382a283a345d48c48343229906c60cf951d0cd2197414a419f809e05840118699039a012c31c81d100ba029421794cf0ac212c404a855f04021d3c03840a584fe277c10f404f813e07340cf81b103e205dc090804f0382143400084bf014a4a1a027d859299e1d14000804e83e30734373820f03da284a0d8c19f0c72001c0e681b10dce093c10782c88363067c31c809f000e1a640e6817728da110c18f81b1033a01740f880a5085e14342c79209096a0b1200dc01b049502960e680150e8a153c05241b1833e027c01181cd041e06b40f682b9287e05bc0a5824d00e1067e0e682570dce07b400397b514660b62097c14b0e9a062204fc023039a05b40b48163018e06c4163809f0dce18bc3418219047a062490c819f109604ba0cfc189039a08f40cf957d0e160dcc1de830d04f65ed204fc16d02c606c416381cd04ae05dc31c8443063e027c0aa880d25d207c204fc16d02c606c416382570c720c7c0bb80c702d2001c01181cd013e0dbc1b1853b053a0314abe86c727de55fc189868f0d2203240fd9857085e60141579830853b073442583bd0a260b442ae977d03f61ca204fc16d04ae18e40d88163058e031c0b48007039a0a7442585130aba027c164d61703c210ba14ec2570c72031cabe829d03f610bcc0280c5058906c60b1816902da001c0118035036204840bb8257018e073416481c1043e14340fd844d067219a4392895f0a550b2612b812102ee0734a67943930b2493c00986bf096208043368247300a27ccc1841b182da073437386db041e07b43c781b0858f214ca3642b980aa493215ac0c501424692159c1cd0a550ac68c3917306464592151c669305a0a3a150d113222e0bec8864295821644ec89a8323228d042e085915505fa45ba085c2fb06864582010c10b004103b607680208187030c0104085810a0082045c08b0041014e029802080b30164010428789f60082112c22500410a0e90a802084ff640c01042798592008213bc3f3004109c63508020845b08b4010426ba786008206cc0d90041027e04f8020849f093c010426985aa00820c8c1910041097e9df802084bb2aa4010423d8faa00820d7c1af004108de3bc80208137026c01040c7818e0082114c783004106260c48020844f0cfc0104221935e008210fca11004108664b78020841f10d4010420b92160082103c9250041080e26f802083f746dc01041f3b1fe00820f6d4a900410756a5c802083a34b5c01041cd8b9600820e0c5a7004106ce3d18020835b17a401041a98bce00820cec5e50041066e2f180208333178401041958b5600820afc5a90041013601085e7009900e60258039032a10b201cc02102be059c84a8161217604140b6912b0332012c047847908de45dc8b4806d045200e437d8499032a10ba01cc4d309a241b48ca80e91b7e03949f18289205e0264882803925850656010815f02c205b4895819b142200ec0ca808f083211e42378229004245a432591770336284401d8199033a06a426984d120da4f8c8ca41a9978a02d481792c700f1067685d912b220a0d0418b8b9d09d609a20cad0bb2256012c04b807700ea45a48828341050a0c5c10b8b9e82bf00847a6816102da44ac7a7804b012a10ac2168a110ec246649b39169064645dc2ef84ad0a5505661bb92c68273056401040298042172c0144131a982267412b412b80264eca085c5ab099d03b628a86a08187040c23f854d0bca172c2c78031018502163cf819b010a052c2af834128362884080408b8b9600d40a5867d0d06214c37386e10116157ca8c83410aba506c28981a90d85022e37086e7006a052c42986830cfa1e7c0cc874d133e185c32a808b0d42161428a86972bde00641c9838d070a)))) (q (q (ReplayFast.packedGroup 6 0x4824a8c869301521b64152814d07162a7cc0b81d28007059c100800502c205b40038023010e01d45f6803502a20f5400c800327c64994333800d005a042423a82770daa1be4042873b0e9a185c061858b0146124c12880370462049c03e944b0091049e81680f320d500de1408036821300d413c86e108fd0036002816117da040c01a400382ce05840028bed02a200d400c809907aa0c4405e816d0a7a000c8489127216e0104082800d08e6157c8b2866b00da0422006c53d005a45cc8c78625093e0e6c42287db026e01b40069164800705840028bed000600d4239802d001b11d4379400382c200145f6816702a200d400c83d5062201d405e820102da008c29e855f04e21cecb7e866b066e0ccc3a685050b0e0034001911320fe01b4328811d820a041e98a8398801b096c024944b0356036439990b88007096c04c8075000601b4024944b0356036411740038622042484286510732214442a921124864c0409b800d0006041c08e90750c5a538c1cf84990b3604d48498525270221d431b8701024e423a09ad0750e1e0b7c18581bd04c603146288fe4823b23ec23f81a9212d04260208105026e1f7498087d70f5621543d485f103420e64868823122cd02f6002816102da059c29e910d2152420c082811d026a2fb401a8109226a02f4036914b026e19449808855073102f609a800527c602f2084c161000a04d45f68035021211d423993e3014904d60b0800502da443408e8167210642a4082853d21de01ac09b87e1101e0b2c22590a9279e44d208ed0a906220c5c5f690ee82133c040b3908302c242a40b6910d1dfe001429e8109033611cc01a9855023a14ec867855321de082432b914e821302f40b0905502da44340028167005a44ec08480f3201d04268a58077210642a429e804501224fac8a386470ebe453c2a68a4b0212130c8774109a83614ec19b8151115502f682a8f0102da443477f8005017a0114110802d012204249f59147026a047c3af914e826b06748a8411f82c2011403b81670a9a292c00280970cca07342a99545014649c436c87b7026a0e2c1524109805a01140028161039a157c13882790cc615d42c288b913ce5e3404b811f08fd02f680780f3044244ea050c2172b3d024605f80c50146097a034c77f06ae0db2027c55f0cba07340844033802a007404b4005800a025401a808d012205840e681b90142013c21685f90065013e0168005012a05840e688b9009e156a002c095006a02340b081cd000a19ec019d23f021100160198005033606a40b380950122026c1008035011a05840b680bd0eea04fc034923f2a6a0a3a09fc1d5039a157c084976f0cd6222c3c540bd82ce0254048809b040200cc3998005035205b40038023010e0a3c39d80bc80d3066c04a808d012201a408e81b70aa504762c2804e80d314540274033800a059c04a8091013605b40198069044206a48c984a72062204c06240ab85fa4632034c033000a06a40b38095012200d4046816102da1ba405589cc806702340489403000a06a40b38095006a05840b680070046021c01986e900d202ac057811d16722c640bc8b30823b139c043827307f20446160841681571ae413a81bf077a0b9cb49830511b61f9a034c4e7161234e406b8d43139241bc247928b05cd00ce04d8201050600cc6b78d750e325a0c40980ae80670a0c019912d06a2350438c968300d202ba019cd3b06a244b2002c095018e059c048809b040200140168035011a05840b68007004602ac01986af0529037e8868343224502ae39980ab14ea279406f82bd1b82297c67d40df86ae2d5a055c1d12252424c85c823f0472436488182dd062e334a050c023005101a60df83bd00d1001604a8499046a0244102802d06ca02ac11f82410472434c0d080df0662050c088826325820a0472797a72f1a265405082b50ff602641528129023a412c83e8161000a428208ed05b21e6421c16e828d18e9044604a802d040a024424c823506ca02ac11f824101be050c01a80c5022205c460e802306a230b206fc4992216037c05a900c81bf44fc869826d03425e9cbc68995056a02648298129210200fc0da81610ff6001485340ab812a02340528499046a4e6c14a40a5805a1bca02cc059236a08ea02cc1c70cfe0922019c0330cbe00a402c8e6330f1016605280330cbe01643428035005a02ac53d958b04aa487a055c0a50066197c02c8685132200b40e680ab038a037c06280bf117201fa06fc0330cbe029418782c481570dbc0c640a5889600ca02cc67f0c6a18c4019865f006a175402c816902c66114c2b81890dc218040a34059806a19fc29d86310c6a62b4b3193c10cfe05740c486e105d60a9cc184033839a00cc02c80a50bf24f040b18108814b031c02c8033280600a401681cd0156037c32e970d133e1d4c08486850a26058c0b081492db257a4052802f03ae01fc062805a81bf031c02c8033005200b40e6855f0ab24d940b181af0a261b843978a190d2e02e605c80708157031ca01802d039a19e4084831f02c605840a48481014a15649b28589035e144c06486e10c2e286434b40a5839a15444cf830b287e01fc9294059806607340ae855f0cba0422019c02902960d8c04582788053031c014803300b207ec052820b04fe19740a5977c814b073432f846d006a) (q (ReplayFast.packedGroup 6 0x50449c408f8c7a205421580150026276c32282b2810b19a4a4e8085247e004c04d4085839e49d2040c13b032a039a030c061203501de0bf911680df45e47e8832522d501b6373917880d707040af944480cf406c80782fb20310196919939f048d00fe01f86e700c900fe0d48067007e00149b3403f807e095a033c1a9005a63c2032c1a9052a2a9409c4061a0320c8c813405d84de0a04057403f807e04ac402403f807a276c000850d039a0704090858f039210ac59e8013013d00f69348427046a10a42fc8e6302ed00ce5e2835b1ad9000e0af801d008200cc373800301ce00f401f80071b7e455407c90588067057c0d681cd006600f401f916a8083057c26484c70dce15fc0d6403f85f60a140af801d02da05840b382a10112421c32e8755097a1d449d586850e1214c41dc818b0a3e0b84681403d803a454437384c9000e36fc89d80f920a900ce44781f30d7604ea001c003003b075c00e8faf05f63ee2018c023007500760eb8325069644d200cc483136900461f0806114a604a2007c617105e0192006c1ef01e1002e00790aa800b05840028003003e09fc2af827101da161c2c48513001a00740088031003243c40058bed2dfa0cdc12d87612fbe459a018c011001a000c0b08005003e00d45f690f080230074006800302c2001400f827f053e012c0b68167000e004483c80312d3e50e444f830b213e43f482190c1020a068401f82dd251a088c40180d1156100c629e816702c2000c002801f04fe0a7c006801d002241e423c802d21fe427c87e861b00da192c018839910ae22b41a983a2802300740b080050006007c13885130b12161c2af827f053e03b402581670a7a246403a8bed2dfa0cdc04b802f0622096c04c97df006642cc84690d500da0414008403380661d8484940338c9600c43b090b8806301b408e401d801a000c0b08005003e09fc14f816d02ce14f400e90e720fe428c889912317da0414036864b0622041a008d351034200fc008401d801a0584002816d006a2fb4873400d800a000c00f816102da059c006801d2225007e025807708de025a00ec04b039a14f400e809701b601dc14f889f02890076237800b215607fc842400d8006012c002816102da059c29e843100de196413f829f001a428c8598217003a11e41cc802d10ae42d4456861b07450076851843104fe008c01a9439113e0b8c185877e801b000c0b0843104fe0a7c32c806f03ba012c0028167000e14f40068317003a0e6421f80352d3e50e400f959f0142082486a401f818240e406b8ab2803b0c5c0ee885510b24c04408813703d20414060400d80060584218827f053e1964037816d0a7a448c0068479073200b442b9125115a186c10983a2801b0a7c8918323222e06a48964003800a0074188801f0006007400681a9017a05840b681670a7a11cc0768019013200c48558317222500c60d1806f0cb20e64428821120fe428c02081050f55000e00681a90006441a00ec00d0352000c883800d0352058485e81a3001a06a400180bd02ce00140b680070a7a01ac0188035212e041400e81370fc2203c019805d23b22c2c066803c80bb4764067803da09a4d5c8324033810e06e437191d9055260bc5708c85078e320a018c06b0346003405e816102da059c29e847308fa03b400c8099003a41fc842908d0cb20e649919356803b0104354400d800602f40b0816d02ce001c29e802d001a00cc00e917121e6421c8568a8f006218940358dbf02ca024200ec033012600340168003017a05840b380230a7a0204042801d212242dc8c7806b0c4a127c048401d8046001c0b38161017a000c016800d0066024c040808502da194c00e9073214642d403380410c4a127c26884d5073642ac81e8845089603a407590b30512085c0f2401d8046059c05e8003005a003401980930102021400e806b0ca6068c24c8165093e2654bc6908f20ce02640208105052e1eac40481ea803b14f4011800702ce02f4001802d001a00cc0498081010a01ac329808f000a05b4054803d02be22e40ef805d003902a6329829709aa07ac4398374807b01ac01e89952072419c3128090807b00f430c862d0c4a187c83390d7230a03a4bab940728b900f603580911fca40e401e80e907360a244034091808204149ac839a810b41e487f91010082189424f839b109222cc9aa8263012213240888ffa81030014011831100e1019e83990b50082189424f828b0735013ec398317063242ea019c00d005a000c05e8167000a05840b680070a7a00d48ec803106860bec03e8081010a00cc033804f0215019e225947530aa037c8c289b300cd021687e844b21e102068c3844b22c901f6832844b20b100ce14b84d505523212018d0f322e6421c8568a8f20b601ac3298105052e4c0c09b400d801a00b400180bd02ce05840b68007006646c4018801c8067112c3708278806300b40b081cd01960204022978d0122057c12f88b915021634a8c811f0ab50076821904d2072416c83390650082127c32682170dfd00360b0800500660aac0ba8015018e00b40018167040205b40038023003a0674370847f001a00c412f803702b2024415a8a81023e0402018c0a3092600da006c175018e080401880a3001900c601880c7039a163c2a9851332960a3a00ec27908ea1be2006c01d002a) (ReplayFast.packedGroup 6 0x4b8a007c007000a003c0bb804b02c210ac25e8088801f00149d99339002a004c3a2865d0cc2196c5b7830301c6009482d400d800e001401d8003041a0a5400e82a10082021c0b081670112197434286350c6202449e090d30a6e0ee400683df00130d6c53a4003801e0114002800900060a540b68029018a279c21580970bfa18f419a938d051d00a6004800300523d0479483231e2900a60078009008a000c14a806b269200a400280071b7e12cc017808d318e05b40b0802d0056011c37c86f302d60664061852b051d00b6007816d00060024002829500d64d2407380450052001c6df84b3005e01d40b0821d06421d04000803503321304295802c806b1bbc8ce80c3018100be14a8423130e025c0178141044d00be0b68167000a039c003802f02da059c0b0821d052a001403b803526da03543af8038806b18144d88bf506420b4c3a080c903321bbc331919c805f0974016c50f051e4e343794029800a00240018295001e011444f842d0bfa17e43a8816d051d000e0078045001200a4c3c8003001e01140148009000a279c04b8995047e40fc01180c52f1a028cbd387b5259605840b3802d005e0d348bc402f808a61e412082a10cfe19ec11f81d5275a00d436d8a7b25820a940174035808a61e415081d5275a0aa40868197005f1ccc1dc8a7505be2802016c67f0cf6075409d803f033a1b840cc95ef053201e2014c00f000a00a40b380108053003c0b08023000a002400780071b7e01e401d4025b1e60c82008c09b102d003e004801d001e01440bb9879000e00440d986e10002009405d88f9306a03a403d802b1bf65edc1c781990982143c05c4025801205dc00780110dc200040d9801d26920144c3c8633318e59e405f80250caa00a430b850f0332048a014c6610cf60eea008c00900dd003e00e84e502ed00260028009000a003c4f38448801f1afc00293a731e21bca002c1cd001e00d4008802f037207b40d98005005250e4016805130f210b409c85f900ca01c2016c03d0022003c01781b9039a07b40d98029287200b4140403d801e00bc0af81b9000e00b400881cd000a07b40d98029007a4e4457681e1006a073421689430baa157201ec051318e61e42169409027100be008800f005e20549348035084e175401e8053835207e2017c053005e008c02a80b5017a105a02ac053005e02a2029c1b3035200a2017c1c10a1a00440079245006a0734177802f04ba08a40ae85f90ab64c6c226923f010a279c1c3827c805f073428681c105de083c92293930c7a08b4462801504fa0e1c1c4808f055a0e5c0c84011801e00bc002804d002100be0028011001e1bb40f38011037249044f384710dda1cda008c00f0022001400e865f01c100460028256801f008c081800f0052001c13b8011005e0adc5918b25163652242e2979b11a62bd48d4836328fa2c12017c02f1b1235e46c38a0d022a035c672971506c6349a017c02f00a636042e4979b2912338c4698363235251f4692405380a60984a44836311a646b417a4053876a035c2ce876f07b2268c7ed96df0fe21b3436587e5236628ec3c08715029d00be1a38d7f1b2a05f406b971519d60d8c6964011801e008c0818029068e001c0638011079600bc0298267107246b4b0480b11ba5014e0298dd0805f040c0638007001e008c0148011068e23d4017805381ae171c0bd402f879600b40e68ddf0b3e4a5448289b5107202b404f8aed2b9100461a382b7002200bc1a398272f36120c1b18b02805f0f34c134011868e2d045aa83a70b3e0bcc4348b13022e0d8c580400f8046004434180710022040c0028679005a008c014808b025e19f404c8577001e064a008c0050206031c01681cd02ee095c008816f0296153c2ab802f00aa014c2108057049a2514b96805700a20054147873326161cbc0e583050c160c6c1c384970e0a06748184055820605dc2ab82570c7a0a3a029c103004600a4217402f820600140bb854f28da095c0e681550836250c18f807e8023040c002817704ae031c0e680110b0a161c2c485130a9a03241474011800a040c12b805502ba05dc221946d000e031c01681cd004600a4008815f08360c7c03f802f01ca046c0b984c10106006c098805f2e5a01a407b401182ba07342ae80050206095c0118029019a01540bb844328da00b4a1f842f0bf656542ea801100a61b6414d8411134a029406580c52f4e469409440cb800a040c12b943f005a0a0418d80ca814b040c01686f9033a00140bb893b0aa649c4162405382060292008c02d0022014c49840cd8c7a040c3e187032432031c3a840cba00a040c0b680fa80331d044b58019064d030e3aa86630ea20f84bf540c18eaa198c3a8870b06750286a3c8d78804f02840d98141004e030a050c0a10182008c061c0071635030605080c1000e2cc2060c3652c320b043f2800705862b4c41d8abb2d362a4457c40bd858202ba050c0a103aa02cc054c0c5206102860118027813e0f6405a80271afe586415d89b503061f8c65c83472ea6352a013c5a307b217243b883b50e72282401387590fc61fb434d849b0d3a23940d388df10621e6c3cc91bb0dfa142204fcd6d1b72220415d85a5069223fc39d8741195234e467c8a210275026e287870304b90036006911e813307340d64093a72201ec1624091832a))) (q (ReplayFast.packedGroup 6 0x33b438d887b06b236248fc810f130500361bd80070002008c0058103164a17043a083d707a62b8c582800d164603f458e80a70e321db43e3810f2d062bd41a380131599003600080230016001c0af8103001d002600180070046002c00487e323520034a5b8b24801f075435d8181115e2bd443d8b1c801b00243f191a9235a000c01180052c120fd2004c003001a000c007800b0002040c01195e3076251a400880091b29004600180010046002c0818021127e35e40778d88801f001c00080230206578c1d8946916462c7449f8020801b001c00080230016040c0068b25159a075459194b701fa2394a808b1c801b057c00080230016040c2e1800d1b0230d4b0481d50d7e1fc46ca8f33015a59b42658d89091626a2006c00b0ee2170c0008103004600240af800b0002040c01181d50d76060460188af10f630b2004c7412942560406b88e51afe03740504003804600340ea80d30002040c006802103aa050404a86830012095c134800304924bdc0c0888900b1000e0008103001a008400482690d06025412b81d500065572006c0070002002c08182c30022003400780950d06002400e825700360d1c1b78014801b00040818017068e003404a868300320022006c017068e004400640178022005c00e801f06c6003200fc2c30046005c00e83cb0022036400f87eb17d1007e0a9800a803b000408180950d0600241b480198036095a00bc00b126e00440008023001601c434180950012040c12b801b06de0f2c00c82650fd5004600380010046002c08180050022025434180090436095c00d834706d20dbc49b80150eaa00641d4801680331ee46ae88a71a3d005e241801907d603d45bd8838802b120c1d383ab16aa297c581401180160b0c003802301a600445628ac30b820f343a0974d29ba0ea42bd83fd15610046000802300160b0c03880d30a360aec08185c3079600445f48a5f002a0d1c09940118002008c00582c300e2034c15d810300222e0449983e12dae2e540fb844707f500561e5851b074e2e0c5f48a5f04aa03f40968b97052246ec1de8062801b001c011800b05760b0c0698071001e0f2c0068b8317d22f7452f809d172e043c009c2d3080d0036161801117b60e8400640118e822202007c1bb158a1ffc561400db1de2fa2005c00500610026000810303f90006000800500121ba40408001001206e400593b3002a001c00980e5286a4ed4c5b400b801a004400080090046003c37481b9065e05b40b0804905022a7c00596110a7100460118071001f008c102800500020024c7886e30dd206e4006823f04720044062805d016a1ddc814902b001e3fea008c009001a08e411f8205000a0004c7886e30dd21bb433881b904c60a044ca8215002208848b590dd1082441a008d06900fa410c007c687050a19ba006c00500020024c7886ed03cd00260028001037200249b389db00990026000800d035200248b5400d8272001400081b9009610ac31e84bd00a500260559150800750dc9f74001800600040b6805b000600040b68a7e8003008c004800d00020014c78936700350006007801102ee00040b08005002e00ea000c00d002205dc0258005097a10b400e8009002205dc0468003000a1d5409e82e90d7e1ab400684b10096108c0af89870002007cc939807024a0b3404d86170cc61bdc012830902c2228a012c1990a55007e0048011000a007cb72936d0cd6091200fc01d001200440bb808d000600143aa813d05d21afc0fa816701350076006801102ee012c0078009000610ac31e833d25c60d34059401180060024006801f2872491400382330022007411296ab03da1b840128f2d23ee0daa012d2f7058a475caa7401f8022003c00480030486007c1378281016a001c057815f0125007e008801d8dce01ba008c00f001a001401d829f02c2059c008801781fe0222007c00d0012000c00b8061047e4d740074017a03640641928f74801f003400480050076000c1218245053e05840b3801110564062006c009000a000c1068295003a08fc0338003052a03fc020806d006d0026002800f041a003c00680050076000c14a801d0082058400480670636002c00b834107661cac250804f1739002e33088850d090026007801d02ce0a8414a800b0cc21a143188091278214dc00483b88017003c00e816100060a5402082a1001a001401d801706820ecc17d836500160d6c6914017801a000c007829500820d34150865d0d0a18bc0b28032801f0034007801f0006001401293b527664ce400b80130e8a1974330865b000e056c1819863058900960bb806100965a7c079821c803f003c00680050076000c1038007004a012cb4f809700e6007c10e802902ce01e439d84bd085a026c3a88663056213545ea8abb175622045eb40298076012c04b807500e6076ca608955077a1afc0d282f701a9007e012804b012e01d4039935b003d00960038003001e05dc99c865d0cc201bc3738225058a475c00fc34100e1003e002801f293a4cec147939328c605ba006c00d001e0014a4e933b24b1003e0068007000a00ec001800f00524ce432e86610cb602240b0806f0dce08948eb905b05520092014c005007600340078177009605840b38097011201d43aa84bd323210b404d87510cc645e40cc8001005212fc37940298a4e) (q (ReplayFast.packedGroup 4 0x8c0038003001a2c943a0800916320f6c0818005163613ac0078b23016e21ac57180111c72408c3aa84bd062a2bd4979871b2041004600480010046002c0018007001a0f6c592874116322c6c275800f1646040c00289e71466004483080f52d22058434c822b0111004600480070002008c51989e70022000c00683db164a2c6458d84eb001e02dc4358ae30522095408180050eaa580c1f08ab524520a4c15286e104b211fc196891903c50046003800d0002008c001800916322c6c275810322f1003e00081030025003600480030002008c005800d001e1d040088d7503aa35b461489a325fe1fc464887e52a26070c16b8ce102320afc69196031751004600780010046040c05a801101ae009c6bf801382820754062902480233d74005400f8016170c000802330ee35dc6ca85a303aa360417880d70fd226843418042801b0034c3b8d771e661f8c3f691ad11be5a14af68c9d1a5e295c8dd91d5186a1c3c0ab8cec801b16941da876f0b861d041ec83af28f263bca5088e511d61f9451d87f70226061a004c15f00060004011800b020600241bd800d0b860f640078d9503aa1aec0c088af19da21ec6c4400f8002008c0048003001a0f6412983d11a5e580c00585c306f60de402480010046580c5da800b02be040c35f8a81062a) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39906 : (runProg 6 (evenMask 217) (s39906,get4 s39906 0) p39906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h60 h64 h76 h78 h80 h103 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z6982,(R u1 Z3 1)⟩,⟨Z986,Z4515,Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z5980,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3722,Z7249,(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),Z4656,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1866 u108 108),Z5522,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2670,(R (R Z6208 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4211,(R (R Z7614 u44 44) u108 108),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1352,Z5245,Z1352,Z1352⟩,⟨(R u120 Z2073 120),(R Z5624 u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2916,(R (R Z6544 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z724,Z4346,Z7815,Z724⟩,⟨(R u93 Z1484 93),Z5338,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R (R Z5731 u103 103) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),Z6737,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,Z7013,(R u65 Z26 65)⟩,⟨Z1003,Z4546,Z1003,Z1003⟩,⟨Z1753,Z5449,Z1753,Z1753⟩,⟨(R u49 Z2526 49),Z6022,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,Z7345,(R u65 Z226 65)⟩,⟨Z1193,(R Z4706 u127 127),Z1193,Z1193⟩,⟨Z1937,Z5545,Z1937,Z1937⟩,⟨(R Z2755 u56 56),Z6362,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z499 76),Z4247,(R Z7711 u64 64),(R u76 Z499 76)⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z5653,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2978,Z6592,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4382,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5357,Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R Z5763 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3305 120),Z6815,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7098,(R u1 Z44 1)⟩,⟨Z1035,Z4568,Z1035,Z1035⟩,⟨Z1799,(R Z5472 u127 127),Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z6084,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3824,(R (R Z7494 u44 44) u108 108),(R (R Z295 u72 72) u78 78)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5203,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1968,(R Z5571 u127 127),Z1968,Z1968⟩,⟨Z2777,Z6408,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z543 76),Z4280,Z7745,(R u76 Z543 76)⟩,⟨Z1410,(R Z5290 u103 103),Z1410,Z1410⟩,⟨Z2205,Z5678,Z2205,Z2205⟩,⟨(R u60 Z3005 60),(R (R Z6630 u44 44) u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z921,Z4430,Z921,Z921⟩,⟨(R u93 Z1535 93),Z5380,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z5800,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3341,(R (R Z6856 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7150,(R u1 Z91 1)⟩,⟨Z1091,Z4615,Z1091,Z1091⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6136,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3880,(R Z7556 u64 64),Z343⟩,⟨Z1323,Z5223,Z1323,Z1323⟩,⟨Z1999,Z5599,Z1999,Z1999⟩,⟨(R u120 Z2871 120),Z6500,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4318,(R (R Z7776 u44 44) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1441,Z5318,Z1441,Z1441⟩,⟨(R Z2240 u108 108),(R Z5709 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3067 60),Z6680,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z945,(R Z4467 u127 127),Z945,Z945⟩,⟨(R u93 Z1590 93),Z5406,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2471 80),Z5845,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3428,Z6907,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,Z6987,(R u1 Z11 1)⟩,⟨Z991,(R Z4523 u103 103),Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z5992,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3738,Z7269,(R u8 Z160 8)⟩,⟨Z1148,(R Z4670 u127 127),Z1148,Z1148⟩,⟨(R Z1870 u108 108),Z5526,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2688 49),Z6252,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4219,(R Z7622 u64 64),(R u65 Z440 65)⟩,⟨Z1356,Z5249,Z1356,Z1356⟩,⟨(R u45 Z2089 45),(R Z5630 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4352,(R (R Z7820 u44 44) u108 108),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1488 93),Z5342,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z5737 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3196,(R Z6747 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7017 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u24 Z1007 24),(R Z4551 u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u49 Z2530 49),Z6036,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R (R Z7355 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),(R Z4731 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1946,(R Z5551 u103 103),Z1946,Z1946⟩,⟨(R Z2760 u56 56),(R (R Z6374 u44 44) u108 108),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4252 u127 127),(R (R Z7715 u44 44) u108 108),(R Z510 u78 78)⟩,⟨Z1391,(R Z5269 u103 103),Z1391,Z1391⟩,⟨Z2171,Z5657,Z2171,Z2171⟩,⟨Z2990,(R (R Z6602 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4396,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5364,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R Z5773 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7119,(R u65 Z64 65)⟩,⟨Z1039,Z4584,Z1039,Z1039⟩,⟨(R Z1813 u103 103),Z5476,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6100 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3854,(R (R Z7515 u44 44) u108 108),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1255 29),Z5209,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5579,Z1973,Z1973⟩,⟨Z2787,Z6418,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z547 76),Z4288,(R (R Z7749 u44 44) u108 108),(R u76 Z547 76)⟩,⟨Z1414,(R Z5297 u127 127),Z1414,Z1414⟩,⟨(R Z2214 u44 44),(R Z5682 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3015,(R (R Z6640 u44 44) u108 108),Z3015,Z3015⟩⟩,⟨⟨Z925,(R Z4439 u103 103),Z925,Z925⟩,⟨(R u29 Z1555 29),Z5384,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R Z5806 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R (R Z7154 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u24 Z1099 24),(R Z4624 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1843 u44 44),(R Z5502 u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2615 113),Z6146,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3884,Z7582,(R (R Z350 u72 72) u103 103)⟩,⟨Z1330,(R Z5227 u103 103),Z1330,Z1330⟩,⟨Z2032,Z5603,Z2032,Z2032⟩,⟨(R u120 Z2878 120),Z6512,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4328,(R (R Z7780 u44 44) u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u76 Z1447 76),Z5322,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2299 45),Z5715,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6708 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z960,Z4480,Z960,Z960⟩,⟨(R u24 Z1611 24),(R Z5417 u127 127),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R Z2482 u108 108),(R Z5856 u127 127),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3455,Z6924,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z6995,(R u1 Z18 1)⟩,⟨(R u24 Z995 24),Z4527,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1733,Z5441,Z1733,Z1733⟩,⟨(R u113 Z2518 113),Z6000,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3758,(R (R Z7274 u44 44) u108 108),(R u76 Z181 76)⟩,⟨(R u24 Z1157 24),Z4686,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 Z1905 109),Z5533,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4226,(R Z7696 u64 64),(R u14 Z465 14)⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z5636,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2947 60),Z6570,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4366 u127 127),(R (R Z7825 u44 44) u108 108),(R u80 Z759 80)⟩,⟨(R u93 Z1492 93),Z5346,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z5745,Z2329,Z2329⟩,⟨Z3208,Z6800,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R (R Z7021 u44 44) u64 64) u108 108),Z35⟩,⟨Z1018,Z4556,Z1018,Z1018⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6062,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3811,(R Z7376 u64 64),(R u14 Z255 14)⟩,⟨(R u24 Z1202 24),Z5195,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1956,(R Z5558 u127 127),Z1956,Z1956⟩,⟨Z2768,Z6384,Z2768,Z2768⟩⟩,⟨⟨(R Z533 u12 12),Z4258,(R Z7731 u64 64),(R Z533 u12 12)⟩,⟨Z1400,(R Z5277 u103 103),Z1400,Z1400⟩,⟨(R Z2183 u108 108),(R Z5664 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2994 u124 124),Z6612,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z883,Z4404,Z883,Z883⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5368,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),(R Z5788 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z6845,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7127 u64 64),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R Z4591 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,(R Z5482 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6116,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3868,(R (R Z7532 u44 44) u108 108),(R u8 Z305 8)⟩,⟨(R u93 Z1287 93),Z5213,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,Z5588,Z1983,Z1983⟩,⟨(R Z2808 u56 56),Z6426,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z554,Z4296,(R (R (R Z7753 u44 44) u64 64) u108 108),Z554⟩,⟨(R u60 Z1420 60),Z5305,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2231,Z5691,Z2231,Z2231⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6650 u44 44) u64 64) u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z929,Z4448,Z929,Z929⟩,⟨(R u29 Z1565 29),(R Z5391 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z5821 u103 103),Z2435,Z2435⟩,⟨Z3395,(R (R (R Z6868 u44 44) u64 64) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R Z7172 u64 64),(R u65 Z115 65)⟩,⟨Z1114,(R Z4631 u103 103),Z1114,Z1114⟩,⟨Z1850,Z5512,Z1850,Z1850⟩,⟨Z2628,Z6160,Z2628,Z2628⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4190,(R (R Z7598 u44 44) u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1342,Z5233,Z1342,Z1342⟩,⟨(R u8 Z2039 8),(R Z5609 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6526,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4334,(R (R Z7798 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1456 76),Z5328,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5719,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6720,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z969,Z4495,Z969,Z969⟩,⟨(R u80 Z1644 80),Z5421,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2498 49),Z5956,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3462,(R (R Z6952 u44 44) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R (R Z7002 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z999,Z4532,Z999,Z999⟩,⟨Z1749,Z5445,Z1749,Z1749⟩,⟨Z2522,Z6008,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3762,(R Z7291 u64 64),Z194⟩,⟨Z1186,Z4701,Z1186,Z1186⟩,⟨Z1924,Z5537,Z1924,Z1924⟩,⟨Z2734,Z6288,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),Z4234,Z7706,(R Z483 u12 12)⟩,⟨Z1369,Z5259,Z1369,Z1369⟩,⟨Z2133,(R Z5642 u127 127),Z2133,Z2133⟩,⟨(R u60 Z2958 60),Z6580,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4374,(R (R Z7830 u44 44) u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1496 93),Z5352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5756,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3234 u64 64),Z6807,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7046 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1025,Z4563,Z1025,Z1025⟩,⟨Z1787,(R Z5465 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3818,(R (R Z7380 u44 44) u108 108),(R u14 Z267 14)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5199,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1963,(R Z5564 u103 103),Z1963,Z1963⟩,⟨(R u120 Z2773 120),Z6396,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z537 u12 12),Z4270,(R Z7740 u64 64),(R Z537 u12 12)⟩,⟨Z1406,(R Z5284 u127 127),Z1406,Z1406⟩,⟨Z2187,(R Z5672 u103 103),Z2187,Z2187⟩,⟨(R Z2998 u124 124),Z6620,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z906,(R Z4420 u127 127),Z906,Z906⟩,⟨(R u93 Z1528 93),(R Z5374 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R Z5794 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3333,(R (R Z6849 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z87,Z3651,(R (R Z7138 u44 44) u108 108),Z87⟩,⟨(R u93 Z1077 93),Z4599,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z5488,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6128,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3876,(R (R Z7549 u44 44) u108 108),(R u8 Z310 8)⟩,⟨Z1304,Z5217,Z1304,Z1304⟩,⟨Z1993,Z5592,Z1993,Z1993⟩,⟨(R (R Z2839 u103 103) u127 127),Z6440,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z558,(R Z4310 u127 127),Z7771,Z558⟩,⟨(R u60 Z1428 60),Z5314,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2236 u108 108),Z5700,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3051 u127 127),Z6664,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z933,Z4462,Z933,Z933⟩,⟨(R u29 Z1569 29),Z5398,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5827 u103 103) u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3417,(R (R Z6894 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R (R Z7220 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1139,(R (R Z4647 u103 103) u127 127),Z1139,Z1139⟩,⟨Z1857,Z5516,Z1857,Z1857⟩,⟨(R u120 Z2660 120),Z6180,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4198,Z7610,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1348,(R Z5239 u103 103),Z1348,Z1348⟩,⟨(R Z2051 u56 56),(R Z5617 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6536,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4340 u103 103),(R (R (R Z7802 u44 44) u64 64) u108 108),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1473 29),(R Z5332 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z5725 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6728,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,(R Z4510 u127 127),Z980,Z980⟩,⟨Z1659,Z5425,Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z5968,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z6963,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z6984,(R u1 Z5 1)⟩,⟨Z988,Z4518,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z5986,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3733,(R (R Z7250 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z4666,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1867,Z5523,Z1867,Z1867⟩,⟨(R u120 Z2673 120),Z6216,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4212,(R (R Z7615 u44 44) u108 108),(R (R u8 Z375 8) u16 16)⟩,⟨Z1353,(R Z5246 u127 127),Z1353,Z1353⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5625 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z6548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4348,(R Z7816 u64 64),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),(R Z5339 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5732,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),Z6740,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,Z7014,(R u65 Z27 65)⟩,⟨Z1004,Z4547,Z1004,Z1004⟩,⟨Z1755,Z5452,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6024,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R (R Z7346 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1194,(R Z4707 u127 127),Z1194,Z1194⟩,⟨Z1940,Z5546,Z1940,Z1940⟩,⟨(R Z2756 u56 56),Z6364,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u76 Z500 76),Z4248,(R (R Z7712 u44 44) u108 108),(R u76 Z500 76)⟩,⟨Z1382,Z5266,Z1382,Z1382⟩,⟨(R Z2158 u44 44),Z5654,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2979,Z6594,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4384,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5358,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5766 u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u120 Z3310 120),(R Z6817 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7100 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z1036 u88 88),Z4572,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1800,(R Z5473 u103 103),Z1800,Z1800⟩,⟨Z2574,Z6088,Z2574,Z2574⟩⟩,⟨⟨(R Z296 u72 72),Z3825,Z7495,(R Z296 u72 72)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5206,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1969,Z5572,Z1969,Z1969⟩,⟨Z2779,Z6412,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z544 76),(R Z4281 u103 103),Z7746,(R u76 Z544 76)⟩,⟨Z1411,(R (R Z5291 u103 103) u127 127),Z1411,Z1411⟩,⟨Z2209,(R Z5679 u127 127),Z2209,Z2209⟩,⟨(R u60 Z3006 60),(R (R Z6632 u44 44) u108 108),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z922,Z4431,Z922,Z922⟩,⟨(R Z1552 u78 78),(R Z5381 u127 127),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),(R Z5801 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3351,Z6857,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R Z7151 u64 64),(R u1 Z92 1)⟩,⟨Z1095,(R Z4619 u127 127),Z1095,Z1095⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6138,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3881,(R Z7565 u64 64),(R Z347 u72 72)⟩,⟨Z1327,Z5224,Z1327,Z1327⟩,⟨Z2001,(R Z5600 u103 103),Z2001,Z2001⟩,⟨(R u120 Z2872 120),(R (R Z6506 u44 44) u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4322,(R (R Z7777 u44 44) u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1442 76),(R Z5319 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2241,Z5710,Z2241,Z2241⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6688 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z957,Z4470,Z957,Z957⟩,⟨(R u93 Z1591 93),(R Z5407 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2476 80),(R Z5846 u127 127),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3451,Z6909,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z6990,(R u1 Z14 1)⟩,⟨Z992,(R Z4524 u103 103),Z992,Z992⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z5994,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3739,(R Z7271 u64 64),(R Z165 u12 12)⟩,⟨(R u24 Z1151 24),(R Z4671 u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1871,Z5527,Z1871,Z1871⟩,⟨(R u49 Z2693 49),Z6256,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4220,Z7689,(R u65 Z441 65)⟩,⟨Z1357,(R Z5250 u103 103),Z1357,Z1357⟩,⟨(R u45 Z2095 45),(R (R Z5631 u103 103) u127 127),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2934 113),Z6564,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z750 u13 13),Z4362,(R (R Z7821 u44 44) u108 108),(R Z750 u13 13)⟩,⟨(R u93 Z1489 93),Z5343,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5738,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,(R (R Z6772 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R (R Z7018 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u24 Z1008 24),(R Z4552 u127 127),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1761,(R Z5456 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z6048,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3795,(R (R Z7363 u44 44) u108 108),Z244⟩,⟨(R Z1198 u88 88),(R Z4732 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1948,Z5552,Z1948,Z1948⟩,⟨(R u120 Z2762 120),(R (R Z6376 u44 44) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z512,Z4253,(R (R Z7716 u44 44) u108 108),Z512⟩,⟨Z1394,Z5272,Z1394,Z1394⟩,⟨Z2179,Z5658,Z2179,Z2179⟩,⟨Z2991,(R (R Z6604 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4400,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5365 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R Z5778 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R Z6838 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7120,(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),(R Z4586 u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1814 u103 103),Z5479,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z6102,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3860,Z7516,Z300⟩,⟨Z1278,Z5210,Z1278,Z1278⟩,⟨Z1974,(R Z5580 u127 127),Z1974,Z1974⟩,⟨Z2801,Z6420,Z2801,Z2801⟩⟩,⟨⟨(R u76 Z548 76),Z4292,(R (R Z7750 u44 44) u108 108),(R u76 Z548 76)⟩,⟨Z1415,Z5298,Z1415,Z1415⟩,⟨Z2215,(R Z5685 u103 103),Z2215,Z2215⟩,⟨Z3018,(R (R Z6644 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z926,Z4442,Z926,Z926⟩,⟨(R u29 Z1556 29),Z5385,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5809,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,(R Z6862 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R (R Z7155 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u24 Z1107 24),(R Z4626 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1845,(R Z5508 u127 127),Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z6148,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3885,Z7586,(R (R Z351 u72 72) u103 103)⟩,⟨Z1335,Z5228,Z1335,Z1335⟩,⟨(R u8 Z2034 8),Z5606,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2880 120),Z6516,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z605 76),Z4330,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u76 Z605 76)⟩,⟨Z1450,Z5325,Z1450,Z1450⟩,⟨(R u45 Z2302 45),(R Z5716 u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6712 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z962,Z4488,Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5418,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R Z5862 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R (R Z6925 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z6998,(R u65 Z19 65)⟩,⟨(R u24 Z996 24),Z4528,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1735,(R Z5442 u127 127),Z1735,Z1735⟩,⟨(R u113 Z2519 113),(R (R Z6002 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3759,(R (R Z7275 u44 44) u108 108),(R u76 Z182 76)⟩,⟨(R u24 Z1158 24),Z4687,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),(R Z5534 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6272,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4227,(R (R Z7698 u44 44) u108 108),(R u14 Z466 14)⟩,⟨Z1363,Z5256,Z1363,Z1363⟩,⟨(R u109 Z2121 109),(R Z5637 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2950 60),Z6572,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4368 u127 127),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u80 Z760 80)⟩,⟨(R u93 Z1493 93),Z5347,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z5746 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,Z6803,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7025,(R u1 Z37 1)⟩,⟨Z1019,(R Z4558 u103 103),Z1019,Z1019⟩,⟨Z1770,Z5462,Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z6064,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3813,(R (R Z7377 u44 44) u108 108),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u24 Z1203 24),Z5196,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1957,(R Z5559 u103 103),Z1957,Z1957⟩,⟨Z2770,Z6386,Z2770,Z2770⟩⟩,⟨⟨(R Z534 u12 12),Z4260,Z7733,(R Z534 u12 12)⟩,⟨Z1401,Z5279,Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z5667,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2995 u124 124),Z6614,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z894,Z4414,Z894,Z894⟩,⟨(R u29 Z1509 29),Z5371,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2381 u78 78),(R Z5789 u103 103),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3327,Z6846,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,Z7129,(R u65 Z69 65)⟩,⟨Z1065,(R Z4592 u103 103),Z1065,Z1065⟩,⟨Z1819,(R Z5483 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3873,(R (R Z7539 u44 44) u108 108),(R u8 Z307 8)⟩,⟨(R u93 Z1292 93),(R Z5214 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,Z5589,Z1984,Z1984⟩,⟨(R Z2810 u56 56),Z6428,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z555,Z4306,(R Z7758 u64 64),Z555⟩,⟨(R u60 Z1422 60),(R Z5306 u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2232,(R Z5692 u127 127),Z2232,Z2232⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z6652 u44 44) u64 64) u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z930,Z4450,Z930,Z930⟩,⟨(R u29 Z1566 29),(R Z5392 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5822 u103 103) u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3399,(R Z6873 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R (R Z7181 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1127,(R Z4632 u103 103),Z1127,Z1127⟩,⟨Z1851,(R Z5513 u103 103),Z1851,Z1851⟩,⟨(R u60 Z2642 60),Z6164,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u8 Z357 8),Z4194,(R (R Z7605 u44 44) u108 108),(R u8 Z357 8)⟩,⟨Z1344,(R Z5234 u127 127),Z1344,Z1344⟩,⟨(R u8 Z2043 8),Z5612,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6528,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4336,(R (R Z7799 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1461 u124 124),Z5329,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2313 109),Z5720,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6723,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z970,Z4496,Z970,Z970⟩,⟨(R u80 Z1648 80),Z5422,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2500 49),Z5958,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3463,Z6954,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R (R Z7009 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z1000 24),Z4534,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1750,(R Z5446 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z6012,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R (R Z7313 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1187,Z4702,Z1187,Z1187⟩,⟨Z1927,Z5540,Z1927,Z1927⟩,⟨Z2742,Z6350,Z2742,Z2742⟩⟩,⟨⟨(R u76 Z488 76),Z4235,Z7707,(R u76 Z488 76)⟩,⟨Z1370,(R Z5260 u103 103),Z1370,Z1370⟩,⟨Z2136,Z5645,Z2136,Z2136⟩,⟨(R u60 Z2959 60),Z6584,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4377,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1497 93),Z5353,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z5760 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u64 64),Z6810,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7060,(R u1 Z41 1)⟩,⟨Z1029,Z4564,Z1029,Z1029⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨(R u113 Z2555 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3820,(R (R Z7381 u44 44) u108 108),Z283⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5200 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1965,(R (R Z5565 u103 103) u127 127),Z1965,Z1965⟩,⟨(R u120 Z2774 120),(R Z6398 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z539 76),Z4272,(R (R Z7741 u44 44) u108 108),(R u76 Z539 76)⟩,⟨Z1407,(R Z5285 u103 103),Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z5673,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2999,Z6624,Z2999,Z2999⟩⟩,⟨⟨Z907,Z4422,Z907,Z907⟩,⟨(R u93 Z1530 93),Z5375,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R (R Z5795 u103 103) u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3335,Z6853,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R (R Z7145 u44 44) u108 108),Z88⟩,⟨(R u93 Z1082 93),Z4602,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z5489,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6130,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z315,Z3877,(R (R Z7550 u44 44) u108 108),Z315⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨Z1994,Z5593,Z1994,Z1994⟩,⟨(R u120 Z2867 120),Z6444,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z564,(R Z4312 u127 127),Z7773,Z564⟩,⟨(R u60 Z1431 60),Z5315,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2237 u108 108),(R Z5701 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3054 60),Z6666,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z934,Z4463,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5401,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5830 u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3422,Z6899,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,Z7224,(R u65 Z126 65)⟩,⟨Z1140,(R (R Z4648 u103 103) u127 127),Z1140,Z1140⟩,⟨Z1860,Z5519,Z1860,Z1860⟩,⟨(R u120 Z2661 120),Z6192,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4202,(R Z7611 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1349,Z5240,Z1349,Z1349⟩,⟨Z2067,Z5618,Z2067,Z2067⟩,⟨(R u49 Z2895 49),Z6538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4342,Z7808,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1476 29),Z5333,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),(R Z5726 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z6729,Z3158,Z3158⟩⟩,⟨⟨Z983,(R Z4511 u127 127),Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z5974,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R (R Z6964 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R (R Z6985 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z989,Z4519,Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z5988,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z139,Z3735,(R (R Z7258 u44 44) u108 108),Z139⟩,⟨Z1146,Z4667,Z1146,Z1146⟩,⟨(R Z1868 u108 108),(R Z5524 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2678 u124 124),Z6224,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4215,(R (R Z7616 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1354,Z5247,Z1354,Z1354⟩,⟨Z2083,(R Z5626 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z6552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4349,(R (R Z7818 u44 44) u108 108),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5340,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5733,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R (R Z6741 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7015 u64 64),(R u65 Z28 65)⟩,⟨Z1005,Z4548,Z1005,Z1005⟩,⟨Z1756,(R Z5453 u127 127),Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z6026 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z7352 u64 64),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R Z4708 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1941,Z5549,Z1941,Z1941⟩,⟨(R Z2757 u56 56),Z6366,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4250 u127 127),(R (R Z7713 u44 44) u108 108),(R u76 Z501 76)⟩,⟨Z1383,(R Z5267 u127 127),Z1383,Z1383⟩,⟨(R Z2159 u44 44),(R Z5655 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2982,Z6596,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4386,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5361,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5767 u103 103) u127 127),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6831,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7101,(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),Z4582,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1811,Z5474,Z1811,Z1811⟩,⟨Z2575,Z6092,Z2575,Z2575⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3830,Z7498,(R (R Z297 u72 72) u78 78)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z5207 u127 127),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1971,Z5575,Z1971,Z1971⟩,⟨Z2780,Z6414,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z545 76),(R Z4282 u103 103),(R Z7747 u64 64),(R u76 Z545 76)⟩,⟨Z1412,Z5293,Z1412,Z1412⟩,⟨(R Z2210 u44 44),(R Z5680 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3009 60),(R (R Z6634 u44 44) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z923,Z4435,Z923,Z923⟩,⟨Z1553,(R Z5382 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2396 45),Z5802,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3352,Z6858,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3677,(R (R Z7152 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u24 Z1096 24),(R Z4620 u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1837,(R Z5498 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3882,Z7580,(R (R Z348 u72 72) u103 103)⟩,⟨Z1328,Z5225,Z1328,Z1328⟩,⟨Z2002,Z5601,Z2002,Z2002⟩,⟨(R u120 Z2874 120),(R (R Z6508 u44 44) u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4325,(R (R Z7778 u44 44) u108 108),(R u76 Z599 76)⟩,⟨Z1444,Z5320,Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z5711,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6692,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z958,Z4472,Z958,Z958⟩,⟨(R u93 Z1593 93),Z5410,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2477 80),(R Z5852 u127 127),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3452,(R (R Z6910 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z6993,(R u1 Z15 1)⟩,⟨Z993,Z4525,Z993,Z993⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨(R u113 Z2516 113),Z5996,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3741,(R (R Z7272 u44 44) u108 108),(R u76 Z175 76)⟩,⟨(R u24 Z1154 24),(R Z4672 u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z1873 45),(R Z5531 u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z6260,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,(R Z4223 u103 103),(R (R Z7690 u44 44) u108 108),Z455⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z5632,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R Z6566 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z755 80),Z4364,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),(R Z5344 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5741,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3206,Z6795,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R (R Z7019 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1009,Z4554,Z1009,Z1009⟩,⟨Z1762,Z5457,Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6052,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3799,(R (R Z7370 u44 44) u108 108),Z247⟩,⟨(R Z1199 u88 88),Z5193,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1951,Z5553,Z1951,Z1951⟩,⟨(R u120 Z2763 120),Z6378,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z524,Z4254,(R (R (R Z7717 u44 44) u64 64) u108 108),Z524⟩,⟨Z1395,Z5275,Z1395,Z1395⟩,⟨Z2180,Z5661,Z2180,Z2180⟩,⟨Z2992,Z6606,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4401,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5366,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2360 109),Z5781,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,Z6840,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7121 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),(R Z4587 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1815,(R Z5480 u127 127),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6108,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3861,Z7520,(R u8 Z302 8)⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z5586 u127 127),Z1975,Z1975⟩,⟨Z2804,(R (R Z6422 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨Z550,Z4294,(R (R Z7751 u44 44) u108 108),Z550⟩,⟨(R u60 Z1417 60),Z5301,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2229,(R (R Z5686 u103 103) u127 127),Z2229,Z2229⟩,⟨Z3041,(R (R Z6646 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z927,Z4444,Z927,Z927⟩,⟨(R u29 Z1557 29),Z5388,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),(R Z5810 u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3392,(R (R Z6863 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,(R (R Z7156 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),(R Z4627 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1847,Z5510,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6154,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3886,(R Z7587 u64 64),(R Z352 u103 103)⟩,⟨Z1337,Z5229,Z1337,Z1337⟩,⟨Z2035,(R Z5607 u127 127),Z2035,Z2035⟩,⟨(R u120 Z2883 120),Z6520,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4331,(R Z7786 u64 64),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u76 Z1451 76),(R Z5326 u127 127),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2303 45),(R Z5717 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,Z6713,Z3105,Z3105⟩⟩,⟨⟨Z967,Z4490,Z967,Z967⟩,⟨(R u80 Z1638 80),Z5419,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2493 49),(R Z5868 u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,Z6927,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7000 u64 64),(R u65 Z20 65)⟩,⟨Z997,Z4530,Z997,Z997⟩,⟨Z1736,Z5443,Z1736,Z1736⟩,⟨(R u113 Z2520 113),(R (R Z6004 u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3760,(R (R Z7276 u44 44) u108 108),(R u76 Z187 76)⟩,⟨Z1161,Z4688,Z1161,Z1161⟩,⟨(R u109 Z1917 109),Z5535,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z6280,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4231,(R Z7704 u64 64),(R u14 Z476 14)⟩,⟨Z1364,(R Z5257 u127 127),Z1364,Z1364⟩,⟨(R u109 Z2122 109),Z5638,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2952,(R (R Z6574 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z776,Z4370,(R (R Z7828 u44 44) u108 108),Z776⟩,⟨(R u93 Z1494 93),Z5350,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z5752 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),Z6804,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R Z7026 u64 64),(R u1 Z38 1)⟩,⟨Z1023,(R Z4559 u103 103),Z1023,Z1023⟩,⟨Z1772,(R Z5463 u127 127),Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z6068,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3816,(R (R Z7378 u44 44) u108 108),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5197,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1960,(R Z5560 u103 103),Z1960,Z1960⟩,⟨(R u120 Z2771 120),Z6388,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z535 u12 12),Z4262,(R (R Z7734 u44 44) u108 108),(R Z535 u12 12)⟩,⟨Z1403,Z5280,Z1403,Z1403⟩,⟨(R Z2185 u108 108),Z5670,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2996 u124 124),Z6616,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z904,Z4416,Z904,Z904⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5372 u127 127),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2382,(R Z5790 u103 103),Z2382,Z2382⟩,⟨Z3328,(R Z6847 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R (R Z7130 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4595,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z5486 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6120,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3874,(R (R Z7546 u44 44) u108 108),(R u8 Z308 8)⟩,⟨(R u93 Z1293 93),Z5215,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,(R Z5590 u103 103),Z1987,Z1987⟩,⟨(R u120 Z2817 120),Z6432,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z556,Z4308,(R (R Z7769 u44 44) u108 108),Z556⟩,⟨Z1424,(R Z5312 u127 127),Z1424,Z1424⟩,⟨Z2233,Z5693,Z2233,Z2233⟩,⟨(R (R Z3048 u124 124) u127 127),Z6656,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z931,Z4451,Z931,Z931⟩,⟨(R u29 Z1567 29),(R Z5395 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5823 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R (R Z7208 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1128,(R Z4643 u103 103),Z1128,Z1128⟩,⟨Z1854,Z5514,Z1854,Z1854⟩,⟨(R u60 Z2648 60),(R Z6166 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4195,Z7607,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1346,Z5236,Z1346,Z1346⟩,⟨(R u8 Z2045 8),Z5615,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6532 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4338 u103 103),(R (R Z7800 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),Z5330,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5723,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6724 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z971,Z4506,Z971,Z971⟩,⟨(R u80 Z1651 80),(R Z5423 u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2502 49),Z5960,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3464,Z6957,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,Z7010,(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),Z4535,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1751,Z5447,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z6016,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3764,Z7318,(R u1 Z207 1)⟩,⟨Z1190,Z4703,Z1190,Z1190⟩,⟨Z1930,(R Z5541 u127 127),Z1930,Z1930⟩,⟨Z2751,Z6352,Z2751,Z2751⟩⟩,⟨⟨(R u76 Z489 76),Z4236,Z7708,(R u76 Z489 76)⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨Z2145,(R Z5646 u127 127),Z2145,Z2145⟩,⟨(R u60 Z2962 60),Z6586,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4378,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1498 93),Z5354,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R Z5761 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,(R (R Z6811 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7061 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1030,Z4566,Z1030,Z1030⟩,⟨Z1789,Z5468,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z6076 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3821,(R (R (R Z7382 u44 44) u64 64) u108 108),Z292⟩,⟨(R u24 Z1212 24),Z5201,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1966,Z5567,Z1966,Z1966⟩,⟨(R u120 Z2775 120),(R Z6400 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4276,Z7742,(R u76 Z541 76)⟩,⟨Z1408,(R Z5286 u103 103),Z1408,Z1408⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨(R u60 Z3000 60),(R Z6626 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z908,Z4425,Z908,Z908⟩,⟨(R u93 Z1531 93),Z5376,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z5796,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,Z6854,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,Z7146,(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z4603,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5492,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6132,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3878,(R (R (R Z7551 u44 44) u64 64) u108 108),Z320⟩,⟨Z1321,(R Z5221 u127 127),Z1321,Z1321⟩,⟨Z1996,Z5596,Z1996,Z1996⟩,⟨(R u120 Z2868 120),(R Z6448 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4314,Z7774,(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1434 u12 12),Z5316,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2238 u108 108),(R Z5707 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3056 60),(R Z6672 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z936,Z4464,Z936,Z936⟩,⟨(R u93 Z1581 93),(R Z5402 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5831 u103 103) u127 127),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3424,(R Z6900 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7240,(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z4652,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1863,(R Z5520 u127 127),Z1863,Z1863⟩,⟨(R u120 Z2666 120),Z6196,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4206,(R (R Z7612 u44 44) u108 108),(R u8 Z366 8)⟩,⟨Z1350,Z5241,Z1350,Z1350⟩,⟨(R u120 Z2068 120),Z5619,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u49 Z2901 49),Z6540,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4343,(R Z7811 u64 64),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z5334,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z5727 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),(R Z6730 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z984,(R Z4512 u127 127),Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5429,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z5976,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z6965,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z6986,(R u1 Z9 1)⟩,⟨(R u24 Z990 24),Z4520,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5434,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z5990,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z141,Z3737,(R (R Z7265 u44 44) u108 108),Z141⟩,⟨(R Z1147 u88 88),Z4668,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1869 u108 108),Z5525,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),Z6244,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4216,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u1 Z420 1)⟩,⟨Z1355,Z5248,Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R Z5627 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),Z6556,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4350,(R (R Z7819 u44 44) u108 108),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z5341,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5736,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,Z6742,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R Z7016 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u24 Z1006 24),(R Z4550 u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨(R u49 Z2529 49),(R Z6028 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7354,(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R Z4730 u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,(R Z5550 u127 127),Z1943,Z1943⟩,⟨(R Z2758 u56 56),Z6368,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z505,(R Z4251 u127 127),(R (R Z7714 u44 44) u108 108),Z505⟩,⟨Z1388,Z5268,Z1388,Z1388⟩,⟨Z2170,Z5656,Z2170,Z2170⟩,⟨Z2989,(R Z6600 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4392 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5362 u127 127),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2356 109),Z5772,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R (R Z6832 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7106 u64 64),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z4583,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1812 u103 103),Z5475,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z6096,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3833,(R Z7500 u64 64),(R Z298 u78 78)⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨Z1972,(R Z5576 u127 127),Z1972,Z1972⟩,⟨Z2785,Z6416,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z546 76),(R Z4284 u103 103),(R (R Z7748 u44 44) u108 108),(R u76 Z546 76)⟩,⟨Z1413,Z5296,Z1413,Z1413⟩,⟨(R Z2212 u44 44),(R Z5681 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3011,(R (R Z6636 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨Z924,Z4436,Z924,Z924⟩,⟨(R u29 Z1554 29),Z5383,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z5805,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3355,Z6860,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R (R Z7153 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u24 Z1098 24),(R Z4623 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1840 u44 44),Z5501,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2614 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3883,(R (R Z7581 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1329,Z5226,Z1329,Z1329⟩,⟨Z2030,Z5602,Z2030,Z2030⟩,⟨(R u120 Z2877 120),Z6510,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4326,(R (R Z7779 u44 44) u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u76 Z1445 76),Z5321,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2298 45),Z5712,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6696,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z959,Z4476,Z959,Z959⟩,⟨Z1606,(R Z5411 u127 127),Z1606,Z1606⟩,⟨(R u80 Z2481 80),Z5855,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3454,Z6912,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R (R Z6994 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u24 Z994 24),Z4526,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1725,Z5438,Z1725,Z1725⟩,⟨(R u113 Z2517 113),Z5998,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3756,(R (R Z7273 u44 44) u108 108),(R u76 Z176 76)⟩,⟨(R u24 Z1155 24),Z4675,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1894,Z5532,Z1894,Z1894⟩,⟨(R u113 Z2713 113),Z6264,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,(R Z4224 u103 103),Z7692,Z459⟩,⟨Z1359,Z5252,Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z5633,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z6568 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z758 80),(R Z4365 u127 127),(R (R Z7823 u44 44) u108 108),(R u80 Z758 80)⟩,⟨(R u93 Z1491 93),Z5345,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z5742 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3207,(R (R Z6799 u44 44) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7020 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1017,Z4555,Z1017,Z1017⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z6060,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3810,Z7374,(R u14 (R u8 Z249 8) 14)⟩,⟨Z1200,Z5194,Z1200,Z1200⟩,⟨Z1954,Z5554,Z1954,Z1954⟩,⟨(R u120 Z2764 120),Z6380,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z531,Z4256,(R Z7722 u64 64),Z531⟩,⟨Z1396,(R Z5276 u127 127),Z1396,Z1396⟩,⟨Z2182,(R Z5662 u127 127),Z2182,Z2182⟩,⟨(R Z2993 u124 124),Z6608,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4403,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5367,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),(R Z5782 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,(R (R Z6841 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7126,(R u65 Z67 65)⟩,⟨Z1042,(R Z4588 u127 127),Z1042,Z1042⟩,⟨(R Z1817 u103 103),(R Z5481 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z6114,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3866,(R (R Z7524 u44 44) u108 108),(R u8 Z304 8)⟩,⟨(R u93 Z1286 93),Z5212,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z5587,Z1976,Z1976⟩,⟨Z2807,(R (R Z6424 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z551,Z4295,(R (R Z7752 u44 44) u108 108),Z551⟩,⟨Z1418,(R Z5302 u127 127),Z1418,Z1418⟩,⟨Z2230,Z5688,Z2230,Z2230⟩,⟨Z3045,(R (R Z6648 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z928,Z4446,Z928,Z928⟩,⟨(R u29 Z1564 29),(R Z5389 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R Z5816 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,(R (R Z6867 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R (R (R Z7157 u44 44) u64 64) u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),(R Z4628 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1848,Z5511,Z1848,Z1848⟩,⟨Z2626,Z6156,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z354 8),Z3923,(R (R Z7590 u44 44) u108 108),(R u8 Z354 8)⟩,⟨Z1341,Z5230,Z1341,Z1341⟩,⟨(R u8 Z2037 8),Z5608,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2887 120),Z6524,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4332,(R (R Z7797 u44 44) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1453 76),Z5327,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2306 45),Z5718,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6718,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z968,Z4492,Z968,Z968⟩,⟨(R u80 Z1642 80),Z5420,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2497 49),Z5883,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3460,Z6948,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7001,(R u65 Z21 65)⟩,⟨Z998,Z4531,Z998,Z998⟩,⟨Z1737,Z5444,Z1737,Z1737⟩,⟨(R u113 Z2521 113),Z6006,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3761,(R (R (R Z7277 u44 44) u64 64) u108 108),(R Z190 u72 72)⟩,⟨Z1167,(R Z4692 u127 127),Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5536,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z6286,Z2731,Z2731⟩⟩,⟨⟨(R u14 Z478 14),Z4232,(R (R Z7705 u44 44) u108 108),(R u14 Z478 14)⟩,⟨Z1368,Z5258,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5641,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2957 60),(R (R Z6576 u44 44) u108 108),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4373,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1495 93),(R Z5351 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z5753 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3233 u64 64),(R Z6805 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7030 u64 64),(R u1 Z39 1)⟩,⟨Z1024,(R Z4560 u103 103),Z1024,Z1024⟩,⟨Z1786,Z5464,Z1786,Z1786⟩,⟨(R u113 Z2553 113),Z6070,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3817,(R (R Z7379 u44 44) u108 108),(R u8 Z263 8)⟩,⟨(R u24 Z1206 24),Z5198,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1962,(R Z5561 u103 103),Z1962,Z1962⟩,⟨(R u120 Z2772 120),Z6392,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4266,Z7738,(R Z536 u12 12)⟩,⟨Z1404,Z5283,Z1404,Z1404⟩,⟨(R Z2186 u108 108),(R Z5671 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,Z6619,Z2997,Z2997⟩⟩,⟨⟨Z905,(R Z4418 u127 127),Z905,Z905⟩,⟨(R u93 Z1527 93),Z5373,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z5791 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,Z6848,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7137,(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4596,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R (R Z5487 u103 103) u127 127),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6126,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3875,(R (R Z7547 u44 44) u108 108),(R u8 Z309 8)⟩,⟨(R u93 Z1299 93),Z5216,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1989,Z5591,Z1989,Z1989⟩,⟨(R u120 Z2820 120),Z6436,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z557,(R Z4309 u127 127),Z7770,Z557⟩,⟨(R u60 Z1426 60),Z5313,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z5696,Z2235,Z2235⟩,⟨(R (R Z3050 u124 124) u127 127),Z6660,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z932,Z4452,Z932,Z932⟩,⟨(R u29 Z1568 29),(R (R Z5396 u103 103) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5826 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3413,Z6893,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7212,(R u65 Z118 65)⟩,⟨Z1138,(R Z4644 u103 103),Z1138,Z1138⟩,⟨Z1856,Z5515,Z1856,Z1856⟩,⟨(R Z2651 u56 56),(R Z6168 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z360 8),Z4196,Z7609,(R u8 Z360 8)⟩,⟨Z1347,Z5237,Z1347,Z1347⟩,⟨(R u8 Z2048 8),(R Z5616 u127 127),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6534,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4339 u103 103),(R (R Z7801 u44 44) u108 108),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1472 29),Z5331,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R Z5724 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6725,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,Z4508,Z979,Z979⟩,⟨(R Z1654 u88 88),Z5424,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),Z5964,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z6958 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,Z7011,(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),Z4536,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1752,Z5448,Z1752,Z1752⟩,⟨(R u49 Z2525 49),Z6020,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R (R Z7325 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1191,Z4704,Z1191,Z1191⟩,⟨Z1936,(R Z5543 u103 103),Z1936,Z1936⟩,⟨Z2754,Z6360,Z2754,Z2754⟩⟩,⟨⟨Z495,Z4246,Z7709,Z495⟩,⟨Z1377,Z5262,Z1377,Z1377⟩,⟨Z2156,(R Z5652 u127 127),Z2156,Z2156⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨Z830,Z4380,Z830,Z830⟩,⟨(R u93 Z1499 93),(R Z5355 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5762 u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u120 Z3304 120),Z6812,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R (R Z7088 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1031,Z4567,Z1031,Z1031⟩,⟨Z1791,Z5471,Z1791,Z1791⟩,⟨(R u113 Z2557 113),Z6080,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3823,Z7490,(R (R Z294 u72 72) u78 78)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5202,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1967,Z5570,Z1967,Z1967⟩,⟨(R u120 Z2776 120),Z6406,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4278,Z7743,(R u76 Z542 76)⟩,⟨Z1409,(R Z5287 u103 103),Z1409,Z1409⟩,⟨Z2203,Z5675,Z2203,Z2203⟩,⟨(R u60 Z3004 60),(R Z6628 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z920,Z4426,Z920,Z920⟩,⟨(R u93 Z1533 93),Z5377,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z5797,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3339,(R Z6855 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,Z7147,(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),Z4604,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1830,(R Z5493 u127 127),Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z6134,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3879,Z7555,Z340⟩,⟨Z1322,Z5222,Z1322,Z1322⟩,⟨Z1998,Z5598,Z1998,Z1998⟩,⟨(R u120 Z2869 120),Z6496,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z593 76),Z4316,(R Z7775 u64 64),(R u76 Z593 76)⟩,⟨Z1440,Z5317,Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z5708,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3061 60),Z6676,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z941,(R Z4466 u127 127),Z941,Z941⟩,⟨(R u93 Z1582 93),Z5403,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2470 80),(R (R Z5837 u103 103) u127 127),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3427,Z6903,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7241 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z4655,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1865 u108 108),Z5521,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2667 120),Z6204,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4210,(R (R Z7613 u44 44) u108 108),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1351,Z5242,Z1351,Z1351⟩,⟨(R u120 Z2070 120),Z5620,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2908 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4344,(R Z7814 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5335,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2319 109),(R Z5730 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),Z6735,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z985,Z4514,Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5430 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z5978,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z6966,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39906 ok39906)

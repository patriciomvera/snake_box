import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s17686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298059827641410191404) (lf 57349) (lf 57349)) (node (lf 97926090784102505085681668) (lf 1107999865461932040) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129722712109) (lf 3359063)) (node (node (lf 3154255887) (lf 8265060178308352278580) (lf 3154255887) (lf 3154255887)) (node (lf 8707854107422429315212) (lf 114360350015526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135256306770130) (lf 954870334661230632)) (node (node (lf 8412526040113556504708) (lf 9298113881832055013440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2040033) (lf 1153035867104346182) (lf 2040033) (lf 2040033)) (lf 17249018101) (lf 954875284275494988)) (node (node (lf 11363716797751741415444) (lf 9372026971011221946454) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 7852630117) (lf 3178773) (lf 8265060158517142978576))) (node (node (node (lf 7158066364012550996100) (lf 9371954890327439704108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035945575395639430) (lf 107761535320076) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507057627309) (lf 3260771)) (node (node (lf 9731956877) (lf 9372062981116543303732) (lf 9731956877) (lf 9731956877)) (node (lf 132505178579145) (lf 127556637229126) (lf 132505178579145) (lf 132505178579145)) (lf 139104933028053) (lf 1116987276527599660)) (node (node (lf 57728185999399) (lf 112163608428616) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832804045) (lf 1153056760912593012) (lf 14832804045) (lf 14832804045)) (lf 115457101795695841518534718) (lf 16913031292)) (node (node (lf 31339772813353) (lf 140750776918086) (lf 31339772813353) (lf 31339772813353)) (lf 7986815079) (lf 3490079) (lf 8264961092519480180776))) (node (node (node (lf 13356032135) (lf 109962840309806) (lf 13356032135) (lf 13356032135)) (node (lf 114912455614661) (lf 17181032462) (lf 114912455614661) (lf 114912455614661)) (lf 140203907735727) (lf 3375485)) (node (node (lf 5838659591) (lf 8265096208204882935862) (lf 5838659591) (lf 5838659591)) (node (lf 64327135043605) (lf 936856480001851448) (lf 64327135043605) (lf 64327135043605)) (lf 113039213253971786519593014) (lf 1144013269854871604)) (node (node (lf 24741897609229) (lf 8265096220299510841420) (lf 24741897609229) (lf 24741897609229)) (lf 193520556818512) (lf 141304224751857) (lf 1135043456478969976)) (node (node (lf 2072769) (lf 1062939679260966920) (lf 2072769) (lf 2072769)) (lf 16577781927) (lf 3522869) (lf 9298239969427482083368))) (node (node (node (lf 3020038157) (lf 7084369478396991160372) (lf 3020038157) (lf 3020038157)) (node (lf 59928820162629) (lf 8707610890496253411364) (lf 59928820162629) (lf 59928820162629)) (lf 141303419363561) (lf 810737552788455440)) (node (node (lf 352291) (lf 7822338327135587500096) (lf 352291) (lf 352291)) (node (lf 14967038151) (lf 8707755023276515573828) (lf 14967038151) (lf 14967038151)) (lf 9372063017957162926262) (lf 954868685058244672)) (node (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (lf 1876163) (lf 3318163) (lf 9297969740255699828752)) (node (node (lf 175926223028280) (lf 135247849521160) (lf 175926223028280) (lf 175926223028280)) (lf 136905372803241) (lf 3547567) (lf 7896026213243641315372)))) (node (node (node (node (lf 548883) (lf 116559775957036) (lf 548883) (lf 548883)) (node (lf 117111747289221) (lf 1108013059601661960) (lf 117111747289221) (lf 117111747289221)) (lf 68727060930605) (lf 3391835)) (node (node (lf 96216999387275) (lf 123157382692916) (lf 96216999387275) (lf 96216999387275)) (node (lf 62127843418185) (lf 1062940778772758566) (lf 62127843418185) (lf 62127843418185)) (lf 68727329415253) (lf 1134999476013858856)) (node (node (lf 100617059377319) (lf 9150548936441364922432) (lf 100617059377319) (lf 100617059377319)) (node (lf 778315) (lf 9003074066341757288518) (lf 778315) (lf 778315)) (lf 1024123) (lf 14227767331)) (node (node (lf 31339772796967) (lf 9298276029010826690656) (lf 31339772796967) (lf 31339772796967)) (lf 6778560549) (lf 3211543) (lf 131951059927056))) (node (node (node (lf 1409392645) (lf 7379508373079091216430) (lf 1409392645) (lf 1409392645)) (node (lf 40136939708425) (lf 129751768203276) (lf 40136939708425) (lf 40136939708425)) (lf 9298240007368015970476) (lf 3359083)) (node (node (lf 1543675923) (lf 7822284278442500816950) (lf 1543675923) (lf 1543675923)) (node (lf 132506252353737) (lf 129756331606096) (lf 132506252353737) (lf 132506252353737)) (lf 9298276040563618513076) (lf 954870335063883822)) (node (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (lf 6510338135) (lf 140754603131102) (lf 1008922877850550356)) (node (node (lf 66524279136297) (lf 882782497342062600) (lf 66524279136297) (lf 66524279136297)) (lf 7449927751) (lf 3162407) (lf 9298059825442386935848))) (node (node (node (lf 79791760605864921497911300) (lf 9298059828740921819182) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128107132035271) (lf 140753863868436) (lf 128107132035271) (lf 128107132035271)) (lf 1144046262788374702) (lf 3506557)) (node (node (lf 2326548) (lf 9150593966940080570422) (lf 2326548) (lf 2326548)) (node (lf 12544308434414017740820) (lf 936857579513495608) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204444672215) (lf 954863182198366262)) (node (node (lf 1351139264859291660) (lf 9150593979034708475980) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 15101305041) (lf 141303956250817) (lf 7527046280379342618640)) (node (node (lf 4362592311) (lf 458760) (lf 4362592311) (lf 4362592311)) (lf 66528037642313) (lf 3359035) (lf 9372080988917983051816))) (node (node (node (lf 5167751181) (lf 9150404814656219037748) (lf 5167751181) (lf 5167751181)) (node (lf 12249124497688531386436) (lf 114360215797796) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507057856721) (lf 13087408144)) (node (node (lf 1351717) (lf 9298077853035035983936) (lf 1351717) (lf 1351717)) (node (lf 1761493) (lf 8560226106682844512324) (lf 1761493) (lf 1761493)) (lf 66528440295481) (lf 1008913531800387648)) (node (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 1892547) (lf 3482023) (lf 9371765723749927010320)) (node (node (lf 2105537) (lf 1044942872669356040) (lf 2105537) (lf 2105537)) (lf 9150666052579048063144) (lf 3162439) (lf 105564659515436)))) (node (node (node (node (lf 1335429) (lf 139649520484396) (lf 1335429) (lf 1335429)) (node (lf 8412670170696942895236) (lf 140753863868424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091627) (lf 3375457)) (node (node (lf 95667176464522) (lf 139650057355316) (lf 95667176464522) (lf 95667176464522)) (node (lf 62128917192777) (lf 15570108472) (lf 62128917192777) (lf 62128917192777)) (lf 66528305913909) (lf 864785690750451747)) (node (node (lf 8486285992611741450374) (lf 9298167925027583557696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810643) (lf 9003056057440805912656) (lf 1810643) (lf 1810643)) (lf 1711436586065756268) (lf 14362894422)) (node (node (lf 93696104730989123407855654) (lf 9372063014101892137072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15638241445) (lf 3440925) (lf 9298113855443775946768))) (node (node (node (lf 13221798021) (lf 8264961095818015064110) (lf 13221798021) (lf 13221798021)) (node (lf 57729796874309) (lf 936825693676175372) (lf 57729796874309) (lf 57729796874309)) (lf 62129856929839) (lf 3195253)) (node (node (lf 5704425491) (lf 9298023804341949300790) (lf 5704425491) (lf 5704425491)) (node (lf 1008921229187940496) (lf 129757942218856) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023543) (lf 864790088998453300)) (node (node (lf 11342758052) (lf 9150593976835685220424) (lf 11342758052) (lf 11342758052)) (lf 778327) (lf 141304359002353) (lf 1144030866671910996)) (node (node (lf 66524816023593) (lf 9529573384) (lf 66524816023593) (lf 66524816023593)) (lf 16040927463) (lf 3457327) (lf 138549740404776))) (node (node (node (lf 1006739467) (lf 123156980039726) (lf 1006739467) (lf 1006739467)) (node (lf 15638012101) (lf 936856480001851414) (lf 15638012101) (lf 15638012101)) (lf 62129856946281) (lf 3408255)) (node (node (lf 157236471513110) (lf 9372026953419035902006) (lf 157236471513110) (lf 157236471513110)) (node (lf 1098999269653364932) (lf 1044949469739221048) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310421719) (lf 1116992774085738550)) (node (node (lf 11142112669538808283150) (lf 131955623329876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 17248821457) (lf 9482770504547611443392) (lf 9150359758868735950864)) (node (node (lf 4228309039) (lf 15570108424) (lf 4228309039) (lf 4228309039)) (lf 108807456308923179341512744) (lf 3522875) (lf 7379508371979579588652))) (node (node (node (lf 112711552868493) (lf 8265006135112823734324) (lf 112711552868493) (lf 112711552868493)) (node (lf 121510062301381) (lf 134151425392676) (lf 121510062301381) (lf 121510062301381)) (lf 1153054011731837160) (lf 774711505823563816)) (node (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (node (lf 1761481) (lf 9076843027138708570180) (lf 1761481) (lf 1761481)) (lf 1693419988264484920) (lf 1116998268757762112)) (node (node (lf 64324987412501) (lf 9150593983432754987092) (lf 64324987412501) (lf 64324987412501)) (lf 1925283) (lf 3211529) (lf 9150449830861283524624)) (node (node (lf 614467) (lf 140750642249736) (lf 614467) (lf 614467)) (lf 9150666052578913616040) (lf 3244363) (lf 8855301941074556616748)))) (node (node (node (node (lf 1597575) (lf 9371909854331165917228) (lf 1597575) (lf 1597575)) (node (lf 1035945575462789314) (lf 9395404812) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104396091621) (lf 3490145)) (node (node (lf 44531361898509) (lf 9298167918430513791028) (lf 44531361898509) (lf 44531361898509)) (node (lf 12396716473473078755344) (lf 127556503011396) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 136905641320629) (lf 954870334929666092)) (node (node (lf 31338833174565) (lf 9372026958916594040896) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728715) (lf 1153056758496673872) (lf 1728715) (lf 1728715)) (lf 1153060609204256988) (lf 16107724912)) (node (node (lf 2015415) (lf 107760394469432) (lf 2015415) (lf 2015415)) (lf 16443547845) (lf 3359007) (lf 8264925063722461151272))) (node (node (node (lf 1543626759) (lf 8265006131814288850990) (lf 1543626759) (lf 1543626759)) (node (lf 12101532530700077023300) (lf 9529917454) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 140203907735787) (lf 3424633)) (node (node (lf 10182981059645083369476) (lf 9371864823832450269238) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 14430150867) (lf 17181802604) (lf 14430150867) (lf 14430150867)) (lf 66528440148023) (lf 963869282075697204)) (node (node (lf 3154485291) (lf 9372081006510169096264) (lf 3154485291) (lf 3154485291)) (lf 1843297) (lf 141304358969569) (lf 1080987068958376032)) (node (node (lf 1007679) (lf 108856348950536) (lf 1007679) (lf 1007679)) (lf 16577847527) (lf 3375413) (lf 8855446054063609479208))) (node (node (node (lf 111060205011083) (lf 8855446057362144362542) (lf 111060205011083) (lf 111060205011083)) (node (lf 12175328511995280900106) (lf 140751447654422) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1657386792662138960) (lf 1597475)) (node (node (lf 1843393) (lf 8265042170506912530496) (lf 1843393) (lf 1843393)) (node (lf 12618104422856248672326) (lf 140753863868472) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204310192311) (lf 12885426211)) (node (node (lf 15973343398) (lf 131955757547606) (lf 15973343398) (lf 15973343398)) (lf 106994141370981130044981282) (lf 3219847) (lf 7084360451406527102992)) (node (node (lf 8523341871) (lf 108856349229064) (lf 8523341871) (lf 8523341871)) (lf 132506789388457) (lf 3440961) (lf 8855247897879028072492))) (node (node (node (lf 918828891648401546) (lf 9371810779537410097204) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707854109071898132676) (lf 140748494667812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1153054011597586640) (lf 810740296400142376)) (node (node (lf 6641602578041397330052) (lf 139650862661696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1843413) (lf 1153055658179723332) (lf 1843413) (lf 1843413)) (lf 141303956300009) (lf 1144019866924638272)) (node (node (lf 64324987297813) (lf 9150593984532266614870) (lf 64324987297813) (lf 64324987297813)) (lf 1876069) (lf 3178765) (lf 7822320286348798918672)) (node (node (lf 1663171) (lf 1107994367903711240) (lf 1663171) (lf 1663171)) (lf 130857723322570) (lf 3391829) (lf 7527172396562072010796))))) (node (node (node (node (node (lf 90117) (lf 8265060173910305767468) (lf 90117) (lf 90117)) (node (lf 97926681079912863791333380) (lf 140751447654408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727060930661) (lf 3424599)) (node (node (lf 3154239499) (lf 9150503893848021368884) (lf 3154239499) (lf 3154239499)) (node (lf 8707854109071898083468) (lf 127554489745446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007157) (lf 1008898681950502947)) (node (node (lf 1368103) (lf 9371900858127027437632) (lf 1368103) (lf 1368103)) (node (lf 2040009) (lf 9003056051943247773766) (lf 2040009) (lf 2040009)) (lf 16712114409) (lf 1008918477656555596)) (node (node (lf 16443154597) (lf 9150666047623862812768) (lf 16443154597) (lf 16443154597)) (lf 7315693637) (lf 3195157) (lf 116557896908816))) (node (node (node (lf 1409359877) (lf 9150666019036560490540) (lf 1409359877) (lf 1409359877)) (node (lf 1646665) (lf 108861046964236) (lf 1646665) (lf 1646665)) (lf 139104127590605) (lf 3309923)) (node (node (lf 14026940559) (lf 9372080995515052818484) (lf 14026940559) (lf 14026940559)) (node (lf 114912724066449) (lf 134153707094086) (lf 114912724066449) (lf 114912724066449)) (lf 139104664461525) (lf 1135001675037114412)) (node (node (lf 57727112241161) (lf 116561655005256) (lf 57727112241161) (lf 57727112241161)) (lf 16980353237) (lf 141304358953199) (lf 17046683715)) (node (node (lf 66524279136309) (lf 140753998143606) (lf 66524279136309) (lf 66524279136309)) (lf 7047274567) (lf 3522847) (lf 105564391079976))) (node (node (node (lf 40134925950983) (lf 7822320302841473335342) (lf 40134925950983) (lf 40134925950983)) (node (lf 13490512069) (lf 936826793187803150) (lf 13490512069) (lf 13490512069)) (lf 140203773485231) (lf 3391869)) (node (node (lf 5838921751) (lf 9150539923744552026166) (lf 5838921751) (lf 5838921751)) (node (lf 1531287650685304900) (lf 1044942872669356088) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 140204444672243) (lf 864791188308672547)) (node (node (lf 59926403964941) (lf 8265105227498765598796) (lf 59926403964941) (lf 59926403964941)) (lf 23623114832) (lf 141304224751809) (lf 6641602564839673528336)) (node (node (lf 1482925) (lf 11140382728) (lf 1482925) (lf 1482925)) (lf 15503777959) (lf 3424567) (lf 9372026945722454507560))) (node (node (node (lf 5167521805) (lf 7896026217641687826484) (lf 5167521805) (lf 5167521805)) (node (lf 44535388872717) (lf 11006312484) (lf 44535388872717) (lf 44535388872717)) (lf 132507192074449) (lf 900799095143424016)) (node (node (lf 417827) (lf 8265060184905422045248) (lf 417827) (lf 417827)) (node (lf 16577650887) (lf 9002902928456405270596) (lf 16577650887) (lf 16577650887)) (lf 2039929) (lf 954868679756505152)) (node (node (lf 3557187603) (lf 136354475212896) (lf 3557187603) (lf 3557187603)) (lf 1876131) (lf 3326211) (lf 7084369458605781860368)) (node (node (lf 175926223028280) (lf 17180327944) (lf 175926223028280) (lf 175926223028280)) (lf 132506789159081) (lf 3195205) (lf 8264961094718503436332)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659287601196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412670172896167502018) (lf 140753058463752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129722466349) (lf 3473755)) (node (node (lf 96216999387271) (lf 131953475846196) (lf 96216999387271) (lf 96216999387271)) (node (lf 62128917192781) (lf 13153894456) (lf 62128917192781) (lf 62128917192781)) (lf 68727597867093) (lf 810742501865848876)) (node (node (lf 100617059360903) (lf 9298122889031309770816) (lf 100617059360903) (lf 100617059360903)) (node (lf 1007699) (lf 1153051260267364422) (lf 1007699) (lf 1007699)) (lf 1040507) (lf 14227767363)) (node (node (lf 31339772698647) (lf 9372063005305799114848) (lf 31339772698647) (lf 31339772698647)) (lf 15906709733) (lf 3277079) (lf 136349106503696))) (node (node (node (lf 4630814725) (lf 98967723868206) (lf 4630814725) (lf 4630814725)) (node (lf 57729796874311) (lf 130851279847436) (lf 57729796874311) (lf 57729796874311)) (lf 9298226494919463764140) (lf 3285391)) (node (node (lf 3422724115) (lf 8265006136212335362102) (lf 3422724115) (lf 3422724115)) (node (lf 132505178546321) (lf 130855843250256) (lf 132505178546321) (lf 132505178546321)) (lf 9298276040563618382004) (lf 819754099167117364)) (node (node (lf 57728185999369) (lf 138551887888456) (lf 57728185999369) (lf 57728185999369)) (lf 8523620447) (lf 140754603065566) (lf 1117009263874179139)) (node (node (lf 35737953542185) (lf 891789696731021320) (lf 35737953542185) (lf 35737953542185)) (lf 7449927719) (lf 3457321) (lf 8265060171711282511912))) (node (node (node (lf 9740205152082650513412) (lf 8265060175009817395246) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15638012103) (lf 11006148630) (lf 15638012103) (lf 15638012103)) (lf 1144046262788341934) (lf 3539325)) (node (node (lf 2326540) (lf 9298167919530025418806) (lf 2326540) (lf 2326540)) (node (lf 14295916741) (lf 1062958370958917688) (lf 14295916741) (lf 14295916741)) (lf 140204444672183) (lf 954870335600754742)) (node (node (lf 129753983254668) (lf 9298167931624653324364) (lf 129753983254668) (lf 129753983254668)) (lf 1843421) (lf 9482770506747171700960) (lf 94567664025616)) (node (node (lf 4362592303) (lf 13153894408) (lf 4362592303) (lf 4362592303)) (lf 66528037642281) (lf 3391803) (lf 7084333445201925619756))) (node (node (node (lf 81000834017446539126980612) (lf 9297978767246163886132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 114912724082885) (lf 127554355527716) (lf 114912724082885) (lf 114912724082885)) (lf 141303419347153) (lf 954870333050617872)) (node (node (lf 29140078370853) (lf 9371864829330008408128) (lf 29140078370853) (lf 29140078370853)) (node (lf 16711950551) (lf 9002947964452679057476) (lf 16711950551) (lf 16711950551)) (lf 66528306077753) (lf 1080969471201927232)) (node (node (lf 31339638579237) (lf 138555109113976) (lf 31339638579237) (lf 31339638579237)) (lf 1892515) (lf 3514795) (lf 105562780467216)) (node (node (lf 1597507) (lf 1062957271447273480) (lf 1597507) (lf 1597507)) (lf 8855486620552901755048) (lf 3211591) (lf 7822284272944942678060)))) (node (node (node (node (lf 1597573) (lf 8265096202707324796972) (lf 1597573) (lf 1597573)) (node (lf 8412670172895966150788) (lf 140753998102536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507057873101) (lf 3408225)) (node (node (lf 95667176464518) (lf 8265096207105371308084) (lf 95667176464518) (lf 95667176464518)) (node (lf 53331750363153) (lf 2097208) (lf 53331750363153) (lf 53331750363153)) (lf 68727329169461) (lf 918841537910636588)) (node (node (lf 8486322021408760414342) (lf 9371954901322555981888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1810635) (lf 9076843033735778336848) (lf 1810635) (lf 1810635)) (lf 208915598884980) (lf 15033172003)) (node (node (lf 93696104730989123407855638) (lf 9372081032898448162936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443613413) (lf 3473693) (lf 9372062961325334003728))) (node (node (node (lf 107763146522757) (lf 7379562416274619760686) (lf 107763146522757) (lf 107763146522757)) (node (lf 44535120437257) (lf 1153035863212032012) (lf 44535120437257) (lf 44535120437257)) (lf 62129856897071) (lf 3211639)) (node (node (lf 3556941829) (lf 9371810780636921724982) (lf 3556941829) (lf 3556941829)) (node (lf 1080987069898653840) (lf 130857453863016) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 66528440377431) (lf 900818886352986164)) (node (node (lf 127554691580068) (lf 9150666034429723279432) (lf 127554691580068) (lf 127554691580068)) (lf 1040479) (lf 141304359002337) (lf 1008923977362178134)) (node (node (lf 11511308765289750364200) (lf 78069083783176) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 16577798375) (lf 3506479) (lf 8265096200508301541416))) (node (node (node (lf 2885804043) (lf 8265096203806836424750) (lf 2885804043) (lf 2885804043)) (node (lf 15638077641) (lf 1044942872669356054) (lf 15638077641) (lf 15638077641)) (lf 62129856946257) (lf 3441023)) (node (node (lf 157236471513102) (lf 9298276005921082507318) (lf 157236471513102) (lf 157236471513102)) (node (lf 1761367) (lf 1107999865461932088) (lf 1761367) (lf 1761367)) (lf 140204310421687) (lf 1135007172595253302)) (node (node (lf 11142328850567594852366) (lf 136353669906516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 827459) (lf 9482761497348356702400) (lf 9297933711458680799248)) (node (node (lf 516151) (lf 16375513096) (lf 516151) (lf 516151)) (lf 136905372803303) (lf 3350935) (lf 7527082324569524437036))) (node (node (node (lf 774698310208405636) (lf 8855301945472603127860) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130306155323589) (lf 135250937036836) (lf 130306155323589) (lf 130306155323589)) (lf 1085498367919587536) (lf 783718705078321192)) (node (node (lf 125905692598437) (lf 131954281152576) (lf 125905692598437) (lf 125905692598437)) (node (lf 2040023) (lf 1153049061109858372) (lf 2040023) (lf 2040023)) (lf 1693419988130267192) (lf 1135012667535654947)) (node (node (lf 31339638464533) (lf 9298167936022699835476) (lf 31339638464533) (lf 31339638464533)) (lf 1990851) (lf 3227913) (lf 9298023783451228373008)) (node (node (lf 680003) (lf 936857579513495560) (lf 680003) (lf 680003)) (lf 7449976939) (lf 3490125) (lf 9150449846254446313516)))) (node (node (node (node (lf 1335435) (lf 8855446056262632734764) (lf 1335435) (lf 1335435)) (node (lf 963880284776317062) (lf 90169349013516) (lf 963880284776317062) (lf 963880284776317062)) (lf 132507057823949) (lf 3514795)) (node (node (lf 44531361898505) (lf 9371954894725486215220) (lf 44531361898505) (lf 44531361898505)) (node (lf 12396716473473078722576) (lf 134153572876356) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 139104664576213) (lf 1008900880973791267)) (node (node (lf 22542605918217) (lf 9298276011418640646208) (lf 22542605918217) (lf 22542605918217)) (node (lf 122060556353738) (lf 1153052362060709992) (lf 122060556353738) (lf 122060556353738)) (lf 2089087) (lf 16643981379)) (node (node (lf 16510279846) (lf 108859906113592) (lf 16510279846) (lf 16510279846)) (lf 16443547813) (lf 3408159) (lf 98967321215016))) (node (node (node (lf 2617434119) (lf 9150449847353957941294) (lf 2617434119) (lf 2617434119)) (node (lf 12101424440460528091144) (lf 114358739402766) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 132507192090799) (lf 3449251)) (node (node (lf 3691175955) (lf 123157516910646) (lf 3691175955) (lf 3691175955)) (node (lf 16309199059) (lf 17181818990) (lf 16309199059) (lf 16309199059)) (lf 69826975260759) (lf 1008905279020367907)) (node (node (lf 7181033515) (lf 117661435084876) (lf 7181033515) (lf 7181033515)) (lf 193520556818512) (lf 141304358969537) (lf 1117015860944044067)) (node (node (lf 1414197357364789290) (lf 114354578178056) (lf 1414197357364789290) (lf 1414197357364789290)) (lf 16040911047) (lf 3391797) (lf 9150593959243499175976))) (node (node (node (lf 1155085) (lf 9150593962542034059310) (lf 1155085) (lf 1155085)) (node (lf 15772262603) (lf 140753058463766) (lf 15772262603) (lf 15772262603)) (lf 1657386792527921232) (lf 756694357259911184)) (node (node (lf 15033958544) (lf 9150485886046581620800) (lf 15033958544) (lf 15033958544)) (node (lf 12617996332616565440534) (lf 140753998102584) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9372063017957968363734) (lf 12885450816)) (node (node (lf 15973343374) (lf 136353804124246) (lf 15973343374) (lf 15973343374)) (lf 1892581) (lf 3227907) (lf 7379508356586416799760)) (node (node (lf 1040447) (lf 114354578456584) (lf 1040447) (lf 1040447)) (lf 136904835899561) (lf 3473729) (lf 9150395803058917769260))) (node (node (node (lf 918828891447050372) (lf 109963242962996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8117504253868195217548) (lf 8707745998485074772004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395) (lf 900812295390167080)) (node (node (lf 8412526040113757855906) (lf 8265096213702441074752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1745097) (lf 8560226107782356140102) (lf 1745097) (lf 1745097)) (lf 17249018103) (lf 13422362691)) (node (node (lf 11363446580124630417428) (lf 9298167937122211463254) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315726437) (lf 3244303) (lf 8855337954478412857360)) (node (node (lf 1728707) (lf 140750776483848) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 3424597) (lf 109962706092076))))) (node (node (node (node (node (lf 548869) (lf 9150503889449974857772) (lf 548869) (lf 548869)) (node (lf 97926681115943859833552900) (lf 1062977062656868360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129722662957) (lf 3539287)) (node (node (lf 3154239495) (lf 116560312827956) (lf 3154239495) (lf 3154239495)) (node (lf 1712209) (lf 134151559610406) (lf 1712209) (lf 1712209)) (lf 68727597867123) (lf 1008898686447255592)) (node (node (lf 30239724216359) (lf 8265105220901695832128) (lf 30239724216359) (lf 30239724216359)) (node (lf 1117015867253227720) (lf 9076843028238220197958) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 17249018089) (lf 1008918479804039244)) (node (node (lf 16376045732) (lf 9298240000213807661152) (lf 16376045732) (lf 16376045732)) (lf 7852564549) (lf 3277077) (lf 117657408552976))) (node (node (node (lf 2483101701) (lf 9298276000423524368428) (lf 2483101701) (lf 2483101701)) (node (lf 44535120453701) (lf 114358605185036) (lf 44535120453701) (lf 44535120453701)) (lf 9298240007368016167116) (lf 3342691)) (node (node (lf 14026940557) (lf 7527136373262611120182) (lf 14026940557) (lf 14026940557)) (node (lf 132506252353741) (lf 17181491270) (lf 132506252353741) (lf 132506252353741)) (lf 134705544077493) (lf 1135014320024813612)) (node (node (lf 31338833158153) (lf 123158724870216) (lf 31338833158153) (lf 31338833158153)) (lf 16980353229) (lf 1153061708850118878) (lf 17047249022)) (node (node (lf 35737953558569) (lf 9395339272) (lf 35737953558569) (lf 35737953558569)) (lf 7047274535) (lf 3195173) (lf 8265006128515753967656))) (node (node (node (lf 40134926016521) (lf 8855337970971087274030) (lf 40134926016521) (lf 40134926016521)) (node (lf 128106595147973) (lf 1153035863346249742) (lf 128106595147973) (lf 128106595147973)) (lf 140203773452463) (lf 3416479)) (node (node (lf 10256777044238822162438) (lf 8265105215404137693238) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531270608053633044) (lf 1062957271447273528) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136905775538359) (lf 864791194952532022)) (node (node (lf 59926403915789) (lf 9371909871923351961676) (lf 59926403915789) (lf 59926403915789)) (lf 1843423) (lf 141304224686305) (lf 7084324422609508073488)) (node (node (lf 2072757) (lf 1062940778772611080) (lf 2072757) (lf 2072757)) (lf 1908841) (lf 3178809) (lf 9298275998224501112872))) (node (node (node (lf 3020005381) (lf 8264961099116549947444) (lf 3020005381) (lf 3020005381)) (node (lf 59928820162573) (lf 107763145932836) (lf 59928820162573) (lf 59928820162573)) (lf 141303419363537) (lf 918841536031588368)) (node (node (lf 1351843) (lf 8855355995265201438784) (lf 1351843) (lf 1351843)) (node (lf 15101255893) (lf 9076689904751377694788) (lf 15101255893) (lf 15101255893)) (lf 66528440393833) (lf 963875879145439267)) (node (node (lf 7717953587) (lf 138553498501216) (lf 7717953587) (lf 7717953587)) (lf 1925351) (lf 3416479) (lf 100065222246416)) (node (node (lf 21475369022) (lf 891820483057057800) (lf 21475369022) (lf 21475369022)) (lf 136904835670185) (lf 3227973) (lf 9371765739143089799212)))) (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (node (lf 7822338331541218279556) (lf 1099008059235991560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68726792429613) (lf 3539291)) (node (node (lf 79174434898054) (lf 136351522422836) (lf 79174434898054) (lf 79174434898054)) (node (lf 53331750395921) (lf 13288128568) (lf 53331750395921) (lf 53331750395921)) (lf 68727597867061) (lf 878300894926897196)) (node (node (lf 127005875364007) (lf 9371909865326282195008) (lf 127005875364007) (lf 127005875364007)) (node (lf 1558312547588390986) (lf 1153055658313941062) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 1007723) (lf 14228676692)) (node (node (lf 65424767508503) (lf 9372081019704308629600) (lf 65424767508503) (lf 65424767508503)) (lf 16443580645) (lf 3375389) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 8264952088618760306734) (lf 11074117765) (lf 11074117765)) (node (lf 44535120453641) (lf 134149814779916) (lf 44535120453641) (lf 44535120453641)) (lf 9298240007367613317292) (lf 3457393)) (node (node (lf 1720467) (lf 8855301946572114755638) (lf 1720467) (lf 1720467)) (node (lf 132506252353681) (lf 134154378182736) (lf 132506252353681) (lf 132506252353681)) (lf 9150688575524852891828) (lf 864790088797028387)) (node (node (lf 10920940896786378440740) (lf 139651399532616) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 794719) (lf 140204243271902) (lf 1117009268907638868)) (node (node (lf 66524816023605) (lf 1044912086343319560) (lf 66524816023605) (lf 66524816023605)) (lf 7986798663) (lf 3309867) (lf 123156577386536))) (node (node (node (lf 9740205152083120300038) (lf 116559910174766) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 14027399365) (lf 2097174) (lf 14027399365) (lf 14027399365)) (lf 1144045712696983726) (lf 3359103)) (node (node (lf 19059081228) (lf 9371954895824997842998) (lf 19059081228) (lf 19059081228)) (node (lf 14832804037) (lf 1107994367903711288) (lf 14832804037) (lf 14832804037)) (lf 136905775440055) (lf 1008913531129298998)) (node (node (lf 1433647) (lf 9371954907919625748556) (lf 1433647) (lf 1433647)) (lf 1843409) (lf 9482770506747171569856) (lf 7822194185559232315408)) (node (node (lf 532543) (lf 13288128520) (lf 532543) (lf 532543)) (lf 62129453998121) (lf 3440955) (lf 8264925065921484406828))) (node (node (node (lf 112709673787531) (lf 105565196386356) (lf 112709673787531) (lf 112709673787531)) (node (lf 114912724082829) (lf 129753378816036) (lf 114912724082829) (lf 114912724082829)) (lf 141303419314385) (lf 1008913528579162128)) (node (node (lf 88255274378863047984037892) (lf 116561118134336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1843415) (lf 9076734940747651481668) (lf 1843415) (lf 1843415)) (lf 1693419988264583272) (lf 1116998268757737507)) (node (node (lf 31339638579221) (lf 139654620758136) (lf 31339638579221) (lf 31339638579221)) (lf 1990891) (lf 3547567) (lf 7822284257551779889168)) (node (node (lf 565315) (lf 1098986069003108360) (lf 565315) (lf 565315)) (lf 9150634525732254580904) (lf 3227975) (lf 7896071249239915102252)))) (node (node (node (node (lf 1138823) (lf 8265105209906579554348) (lf 1138823) (lf 1138823)) (node (lf 56630687899719) (lf 78074720927756) (lf 56630687899719) (lf 56630687899719)) (lf 132507057873069) (lf 3440993)) (node (node (lf 1187857) (lf 8855446060660679245876) (lf 1187857) (lf 1187857)) (node (lf 62127843385361) (lf 108864805060676) (lf 62127843385361) (lf 62127843385361)) (lf 112434676557187077582389300) (lf 11543273516)) (node (node (lf 8486322024707295297670) (lf 9150666030031676768320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1827027) (lf 1153049061915164752) (lf 1827027) (lf 1827027)) (lf 208915598884972) (lf 15033172035)) (node (node (lf 1499302) (lf 17180876808) (lf 1499302) (lf 1499302)) (lf 15906676933) (lf 3490077) (lf 7084324435803647606824))) (node (node (node (lf 1543577607) (lf 105564793733166) (lf 1543577607) (lf 1543577607)) (node (lf 57729259970569) (lf 90169483231246) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574767) (lf 3252619)) (node (node (lf 5704425477) (lf 109963377180726) (lf 5704425477) (lf 5704425477)) (node (lf 1080987069898621072) (lf 17181769832) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 69827109511255) (lf 13087703092)) (node (node (lf 15570641062) (lf 9298239987019668127816) (lf 15570641062) (lf 15570641062)) (lf 17114603743) (lf 141304359002305) (lf 1144031961552699459)) (node (node (lf 516147) (lf 140747017928712) (lf 516147) (lf 516147)) (lf 15638257863) (lf 3277107) (lf 9371900844932887904296))) (node (node (node (lf 5033287691) (lf 8265105211006091182126) (lf 5033287691) (lf 5033287691)) (node (lf 1044949476249747652) (lf 936857579513495574) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 62129856913489) (lf 3506559)) (node (node (lf 1581201) (lf 9372080996614564446262) (lf 1581201) (lf 1581201)) (node (lf 65426781003799) (lf 140751447654456) (lf 65426781003799) (lf 65426781003799)) (lf 140204310323415) (lf 1144014369366499382)) (node (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (lf 843843) (lf 3162371) (lf 7379481334988652527632)) (node (node (lf 8523341879) (lf 2097160) (lf 8523341879) (lf 8523341879)) (lf 132506789404841) (lf 3375425) (lf 98967589650476))) (node (node (node (lf 918813498284261508) (lf 9150449850652492824628) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 114912724033677) (lf 17181212708) (lf 114912724033677) (lf 114912724033677)) (lf 1153054011731837136) (lf 810740295393411107)) (node (node (lf 99517145063557) (lf 136352327729216) (lf 99517145063557) (lf 99517145063557)) (node (lf 15101239497) (lf 9003074065242245660740) (lf 15101239497) (lf 15101239497)) (lf 141303956300021) (lf 1135012670153392192)) (node (node (lf 64325255864357) (lf 9371954912317672259668) (lf 64325255864357) (lf 64325255864357)) (lf 1990819) (lf 3260681) (lf 7527172381168909221904)) (node (node (lf 1614019) (lf 1044943972181000200) (lf 1614019) (lf 1614019)) (lf 109412288176133265261412394) (lf 3178833) (lf 9298023798844391161900)))) (node (node (node (node (lf 1597579) (lf 9150593961442522431532) (lf 1597579) (lf 1597579)) (node (lf 1035937878814244998) (lf 91268860657676) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507057823917) (lf 3539297)) (node (node (lf 44531361882121) (lf 9150666023434607001652) (lf 44531361882121) (lf 44531361882121)) (node (lf 101553901350691461164236816) (lf 17181474884) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 134706483601589) (lf 1008900885470511148)) (node (node (lf 57727112241189) (lf 9372062987713613070400) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101305037) (lf 1153055660595642472) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902398014) (lf 16644595832)) (node (node (lf 16510279846) (lf 17180876856) (lf 16510279846) (lf 16510279846)) (lf 15369543845) (lf 3440927) (lf 8264952085320225423400))) (node (node (node (lf 11208351879) (lf 9298023799943902789678) (lf 11208351879) (lf 11208351879)) (node (lf 12101532526851584983048) (lf 130851414065166) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 140203907735783) (lf 3187075)) (node (node (lf 5838659603) (lf 136351656640566) (lf 5838659603) (lf 5838659603)) (node (lf 14295916691) (lf 17181868148) (lf 14295916691) (lf 14295916691)) (lf 69826975162455) (lf 1008913530995081268)) (node (node (lf 90068884478223274941366282) (lf 123158993305676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 193520556818512) (lf 141304358904033) (lf 1117015865977405536)) (node (node (lf 1581237) (lf 127550328324104) (lf 1581237) (lf 1581237)) (lf 16040911015) (lf 3424565) (lf 9298167911833444024360))) (node (node (node (lf 3020005387) (lf 9298167915131978907694) (lf 3020005387) (lf 3020005387)) (node (lf 13758980235) (lf 140753863868438) (lf 13758980235) (lf 13758980235)) (lf 132507192107241) (lf 774708755769425936)) (node (node (lf 303139) (lf 9371846814931498893376) (lf 303139) (lf 303139)) (node (lf 12618104422856248672278) (lf 7674737355146901635140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9372063017957968232630) (lf 13087801408)) (node (node (lf 130853629116558) (lf 138552827412566) (lf 130853629116558) (lf 130853629116558)) (lf 1925349) (lf 3260675) (lf 98965710602256)) (node (node (lf 1581121) (lf 127550328602632) (lf 1581121) (lf 1581121)) (lf 128108474212521) (lf 3506497) (lf 7084369473998944649260))) (node (node (node (lf 918828891648401540) (lf 8855337974269622157364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707800064226900869260) (lf 8707755005684329529380) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7718199347) (lf 11275624488)) (node (node (lf 8412490009117514285188) (lf 8855392024062220468288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2040021) (lf 9002947965552190685254) (lf 2040021) (lf 2040021)) (lf 16712130793) (lf 13423370312)) (node (node (lf 11363716797751741530148) (lf 9371954913417183887446) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 7852597349) (lf 3408145) (lf 9298059812248247402512)) (node (node (lf 1613893) (lf 1044949469739221000) (lf 1613893) (lf 1613893)) (lf 68727060930667) (lf 3490133) (lf 8855337969871575646252))))) (node (node (node (node (node (lf 548871) (lf 9298077842039919706156) (lf 548871) (lf 548871)) (node (lf 125908377247941) (lf 1099005860212703240) (lf 125908377247941) (lf 125908377247941)) (lf 68727060930637) (lf 3359067)) (node (node (lf 9961448974183116652550) (lf 117659824472116) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 53331750395977) (lf 17181229094) (lf 53331750395977) (lf 53331750395977)) (lf 66528306159669) (lf 1008913530189774888)) (node (node (lf 88859811120682653817520134) (lf 8855401031261475225664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 778323) (lf 1153049061244076102) (lf 778323) (lf 778323)) (lf 1153058410315284712) (lf 1117004870861127756)) (node (node (lf 1499191) (lf 9372026976508780085344) (lf 1499191) (lf 1499191)) (lf 7852564517) (lf 3293461) (lf 123154966773776))) (node (node (node (lf 4630585349) (lf 9372080991117006307372) (lf 4630585349) (lf 4630585349)) (node (lf 57729259987013) (lf 127552744914956) (lf 57729259987013) (lf 57729259987013)) (lf 9298240007368016167084) (lf 3309929)) (node (node (lf 114358941237388) (lf 105565330604086) (lf 114358941237388) (lf 114358941237388)) (node (lf 132505178579089) (lf 127557308317776) (lf 132505178579089) (lf 132505178579089)) (lf 9298276040563618513108) (lf 13087653934)) (node (node (lf 57728185999397) (lf 131954818023496) (lf 57728185999397) (lf 57728185999397)) (lf 1135030266232471756) (lf 140754603131118) (lf 963886874261880899)) (node (node (lf 66524816023607) (lf 76969572139016) (lf 66524816023607) (lf 66524816023607)) (lf 7986864231) (lf 3309861) (lf 8265042157312772997160))) (node (node (node (lf 9740061023700435124228) (lf 9150485876150976970798) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 14027399367) (lf 11006148628) (lf 14027399367) (lf 14027399367)) (lf 1144046262788374758) (lf 3441021)) (node (node (lf 19059081228) (lf 8855401025763917086774) (lf 19059081228) (lf 19059081228)) (node (lf 1531287650685304852) (lf 140750642249784) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 140204444672231) (lf 864791188510081078)) (node (node (lf 1351104630041640972) (lf 8855446073854818779212) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15101321425) (lf 141304224686273) (lf 7379472327789397770256)) (node (node (lf 2072749) (lf 140748628738056) (lf 2072749) (lf 2072749)) (lf 66528037642343) (lf 3277113) (lf 9372062974519473537064))) (node (node (node (lf 5167489029) (lf 8855256909476329340980) (lf 5167489029) (lf 5167489029)) (node (lf 59928551661581) (lf 108862657576996) (lf 59928551661581) (lf 59928551661581)) (lf 141303419347177) (lf 9664225296)) (node (node (lf 1368227) (lf 9150503900445091135552) (lf 1368227) (lf 1368227)) (node (lf 14430150857) (lf 1153030369411907652) (lf 14430150857) (lf 14430150857)) (lf 66528440393785) (lf 963875879145463872)) (node (node (lf 92487031301390908245950482) (lf 139653010145376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1990887) (lf 3449251) (lf 9150404794865009737744)) (node (node (lf 21475369016) (lf 936856480001851400) (lf 21475369016) (lf 21475369016)) (lf 9150666052579048063176) (lf 3293509) (lf 7527136367765052981292)))) (node (node (node (node (lf 1138821) (lf 138550008840236) (lf 1138821) (lf 1138821)) (node (lf 8412634141899923931268) (lf 140753326931976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792233005) (lf 3318163)) (node (node (lf 783705509597364358) (lf 138550545711156) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62127843418129) (lf 13959299128) (lf 62127843418129) (lf 62127843418129)) (lf 66528306044981) (lf 819749701120606252)) (node (node (lf 8486322024707362447522) (lf 9150593972437638709312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1827037) (lf 1153056757825585222) (lf 1827037) (lf 1827037)) (lf 2072701) (lf 14362001475)) (node (node (lf 65424633258007) (lf 9298276037806919712880) (lf 65424633258007) (lf 65424633258007)) (lf 15638241477) (lf 3391773) (lf 8855391997673941401616))) (node (node (node (lf 13221601413) (lf 7084369475098456277038) (lf 13221601413) (lf 13221601413)) (node (lf 57729259986953) (lf 17181016076) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 3482023)) (node (node (lf 3556941843) (lf 9150449851752004452406) (lf 3556941843) (lf 3556941843)) (node (lf 1080987069898653896) (lf 17181573200) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9298276040562678857908) (lf 864790095440904244)) (node (node (lf 128104447402149) (lf 8855446071655795523656) (lf 128104447402149) (lf 128104447402149)) (lf 8523604055) (lf 141304359002361) (lf 1144030862041055299)) (node (node (lf 66524279119913) (lf 140746883694600) (lf 66524279119913) (lf 66524279119913)) (lf 6912794663) (lf 3457325) (lf 136350717116456))) (node (node (node (lf 9740205152083120300036) (lf 117659421818926) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 128107132035269) (lf 891820483057057814) (lf 128107132035269) (lf 128107132035269)) (lf 1974385) (lf 3383707)) (node (node (lf 6375530511) (lf 9150666024534118629430) (lf 6375530511) (lf 6375530511)) (node (lf 16443416773) (lf 140750776483896) (lf 16443416773) (lf 16443416773)) (lf 136905775308983) (lf 1080963977066709046)) (node (node (lf 61026049777679) (lf 123159530176596) (lf 61026049777679) (lf 61026049777679)) (lf 2105569) (lf 9482770506746634698944) (lf 8264916043329066860560)) (node (node (lf 8523358271) (lf 13959299080) (lf 8523358271) (lf 8523358271)) (lf 66527500509225) (lf 3506491) (lf 6715425585324827770924))) (node (node (node (lf 112709673787525) (lf 7822284277342989189172) (lf 112709673787525) (lf 112709673787525)) (node (lf 130305886871693) (lf 130852890460196) (lf 130305886871693) (lf 130305886871693)) (lf 9445818464107210014928) (lf 1135014318145765392)) (node (node (lf 88255274414891845003001860) (lf 117660629778496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16711868617) (lf 1153035866970128452) (lf 16711868617) (lf 16711868617)) (lf 1693419988264583224) (lf 1116998271643877440)) (node (node (lf 64325255864371) (lf 8265105231896812109908) (lf 64325255864371) (lf 64325255864371)) (lf 1925315) (lf 3178761) (lf 8855301925681393827856)) (node (node (lf 581699) (lf 1107993268392067080) (lf 581699) (lf 581699)) (lf 9150666052579047833768) (lf 3457353) (lf 8265006130714777223212)))) (node (node (node (node (lf 1335431) (lf 9150548925446248644652) (lf 1335431) (lf 1335431)) (node (lf 12027736542807803314182) (lf 639588116658765836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104127639757) (lf 3473761)) (node (node (lf 9346855575561) (lf 9150593965840568942644) (lf 9346855575561) (lf 9346855575561)) (node (lf 12396716473473078755400) (lf 114362363281476) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 139104933028083) (lf 13087637548)) (node (node (lf 1384489) (lf 9298239982621621616704) (lf 1384489) (lf 1384489)) (node (lf 1827019) (lf 1153055658985029712) (lf 1827019) (lf 1827019)) (lf 141304224719085) (lf 15033983072)) (node (node (lf 16510279846) (lf 140748495216676) (lf 16510279846) (lf 16510279846)) (lf 15906676901) (lf 3522845) (lf 8264916056523206393896))) (node (node (node (lf 4764803079) (lf 7822284274044454305838) (lf 4764803079) (lf 4764803079)) (node (lf 57729796874249) (lf 91268994875406) (lf 57729796874249) (lf 57729796874249)) (lf 69826438324271) (lf 3408249)) (node (node (lf 5704687637) (lf 8265060179407863906358) (lf 5704687637) (lf 5704687637)) (node (lf 5839167571) (lf 130857722298476) (lf 5839167571) (lf 5839167571)) (lf 69827109511223) (lf 954870335466537012)) (node (node (lf 15570641060) (lf 9372062992111659581512) (lf 15570641060) (lf 15570641060)) (lf 17114587351) (lf 141304358969585) (lf 1080987066810892384)) (node (node (lf 516139) (lf 107756703105032) (lf 516139) (lf 516139)) (lf 15638257831) (lf 3309875) (lf 8265105207707556298792))) (node (node (node (lf 9597722763) (lf 9371909855430677545006) (lf 9597722763) (lf 9597722763)) (node (lf 7181279307) (lf 1044949469739221014) (lf 7181279307) (lf 7181279307)) (lf 62129722695761) (lf 3539327)) (node (node (lf 1843345) (lf 109964048269376) (lf 1843345) (lf 1843345)) (node (lf 65426780905495) (lf 140753058463800) (lf 65426780905495) (lf 65426780905495)) (lf 140204310323383) (lf 900825483422752832)) (node (node (lf 11745411214) (lf 123159664394326) (lf 11745411214) (lf 11745411214)) (lf 942147) (lf 3195139) (lf 6715425569931664982032)) (node (node (lf 516143) (lf 107756703383560) (lf 516143) (lf 516143)) (lf 136905372803301) (lf 3408193) (lf 8264952087519248678956))) (node (node (node (lf 7527046280383705464964) (lf 9298023803242437673012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130305886822541) (lf 1062939679261130788) (lf 130305886822541) (lf 130305886822541)) (lf 1153054011731804368) (lf 810740302842593320)) (node (node (lf 125906229469349) (lf 138551351017536) (lf 125906229469349) (lf 125906229469349)) (node (lf 16711950549) (lf 1153051260133146692) (lf 16711950549) (lf 16711950549)) (lf 136905775554793) (lf 1144019866924613667)) (node (node (lf 64325255864341) (lf 8855446079352376918102) (lf 64325255864341) (lf 64325255864341)) (lf 8929278100447367282850) (lf 3293449) (lf 109960827043856)) (node (node (lf 1630403) (lf 1098987168514752520) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 3244369) (lf 9371810775139363586092)))) (node (node (node (node (lf 1597587) (lf 9298167914032467279916) (lf 1597587) (lf 1597587)) (node (lf 8486466154191170060422) (lf 9395699724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104396091597) (lf 3228003)) (node (node (lf 1225023080250851340) (lf 9298276004821570879540) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 123709085556937) (lf 114362497499206) (lf 123709085556937) (lf 123709085556937)) (lf 139104933028069) (lf 1008913530458210348)) (node (node (lf 31338833174537) (lf 9372081002112122585152) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980386013) (lf 1153056760107286632) (lf 16980386013) (lf 16980386013)) (lf 14093884496544365527102) (lf 16912449603)) (node (node (lf 35737953558581) (lf 140750642700356) (lf 35737953558581) (lf 35737953558581)) (lf 7449944167) (lf 3473695) (lf 9371756729744811786280))) (node (node (node (lf 13355835527) (lf 9371810776238875213870) (lf 13355835527) (lf 13355835527)) (node (lf 12101532530700077006856) (lf 134149948997646) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 132507192058031) (lf 3219847)) (node (node (lf 3691175943) (lf 138550679928886) (lf 3691175943) (lf 3691175943)) (node (lf 1744981) (lf 891820483057057848) (lf 1744981) (lf 1744981)) (lf 69826975031351) (lf 1116991674574110772)) (node (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (lf 23623114846) (lf 141304358904001) (lf 1144037459110920227)) (node (node (lf 1581229) (lf 11006148616) (lf 1581229) (lf 1581229)) (lf 16577781959) (lf 3506485) (lf 9371954888128416448552))) (node (node (node (lf 5167489035) (lf 9371954891426951331886) (lf 5167489035) (lf 5167489035)) (node (lf 1679437) (lf 91270471270436) (lf 1679437) (lf 1679437)) (lf 132507192107217) (lf 878296495001272336)) (node (node (lf 319523) (lf 112163071557696) (lf 319523) (lf 319523)) (node (lf 14430134471) (lf 8560181070686570725444) (lf 14430134471) (lf 14430134471)) (lf 9150697582724241866934) (lf 954868679756480547)) (node (node (lf 130853629116558) (lf 139652339056726) (lf 130853629116558) (lf 130853629116558)) (lf 1990885) (lf 3293443) (lf 7822230214356251344912)) (node (node (lf 175926223028280) (lf 129749620293640) (lf 175926223028280) (lf 175926223028280)) (lf 136905372803273) (lf 3522881) (lf 100067101294636))) (node (node (node (lf 1171471) (lf 112162266251316) (lf 1171471) (lf 1171471)) (node (lf 8707854109071898132620) (lf 11140530214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577896691) (lf 13087604776)) (node (node (lf 8412526037914533249156) (lf 9150539929242110165056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1843401) (lf 9076734941847163109446) (lf 1843401) (lf 1843401)) (lf 141303956283625) (lf 13691805772)) (node (node (lf 11363716797751741530132) (lf 9150666042126304673878) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7047258181) (lf 3457297) (lf 112159850332176)) (node (node (lf 46734412161093) (lf 1098992666072973320) (lf 46734412161093) (lf 46734412161093)) (lf 62129722712141) (lf 3539285) (lf 9150485875051465343020))))))
set_option maxRecDepth 524288 in
private def p17686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6c07d4baf896206625d6c10902ad2eae1c880fa95eb0e341c78af4975312b40e284a682ab00f40aa461f807a187a124c09504912e5e2ea81e485c30e741704b93805e08321b6c5d703c50c6e1b6835d09590b86018821085bf0b8416f831a849f0e3c127860d805e183231dc12f0c75083e1c7820e8ae717dc2b940dd82ea03721c3c3a5008d09161da824481bb0e1c06e4b8384b60fe2124c34d05690916124821c841f091410743c3878604425a0c5550c9f15e4035464586b62dca31ec39101f918ae1d8862a8c770e4407f81c301f90c4e1ce80fe85070e7407e427d84fa0c4c141415582aa0ef408a461f82aa187a31cc33f0b6a184a31ac45514dd13d61c583e8863f0c7c28c43b988fe13d41dc45c7863a09e2083c5c70015021e08380868c5f0e3c107462b88c20f9a083c1070ab517962fb85e48c5301442ab46258776087a311c34f14e918861ca820e8c3f0ef4088461b8b0a002a30cc3c3043d183e1da821e8c1b07d45cb457783ea15da305c509170503be1c7863881bb0374077420183da0802102c1ed0409148628585208a3b142c28e46098a122d0228ac5090a29147e285851e8bc313d45c945a38bc2168a2cbc5e10b2d17f630d86188be7186c2fe45d38c3617ca2b1c5d30ac5157e307855e8bdf18bc2f745ab8c5e16aa2dec63b0b7916d632285b48b5b19142d643f58c9e0fd22dbc64f0b6d1576315855c84b318d412c45f78c6a17da2aac63d0aa90fd631483f486b318941ac46078c460d622f8c62106b1173630f8358861b183418645cb8c160c322dbc607061916d6304830c84b317c412c41bb8b9a06ea2d6c5cb0375059e2db81668abb16d40b3413d8b5a04f2005c55d0015156e2ad800a8aab1554005455f8abe002a2b1c56300152e9e1b68426974b0eec10c421d83ee087231fc0e50c7d2a9e19a8aa68b0f07d42c3411181ce0442087c0e7021d0406072810081ff039407f40fb81ca03ea07ec0e501f908360fa820c842707d4109421f83ee087a107c1f5041d082e0fa820a96bb07d45ae4b9784ea083a2e7c3bb16e516561ca8b9689b716540dd861b0b9d0ee61dc84da97470cdc296403b824200ea555c3bf155517e632285f88097009c0254ba1969a077a26dc52309b52e4e1c98b92973f008c0254b9d8af6066a110c04104412df61958b7c8b93193c2e481ba8b17162c3158574972b0ed45ca4b9b88fe136a108c1f504212e5e0fa802f172d2e6605480c4972f09dc1074b95871e2e52089c4c306ed013e0738112809b0ed4122838f07d900060268001009d145e28b842c972b09141f34b9388fe145c253407d9696166a01dc18b09d605dc03e803a9723003400c8399059e08425b6c36d089915ee0208b6c8aef11fc1cc8376889307d422443a58c1e15da06fc38d0a060fb201dc0df0075041e31a857a80770e9401d8106843307dc10c4b8f8c56162a10ec03f04392e3607a818497172cb40684aab85c60862554c30f0a5103e62658526805b039401680f8895f0734255c32d0c0510b6257835f095510a6216835d08512a9e299852a8b5f18bc2d74791891a124448041538272054a31fc39d0201138623f84a889bb13741b384e088a32aa45558451154d17460dd85e10ba1170e31d85c285770aec24046318c7e18c202bc057011917a601b85e8842f07bc10b476181ce0ef41bb475f8f221d84245875e8f23123424887908bd307bc10b80490bd218f42b746438586191c2fdc63b0bf518e612883e68b8b0ec41f445658c861594309833e89df191c27785678ace18e2101c1ed040516a631e85e881db037407645118a12144203ec1b30b5218f42e2407980f2003c03e46038c060cfa5c4c33709b214a25c3c1cb03c92e16251849b06ed2e0e207851497030d04301c1e50ab3186430d85dc85bb0b74301859c8aaf002c2ac855696ff130c294831509012df61a0851f16f719343084587871e082a2b0c5610b0d2de619c80da96ef0c8413f45c78c56171a2c1c63f0b052dd60de80da96bb0e74018820e8bcf183c2f345a58c7e16922cccb5d0b31086e0fb821a96e707dc10e4b71812a036a5b6c1f716d92da65b4859896df10bc0ad4b6d8786087208ac0e702292dae24585650c86144a5b4c64f0c212d9e5af8340844307dc1e1822085730ae41684b5786fe2d5a2c2c62b0b09170623f84a68adb15b42e045e38c7e178a5b2c6110c03193c3004b639696184a5b0c61106812d7e59c861296bb193c32046038ace180a5adc5e70c1e169a5acc5bd0c7616425abc38308b5163e2b2858f019120ce0e781d910652d561fb842696a716f431d864687e30ecc1f343ef87de0d6c1f8444786b60d74223462d8ad619222b4c5690c592d463268640969f2ce42bf45138a12144a2bfc509091a144a04fc5690afe027a5a6c5d7169719142c74b49889607822ddc6450b752d1e0fc81fb06352d1615b82c6968710240a44b4188121452225cb390bad11261cc8210812711241b2844a8123024400a8092967f17540f04b3d8cae2cee0f085df8ada177a2d8c62f0b612ce63228642966f073459ac1e501a62cce2ea8b318c9e1662597c0d3165b19542d0c61b0b411936327864c96570794326864f0ba92ca60f28061164f1774065856b8ad616522bec0610196027c2c786450af92c9619681cd01a12c8e4b4828b127d) (ReplayFast.packedGroup 6 0x5dc289419381860cc40c9859d01a1136e0b0813915d2074428484da998b2f244444cc3998621940d588aa998706840d2887099832d640bf4cab9956032a65fc4b7097e25e2521cc9b0ba928c651889db012e290a627c443189d32f600e801300e530d60ea8c350b1932ee19981db01a1308e0ed8c2298730c8461c82809973074c2958337196d251e207894698bf07240ef45c58b8a0e4462f4cb78632255a4c3c987104132d6141827c965f10bc03f815c878314ac29383370782137a02bc51f03b60ccc597403d82b6056401e8056981302346044ca7987625820c7c1d506662bd40c780d09363329c4d8809701362892636c10303291c0e381870500412ebe3268bae829331b40a44cb38206065a658c3e3026921760e781e490b3216442e4bc9837a2f225a1c3c908b525de09c806115d216342c98b310b5e31c45a1897698df31bc5744caf87c211e2656cc6d028d06262cd859f0b5a16c40c44cab8b2e144263ec43d0a4d104e21c841298a7217c0ed8c52936702744d94c5390be314c63e4ca5876232925e2cb2703c50b7625c82b706620b7208ec11d14d62f144e8411d823a048c0948a5e99532754543811b14e904764df811d1385314e2c68b3118a52e2e5498a87023e2752596c1db06662e2c28f4a83919212d446249f3844e27ca51dc1db165914463258510942b2a0c09589c2936326c450a809d1475329e4d889a50132273a1eac3d506ed32961d9852c8b8b0fa42e283b30a4d328e0ec8bc0979332844784b2d82ae056403f842f165a308a087cbc9021e149a27fc4ff030932860ee8b70965b2cb428f4c9f84ca145264ec4d90a59326e3268af48b1f163c2eb441388262e0a64cc58d15d1325e258842f0a413256078814a9927132c0cc4c918842052a647c1cb191b31a46174b3786622cda4c3cc3b130d2ebe5d78af499170f842384c89888230b462d83c102b1321e28f8b6f1845319628a862d01952f2e1878bca90b3319442c4c5398a6308a62ac33318a93216241818499070ba44be4c8198d2032204fc09f0b3d31fe638895698fb2ba43e64c7b88da04d263cc1df18ef2ccc0684c7583ae034a639cc6f01911a7e04081d706621a7c0694c718102075c6254c6f8c5a144a636c5af0b2531ae6368c6b0f7531b60d881a5119131ae0d387a098d32d340f24c6796622e5a632cc3b0f99318e08281a514fd1ce64c18c3b10391a7e620859a8d3b1a7434f83768e6f1cdc39c837698c31024401449989322dfa622c5151747311432544c989922e8a62fc38d0309317620785150c9215ac6064c4d89ae313262dc159009e056a62bc1cb18ad013e01e804e98b30ba44824c57839220c262ac08101a5314e040885098a32d2c0654213805e084a627c44506ed3136269837698970cc40694c49839a034a623c443170531162ef81e48633030c19880d084f30c6413c4c43880e1452620cb4b15d103de07b813698771824266c62d15d110fe26284cd06ed10ee21d843f06ed2df62858b7c979f07645e74c27806e309a5ffc023182d2ef61928bfe8a1b0ccc5de43f58a1a0fd20b3c0e302cd1576071855c827b038409e425983e2096257ac33318752aae1c58af48c3307dc555428380620a0a020c0410c3118fe018863e987f0a2c1a04c3d83c62d346064c3b83b6147261cc31905a130de19a8528986b0ccc598864d01a2063428e4c338a7e14aa618c329067d0b7616e80d08c370144014861a96f70cfc5bd851c985f018c0654c2d8882149a089c4c7022506260c481508ec30e4c3b04a37946a28dc08d89b0985700ac1c480ec98532d9c28a4c1b8732306a613c229042d309617f82ed0431308e19980d28bcb17941014c21877e087a1e1c04107852cfe5988b3e8c37186c05c44cf899e0662240c4970901307e09783e89837093460d45e9875217a260ec571008d306e167820a8ec30fdc3b04c1986ca10aa60bc035008d000611180008b4f0e3428183e6870f0e1c2d34c15865a2fc2609c035173130461db8110981f07340f14c0d80d2032a605c1090269106e209841b06ed30260738156980f07d40fc8278980b1064208837698072dec19f4c0186ce0d6c2564bff883e0a025fec10903292fee5748bf996c60cfa5fbcae917eb2d8c1a04bf381a62da41a14bf181a62bee5b4833e95d3018406549fd95d227f41148afa97df089411989d897db132419b852897d7107c13c4be98212066a5f3c53d17cb11042954be389b206625f0c42d15792f560848158821f0f04087464797aa191a5efc4350a3f076c199851e97bb16f40be418181d606bc0c044ef89de144a5b7c07f16dd03ee1cb80fa97b7132c29445b38b4216ca066c62d01992d4e2498b5297b314dc22080f897af0f8409b4bd58bf60b1a5e0c32f17812f4e0e7851c97a3124c28941e1835607825e7c4350a3d2f36078813097970c5c13f45ff9692144a2b6c56d0bfd2ed61998bb48ba70784225851484d3174c1344191820606425a9cb530a2516762e1859c97930ef40874bc78882056401e815a857b193428f40ad857a02b25e2c11b15052f0e2cb85fe978312d428e4bbf8796116a19dc5fd06752ef60ed8b2f0a392eee1df821892ff12dc25f897e96a72d4c0bf4b4f969e19425dcc48b0a252ede5a88512976b075425b851c976701a45d8c0b70199174e2e986488737)) (q (ReplayFast.packedGroup 6 0xbbc498861305e22a82177c2f50c2618dc18e8aa105de18ea17ac28503ea2d2c59c80cb0a2a016c1fd827d0e662ee4181870684c71bf413182850d9a0bd413d831d0c262ce428a81f51696032c02d83fb04fa1cce17d8700863b2a84173870c85eb0a1417a831d0e0109ee3948705064209ea366c6fd0582184c31b83030c770afc287836106e6129c38e82ff05e20f16245862d050a07dc00981f515421af43998255078a13b425884b9030a1b3431d819695432a8419f4ccf839e078a18ec31d04f5301e1b7836906c20dcc3368ccf0e6d2e7e3368bc90d792a86194871092632d2c59c8c9f01950d2637f828b0e31098e131826118c90b065a58b3901920b04289434786920d1a13dc1f903ea301c13d83fb00b631921a3c347168d24be234814a8f732a8468547a78f4e1eec4c183cd12611e9e49787b907921e9a497c3cb079e24ba2f2c037173d012e11a804a853b09841c185e5053930a614584071851317e27b84e096fb10d45be4bf3854e108423a4b5b839a0cb45c04b4d865a2fca544c32d185129de0d38c5e94c32d340ef49c594c227044ef81191389298653b8125023e298253bca7702362a22323c2b7016e191a015c02b01ba2d6c1024d1d88123112250c41f0941346e20f85310a3134661da8218894315042504d17835a2cf268ac41717052f060ed8bc08c8f2f4424986469a2707645bd4aa1954208d41178a94905f177c0f341d583aa20ba15ec32b057a0cfa540c9cf02362a02683c38f1a0d344654b89cf04522a7a687c243060933ae0408cea98eb020463a4a7f802a0034039427794fe0d02109c277042527664eb822713b13436550812b046a2a2a550ca9904522a82685c9d11396089c4e640f581ea0b42684c35b043d0cee19d8654857b0af43084d07805e0842682c2e104f9340e0ed8c1487332d741058399030934061c78210921312dc25f890896f70cac5bd4cf781ca33da07acb5d030900ce07a803280df01bc010442b86c60dc42154c1986b6306267fc1cd03c933f624e82ba99f717e41614cf9915e0c644844cf781ce04c267acb4b181933ce1ca820a84270e541094b698186285253fcb6901a128561968afb01a1048e626852c8243048450a8a7e8243048c4e881211391048e091811f15210d9e1b3835b094d2e8e5d1851299e32d245dc4cef865a07345f94ced967e034a675c1d7182933a619681cd17e1339e2fe834285b30ca416c4ce586e60da426f4ce399a601f603e831896870a245a14c6998d2303259ec1cf167a2f02250c323094103ee14180fb19c300b413e4433892210ca5a8cb510a2932fe085819a96ab0e2c5aa416b82d632fc44c416b891a05aa661ccc30f421e740cf87a499bf115c5574147812a051c06d4cb394fe32cc531400f801e00340464cd7835606bc4874cb38236272262ac3370a55064e0e98192828f06fc0a3451183b231520a3cbc9111232cc5e48147101a03ac0308cd682d7122c4494141828205d40b58510950f0584219414f829e2a1a659c117028d31860e981db11992db609c85ac930b0e5c09b494b86ce2db24a3c59f0b6232cc0a8481b9036252c40f840b1309206e40d840718c1206e4a3881a99bb18b44a74c098036005c6044b339666317a0bcc17901910f561ec83d48867330466943c788660f1c22c4cdb85d2250a65fc49112e5321e25b8a4297bb2f744388c8710c92f7665f8c8717b932fe48781a311552a0e65f8a82828f051c66cc09519ab06fc06d4cd19696334a316ccd30c5a2f425a6cb4d19a52cee5a58cda8caf194432b859d167533260498aba998b33144b34cc1816e3302662c851086a258265cc3c909e132de0e78ca7835a078a650c41f0a31064625b8190990f067c0d3889697bb06b44644b2f966219346118b2f0a3d06ee5ee81ba977b07d40fc8cbd177931fe11182b4893f0c9424f4147828e2dc2629c2a107c611e25f4c3e10269261e0d689628ca70cc44be45c3835a23c20c8c1d50346058457a850d0ca601fc2e1819102ad25de3268b31190d051e0e08146893f108c247c49f0a31121e243848f06b1216605b849102fd1ce666988128b5f2c9c0f244a1894214620a3c14712c9164e08484db0b42195428f842f02b1136e611807f1759051e4068ca1028e164c65388f115d21634598853f09b6110465c88ba89b7214445d84db1989164e2c98ae919b233122c9cae90b2e192c2c68cc519922cc40ed88bb05e632da0a3cae90b1a2cc43d68bc9028e164c2d7887119a2132c29b8bed185a31fc41c45af95d21634598853f17122ff463f88508b2723c457485970c96164c39c8b8912ee2ff442c4593899614ec5f6897717d221420a3cae90b1a261c2cb864b0b2616bc0308bc9028e2ebc66a41478f5a0f840a38bfd18a5261e5d7898699b7175c42e48958396077a39cc54b0e7222520a3c13919b6051a2b1c0af0166158a66dc0e9026d14462e885108e7314fc2bf873881ff0e4407f4cd98b2e192c2bf896299932f446644cd7945e00b453a4cd5913615fc4c5489597921f5c61d889487d30e341f483670951013e1db804e94f3032453c817982f2144a669c0b701912d4e05b8b5299a31fbc666890e990f076c6434ccf985e18b4621431983a60c62666c48d18dd2d3e5a78bb49997123456c4cc985fa25d2663c031062516765a58b390192) (ReplayFast.packedGroup 6 0x4c1bb4021802600821a2c32b06890d86195833f12ee18421a5c01319ee0f521a4c38b08ce109a1a3c09d164d0cee5b685d6862707342d7403180620a0c0e1831280df004c036806e864f238c4a688811286345c4a44269839a180a009c01304d212bc38b401380261b720fac5050a99053e148833b179d045619a852480ef07645be401f9482053c55d4013837e0354009828501b21c5c0e0832d003e2fd408a401d865a25dc5b04019865a2fea009c0d501b21c5c0fa8013197a0cb413e83fb038200640e0801f0d4900665fd83450cdd004e06a8013003a01dc00c80d90e2e0d0c3098b4b064e1994606865e864f2ba400c869300c6289200cc0d90e2e006419386688033036438b834900320d1c03f8d030e490d1e009801d00f6029a1a2c5650a29089e1158226867b2a045344327851a1bfa18ecb510a3d0c26184831d163e139c56b431d89ca13ac56d430995b22c842748b1c85a301fc02d80a6858f067c145cb33063107de5fa8cd282230a2c5ad40fd845e279a00cc01901fa07745bc40fd81fa0c0c17982c703ee1bf437f8711050e0ca419e8613169630340e3869681fb044416380fd0dfd07ee2ac81e2822b19bc57486a482230b1c00c871d022a07140fd8110858333d430941fb981a07ae5a5861303d504562ee85fd03d504460e3868d020306b460740fd83ee071c5de401985820062047cb31063102362468b670a250066334808f16f2007400c808d04ee1a9c33f808106d200640888361002606fc07e8a36811f19a436e81bd03820d8419c8013037e040408a81fb003a0064177808f197a04dc23189b083f714fc5c4836103ea07ec619852701f20c3c270813707c60b4418242ef88822f5208ac1bd00260d840df810117ae06fc0de801306c204041b4801905de110408a813085df14fc6198527066e3392163c01f0e410b0606a86dc856712445a241f7854e0c940fb42b199a62f0c16342778882056a132c44b181d064e0b081a30972064a131c1d9057907e622782b283ef07e40fa8bea820b0cb40e98276803f09a413181f7020a007c11982251399007e00f826484f708d44f9426584c607dc0fa8d10820b07d400f8105152d089e11b89e4820b07dc0fa8a9504c607d411689f104c608ac11681f513d2098c00f822d04460da41b0850507ce119c082805b01962d2c309871703d70cb419f410583ea27ac13e89a904ca1bfa00fc26305de041439481eb0d0e09ec15880a5003e088c1b4836103ee07d417e83ed1a19007e009801f003a006438181f5044e0b04184846d08d227c41338a0e861307dc0fa87b88583004c00f801d00321c0c34382230a1e0dbc1b4836106e61cdc1f58425080e0f34502422784460da41b081f703ea26ac4d789a9044e26b423683ea8563004c00f801d00321c0c13181f703ea19b4603807500c601144d589af1352089c23689ac84f704140f582ef0e52098c1588b9f0cda05a4287836106e609ec2548501028d0ac6111836906c207dc0fa82a7058109ee0fa81fb050107ae17781050e5207d40fd827b03d61c14140c32105a107ae08281eb0e7a0dbc1b4836106e60a0428a860b0afe0fec34e8b9f0d7a029464a4281820a0dbc1b4836106e61924325856b0bbe30bc606866d0d3a03543748c0f035a070c35e427b820a07ac287836106e6120c254851302d2192c5cf85df04f507ae177810505fa1ca2082c2ef050a098c0fa81eb05620d0c308861316622d2c59c80c90196144c28a805b09060fec61c866b15d21a64082873103861adc2bf81770e5a0a04184809718450c260fb81f513b214144ee428183ee07d45678ac70452278a082c28505de0ac41a186131696032c02d8b390a2a0fec06481f50a26120c61c81eb0cd62ba434c81f905020c3c1318309063a1a0402281050e5a15fc0e186b6820b1a041b480190a6e2f6c64486cb022a1aa408289c6863b14541fd851303ee07d464a86b70afe05dc396853707c22b3c563822715ad0c2663f8262856307ac1318223056107ae177828501aa07aa17ac0e101c616b20f5c1eb0cb21b741968cef039a0d0430886130c3a2cc45a585df164a032406581e3007202a42ce861a85df0a1431687170686184c5a582f506120a9c37f86b5181a0bba184cb390e321ad430482ee85eb0a1438b83430c2618b435a8b4b0cd22ba4177c1c30d2d0b061f587b884f7035467f86e884c7098c38b8269868a0d2c5a3426384c61bf417a82ef04f609a40fa861316962ce416080cb0a26145402d848307f630e438642ef84d20bbc3098b4b1672032c133851485df098c17a86fc84f7098c1a182690dfa184c160873284d309a418186fc84d3098c0fa8a9704c60bbc37e830904f60aac15186ff04d21c62184c26305de1bf40658b4b0c260bd61a0832905e21c4213dc27b0cd109a66148c43080e0c24134427b80b60bbc17a806304f50bd613183fb151109ee13182ef05ea09ec190871d0686184c59c8bb90e1909ee131827b05de0bd437e850f05f60c9a17ac1f903ea0a0438382f519ce192217ac1f503f6144c5dc848305a21c02177c2630e2e09ee0fa8347069e2bba131c6fd04c60bfc1778303063a0a1413d873d16d60bd218ec93105de0bd417d82ff0e510bd617782f10a1e0d841b982bf094e0bd417f873c85eb18dc30981f509162be41a783c485df))) (q (q (ReplayFast.packedGroup 6 0x1b52265c643065a070426586e70c0a168a265c1c10c860cb416d85fd0372132c30186c689970704321832d0bfa06e4618861d0bbe132c0f781f30c22180416c86170bde071433e8ca70962190c0f7819b05f61b5c02086870522268429886ea8d0f07b40f786d7008208e4274899a8cfb06e432186030d61132e0f886f9194e12060e286c083e3190c0f981f10a160cac31c43158646039428c40f989962f6c18a8481155203e421e8439067a123c01045fb8e4e1ae4162ccd3016e16442fd82c48ce707cc158466f86461464211841706d20dc415d836a8ccf01a40e68bc4886705840d184328cbf10e418b44d989b218ea322c67103c90b160f681f30589190e11d87148c0b06b40e286b88bfb07cc0f8832d0c71172e17189a08a4b0ca40f681f3067e14942d1861309ce33ea16ec2dd0afd16de0f681f303e2267c31c45a383e607c40fd81b90c7114960f981ef05b22d94618423b81b208ec36d43ed84b600821e6cca507cd08ee17f86fb01ae199c0e6823b0e3e071c5948694847714941e6870b04760fb22bbc475092e0d8a292c3010e350c360178448847714240f681f303de07c40e68331061a172c2db85b50bde16342cd823b0196025c06944258a7a08645dd842489ff0834105800d0c89109621e811488370834105800d1a110ac624882b087f3069c678430d83e607c418685a30b2e034c04c80ca87db0b9438743cd83da07cc245864317710b6e0f981ef01860b6c30285a306310f160ce852302bd03ce07983d9026d0dde5b18c2e82d705ac44b8971092626221bac27319e50dce2038c448023004433943718022197a1b7c0110a4901be008806e80270044009436b802210921b4c0110835044e008811286c700441e6434980220f1219ec01106ed0686008837281cf00442bb40e580220dba010c01106d1005e01080118d0e19f407380e5023a004419e81b10342071400b819709f21d040e685fc802f039433e80e7023a0dc419e81a1038a1a1c0e1834906c6271400881a503621b441ef801686c70cf40d0868701ce19f4072811d022e0dac1b184ff07d90cf6337867c834300440ee80e70cfa039408e8687036206ac0d0833d0d7d0046073867d01ca047408b836b06c60dd4008868d038a1a4c1f682fb17521a3c1fc469381ce19f4072811d0a0a1a1a346c01101ce19f4072811d0d0e1abc346867d0dde06bc337468d89f2065c346468f8dde1bd424586e08d1b0684337468b864a3282343c6870cfb33dc33e468781ca039c6544679835630f233acb6717a1195e5db8bc087ef11dc1fb84788cab02a401c8554810f00e402880868bcb08a42f24241848208722d0c4c50331147e1c6838b0a3106ce054818d0189041e0df8bad0f461a1c0ad842f038e2eb408387c519261f240e682bd0d19041e5d681070332132c3d7410782b6070c2178bad020e1a2c3e34107839a061c596851f175e195432b858d0baa168433a8679019603246678c2300a202a401481b30072041a345c1c3175a1e7c31682fd0f691a1e34381c3038e2eb434587b08d1b035c3de468b84ca1e6a344ccc704f91a1e0df8bad0f45046e0e9811a856702dc159427b846209ea342c3dd01ed0c5e29883168cff11745aa467b871a317a21fc539087d05060a28140831307440c4467787162612339c3370a4a14a2338cbaf0ba907ee0fd833e8ccb01c46484427884e303a008c1bf002119860cf816102fd06860d086af034a1aaa32ec1b11879196e0e68c8c86db06940f141b588662d2c0da836c8bfb03946428ba28bbb073468e44a9856e0ac2234ca77011e1752215c33517cd109e59785d484cb06b4132857e85bb2d7c618411f98ce034200bc0170d1d046e06182dc82330c9468d4073865a078c5e285d50bba016c59885fd01a60d0403f8285014d006e5218cce8023070400840178da610243674011802e07a40de8cf70236047c00880d9023100460de8cf70236047c008801b00e5047e1b183750952039c07286710cca0fe208dccf701ce039408d8ca90ce1046e1808cf70022006c08c8073823e046c06a8072823f039c0728145023d046e07380e5143a269408d8a1a82331a1406a865b15d21634598832d18ea30243394017802e04621fcca71150a046c4e9433d89f2065a08cc1bd02320cf407280e701aa1974075811f937e298c08f8a5e867b0354330411981ce039409880d50cb5005e1b8836b06c6005c33f842708560464234827305422dcc07380e5026604743dc867a8233004400d809500e606f407380e519ee0cf450d8a1d143e046433b868902ea32aa19eccf701ce03941fc833d013a1a064e489bf0232270a33fc1e9157119be07380e5196519b60cf81e68cd72ce45a5859d14f119a60b08b52834306840d586c48ccb1a84345848d0d451046196833312cd0fe60308670862f1044295831707f1197e20d85268cb3067c543463b888214b231bc29305221e2203ac12b14c5005600a800d00e9186e0e58c688b5f07346338c748ab30e342e0452589aa13441b44501865a31d2270c58f199d0ac605b82b0889706141418c38887f132c61b403f807e086a21dc27d0c7e29a2091c0c90c36032a009c013024510960098c4e8837004c62641138026044a1eac0130ec10f36009843a878b004c21f4377802630121b9c01308350dbe0098b8486d3) (ReplayFast.packedGroup 6 0x19f4074817c867b197c2988b8901f2071425e82bb08320cf442a885b105a1a5c42944198fae207440a82b710250cf60e280f90d650aee32f8531062a039420c82bb06791ace44481cb130e30f20beccc317ae2f720a4c149127905962aa8359090e05940be46b1838a1f5a357c333039e333c5e2860709c2175403380a91662021c06946ab9762124466046a9920a2ec45e182b28d4f05ac5f046a599ae06b43dd46618cc22d645d84661816e1982240c481183919862488660829323c40a48961039a0dcc4b24149829223c21ffc2f312f905260e3814912c10fd60e68c68829305244064257835a33b203ec8cd00fa208209dc25708620ffc09d83f480fb01f460646a380d21fba15dc36905750ade15b82b08d4306c43ce469d912e02dc4b840e38b0a02e2070c0e101c6172234cc331023d195e24686568d2f0acc5e18bb28d2b15740054693886a0c72263c441185a131c62d436d83960db22e8cca30ba100fe01f82188d1f0d5c606468d835a30f2343ccd303562e8233ec069195a303219dc1cb033e058419d88948ce7321c65b430f8a620c3a2e8ccbb18462bd40548085096e03121afc4b706bd00fe01f83bb877615ec0ae41238152048a29cc48d035a17fa28fc53917d9141e1eb8020897b0d6c21e837087ab142c0ec8d130ba212ec25e84c0861f197c2208be509860c3c20c851f08e10d261f0847708f20fdc20c83490a0e125c1ea81348cd310f4010465586321f72321c7f518521fc2260c55d0981102e48484b5115d06de5c484d90aa503c62bf8641166232ec0788c228293102c63481b7029118ce044808b002d00264bb80088c6314c41884149981a01a40a445e7850e0a343a344cb8bce132a314cc0d0e950c5e297831681f314c407c455989ee15620a0c5090281181e0e68c788bd308b42f4460591be0a1c46b4601981a1fa22c2c585001517f60df8b788bf704a453a4263886a098a03bc29100ed17e62108c528be30cdc64e45cd876a04d22c4c1350b1204c22e5c7710ec61db4219875886230cdc5f24279862209e2183c307067d07f60fe827c8b6f122c5d141eb83d6334a26cc33709b1168e170814a8b130e441f34583920621e4316891e8aeb067c33444938aea21d448d849311fd15d63c88877091621ba07ec9fd04f603f456e41d5839e07640ea40979406291404b8a3289931104264456586ae2ba2261c369185906d60d681b515d1123e3c288ef05b2071c67f85d716962ba4405431788820c5c5f2830f185a131c261855b067a123a2adc1130a4d031606283df971e002a1afca4314ed0d5e5d7858c86ab26044bf88c6868f156c40c42d992ba159406c82d885b70d7c5d342d98aca0b6416d88ef039a07942ea897712bd0b6e3c2842b060225644778c3b1016256c13281c3110d0b662b2878505b223bc16d83550baa2cc41ab83de85b71e140e6809106ae0b6c4278c8f12750b6e29e82a503ca29141a389b485b3159447783010f0a07340f285d716720b640e182da8acb036c4ab81bf0f0a0cb45fd880a8ac714fc5f2455f892a132a1bbc3770681156e40b84b70fc1155e1498bf6800b001432a4087800a021a091c0050245121e00284868aab00142b14525800a156a005c0050015144600285548a1b00142e644cb800a181a1acc00506b1130600285f0892b00142af4481800a155a1efcc2312bd0d5e040884e813f027c6114355970e217442b43538c2618742ce882e85b7256461d880a85b3256c2bf8886831304e40c442c583b6144404081390a1a12c44a342c396921822160c1cf16562f3a11ec5650afd08ee2b28bb883e70f7c30741f180fe2fc20f7c039010607b65a58b39000a03240658c43015200a45a0418f83b6142c598864d031e17220dcc2c1187d06ce0ed8bc5186a032a078c005091a00e42bf8c730c9202a4059856b018a032c31485888013163430886410196327c1a0400781e22f5a002c0050c8617f4284871e800b0b6417480050c8606e42fe40058c860cb419f861d0bbe28540d982d906a607c429782db000a1b8c53b8be30d9100160d98643065a0b6419f861303e214c42fc85fd03da07cc16282c3090600142d186b11332061417882e0800b0b1400281b10cf90016321832d067e184c2fc81f303da0b0c275823b01b6025430b85ef05b207bc00286eb05e21b5c1488238800b190c196833f0c2617e40f981ed058613ac162861d0bbe185c2f782d905a60024003800503de29dc0628b8f0aea305c11e82f1038a1aca16dc2db0c8507c60f8872f058a12021a9c1f10a6a1c8a0d9c2d905a6190c19681ef0bfa0cfc2db85cb0372268430989a3182a28541218b4b05c2032c0648997000e00144ce89950366049404b858b182d0b6616c86430bfa0cb40dc84cb05fa070416dc6030de10b6632185fd065a0cfc3098b4b019217e430886010996143c0f8835703e60d540f785fb05b60b6425884c10c66160c318835319a61cbc39586c90a5e16dc4d0819b048615ea1a9c35703da002400281f306a602e424a82c28997132c30285250bf707142fd45258c860cb419f86110c0207cc0f782db05b212c429281990d91149632185250ce619f60e286b08c0b190c19684e3099617f433e833f0c2218040f881f303de14d439a82db05b212c4302467d8c8608ec0f785b71a1e2682302c1f10332)) (q (ReplayFast.packedGroup 6 0x197c0898c7d004102de05a801b01160a9c2a080d501f20d244ba8913039a05ea045c0d511e2035403e893c8037035400d808b016a0a9c40e87d70fde02dc4108cb707fe175c5a5827e816f14c408c80e70906204c32c82b70fc62e2440a408b8fde0644401401b9112035405b801b011622ac487819318b1006e0458bdd016e006c464828b05d225e200dc0b7011602d40628bdd01d2006c1748a8281d30a9c07388cd08d2320a073c41f0a62197c18a843d0a4e0ecc23740c589e606444a4819319b5022e05a80b705760c8c062808b121e216c4c5833d1292107c1538bfd02be109c085806f815a01ba045c0c5016e02d40a9883901ce107c1538bfd01d2022c31f8ce081d30c8c28c84750946126c1b1408b8f4a0a9c20f8323015a01bc045810b023a11840ae40e781d2054c0628839016e238c03481630f4a335c073419d87762dca0bfc08902b5039e0bf87a5005a2eac51382fb01cd05fe3d280eb14c5058e1878c0c82a703a406280b5016e0c8c0a9841f054e06b400d84b1015a01bc65f885082a702d405b82bb03220ba419340e9818a02d405b82bb0646244c42f8481039a06b420f82a703be1754598841101a601fc056806f0216055a062c9630b8602dc06288f081cf0f3c46c40c5816a0aec4b3850b03ae04e40c38b3d112a17542eb8b310b920bd40b18c2318a232ec042808300ca031205bc0d5111203a45ee80e702a6243c47d89131156124405b8161096e05fc64d85b882a7039c0748bdd02a6262c34e84e082a7054c65b86730bae33444604153919a10cc4ba40e781d22f7405a853102a6039c48788fb107222ac188816104122412073c153016a14c407480e7119225c442d831119c625e2073c0b501ce18c4222883081cf02d432f8531033a107c15381191802039c02d81fd1182064c4b741fd8cc20adc462419d832214720a9c0e917ba02d409c8153121e23ec4558491016e074c0b0817f0d5616e42df805b0d4617242f988e306160b2420f82a703f9054e5ee852e81d3222407480b5033a054c48788fb1072244c1e28cd30f4a0c3e26d858c82a70734187815310b61a74064858d1696136c2eb815f03bd054e18781ad02a6333a187c98b12ea217c1e28bfd0f7d0676298830f1712216c42982b710a903a607484bd11e22cec0ce44bd83ae244c4c58975035a2982074c0b50a62197c5c484bd01d2107c153811901ce016c294890f0d5223ea294c9870a5d039e5e5827d01ce14a2297c8950bae2d2c0ce40e98a3a03a448788fb0d461aa228ec94912820adc4a144f39156064445b4481922606444a6444590b610cc42944178a820c9420f82a7093e15dc28c42bb8a62197c25e82ba81cb1f5c3e687971026072c343406f80de03921ffc7d7103a345c40a4317879606bc18b42b38566259a1e2c491016e334c5ac8180816b035405a431795222eac53142b3886a214205ac8f1016a258213fc2e90e7102d605a880c84130acc2b6885881cb09f413f820904ba005a05ac0e5082207340f285d7169617543268b31078a0c5c0a6809501a603441ff850b0a3a0bd425882e90332253c45d80bb019202d406543ff839a03940f285d51662034c06885d716960f1418b814d012a1cfc174897501920fd606580a9016b02d404343c581ca0fd40e283c487eb0ccc32943c5862e03940e683c500fe2cd21e2c889039a0f140f289570bae345c5a5896305fa06721e2c88907ea07340f285d70bb62d2c2d58cd312ea2eb43df81ab05fa11141e243f592fa226c16388cc878b1efc0758c6d02590c5e072831710a1039607281c5039a07942eb8b4b05d206721b5c0b1018906764448cd3129d054e2eb8cd1129d05262d9815281cb03940e6841703c903960e281dd02920dac1b280e517fa057e0ee83fe81cb07341b581df0baa2cc424085d90ace176c2d585d71696222403f81dd02920fd45d683650f76334c0758971088a04b408183c5033a057c33784d7088603921fac07f03ba0524192852f079603ac279812d0906040c1e2819d07ea1462297c07f175a1eb2240cc4b12ad111617d87a686d70dac649898711110dae649836b1111108e198895686d707340ef85d71696334c2ea8b3112ae253c1988c4b01a202f41b580b30e26108c17d844507de1e9c54844458072025408b84811391108e041885086d707342c781de86cb14bc24f836508460dac68a8020884714bc24b8b7e86cb0d94222855a882f17545988957063222ea1ffc6a50d42225a1fac41708460da218bc4110582259a0d9c8cd0cb225d20bdc6870f7d03a60e3807d829203a40bd8191101a0c5c03e8069036622ea03ec07d07fd06460bd814901d206441fa86b0832316443f1881d0b7a064441045bd8c62064c40a459182d22f74333417b829203a40bd81c51112203420c830f0d1e073433c87be88330f84605417b829203a40e684190d1e20745fe817b03621e5a19ec14d012a0cf434d881d035a1aba19ec1cd067a303433c858d0f76136e59884da88330c3c0e6882113162ff432e87be867b0734346417b8ce2078a074c14901d205ec42f87cd039e31a20bec0eb0f4105ee30d880c81d30cf40be87cd01d2071441640e99062315c0cf816100d2303433c858d0b221e6459885bd0632215417488530cc202dc42d817b01d22f5a0bec80d067a315c09c81c5187a) (ReplayFast.packedGroup 6 0x12bc009826f00de0af41748143065a075405a833f18ba004c13780d50c262ce4289848302a6237a05ac0d5038a0cec3088613175e2d2c48f80cb181a016c47482a7016a18ec67e8197179604340d041d584de03543f4406f84de050c06a81d505ea07141b5826f065a01bc00942bd802609bc06a8bfd057a050c19681d5038a0dac037c33f18ba035415f81690c22184c5988b4b1672032c064851500ca01741fd836f03b6074c45288b306420a9c5e3806e86d7242c1e788b0857b0ba417a418383621f020a1c4af065a0cfc009826f01aa0af40ea81c50286184c59c88f70a261824241860b02a623920a1c3390aa60cb43ca81430fea1fb42e28c310c86184c3f3815303060daa1b7c0d301a200e405480b90b02144436180c30dc9048e598850901a6038409142bd84de03540ea81c517fa12bc19682f5057a0cfa19dcc3112150af63088613057a2cc459c833b0c1222b418c89068677242c06188b085eb1f741e787ec857b0cb4308861316622ce459280d103a622b445886090fb908ee097815883ab0ba4009418f8382036a0a1c7f30fee1fb40ed80f8816326443e181a7175a2342009c1c5031e02c400983ff029a05a40d9832d028603543fb87eb18062bec11d8af50fe612c40cc87dd06320bcc3f6418f8162004c1ff818f02d206f40a681b3065a1fac57d823b0fe613245ec86550fd9063e257818e83670734284832d067e33a450a861316960bd40ea8122831f02c4196801307fe0cfc3098b39028603541ea87f10d22077c1fa4143837a1d12058c01307fe1d4c06a84af0fe901b6220853708e9004e058832d067e184c59c8b4b0c222cc40b480cb0192303402d84170a26145424183fb028612bc13780d5002606140d9818f0676076c5bd82bd197602a4036433b91d622cc1538419196906ee196833f0c26184450a8c1505ea172401c8694831f0cb419f84af0c222cc40c7831905e624320d9c4410a6e2f6464584c680270cb419f8613169612bc065805b181a0ce4009854d149a275401a81b30dbe240c0ed81ba83670cb419f861316962ce428a84af0a260e042848c0d17721bb448e80550365004e196833f0c262ce428a83fb0c222cc4220836f07da0cec11d81d3054e311c4548bcb08e609f41c7801286df110447382a7188e2f2c239827d0c760e3c1b4836f19f102c60588417865a0cfc30e85df07fe105c67f81bd0ee5105e25780d511ed02c61ff832d067e184c59c8609095e02c43c780d511f902c6196833f0c262d2c59c8515095e032406581430c1218445988169177202c420b80d5122a107c48c81db16f60af40c7806c883f035417989070632324c4564417837a1dba206cbaf0fed0ffe04a826e87eb324c3ee43ed865a0cfc309850904760bd40dd43d58fd62ee43f943cf83a62da2191cc1908e10b5617482d885730b3c1e7426f86722dd212ec77106461dca02ac33f0c222cc430981db057a2dec6118cbb05ea0fcc1d384bb05aa143431c805504b102262208321066e14b426884d50342311c1b784a5040e0ae2036c3a71672144c23d8b390a12145428982f50b920e041f984c080b3022412e806d00b109b6136826f08dd0f3e1418184878b2c7c58382d714b50dae55a85fb13a90c9e52c82d71601042e25a810a841307f4104832701aa33ac3c24327841203540fe820905d20bcc0e081d719d63054193836b0f050eee09180d086d70cb457d823b0a021e2a1a4c47508ee0d161e981a0867b23dc62e87e883770cb460a81bb14290cee11d88e0864708ec3b641b3865a0cfc0c781b30c2508260fe820911de0bcc191432781021e32191c4af05d20c8a192c1d7065a305419f8a150c261b645a5812286470714196831591ea23dc11d88ec861f11341d884788617102434942c980e2052a134c1d7065a285460a833f0072020c3098b3904d109fe0fe8b79038a082413f40b78bba02da13fc8f303fa075c1968095142a305419f80390106184c59c88f70db209a630481ec8413075c25541b3969606ca0fec1911055077e0e9832d067e285460a8613017e2d2c0f680510195063e1968345067e1844309818f1696050c06541d5839a0cb4308861316622d2c6408b2507ea034a0c8c1bd032106ee5fc81238072048c06440e38052038a0d9c0cb00ba0324014836a83230cb4134883482f70554239416389721da20b0c4b5097e1d9a0a9cb391696032c28a805b07f6112a08cc1d90a1604e461882bd1a260d1430886130c3a10dc25f840d0b922d2c17a83d501560322089c07108423414332410b89c60d1c25c87e481f7251425c88b881f312d45bd40e9854e01c421086890cc903962148a6c816b135c26981a10169031615380fa816f07345c385d50bae2cc406981ef01a102d613e8b77040e0fb2045c16b15b1006e0e3801a80fb0014327401b838a02d400d80d50a82022c3f7807d083e0a9c2508417195e039203ec0d501161fbc03e88028117222400d82fd016a006c2a080d5016e142c0458325083e0a9c20b8519090603140ea8caf198603a445588390f4a058409c80eb037503a606a81d50a1603a4418865910a503a619d88c10d0e1e82062c01b011602d42a082a7016e03541a488f10f5a073c343894e816f02d400d854101aa022c192841f0a32120c05b80c50366244a062c3250a82107c28c8497093e)))) (q (q (q (ReplayFast.packedGroup 6 0x24740dd899080ef01dc0748039012a12bc41f8919123e1bdc134407781d200e407c8123107601dc48a412396b60a444b440f9865603e40fe81d904c60fb4301891681f30cac19f861d0bbe184c59c8cb70afe245c0a7883c80fb0cac01c8095067e1844309864d169601f450a8c151782006407c81fd095e098c43940f98c9a2cc428580cb019203840288029015e1744043403981aa048c01c8067829a0254074836111ba24e449b8265036500e606a812301d200e446e8939126e073413283ec80730ce4074854d0246004c01c842100e20a9c05a814304b62dda01cc83311ae248449480f9003221ec1af80f90656142c0d68cb7178a13843038ced0baa017c03380af00722e6407083de824703540098123038e004c196833f02f202541b081e383c6070c43c41e3829a06cc0e188a282f318742ef8613167218440808977123a0d4c4c941018afe25dc080891e824703540098123054e01c421080b516ee096c0a1833901d215320a1c2a70842050a091c0d5024605e400981d5838622320bcc013065a05e40e1889082f30cfc308864d03fa0764651801910fe21b41438b808247004c19c8123084201c415380b501aa2ddc12d80e90a9a050e1878bf2824703a406a8113127e0cb414383410c2618742ef88f5039a078c2ce896a82270cb419f86130c3a2ce42ef857f020223da074c1c70025023633281c301190316169840a816b0a9c089408d81d2031203ec1cd028501be196842280ab07f44164043827e08e200cc1690411004e009823903d60814037808d065a006403e8743008619242b58628808715fc1818750803308e400c8043040a01bc19681eb011a004c02a83410c262d2c59c8c2f0a261d0c24682fd0ea10236091875280df08e402181eb00320bf400988070fa6075440240558bce1d2414987f8808707ac102804305b20ba400c404380320bec0f58043003208e400987d110020b7417e87fe8087081400c804303d60b52021cc310c262ce45a58611166201bc102801904be010c11c801303d60c640bc8055101e032c28a851300b60fec2418c390c7e081c046853f047e15fc00980b5047a1f3a11fc66b0fb5023619480130c6e208c04687d882f330c43098b391696088c0098339089e0a4415a880f1512032c1fd805b087605e43ea40f1969e03c202acc310c262ce4308864d065a08fc28485150a260e0402a8810847f20945e088268473006417d8013040a08e4037877715d2165c32581eb125621ec2bf89288473081419680130aae08e4037878b065a155c19f8613167215fc3ae423d988e130a11cc32d0aae08143c681eb8382010a037c2fd003301bc00c8808816b004c3a18ceb03f901be00c81eb0169006611c80190086004c03781c112aa254c6668884847300641028783065a2fdc1498303124501be00c82050f05006600c820503d601ba10ac2f305b1081606a804283ab0cb411e41b9911a2f444a9406580ca23ca0b2c90101c6246a0a1c1db03ae20fa096c1fd19a620da091c32d00fb0a341bb40438672036c03e84af0086050c09182fd02ca004c17482bb10da23d44778193114d048e0a1804300fa0bf415380e7065a12bc47b8123047a23d2091c4af024501f609684af11f2076c03e814282cb0cf446f412d85fa050a03ec8f501f204b2021c4af11e6010c257807d0fd104665a183c904ce08e416b8215090e13b203ec32d0372237a021c25f008612bc04a807d023223ca03ec32d067e184c5a586910f96032c06481d70052305450a808300f904660a18043095e004c17d886d05fa0464096c2e911dd046647a8065065a0cfc3098b4b0196017406486150ace185c2b4883503ae0f1c60a86d911ae02141e4855508b2116c2188405090e0d6425984ec8087010c196833f0c262d2c2578118808712bc47984af0fd212bc0a1801305f60194174886d008623ba032c29111ad010e196833f0c262d2c06482fd01960bec02e806504be18542b386170ad217bc2d585bb057e07545fe86d911ae23d43d183c901d62efc0d7812d047e116420284011972010c1d3816483ab0cb419f861116620c64453412d81d62efc0d7845916ae04b420084f10756081425984ca83770a445ad415396462d6a0a1c4af065a0cfc3098b4b0246334c4764123802621b208cc60111bd038e6698b4b0c260c1c15840b580261f52037c75d002701bc0718169002606440eb80b504120ca450a833f0186187464985df170e229a037c16901c602d406a8013032208246758c9300dd038e09181c502d2004c0c88209037a04640c38329067e18742ef8b870c262ce45a5861103ae285405e8c15010a020c09c80cb01c601940a1891f0a12144c24481ba8287075c50a80bd182a020c28581531a2504660de8123038a05a400982090322075c1948a15067e030c30e85df170e22cc08c88b0824702d40a18c93028606f40b4801304120ca419f84af081a184205ac16900260824194833f0c3a177c0c881bd016a0afc0ea40e38246032406586f301c507565c38324816b05a40098191038a02d41048329186218742ef8b8701aa0c520a9c4bb0375050e0b48013041206440eb8a1501861f7a05ac1c502d2004c1048329032202d434f8c310c3a177c5c381bd04b902d66188ceb0c261d343a88b6b0ea501be0eb8a1501861d92009c01305fa) (ReplayFast.packedGroup 6 0xcae00287cc8653001439d4325800a2622190c00512790c560028948861f00143c0429b800a0a6a183c00512dd0bd6002886485bb001445b42d7800a22aa16ac00511910b4600288ca8583001446042bd800a23ea15dc00510a50ac600289708533001440a4297800a250a149c00512090a46002897a851b00144884287800a238a13fc005121d09d600286ba84df00143eb4269800a2202131c00511250976002887084b7001444b4257800a226211fc005113508f6002874e847300143f14209800a207a103c0051005081600287ee83fb001440941fb800a20720fbc0050d0507c600287b683d700143ce41e3800a1e620f0c0050f2d077e00287a083b300143d241d5800a1ef20e9c0050f7d074600287b2837700143d541b9800a1eea0d9c005053106ae0028296833f00144b04193800a1c4a0c8c0051175060e002884a82fb001441c417b800a260a0bcc00512990596002898c82c700144c54161800a20820a9c0051249053e00280d71221050e1c88c1e827700143d6412d8222021a091c0051019044600280d70036259406b810702220bf400280d712ae0014323894e8233001406b801b0232048c44c898d12e62cec669412381ae0464083800519b9046617e8110822700144284111800a044406b89628223040408880d7015d044613280d7020f00144444105800a258a080c00501ae006a07cc411189103a60e681e50bae2ce40dc896a81c709d45c9408b800a10b404540c5813628e205ac00502be243c43881af0f4902ce2ea81e0816300143c340af800a2592046c0050d4d021e00288f0810b073c3224083800a22ac0c9890e80ef00145e44073800a253a01cc16100710196002806480d7072c59f8c7080cf0cc42d7406582fa1f8a010c00512cd004e0d0802107ae11ca002c0050025014e2a98b88802717f40094043876e066a01cc1630f2500760d0847508f2006621c85068013031448e84b91165001606a80050606004c0398067038e001401c8019095e0cb4021809500ca00740e1800900d6324c02981f70225014e19683410c262ce42898b4b0192142430886df10de22a40b881d3020a02fc2e48b4d00a607b200ec1c3003a160a039c0050606006403384af065a004c04a80b5038e23dc03985090c22184c5a5812d03ae038413488f280e701941a04067800a0c0c033406b920207dc43b4009801221ca033c4af065a004c302801911da07dc0e1886c800707b40658003010d00e62108071054e02345fe8be907c205ec053401985fa0012004c9170cea23f2002c0d501d200e40098005001201c415182fb014e01fc0e18ce9010621d2004c0090072054c033400981aa00e400c807701d2001400983390a9a00242fc808c801300e400980090162019c0ea8073033e22f2004c0e900720cb40098019000a2ff40e182fb0f5e01ac44188a10012227a035c06b0107246c31688fe80d707340d580728073035401c806781d2004c0e1832d000a0bec249833f0c262ce4289816510ed00e601c80050026073403981a700d603a40e1806705e2218a01cc0130032073403981b1065a07c4083401198aa110c008401981aa006406a803880cf0f3c1f6886a807300e40fe81d707da03a4033403981aa04640eb800501f2038c0218095020223b40d68039178a32040428083016602bc4a887090a220444327411981c62134080c2fb000903e6196801301aa0aac0e3806b01f2075c47b857f0c821924598856b00fa034a07cc83500d707340d6807280730cb40e68256800b035400284af11ad001606a806b065a00e400280e911ea03e40dd80130386227207cc96905220d0430e83530bbe19b446940058072004c002806b065a053404a81c717fa03e4080829116b6070c43a4101922a06cc4c740f981f20a441a088f50c3a177c0e6835303c21f1207cc915131e0d4c19f4039800a00e403580768163074c0e688ae80ef09dc03f832d067e184459880d3039a23d2035c0d5007200140098043012a01ac07480b101f201dc08081c3022721dc35681df10c10406196833f0c3a177c0a68013012a06cc53b81c310d501de196833f0c3a177c00981c300ed03e60588039000a01ac19c80e90aa6004c04a8bfd07de03e41e48ab481f3053407c81c310e503e6196833f0c3a177c0d98183181d02c6074811280fb0b44065407790e629dc433406b865a0cfc3098b390026070c13b81c700fe33a447b857f10d9001606a8005003312bc47a4005803200140b4827e80cf12bc47b4005803212bc4368095000a0a444794005865a0cfc3098b4b0192032c01480e30c2a159c30b85690bde1844021883503ae1b6447988ed182a28541748051010a001447785550af201ac09d81188033019c03b8169003206440e283cf03ae048a03bc06701d201dc03e81fd10c221dc0e883ec80fb0cb419f8613167201f2033c01303860ce401c8067065a0cfc3098b3900ee01f40fe887703ae0fb203ec57f11ed01de196833f0c3a177c60781cd035a0fb444740678a620aec5c483048073035401c807700cd00e606a8077125a01dc01c832b00fa211c46d82c1126501de06a8143007203e401c80770026050c0588291068618742ef86131672184404a81c70202078a058c91919d20cb40e6807f03f606c4058414386c201da091c3ed117d01de06a807681f3)) (q (ReplayFast.packedGroup 6 0x30c63b836c84470ce41b540498446012211ac22307a108ce111829a8403088c10042038446080a10bc223042d06ae11181aa80a308d40284045808a0142118c29500a108be1198050845b08c4028422b845e0142114c22d00a10896115805083ff08a402841ed844a01420f2c23700a1072e1e48050803b14dc00e41b78a6e131a0dac537093106ce17981b6829309440a441af8a460ffa0d4cb930479057e013815e82870edc0a141a385c203020b9c1470161054e151829f0161052617c8586828306b43ab410b88a20fb4228845508ae2ada062ca8f018a272204cca31013226cc50b40cd819a014207ec28900a103ae00d8b7481cf06cc2b98bfe81a700e43c240d1821612e425a8c6f11a9026604d8099134d03361a18bef13ae08b455f40c786ee0842060c25501fa0142059ca8b00d707fc028406580ee01ac0df826f01660192035c06502d203ac0d7817302ea06fc0a4854318e60822032c07700ca06fc0f0406583d604fc0358065034606e42a48543033e30ec0ea406b83d605cc060819f0a7e15242a381d304ae076c0a0806a818303040e9853b0a6a30ec12b40c180c20d5c06340b381d6041a035c13f04ae02cc0a481a900ca1334075851500d60f7a059c1eb037205cc066857e80d714fc2b2823e80cf0b2c13c405180ce014446b406781b2054a028c15301ae02cc49683fd125201440e581dd00ce123c03580c10b6e248a060c0c1125501ae172815280cf0304028806b0662019c33180b70ef903060e381530a66014419a81dd060224a41768a93091e06b429581c5085e034a028c051108101ae068806b07fa24a402881530182212417c81cd0b6e210a060c2590eee09640ee8067091d01ae12c81dd01a2123c0f2806b0ef606d42cd8c7080d709640ee848f03ca03040a98373038e0a940e280e7154e10bc03580d38eb6034c3e8406b87fa24a412c81ad056e01ac3bc41e586e603041fe892900a2054c42282a5038a039c41482b7108506d60e38c410ff9034617681528183030412c80d10efa01443aa83fd1252072c0a981dd0b6e1de417280bd091d0346028825901821d540e5877507fa24a40e38747187a06b40f640c19242014406840bd83ca175428480e104ca175c5a58b31062a2cda028c15306e610ac028813f017a096421d837302a60774060877d038a0d943ad82ed12520be424782b70ef103060a983730856014409f80c104b210ec0a9837300a207141b2887b125206d417c89228877248432d877680a31fec0a98373038e10ac21d809503ba0734221848f038633fc2ea8b31063222d421f8929088a01444954445926a14e443e444382a633fc17281530a3e24a42eb8b3908862ee44914443838e24aa1b9c92d016710ec05981cf16521fea059c1c310f6073c0a980b30a72110a059c3730876073c19985af1092111445a859312ee02cc3d4444582a619cc221c301125110ee12c877687fb0c040a9437384b221742eb8b4b0eee071c57487fa84b3035c0a941ed838a1d6a0b8c301038204f600d80da81a3323c42040c1925602f649385dd0ff5014606b81dd027e123c005c331039a142459b837303ca32046228ba30baa175c1fe8b3101c22d2c06880cb018202f40288029001607b424a852500ce04f412c85ad0b6a11f40b8855c887311cc0cf43f581aa04b212bc1d507ea095a0c4c509031110de0a3843581aa02c2219c1910162109c03b84330c8219345da8020886715fc08340f18cae03c2185c33303b62cc43268c2300fe066464b815a842b0c6410a40578616015a218c13b020e03ac09140e981d203640b540e981d2124a032c06505e9109e18780af084702540c74063812a018a20fc077020d10660618290861f081c05741578146055a103c01b0161018e031830f040d105e040811280bb017428840e5867a0392206c2650209102e17e827a880b122c2774347932225fc467410b82160d1a200c3df04dd05ee0fd840902f50ffe27c84610a950fd60d7832487db2ac42298ab2862f03ac18b43df84ae102444543d583aa078462e81ba861f0184034830e86872b04564822913b50596285850902c90a3612e82d7057a10cc13f427b84ba0af4316828c844f113c0f7c54f0686332202bc43517be2cb402b81ef0ca103f61ea80fd04f6089a121c2e3048630821eac0fd07aa08cc11289f487ab27a41168ade879f18645d28114878f0d0c0498b1a877707340eb817c875701442af431586620eea177cab919be2ad211eccf30b4507c6104801b047905260fd80eb04b5034e0eb8081029231c2002c0d317fa0012069c1c301a60e9c5fe81fb00360c9463481e51746311418a85d709060fec1538b4b0196061402d8cb481a706c41d584d905de07c41988b971662034c03f8276875706c45fe864503a5059e2b08166874f2dd40828087035a041a1c0c01b0aa5072662e8069051a0b440e48bc486ef0e3c1ca847886df2ffc2c58c1286d70b5c0d4827e8117154c19d808a86c307c40dc81df08d207621afc2dd034a06ea1acc1e1036207ea1a9c2190082173214ec29306320b5a038c07108420a9c13e415f84660a72002c00502bd0d0e0028cc485670014159401b800a006a0b5c00502d50d0600287a6853b001414e4147800a051a19fc00518c10cf6002881a867700145ee4339800a31aa196c0050d35) (ReplayFast.packedGroup 6 0xf6407e819f07ba06ba0e8cc25033d06be1a7818a81fb0a141c8838f071606bc0e880fd04fa0b2402d81df04f2319207ec3dd01fa0c840efc0d703a30f7407e82310efe0f741188285071e0e2c13e81d10ed6016c18941d187ba08c414541af87ba08c418783dd0462035c1c5838d0f1a0d3c18f404d835e278c56a822903ca2b3c0268ad683672bbc5018051162906c60d981b1045e08b44ee41b39582276c0288ad08363275c0f28ac2835f278c563822f15a906ae52b822f14a5068e0ff8a548317062c0f6822913e1062e4fd822f15cd017e02f8afd13fe07fc5754183941e2c2c0ff8af680bf017c571822913d9017e117805e809301241aa417795a627841148acc82cf11841f740c9837a002c2a640b997fa089a042c3ef06822ad2038c2f30209014e00580850041002e0c38c93010e002c05480b10036014c05581c300e102ae0e68105015600a409140ab830631a419540539926021c05480b1003606cc0888bfd0386014c0558087015202c400d81b30222070c00581e70bae048c5a58c0d064102ae0e680048153324c04a83a70016021c0f385d7169630bc1904071815e02a4083400b81b6021c649801b001606cc08881c317fa014c1538123006202ba029c19f0aa607640d88a928017006c0438187015601c40cf8053015e002c0884071882601c4332839d06d20662055cc93020a048c04381cd0036324c0c38113005304e45c385d7015e02a42848b4b167216b406480cb0a262ee401480ab017212140b3400b8bba002c0e1829882bf073434c829080a70bcc029413388520cf455c40f58b2604ea075ca9d154a039e0ff89d481c7280c0ff8b008063073467f8c450bae0fec5a580cb00b6051413e8031004502a6206808680c70c0c05481c101520aa40df82ab01620a845ba806300f2038c51682fb02d5038e15482ab16ea038c1cd84310045038e07183e3022e0aac15480b10542113c03c8063144e039c232846b145628a41cf837b046a189c1268247074a26945108a230bca2862073c0e305560a8403c82a90162018c51740e58a9228ba071c1bf01530aac15480da811f0ccc328859b0a422dbc6114055812a2dd405481eb00aa2fa457481090b1a023c17a40a995d21634598864703a20aec5f4831902120b0204dc26f03fa191c104408393de07b44fc407595da2bfc0ff8a0080bf27dc0f689fe80bb01040d1404b81060972024c347052a12d4468403b9362029c058402788fe170407584ac8047012453580230076091c12689bf14ce29941d1803706fe009c02e82ff0606012c2b883a50bc6189c101823504be113c02f829b003606fc072405f86fe0e8c1d2862703f208d201dc623007501764df804900ea29aa01dc02300920bc418182fb137e29a45358a63026e04ac0dc84e909d629d45398a710772178431a843880470124535802314d207944df4023869a0124535802314ce08ac4df402380ba2994011826b04e20b7c02080490266047452f8a6b148e292c531803b031629c40ef8b910486066a02ec04914d601444df4023937e292c0248a6b045601440f2803514ce29945348c1b148e29c401180a906fa017420d80e306ea083410582ed05e60b8c50d8a6d001a0d6c53985cf04820e84272847b14de28d419483f3075501760248a6b05f20bf41748041023a04cc0dc84e5053d01264df804914d2039c533825303fe2994127805f04e6052c5368a47149602a4531809b0046286c01b805d01ea140c0af80eb16ea0d9c15385a682bf140c216801b03820e9a07aca63148e29c40c2817704de0184058801b054e0f7a02eca63057e0b3c538818502ee09d405c826f00ba160202fc0e714ce0124534825303fe29945238a4b0152298c04d8023049e286c01b858718360afc16682cb01ea29c40bb827504d202e402f85848137083c024ca75069e039c533822902be0f9404d825114ca009c01b819f14ea012414780770356085c2f585e3040608041c18385057e29b428b8a70835729d41d683a914e629bc29181e90aa1012653a80e714ce08a40af811704a229940138037009217a4058856f14de006c2d481af14e60eb410b415f8c46026c53a850514c604c40f480b4826303ac5ba80d50aa5026e0738a6704520944532844f07c6026c51a8131184e17b42fb81ab04c229b42338a7482630ea41d78a6f0c3e297a04dc44f045200dc04d815f046629b42fa845d0b5229bc1d4821681cf092c07389bf043a0a8c534822f026229941c7804d05d60bdc0f982b7801a084214fc61914e508761258131053e0fba098c24b0261083e1a68a6881cf087451a82a314d20a7c525824b137e083c117809b04be29945ca804d148e113c08b80e6843b0ed4125821c841f01fc53489bf045e026c53280b1041e00bc05342a3853e0a8c2368a748547092c1f781318af604c214fc50514e90a6e00d855314e90a5e5038b1104522c0a14ac4b9068d0a2e06c80b085132dd408341a5847206940f0428781aa021a0f8c1f10a2a09e6204812283e3192c2ef8b87010d02f6102829903e202f40fd4259840a08e4145829884af081459b829884470b3c06041b183620d642ee832483b307840ea85dd03b105e619c822303b105860b08c5d02f108de15d82c103a208dc18342558276021c0d28190847b0eec0dd828705ba060c14b82378662))) (q (q (ReplayFast.packedGroup 6 0x7604982b31479006e01d802700360bcc174801d01aa007401682b48077009c1a8801a804f009c06b82f30036009c003803b00870fbc01580428077006c0138007033e0bcc01d81cb020900ee00d8027000e0bcc5c483c718160212013c2e9004e0bcc1768b7501b607040b58abc80370bb417482f30076018c06d801b012a009c1698187009a06640c282e300cb0b8401b404d809a05ac08b8a4914ba0dbc508404d816a0132031c03b01b210da01dc2ed05d20bcc01d801d81b6006c1c0801d0a9900ee03182ed05d201940ca857b01820844017803a80cb018c1748065032a15ec06082e1026d0196176806305d2009c17981950af60304170839501fa187c5f184470a8e03545ba80b102d603140328a7080c70ba4176802705e605142f8806b07de018c2a38073019205ac02f807f8c322e72035c2f3028a17c417482ed004e00ac0218bfd00d6018a021c06100860f9a039cd01005e018c01dc0d5001e00ea035c0d90a8e03545ba816b0305018e09e854c80c30fbc01583f0804f0bb401382f300c2006c5f180d50a9901865ba82e905e6063c216402785da2e24179817300360354013819f01720212013c2e905e60bb40b9801b000e009c0cc4037831600da013c0270ab20e4c23c4055839a047a01ec3cd00560fba016c0d9005a008400380b1050a06fc0918055013e105c03f8b75020e064c0ed81c1015e018c06580f10b1a2d2c0828b3101ca32ec53f803d06160674047846303220634085405580c202c2016c00700aa10ac058828501b606fc215827700fe00b202ac34d000e335400382850162105c016c57d0245001e156801b054e02bc1908c5d000e0ab4091401f82f2006c09181c90641001e051801f04ee0ab400f802d00c60a9c052806b02962d740df80550af6001c03982fd00160c840bc8427077604c40d7808680e7304400681c301fd01ae0518055000e117c235841d082a007c0ad8371021d01560ab82ad02260ab40df8055010d01a6174802c80ab015415681bf00a60ab4631819080ab001c156813a803f070c15681bf0232021a003c2a700c60ab4003845f08ca118c0528c95037e0154035813500d2007a035c2e9055a001c052845f192a06fc096401f80360ef42bd81a9003e252c226835d094e070c035401f97fa070c0ba8426800f007c156800700df0bf40164007803e06fc156800700d3006c17e811904f5007e0df801f055a006c03180690a9a03ac15380f300c62d74306892f026d01ae0b581e680d30ab40df81c300ab00b4027c2e90259007e15680630af6013c09a824502ba007c089404f80c615ec63d4045865e073c5958bd2805b013c0168063003a02c4213850f0a7e2dd4181816b085a060c556844108ea0fec655809d13a500b60bd8305003a2dd429b84270a1e05ec16c80b1009e06fc04d8c930d3e018402a80e5022e011401681b7021e1a02027c42702f600745ba850f05b202c405480690c8e013a034c2bd04c60b1c160404f851200760bd84270a1e07cc00c82a700c6007429b806b03a20e640de800b009e021c03780a500e6272c510822b15320f840d2806906bd01ce03180e680df14dc552404f80320a9c03181d10732013a035c219174a3464191404f80e602cc190401d82f607e400cc1d102f60074035801900de11040ac815b08e6013c1f18304803314dc0da847508f210f400c406f82f6109c0e881bd00d601bc043811b1696165c2eb864b020a29dc5dc82c0823705ec035801d0196016c053830507c632c40aa80fc80df0eec0bc816680d701ac0e8401d83a20074035c1bd001500760e880d500de06d40ff81b7003a0c0c679806a803b14dc00e843d069101ae0bd8087039a08f411b806b04aa2a2a037c06f02f6109c1fd81fc80df05ec0bc830502f6109c03783fb07c632c411080c10426029c03f811b0a2a166462441ff8a6e0f8423b83f70cee19a20fec11b039a174a08dc2bd052609fc08d82d683a303540bd800b02220b5c15e829319c609720b3c1d102cd07e6031830483e706fc0bd81e9838604b20efc1dd001505ee0bd842683a301cc678810482f701cc0bd80870016073403883f9032105ee0de850f02f60bcc19b8563085a05ac06a81838162024420b8a3e82f7002c179817582ea0a340bd8265056105ee132857505a905d619d825d04b6098c0e68cf082cf0af413f82d7052612e4202414582ce00ac315413193ae2afc1158ac282172a344e4822b152103f6239810b033d00ae07e838f07ba00ac0f4857b01c7074454b403781c62bba015c1df07220e3c1c583d907ba0f6c1bc811703d215ec1a680b1055e006c12f8145030607cc09882bf0056277c56581ff158900ae0ba802b006d05d653e89c103fe29ea098c13102d500de57089eb006e03720a2c1df069a02c41c5839107ba0f6415782c9071e0e340ba8a9b00360e441c7817b0412008c0a280a5144105ee1ed83d902f6067c1c8838d081212340c2826e82f705ec192417583be0d34058838b07220f741ec82af0592006c0f4857b071a05d40c2840082eb008c0fc8175139207fc54641f9954607fc4e941f387160e345848aab03fe283206ec025070e03720f3c1e7142107a61ec835b07b60f742c441e795f207fc58641df87b20f7412441d1939e07fc54f41af8ba6099c5e240fd87b203f41ad81d1071e) (ReplayFast.packedGroup 6 0x30ac12f813f0265004e0028003003a02c41c0800702860edc27a8ab90536275400981251525000e001801d01620354005801b000a017200dc003003a02c406a8011000e0edc00281090606006c02083eb071e03aa001c01d01620354003801f025e007401180030052045c0138005033e081c01889d51526293401a8025008e037401d8571157a16940198ab90cfe0b6c29384f7078100ce201840901d900c6002801d016214141c04029800e007c01583b7000a0bcc17883e6803f009c002801f05e60bc41f7401f803e00c40148204806300140cf80310bba0692018c1cd000a067c1618258804f00740028207002e0bcc17481c30115005e00e81e901610046002801d040e002c2a74007800e0064002819f003a081c005854f171602e4005842703a628ec00b4007800a00640088003004e0cdc0038033007a0b9c002801d01620e04103808c800f001400c8007033e109c0f8817d0bba0caa013c0110032009c0188033800a0074058801900220e045e68b8b0275004600c8007003a02c4179812d002200ec0e1803280770074103841905a100ce00e801105e600140cf802904ae0cac102832d019e02da008c01d01620bcc0968005033e004401481c3065608141968299066202da008c01d040e02c40af814e800f00640018021000e070c0088031803e00a412c81fb040a069c11c4011803a02c40e1800500320e040cf8207066e004401e8685072232a40ec4007800a006400e80b100420e040018027002200ac1c88ca9000d009e00e80b10222009a010c019003a081c05882f3003e00a40108111081500a6002819f0c121904598829d000a17740cf40218386048a00fc01d040e02c40a782d105220cc40618054802f00140cf801d03ee078c02b81d28027007410381d5000a067c0588407081206ec16481e0800f06e4002801d01620e0410381d503d602d41f48cca800b00c400b81c30066001400c80130042000c00f801d0162001c014803b024213f40cb403b85060f0c060863d001a3042014c033004600a4093812513a200640108003000a13f40cc4033803e04ea014c0231526272400e80b1000e2a3c227802915220794094804c80530064010801d006500860378004802f00741fa80b08027007405880d5004200740588005000e005c0368003002611e427d81988027001c2d080128043001400e80b1000e005c0368427005210bc0188087007e008401d831c807f070c0884029803a02c40028017000e01b401480fc8067081c0fa403185e60012014c20703ea11d200bc01f000a00740588017036e03540014017802e0014014810d006216840d04031800a007405880310386133c0884031800a2f6421383fb0a2a19045d78160805300a422e815880530014018802902b100c62628196805310bc0028bd9084e0fec00f8363072e047418e81d2803f001400e804b0161006600e8434800b001400bc01d050e02c2002c1dd00e6109c00280170016058c13281c3047d005e00281c303ba00740588007009e000a002c019022e007405881dd000a002c00b801e803300a403981dd0032000c5fe81d28033007405880290882001c00c8017040e01a41ea8111006600fc17d8030807f0b3c5c64033803a02c401f8033014209da01fc01d0162001c00c844102fe01ec05380ad0c6500c6310862f01f9005e014801d0162001c002801900620ba400e80b100ce07740058017022100c600e80b1000e109c08b80310245005e1b0801d0162001c00c82fb011200fc00b849d0446119c623834a802f00740588007003201645c68bc7015a005a033c1dd0016110400e80b1000e0c44616847702220d841d984df08fe08ec0c240058052077400e8207000615340e68005152500a60ee806b0226109c0338029039a00ec2e9402980ce007405880070032077c15f81cd03ba081c0148071034e02aa033c01d0162001c00c8077084e077c15f81cd00ce0ba4014c1dd003a02f401481a7020900a60ee801d040e00a416a4067839a0bec2ff85d309060fec174806705020ae454789c906a608a45464077803a02c4003804f80320774027407383ba146c035c053000700740588003000e021c67f85d50bae2cc45a5807d01f1018e55789d503ca08a455a8d191549012e179804a80070074103819f044e109c043833f03220534208819f003a081c0b285dd023e33fc05f80bb0baa175c59880e11696000c07c405d803a081c0f7404b800e0f845f4804b17ad004e1eb83d3068a0d8c5c18012809b08cc2b9800080970bf4181805c8077048c2078320803b109c66c812300ee041c00e8ccd0209007601d8cd9003a012c0c8812317b200841858c988097012c574858d166205c404a82148077025404884171482007401d8427012a024420b8b710a7e044c2088191009631d40c48a3880770254048841700ee00745b884230076152429f811302ca10440eb8c750b36167c2dd85b1020e012c09c8b6d147205444a3816f02da0b1451f8163020606040e9867b0269012e66c8122807702540488417148100b60f689b8804f012c149401d96e2051c0138543005a14d40df841f02d2067c00e8123020a00842c9831701e900760898b71028e009c29a819f012a05340408091003900b60138b71028e14d42a1809508660412013cb71037e067c0578c3b0245)) (q (ReplayFast.packedGroup 5 0x2400b805b000e00642ca82e1061a11bc0c2862501d2007614b801d045608944ff401d93ee079457e4019802e030401e81b10082087c31283bf08de00440cd83fb031a31944694007804a009c0028d07000d002600b81c700f229fc34581c509060c3418d8c010436030401680df019a0d2c23f804b0332063446184a910d1000601280270042008c001801b000a0064000801d177600ac004401d803a0302000c00100a90026010804d004a010424784e30336004400484b501f6196c01c401d8b0e011a00cc01d000a008c010802500321a2c0178d1917760c22017c005000600bc0108aa5162e08a4508402f8042009c0018005008e00dc680800f005e0b840c280250036123c271875f0926026427380450075007e0108025009e34645dd80108033007400f801909c6009401383671736008410c842d0906008c00d8005091e070c0cc805d00c72c3c58c82291425017627180d101a5007e0108027004a007400c84e30382071400f8c0104322e6c0808199006e138c6008b9b04320c34224800f00ba05dc04c80d280bb1124007830d1362138c2e581a70281007600c8021004a00740314059845e08b4505402d805a29440d189ba805b00b4114822f149d002e0058b13141208a45824051800a011a01ec03d035601440f28a5080ab346401b402d805a26da023c059008e01541148a0a80b32c54580822b1405015e1e2800b064e0156112804680a7038c02981ed045e2732029c9cb04522a52027c025004e00a6014821b06b60ada026c02709fd002e00589f903ca2bfa025c075010608bc1148ae4808f2c1c0f289fa807f0ec4009400989ba0024008403d937626dc11689bc807725b447c81ad112100060a48000806b171c0004033879e0002018c115000100ae212800080533094000402785f20002012c2ed0001008e06b800080430bfc000401f8a8a000200ec53d0001006e06c800080330a94000401786020002008c011002e28041168a08802f01441178b1280232bc44f781e515d9002e112822b1401001e3078036800b0d3c0004003869a000600e80b101aa000c002819f003a081c0038001064a09fc2ee81fa8003001400e80b1070200040cf820702662ad41e581cb03b20bec0a9808d15260bbc07b84eb05b6129c55e4007804e014c0434003800200140cf801d040e008400c801100160bcc00b80031816089a001c001000a067c00e820703b22a4c55a812b13a900060028003000e0edc000801387de00ac1f34001803a02c406a80070026045c0028003003a02c41c08143076e0a6c4ea8025000215c42f185a5003603bc54e401b800a007410383890406) (q (ReplayFast.packedGroup 3 0x63401481b0801f1d9c11888ce801b002400d80250046123c00180050042015a004c003004600140108001002e009c0128043000e00240698049046200dc6808d07001e025a004c061007e00c2003c3b50025000601080030046001c00080170f15001e0048027000e025400289b100a6003c06340098002005c012804f000a002403f8033036200f426e8011031a22f2004c0251a31001e0128023000a001c00a8a7f084200240278035174a346413640098046001c53f800d004a009c00080050036123c0048017003a006407480650309007600b81c30859006602f8d010039001e01280270002008c002801b091e) (ReplayFast.packedGroup 2 0xc00284b1003e00840018001002e00140308050800b000c00280210002005c01380250012002c00380628017000c0088029001500260128021004e00340148001004a009c01080050046000c004800d036601040cd8017005200f40d88013001e13a402c8af28027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17686 : (runProg 6 (evenMask 217) (s17686,get4 s17686 0) p17686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h46 h64 h76 h79 h80 h88 h94 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s17686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5471,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1734,(R Z6861 u68 68),Z1734,Z1734⟩,Z2738,Z3716⟩,⟨⟨(R u15 Z308 15),Z5620,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1975,(R (R Z7570 u24 24) u88 88),Z1975,Z1975⟩,(R (R Z2942 u89 89) u125 125),Z4288⟩,⟨⟨Z934,Z5736,Z934,Z934⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7775 u64 64),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u108 Z3090 108),Z4596⟩,⟨⟨(R Z1333 u30 30),Z5859,(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u49 Z2527 49),Z3412,Z4871⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1817 u103 103),(R (R Z6972 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2776,Z3771⟩,⟨⟨(R u80 Z381 80),Z5651,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z2068,(R (R Z7654 u24 24) u88 88),Z2068,Z2068⟩,Z2984,Z4358⟩,⟨⟨Z998,(R (R Z5753 u39 39) u103 103),Z998,Z998⟩,⟨(R u109 Z2360 109),(R Z7852 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3237,(R (R Z4644 u39 39) u103 103)⟩,⟨⟨Z1415,(R Z6599 u64 64),Z1415,Z1415⟩,(R u49 Z2577 49),Z3465,Z5358⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5543 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1845,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1845,Z1845⟩,Z2822,Z3873⟩,⟨⟨(R u15 Z530 15),Z5688,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z2156,(R Z7689 u92 92),Z2156,Z2156⟩,Z3021,Z4467⟩,⟨⟨Z1101,Z5797,Z1101,Z1101⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3301,Z4722⟩,⟨⟨(R u94 (R u93 Z1530 93) 94),(R Z6801 u68 68),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2616 113),Z3570,Z5413⟩⟩,⟨⟨⟨(R u14 Z261 14),Z5587,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1936,Z7496,Z1936,Z1936⟩,Z2871,Z3998⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5718,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u108 Z2220 108),Z7736,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3050,Z4526⟩,⟨⟨(R u29 Z1255 29),(R (R Z5828 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2509 113),Z3326,Z4836⟩,⟨⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R Z6837 u68 68) u92 92),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,Z2672,Z3620,Z5448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5481 u39 39) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1756,(R Z6872 u68 68),Z1756,Z1756⟩,Z2749,Z3735⟩,⟨⟨Z329,(R (R Z5627 u39 39) u103 103),Z329,Z329⟩,⟨Z2042,(R Z7583 u92 92),Z2042,Z2042⟩,Z2952,Z4306⟩,⟨⟨Z967,Z5740,Z967,Z967⟩,⟨(R u45 Z2303 45),Z7788,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4621 u39 39) u103 103)⟩,⟨⟨Z1362,Z5866,Z1362,Z1362⟩,(R u49 Z2532 49),Z3424,(R (R Z4879 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5511,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1822,(R (R Z6977 u24 24) u88 88),Z1822,Z1822⟩,Z2784,Z3801⟩,⟨⟨(R u1 Z408 1),Z5656,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z2073,(R (R Z7662 u24 24) u88 88),Z2073,Z2073⟩,Z2994,Z4396⟩,⟨⟨Z1005,(R (R Z5765 u39 39) u103 103),Z1005,Z1005⟩,(R u45 Z2383 45),(R (R Z3260 u95 95) u125 125),Z4656⟩,⟨⟨Z1422,(R Z6721 u68 68),Z1422,Z1422⟩,(R u49 Z2587 49),Z3498,Z5380⟩⟩,⟨⟨⟨Z164,Z5549,Z164,Z164⟩,⟨Z1850,(R (R Z7291 u64 64) u74 74),Z1850,Z1850⟩,(R Z2837 u103 103),Z3878⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z5699,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R Z2161 u46 46),(R Z7697 u92 92),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3031,Z4487⟩,⟨⟨(R (R Z1119 u24 24) u30 30),Z5808,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R u108 Z2472 108),Z3308,Z4804⟩,⟨⟨(R u29 Z1554 29),(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2645,Z3589,Z5417⟩⟩,⟨⟨⟨(R u14 Z267 14),Z5595,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1945 u46 46),(R (R Z7504 u24 24) u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2878,(R (R Z4020 u39 39) u103 103)⟩,⟨⟨Z883,Z5723,Z883,Z883⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7742,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3061,Z4536⟩,⟨⟨Z1307,(R (R Z5832 u39 39) u103 103),Z1307,Z1307⟩,(R u113 Z2513 113),Z3335,Z4848⟩,⟨⟨(R u94 (R u80 Z1648 80) 94),(R Z6842 u68 68),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,Z2676,Z3642,(R (R Z5456 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5487 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1762,(R (R Z6882 u64 64) u68 68),Z1762,Z1762⟩,Z2762,Z3758⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5631 u39 39) u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z2047,(R (R (R Z7637 u24 24) u88 88) u92 92),Z2047,Z2047⟩,Z2962,Z4325⟩,⟨⟨Z985,Z5745,Z985,Z985⟩,⟨(R u109 Z2314 109),Z7805,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4628 u39 39) u103 103)⟩,⟨⟨Z1382,Z5870,Z1382,Z1382⟩,(R u113 Z2552 113),Z3454,Z4887⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1830,(R Z6984 u92 92),Z1830,Z1830⟩,Z2791,Z3843⟩,⟨⟨(R u14 Z466 14),Z5661,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z2078 u103 103),(R (R Z7673 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2999,Z4427⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z5780,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,(R u45 (R u15 Z2395 15) 45),Z3292,Z4672⟩,⟨⟨Z1431,(R (R (R Z6736 u24 24) u68 68) u88 88),Z1431,Z1431⟩,(R u113 Z2602 113),Z3540,(R (R Z5395 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5561 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u108 Z1858 108),(R Z7354 u75 75),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2841,Z3882⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5704,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z2187 u74 74),(R Z7706 u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3037,Z4502⟩,⟨⟨(R Z1169 u24 24),(R (R Z5819 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u80 Z2481 80),Z3315,Z4810⟩,⟨⟨(R u29 Z1564 29),(R (R (R Z6823 u24 24) u68 68) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2651,Z3596,Z5433⟩⟩,⟨⟨⟨Z289,Z5603,Z289,Z289⟩,⟨Z1961,(R (R Z7509 u24 24) u88 88),Z1961,Z1961⟩,(R Z2888 u88 88),Z4254⟩,⟨⟨Z920,(R (R Z5727 u39 39) u103 103),Z920,Z920⟩,⟨(R u108 (R u76 Z2277 76) 108),Z7757,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R (R Z3077 u44 44) u64 64),Z4543⟩,⟨⟨Z1317,Z5844,Z1317,Z1317⟩,(R u113 Z2517 113),Z3352,Z4856⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6847 u64 64) u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2680,Z3665,Z5460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1812 u103 103),(R (R (R Z6905 u24 24) u74 74) u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2771,Z3762⟩,⟨⟨Z357,Z5645,Z357,Z357⟩,⟨(R Z2054 u39 39),(R (R Z7646 u24 24) u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z2976,Z4344⟩,⟨⟨Z991,Z5749,Z991,Z991⟩,⟨(R u109 Z2322 109),(R Z7817 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3205 u125 125),(R (R Z4636 u39 39) u103 103)⟩,⟨⟨(R (R (R (R Z1409 u75 75) u89 89) u92 92) u95 95),(R Z6495 u92 92),(R (R (R (R Z1409 u75 75) u89 89) u92 92) u95 95),(R (R (R (R Z1409 u75 75) u89 89) u92 92) u95 95)⟩,(R u113 Z2556 113),Z3460,Z5335⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5537,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1839 u44 44),(R (R (R Z7107 u24 24) u88 88) u92 92),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2815,Z3860⟩,⟨⟨(R Z483 u12 12),Z5679,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u109 Z2110 109),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3009,Z4447⟩,⟨⟨(R u29 Z1044 29),Z5788,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2435,Z3296,Z4696⟩,⟨⟨(R u29 Z1476 29),(R (R Z6770 u68 68) u75 75),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2612 113),Z3563,Z5408⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5577,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R Z1894 u39 39),(R (R Z7376 u64 64) u75 75),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R (R Z2865 u24 24) u64 64),(R (R Z3942 u39 39) u103 103)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5712,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z2210 u44 44),(R (R Z7731 u64 64) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3044,(R (R Z4521 u39 39) u103 103)⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z5824 u39 39) u103 103),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R u49 Z2505 49),Z3320,Z4827⟩,⟨⟨(R u29 Z1568 29),(R (R Z6830 u68 68) u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2667,Z3616,Z5439⟩⟩,⟨⟨⟨(R Z297 u78 78),Z5607,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1971,(R (R Z7521 u64 64) u92 92),Z1971,Z1971⟩,(R Z2892 u88 88),Z4263⟩,⟨⟨Z930,(R (R Z5731 u39 39) u103 103),Z930,Z930⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7767 u64 64),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3083,Z4551⟩,⟨⟨Z1327,Z5854,Z1327,Z1327⟩,Z2522,Z3372,Z4861⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R Z6854 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2731 u85 85) u125 125),Z3708,Z5464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5476,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1735,(R (R Z6862 u64 64) u68 68),Z1735,Z1735⟩,Z2745,Z3719⟩,⟨⟨(R u15 Z314 15),Z5622,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1976,(R (R Z7572 u24 24) u88 88),Z1976,Z1976⟩,Z2946,Z4293⟩,⟨⟨Z936,Z5737,Z936,Z936⟩,⟨(R u108 (R u76 Z2288 76) 108),Z7784,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R u108 Z3092 108),Z4602⟩,⟨⟨(R u94 Z1351 94),Z5863,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u49 Z2528 49),Z3413,(R (R Z4876 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5503,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1818,(R (R Z6973 u24 24) u88 88),Z1818,Z1818⟩,Z2777,Z3773⟩,⟨⟨(R u80 Z388 80),Z5652,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z2069,(R (R Z7657 u24 24) u88 88),Z2069,Z2069⟩,Z2989,Z4362⟩,⟨⟨Z999,(R (R Z5761 u39 39) u103 103),Z999,Z999⟩,(R u109 Z2361 109),Z3242,(R (R Z4647 u39 39) u103 103)⟩,⟨⟨Z1417,(R Z6711 u64 64),Z1417,Z1417⟩,(R u49 Z2578 49),Z3467,(R (R Z5365 u39 39) u103 103)⟩⟩,⟨⟨⟨Z151,Z5544,Z151,Z151⟩,⟨(R u108 Z1846 108),(R Z7120 u92 92),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2828,Z3874⟩,⟨⟨(R u15 Z531 15),Z5690,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7691 u92 92),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3026,Z4469⟩,⟨⟨Z1105,Z5802,Z1105,Z1105⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3303,Z4800⟩,⟨⟨(R u94 (R u93 Z1531 93) 94),(R (R (R Z6806 u24 24) u68 68) u88 88),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2617 113),Z3575,Z5414⟩⟩,⟨⟨⟨(R u14 Z262 14),Z5592,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1937,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1937,Z1937⟩,Z2872,Z4009⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5720,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u108 Z2223 108),Z7738,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3052,Z4527⟩,⟨⟨(R u29 Z1260 29),(R (R Z5829 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u113 Z2510 113),Z3327,Z4838⟩,⟨⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z6838 u64 64) u68 68) u92 92),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,Z2673,Z3633,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5482 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1759,(R (R Z6873 u64 64) u68 68),Z1759,Z1759⟩,Z2750,Z3738⟩,⟨⟨Z332,(R (R Z5628 u39 39) u103 103),Z332,Z332⟩,⟨Z2044,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2044,Z2044⟩,Z2958,Z4318⟩,⟨⟨Z979,Z5741,Z979,Z979⟩,⟨(R u45 Z2307 45),(R Z7790 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4623 u39 39) u103 103)⟩,⟨⟨Z1368,Z5867,Z1368,Z1368⟩,(R u113 Z2549 113),Z3427,(R (R Z4880 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5513 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1824,(R (R Z6978 u24 24) u88 88),Z1824,Z1824⟩,Z2785,Z3823⟩,⟨⟨(R u1 Z414 1),Z5658,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2075,(R (R Z7663 u24 24) u88 88),Z2075,Z2075⟩,Z2995,Z4422⟩,⟨⟨Z1009,(R (R Z5766 u39 39) u103 103),Z1009,Z1009⟩,(R u45 Z2385 45),(R (R Z3261 u95 95) u125 125),Z4663⟩,⟨⟨Z1424,(R Z6722 u68 68),Z1424,Z1424⟩,(R u49 Z2588 49),Z3512,Z5385⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5554,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u108 Z1852 108),(R (R (R Z7308 u24 24) u75 75) u88 88),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2838 u103 103),Z3879⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z5700,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u108 Z2164 108),(R Z7700 u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3032,Z4488⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z5809,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u108 (R u80 Z2474 80) 108),Z3311,(R (R Z4805 u39 39) u103 103)⟩,⟨⟨(R u29 Z1555 29),(R (R (R Z6819 u24 24) u68 68) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2646,Z3591,Z5420⟩⟩,⟨⟨⟨Z270,Z5596,Z270,Z270⟩,⟨Z1951,(R (R Z7506 u24 24) u88 88),Z1951,Z1951⟩,Z2880,Z4024⟩,⟨⟨Z894,Z5724,Z894,Z894⟩,⟨(R u108 Z2274 108),Z7745,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3067,Z4539⟩,⟨⟨Z1309,(R (R Z5835 u39 39) u103 103),Z1309,Z1309⟩,(R u113 Z2514 113),Z3337,(R (R Z4851 u39 39) u103 103)⟩,⟨⟨Z1659,(R Z6843 u68 68),Z1659,Z1659⟩,Z2677,Z3644,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1763,(R (R Z6883 u64 64) u68 68),Z1763,Z1763⟩,Z2763,Z3759⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z5633,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z2048,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z2048,Z2048⟩,Z2965,Z4336⟩,⟨⟨Z986,Z5746,Z986,Z986⟩,⟨(R u109 Z2315 109),Z7806,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4629 u39 39) u103 103)⟩,⟨⟨Z1383,Z5872,Z1383,Z1383⟩,(R u113 Z2553 113),Z3455,Z4902⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z5532,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1831,(R Z7015 u64 64),Z1831,Z1831⟩,Z2794,Z3852⟩,⟨⟨(R u14 Z476 14),Z5662,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z2080 u103 103),(R (R Z7674 u24 24) u88 88),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3002,Z4431⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5783,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R u45 (R u15 Z2398 15) 45),Z3293,Z4676⟩,⟨⟨(R Z1437 u12 12),(R (R Z6737 u68 68) u92 92),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u113 Z2603 113),Z3542,Z5398⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5567,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u108 Z1861 108),(R Z7356 u75 75),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2843,Z3883⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5705,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z2189,(R Z7710 u92 92),Z2189,Z2189⟩,Z3038,Z4506⟩,⟨⟨(R Z1172 u24 24),(R (R Z5820 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u49 Z2493 49),Z3316,Z4811⟩,⟨⟨(R u29 (R u15 Z1565 15) 29),(R (R (R Z6826 u24 24) u68 68) u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2659,Z3613,Z5434⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5604,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1962,(R (R Z7510 u24 24) u88 88),Z1962,Z1962⟩,(R Z2889 u88 88),Z4258⟩,⟨⟨Z922,(R (R Z5728 u39 39) u103 103),Z922,Z922⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7758 u64 64),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R (R Z3078 u44 44) u64 64),Z4545⟩,⟨⟨Z1321,Z5845,Z1321,Z1321⟩,(R u113 Z2518 113),Z3353,Z4857⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z6848 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2682 49),Z3677,Z5461⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5499,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1813 u103 103),(R (R Z6947 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2772,Z3763⟩,⟨⟨Z360,Z5646,Z360,Z360⟩,⟨(R Z2055 u39 39),(R (R Z7649 u24 24) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2978,Z4349⟩,⟨⟨Z992,Z5750,Z992,Z992⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7839 u64 64),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3211,(R (R Z4639 u39 39) u103 103)⟩,⟨⟨(R (R (R Z1410 u75 75) u89 89) u92 92),(R Z6499 u92 92),(R (R (R Z1410 u75 75) u89 89) u92 92),(R (R (R Z1410 u75 75) u89 89) u92 92)⟩,(R u113 Z2557 113),Z3462,(R (R Z5344 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5539,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1840 u44 44),(R (R Z7110 u24 24) u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2817,Z3861⟩,⟨⟨(R u15 Z524 15),(R (R Z5682 u39 39) u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u109 Z2115 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3011,Z4449⟩,⟨⟨(R u29 Z1057 29),(R (R Z5790 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3297,Z4697⟩,⟨⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R Z6771 u68 68) u75 75),(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,(R u113 Z2613 113),Z3564,Z5409⟩⟩,⟨⟨⟨Z247,Z5578,Z247,Z247⟩,⟨(R u109 Z1905 109),(R (R Z7387 u64 64) u75 75),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2866 u24 24) u64 64),Z3986⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z5714,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R Z2211 u44 44),(R (R Z7732 u64 64) u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3046,(R (R Z4523 u39 39) u103 103)⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R Z5825 u39 39) u103 103),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R u113 Z2506 113),Z3321,Z4828⟩,⟨⟨(R u29 (R u15 Z1569 15) 29),(R (R Z6831 u68 68) u92 92),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2669,Z3617,Z5440⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z5609 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1972,Z7526,Z1972,Z1972⟩,(R u49 Z2895 49),Z4274⟩,⟨⟨Z931,Z5733,Z931,Z931⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7770,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u108 Z3084 108),(R (R Z4559 u39 39) u103 103)⟩,⟨⟨(R Z1328 u30 30),Z5855,(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u49 Z2523 49),Z3385,Z4864⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6855 u64 64) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734,Z3710,(R (R Z5465 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5478,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1737,(R Z6869 u68 68),Z1737,Z1737⟩,Z2747,Z3724⟩,⟨⟨(R u15 Z317 15),(R (R Z5625 u39 39) u103 103),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z2030,(R (R Z7575 u24 24) u88 88),Z2030,Z2030⟩,Z2947,Z4294⟩,⟨⟨Z941,Z5738,Z941,Z941⟩,⟨(R u108 Z2289 108),Z7785,(R u108 Z2289 108),(R u108 Z2289 108)⟩,(R u108 Z3095 108),Z4604⟩,⟨⟨(R (R (R Z1357 u74 74) u89 89) u92 92),Z5864,(R (R (R Z1357 u74 74) u89 89) u92 92),(R (R (R Z1357 u74 74) u89 89) u92 92)⟩,(R u49 Z2530 49),Z3417,(R (R Z4877 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1819,(R (R Z6974 u24 24) u88 88),Z1819,Z1819⟩,Z2781,Z3774⟩,⟨⟨(R u80 Z394 80),Z5654,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z2070,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2070,Z2070⟩,Z2992,Z4364⟩,⟨⟨Z1003,(R (R Z5763 u39 39) u103 103),Z1003,Z1003⟩,(R u109 Z2363 109),(R Z3258 u125 125),(R (R Z4648 u39 39) u103 103)⟩,⟨⟨Z1418,(R (R (R Z6719 u24 24) u68 68) u88 88),Z1418,Z1418⟩,(R u49 Z2579 49),Z3489,Z5368⟩⟩,⟨⟨⟨Z160,Z5547,Z160,Z160⟩,⟨Z1847,(R Z7151 u64 64),Z1847,Z1847⟩,Z2831,Z3875⟩,⟨⟨(R Z536 u12 12),Z5693,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z7692 u92 92),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3029,Z4470⟩,⟨⟨Z1114,Z5806,Z1114,Z1114⟩,(R u108 (R u80 Z2468 80) 108),Z3304,Z4802⟩,⟨⟨(R u94 (R u93 Z1533 93) 94),(R Z6813 u68 68),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,Z2628,Z3581,Z5415⟩⟩,⟨⟨⟨(R u14 Z264 14),Z5593,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1940,(R (R Z7502 u24 24) u88 88),Z1940,Z1940⟩,Z2874,Z4016⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5721,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z2269 108),Z7739,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3054,Z4529⟩,⟨⟨(R u29 Z1261 29),(R (R Z5830 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u113 Z2511 113),Z3331,(R (R Z4841 u39 39) u103 103)⟩,⟨⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z6839 u68 68),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,Z2674,Z3635,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5483 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1760,(R Z6875 u68 68),Z1760,Z1760⟩,Z2752,Z3741⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z5629 u39 39) u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z2045,(R (R (R Z7634 u24 24) u88 88) u92 92),Z2045,Z2045⟩,Z2959,Z4320⟩,⟨⟨Z980,Z5742,Z980,Z980⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R Z7795 u64 64),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,(R u45 (R u29 Z3125 29) 45),(R (R Z4624 u39 39) u103 103)⟩,⟨⟨Z1370,Z5868,Z1370,Z1370⟩,(R u113 Z2550 113),Z3451,(R (R Z4881 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5516,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1825,(R (R Z6979 u24 24) u88 88),Z1825,Z1825⟩,Z2786,Z3829⟩,⟨⟨(R (R (R (R Z455 u74 74) u75 75) u77 77) u89 89),Z5659,(R (R (R (R Z455 u74 74) u75 75) u77 77) u89 89),(R (R (R (R Z455 u74 74) u75 75) u77 77) u89 89)⟩,⟨Z2076,(R (R Z7664 u24 24) u88 88),Z2076,Z2076⟩,Z2996,Z4425⟩,⟨⟨(R Z1011 u24 24),(R (R Z5767 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u45 (R u15 Z2386 15) 45),(R (R Z3263 u95 95) u125 125),Z4664⟩,⟨⟨Z1426,(R Z6725 u68 68),Z1426,Z1426⟩,(R u49 Z2589 49),Z3524,(R (R Z5392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5559 u39 39) u103 103),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u108 Z1855 108),(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2839 u103 103),Z3880⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z5701,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u108 Z2173 108),(R Z7703 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3034,Z4496⟩,⟨⟨Z1148,Z5810,Z1148,Z1148⟩,(R u108 (R u80 Z2479 80) 108),Z3313,Z4806⟩,⟨⟨(R u29 (R u15 Z1556 15) 29),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,Z2647,Z3593,Z5426⟩⟩,⟨⟨⟨Z277,(R (R Z5600 u39 39) u103 103),Z277,Z277⟩,⟨Z1954,(R (R Z7507 u24 24) u88 88),Z1954,Z1954⟩,Z2883,Z4032⟩,⟨⟨Z906,(R (R Z5725 u39 39) u103 103),Z906,Z906⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7746,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R (R Z3073 u44 44) u64 64),Z4541⟩,⟨⟨Z1310,(R (R Z5836 u39 39) u103 103),Z1310,Z1310⟩,(R u113 Z2515 113),Z3339,Z4852⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z6845 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2678,Z3645,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5494,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1773,(R (R Z6889 u24 24) u88 88),Z1773,Z1773⟩,Z2764,Z3760⟩,⟨⟨Z353,Z5643,Z353,Z353⟩,⟨Z2049,(R (R Z7643 u24 24) u88 88),Z2049,Z2049⟩,Z2968,(R (R Z4339 u39 39) u103 103)⟩,⟨⟨Z988,Z5747,Z988,Z988⟩,⟨(R u109 Z2318 109),(R Z7807 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4631 u39 39) u103 103)⟩,⟨⟨(R (R (R (R Z1407 u75 75) u89 89) u92 92) u95 95),(R (R Z6027 u64 64) u68 68),(R (R (R (R Z1407 u75 75) u89 89) u92 92) u95 95),(R (R (R (R Z1407 u75 75) u89 89) u92 92) u95 95)⟩,(R u113 Z2554 113),Z3456,Z5316⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5534 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1834,(R (R Z7083 u24 24) u88 88),Z1834,Z1834⟩,Z2796,Z3854⟩,⟨⟨(R u14 Z477 14),(R (R Z5664 u39 39) u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z2081 u103 103),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z3005,(R (R Z4440 u39 39) u103 103)⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z5784,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,(R u109 Z2411 109),Z3294,Z4691⟩,⟨⟨(R u29 Z1473 29),(R (R Z6747 u64 64) u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2604 113),Z3559,Z5402⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5572,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1867 u68 68),(R Z7362 u75 75),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2846,Z3885⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5707,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z2205,(R (R Z7711 u64 64) u92 92),Z2205,Z2205⟩,Z3042,Z4511⟩,⟨⟨Z1193,(R (R Z5821 u39 39) u103 103),Z1193,Z1193⟩,(R u49 Z2497 49),Z3317,Z4816⟩,⟨⟨(R u29 Z1566 29),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2661,Z3614,(R (R Z5435 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z5605,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1963,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1963,Z1963⟩,(R Z2890 u88 88),Z4261⟩,⟨⟨Z923,(R (R Z5729 u39 39) u103 103),Z923,Z923⟩,⟨(R u108 Z2279 108),Z7760,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3079,Z4546⟩,⟨⟨Z1322,Z5846,Z1322,Z1322⟩,(R u113 Z2519 113),Z3355,Z4859⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z6850 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2705,Z3689,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1814 u103 103),(R (R Z6959 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2773,Z3764⟩,⟨⟨Z366,Z5647,Z366,Z366⟩,⟨Z2056,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2056,Z2056⟩,Z2982,Z4350⟩,⟨⟨Z993,Z5751,Z993,Z993⟩,⟨(R u109 Z2357 109),(R Z7841 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3234 u64 64),(R (R Z4640 u39 39) u103 103)⟩,⟨⟨(R (R (R Z1412 u75 75) u89 89) u95 95),(R (R Z6531 u64 64) u92 92),(R (R (R Z1412 u75 75) u89 89) u95 95),(R (R (R Z1412 u75 75) u89 89) u95 95)⟩,(R u113 Z2558 113),Z3463,Z5347⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1842 u44 44),(R (R Z7114 u24 24) u88 88),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2818,Z3866⟩,⟨⟨(R u15 Z525 15),(R (R Z5684 u39 39) u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u109 Z2116 109),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3016,Z4452⟩,⟨⟨Z1065,(R (R Z5791 u39 39) u103 103),Z1065,Z1065⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3298,Z4700⟩,⟨⟨(R u94 (R u93 Z1527 93) 94),(R (R Z6773 u68 68) u75 75),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2614 113),Z3566,Z5410⟩⟩,⟨⟨⟨(R u14 Z255 14),Z5579,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u109 Z1906 109),(R (R Z7396 u64 64) u75 75),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2867,Z3990⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5716,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z2212 u44 44),Z7733,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3048,(R (R Z4524 u39 39) u103 103)⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R (R Z5826 u39 39) u103 103),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u113 Z2507 113),Z3323,(R (R Z4830 u39 39) u103 103)⟩,⟨⟨Z1606,(R (R Z6833 u68 68) u92 92),Z1606,Z1606⟩,Z2670,Z3618,Z5443⟩⟩,⟨⟨⟨(R Z299 u78 78),Z5613,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1973,Z7534,Z1973,Z1973⟩,(R u49 Z2913 49),(R (R Z4282 u39 39) u103 103)⟩,⟨⟨Z932,Z5734,Z932,Z932⟩,⟨(R u108 (R u76 Z2284 76) 108),Z7773,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u108 Z3086 108),(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R Z1329 u30 30),Z5856,(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u49 Z2524 49),Z3393,Z4866⟩,⟨⟨Z1712,(R Z6857 u68 68),Z1712,Z1712⟩,Z2736,Z3713,Z5469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5479,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1755,(R Z6871 u68 68),Z1755,Z1755⟩,Z2748,Z3733⟩,⟨⟨(R Z323 u39 39),(R (R Z5626 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z2041,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2041,Z2041⟩,Z2950,Z4296⟩,⟨⟨Z960,Z5739,Z960,Z960⟩,⟨(R u45 Z2302 45),(R Z7786 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3100 u92 92),Z4612⟩,⟨⟨Z1360,Z5865,Z1360,Z1360⟩,(R u49 Z2531 49),Z3418,(R (R Z4878 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1821,(R (R Z6976 u24 24) u88 88),Z1821,Z1821⟩,Z2782,Z3799⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z5655 u39 39) u103 103),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z2072,(R (R Z7661 u24 24) u88 88),Z2072,Z2072⟩,Z2993,(R (R Z4392 u39 39) u103 103)⟩,⟨⟨Z1004,(R (R Z5764 u39 39) u103 103),Z1004,Z1004⟩,(R Z2381 u78 78),(R (R Z3259 u95 95) u125 125),Z4651⟩,⟨⟨Z1420,(R (R Z6720 u68 68) u92 92),Z1420,Z1420⟩,(R u49 Z2586 49),Z3495,Z5377⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5548,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u108 Z1849 108),(R (R (R Z7203 u24 24) u74 74) u88 88),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2834 u103 103),Z3876⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5694,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7696 u64 64) u92 92),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3030,Z4471⟩,⟨⟨(R (R Z1116 u24 24) u30 30),Z5807,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R u80 Z2470 80),Z3305,Z4803⟩,⟨⟨(R u94 (R u93 Z1535 93) 94),(R (R Z6817 u64 64) u68 68),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,Z2633,Z3585,Z5416⟩⟩,⟨⟨⟨(R u14 Z265 14),Z5594,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1943,(R (R Z7503 u24 24) u88 88),Z1943,Z1943⟩,Z2877,(R (R Z4019 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5722,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z2270 108),(R Z7740 u64 64),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3056,Z4531⟩,⟨⟨Z1278,(R (R Z5831 u39 39) u103 103),Z1278,Z1278⟩,(R u113 Z2512 113),Z3333,Z4846⟩,⟨⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R Z6840 u68 68),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,Z2675,Z3639,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5486 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1761,(R (R Z6877 u64 64) u68 68),Z1761,Z1761⟩,Z2754,Z3756⟩,⟨⟨(R Z349 u103 103),(R (R Z5630 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z2046,(R (R (R Z7635 u24 24) u88 88) u92 92),Z2046,Z2046⟩,Z2961,Z4322⟩,⟨⟨Z984,Z5744,Z984,Z984⟩,⟨(R u109 Z2313 109),(R Z7796 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3158,(R (R Z4627 u39 39) u103 103)⟩,⟨⟨Z1376,Z5869,Z1376,Z1376⟩,(R u113 Z2551 113),Z3452,Z4885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1828,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1828,Z1828⟩,Z2787,Z3830⟩,⟨⟨(R u14 Z465 14),Z5660,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z2077 u103 103),(R (R (R Z7666 u24 24) u64 64) u88 88),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2998,Z4426⟩,⟨⟨Z1019,Z5779,Z1019,Z1019⟩,(R u45 Z2394 45),Z3291,Z4671⟩,⟨⟨Z1428,(R (R Z6730 u64 64) u68 68),Z1428,Z1428⟩,(R u49 Z2591 49),Z3531,(R (R Z5394 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5560 u39 39) u103 103),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1856,(R Z7353 u75 75),Z1856,Z1856⟩,Z2840,Z3881⟩,⟨⟨(R u15 Z742 15),Z5702,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u108 Z2176 108),(R (R Z7704 u64 64) u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3035,Z4498⟩,⟨⟨Z1167,(R (R Z5818 u39 39) u103 103),Z1167,Z1167⟩,(R u108 (R u80 Z2480 80) 108),Z3314,Z4808⟩,⟨⟨(R u29 Z1557 29),(R (R (R Z6821 u24 24) u68 68) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2648,Z3595,Z5431⟩⟩,⟨⟨⟨Z286,Z5601,Z286,Z286⟩,⟨Z1960,(R (R Z7508 u24 24) u88 88),Z1960,Z1960⟩,Z2887,Z4044⟩,⟨⟨Z907,(R (R Z5726 u39 39) u103 103),Z907,Z907⟩,⟨(R u108 Z2276 108),(R Z7747 u64 64),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R (R Z3075 u44 44) u64 64),Z4542⟩,⟨⟨Z1311,Z5838,Z1311,Z1311⟩,(R u113 Z2516 113),Z3351,Z4855⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R Z6846 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2679,Z3656,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1788 u39 39),(R Z6890 u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2768,Z3761⟩,⟨⟨Z354,Z5644,Z354,Z354⟩,⟨(R Z2051 u39 39),(R (R Z7644 u24 24) u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2973,(R (R Z4340 u39 39) u103 103)⟩,⟨⟨Z989,Z5748,Z989,Z989⟩,⟨(R u109 Z2319 109),(R Z7816 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3195,(R (R Z4632 u39 39) u103 103)⟩,⟨⟨(R (R (R Z1408 u89 89) u92 92) u95 95),(R Z6399 u64 64),(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R (R Z1408 u89 89) u92 92) u95 95)⟩,(R u113 Z2555 113),Z3458,Z5322⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5535,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1837,(R (R Z7095 u24 24) u88 88),Z1837,Z1837⟩,Z2802,Z3859⟩,⟨⟨(R u14 Z478 14),Z5675,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u45 Z2084 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3006,Z4444⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5787,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,(R u109 Z2420 109),Z3295,Z4694⟩,⟨⟨(R u29 Z1474 29),(R (R Z6769 u68 68) u75 75),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2605 113),Z3560,Z5403⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5576,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u45 Z1879 45),(R Z7371 u75 75),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2852,Z3886⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5709 u39 39) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z2209,(R (R Z7722 u64 64) u92 92),Z2209,Z2209⟩,Z3043,Z4515⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z5823 u39 39) u103 103),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u49 Z2502 49),Z3319,Z4826⟩,⟨⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6829 u68 68) u92 92),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2665,Z3615,Z5438⟩⟩,⟨⟨⟨Z296,Z5606,Z296,Z296⟩,⟨Z1969,(R Z7517 u92 92),Z1969,Z1969⟩,(R Z2891 u88 88),Z4262⟩,⟨⟨Z924,(R (R Z5730 u39 39) u103 103),Z924,Z924⟩,⟨(R u108 Z2280 108),(R Z7762 u64 64),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3080,Z4549⟩,⟨⟨Z1323,Z5853,Z1323,Z1323⟩,(R u113 Z2521 113),Z3357,(R (R Z4860 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R Z6853 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2708 113),Z3691,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1815,(R (R (R Z6971 u24 24) u88 88) u92 92),Z1815,Z1815⟩,Z2774,Z3769⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5650,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z2067,(R (R Z7652 u24 24) u88 88),Z2067,Z2067⟩,Z2983,Z4352⟩,⟨⟨Z997,Z5752,Z997,Z997⟩,⟨(R u109 Z2358 109),(R Z7842 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3235 u64 64),(R (R Z4643 u39 39) u103 103)⟩,⟨⟨Z1414,(R Z6567 u64 64),Z1414,Z1414⟩,(R u49 Z2576 49),Z3464,Z5351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5541,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1844 u44 44),(R (R Z7115 u24 24) u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2820,Z3868⟩,⟨⟨(R u15 Z529 15),(R (R Z5685 u39 39) u103 103),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z2136,(R Z7688 u92 92),Z2136,Z2136⟩,Z3018,Z4458⟩,⟨⟨Z1095,(R (R Z5793 u39 39) u103 103),Z1095,Z1095⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3299,Z4705⟩,⟨⟨(R u94 (R u93 Z1528 93) 94),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2615 113),Z3569,Z5411⟩⟩,⟨⟨⟨(R u14 Z256 14),Z5580,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1924,(R (R Z7489 u24 24) u88 88),Z1924,Z1924⟩,Z2869,Z3992⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5717 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u108 Z2217 108),Z7735,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3049,Z4525⟩,⟨⟨(R (R Z1200 u85 85) u95 95),(R (R Z5827 u39 39) u103 103),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,(R u113 Z2508 113),Z3325,Z4831⟩,⟨⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R Z6834 u68 68) u92 92),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,Z2671,Z3619,(R (R Z5446 u39 39) u103 103)⟩⟩,⟨⟨⟨Z300,(R (R Z5617 u39 39) u103 103),Z300,Z300⟩,⟨Z1974,(R (R (R Z7567 u24 24) u88 88) u92 92),Z1974,Z1974⟩,(R u113 Z2921 113),(R (R Z4284 u39 39) u103 103)⟩,⟨⟨Z933,Z5735,Z933,Z933⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7774,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3089,(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R Z1330 u30 30),Z5857,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2525 49),Z3395,(R (R Z4868 u39 39) u103 103)⟩,⟨⟨Z1723,(R Z6860 u68 68),Z1723,Z1723⟩,Z2737,Z3715,Z5470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17686 ok17686)

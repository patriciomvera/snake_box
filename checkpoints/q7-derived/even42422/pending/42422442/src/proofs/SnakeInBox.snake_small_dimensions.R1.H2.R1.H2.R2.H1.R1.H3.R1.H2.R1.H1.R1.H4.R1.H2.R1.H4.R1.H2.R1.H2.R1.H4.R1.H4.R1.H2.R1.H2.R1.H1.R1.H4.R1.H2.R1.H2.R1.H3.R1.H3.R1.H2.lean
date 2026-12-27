import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s41047 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293443) (lf 108862657576996) (lf 548869)) (node (lf 88859811120682653817520134) (lf 864790095440904244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7822230227550390878248) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 16845684774) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 92918464454789) (lf 3547567) (lf 1153049061244076102) (lf 92918464454789)) (node (lf 129754989936804) (lf 954875284275494988) (lf 129754989936804) (lf 129754989936804)) (node (lf 7181279307) (lf 9371810776238875213870) (lf 7181279307) (lf 7181279307)) (node (lf 6912794663) (lf 140754334695542) (lf 6912794663) (lf 6912794663))) (node (node (lf 2214731785) (lf 3162487) (lf 2214731785) (lf 2214731785)) (node (lf 134702322458773) (lf 7084333429808762830864) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 9371846809433940754486) (lf 53331750395921) (lf 53331750395921)) (node (lf 909421) (lf 1062926485121400844) (lf 909421) (lf 909421))) (node (node (lf 10330428900450144256008) (lf 810737553593761820) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1548467) (lf 7084333436405832597532) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 1130517864806744072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896633) (lf 108861718052886) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1597587) (lf 3211535) (lf 8781587019075087368230) (lf 1597587)) (node (lf 31338833174565) (lf 864791188510081078) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 7896071247040891846696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 548899) (lf 1130517868833275972) (lf 548899) (lf 548899))) (node (node (lf 909820592747806859) (lf 3490125) (lf 1153056758496673872) (lf 909820592747806859)) (node (lf 855780147877691534) (lf 1008922877850550356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114897932) (lf 9298122879135705120814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257833) (lf 738665108095631368) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 7084369458605781860368) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 7896107289032050409536) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 747675606019473422) (lf 16309182643) (lf 16309182643))) (node (node (lf 120956816359564) (lf 1008892084880957468) (lf 120956816359564) (lf 120956816359564)) (node (lf 8389107741) (lf 9371756723147742019612) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 1130512367651176462) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 11140382752) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 8781587028970692018232) (lf 13221601413)) (node (lf 7046897705) (lf 900825483422752832) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 8265096200508301541416) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 1130537660177088582) (lf 1597603) (lf 1597603))) (node (node (lf 112709673787525) (lf 3473751) (lf 1153055660998295662) (lf 112709673787525)) (node (lf 1369129474180055056) (lf 1135030259721961539) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 8707854109071898132676) (lf 8265006135112823734324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 8560036922513145774088) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801187861) (lf 878297594512916496) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 7822320286348798918672) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879364) (lf 9298167925027583557696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 82473304375316) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293661) (lf 954870334661230632) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341879) (lf 7822320292945868685340) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 16845553686) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 936857579513495584) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 127556503011396) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 1135012670153392192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 9297969756748374245422) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 15972810779) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3539297) (lf 9731956871) (lf 9731956871)) (node (lf 93089501971846011145191444) (lf 8264843985735028801552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407022094) (lf 9298122882434240004148) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 909415) (lf 135249057988616) (lf 909415) (lf 909415))) (node (node (lf 14429642899) (lf 954870333050617872) (lf 14429642899) (lf 14429642899)) (node (lf 106115288703145) (lf 9298167898639304491024) (lf 106115288703145) (lf 106115288703145)) (node (lf 1761367) (lf 9371909876321398472788) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 108861583835156) (lf 16577880279) (lf 16577880279))) (node (node (lf 12148088997) (lf 918829992434565166) (lf 12148088997) (lf 12148088997)) (node (lf 141300197728441) (lf 9371909845535072895004) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510338135) (lf 130850138996768) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099197104318) (lf 1071984262045827104) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 130852890460196) (lf 1138821)) (node (lf 100616656707719) (lf 954862087988478004) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 9371756729744811786280) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 1130537658029604902) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 756683911430455428) (lf 3293509) (lf 129756331606096) (lf 756683911430455428)) (node (lf 129754989887628) (lf 1008918473160097859) (lf 129754989887628) (lf 129754989887628)) (node (lf 1053954476615417994) (lf 9298059828740921819182) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 7674476113383164837896) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9002839869819446395028) (lf 8264925050528321617936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436416017) (lf 9298077847537477845046) (lf 5436416017) (lf 5436416017)) (node (lf 7315726417) (lf 101164465455116) (lf 7315726417) (lf 7315726417))) (node (node (lf 1261038684136964104) (lf 864780749122306076) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 1564843) (lf 7895990175650529263644) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 1130531058946473992) (lf 778333) (lf 778333)) (node (lf 17248985321) (lf 127553416003606) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483101701) (lf 3391763) (lf 130853024677926) (lf 2483101701)) (node (lf 2751782921) (lf 954863187500105782) (lf 2751782921) (lf 2751782921)) (node (lf 6912811079) (lf 7527172394363048755240) (lf 6912811079) (lf 6912811079)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3440975) (lf 17181769832) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 1144030864524427348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 9372080992216517935150) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 891787497707929608) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 7896026197850478526480) (lf 135802102669479) (lf 135802102669479)) (node (lf 102158438002440724053245970) (lf 7822338327135587500096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415221) (lf 1071934784021987342) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12819030159) (lf 1135014318951071772) (lf 12819030159) (lf 12819030159)) (node (lf 16980123837) (lf 7822239228152575868956) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 81372115107860) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 936849882931986464) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 135252279214136) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 918839882200670272) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 9298122875837170237480) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 16846028880) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246853) (lf 3391835) (lf 10537246853) (lf 10537246853)) (node (lf 12148170899) (lf 1144052854756982908) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 8265042163909842763828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429645) (lf 8560117987306438590472) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516339626117) (lf 878301992559493136) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543159) (lf 7822338300747308433424) (lf 4362543159) (lf 4362543159)) (node (lf 12544308438262509764628) (lf 8265105225299742343240) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9298262528114529304756) (lf 882786895388737556) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 53330676293649) (lf 1008898681950724136) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581247) (lf 9371846795140289593372) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 138001863180320) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 13959299104) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 135253084520516) (lf 13355901063)) (node (lf 1433771) (lf 1144019866924638272) (lf 1433771) (lf 1433771)) (node (lf 128106595147913) (lf 7527091332868290822190) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 2097275) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3309923) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 6641584550441164013584) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 9372080995515052818484) (lf 6510223437) (lf 6510223437)) (node (lf 8523735143) (lf 1153052355618258952) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429905047) (lf 1008885487811190800) (lf 14429905047) (lf 14429905047)) (node (lf 864792845495992488) (lf 6641584557038233780252) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12617996332616565440534) (lf 9298167937122211463254) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17114783927) (lf 129752305074196) (lf 17114783927) (lf 17114783927))) (node (node (lf 125906229469349) (lf 1008901984982138926) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922748) (lf 6641611585233067819048) (lf 140750441922748) (lf 140750441922748)) (node (lf 8523604055) (lf 17181925408) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002305) (lf 140753326932000) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1153052357497307172) (lf 1138823)) (node (lf 127005875364007) (lf 1008905283517022260) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 7822239234749645635624) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942032) (lf 1130512370469748792) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812294115631238) (lf 3293511) (lf 17181573200) (lf 900812294115631238)) (node (lf 7449468967) (lf 1144026463994478627) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 8265060175009817395246) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 7674485120582419595272) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697043081) (lf 3391869) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772698647) (lf 7084360451406527102992) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556881) (lf 9371900852629469298742) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260479568) (lf 127552744914956) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 18143888187405) (lf 900827138327379996) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056363) (lf 6715425576528734748700) (lf 2056363) (lf 2056363)) (node (lf 778323) (lf 1130494775330652172) (lf 778323) (lf 778323)) (node (lf 140753999134952) (lf 747687700647411744) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 1153049059096592422) (lf 4630683653)) (node (lf 57727112241161) (lf 963877534855512118) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 9298059825442386935848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 140754334285892) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3375445) (lf 17181802604) (lf 86321394720907)) (node (lf 385065) (lf 1008923977362178134) (lf 385065) (lf 385065)) (node (lf 130306155323589) (lf 7822239241346715402292) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 140746615422984) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329107) (lf 139651063988259) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 7379562399781945344016) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 9371864829330008408128) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 108861181181966) (lf 16980549875) (lf 16980549875))) (node (node (lf 14899724438) (lf 810740302842593320) (lf 14899724438) (lf 14899724438)) (node (lf 1548445) (lf 9371765730346996776988) (lf 1548445) (lf 1548445)) (node (lf 1126021967398977738) (lf 1130511268542185492) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 68727329366109) (lf 140749836845088) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 8781713129760258621496) (lf 4764852231)) (node (lf 128104447402121) (lf 954870336271843392) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 9372080988917983051816) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 1130534362313244752) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 3539291) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308920467) (lf 6420169578360718196752) (lf 16308920467) (lf 16308920467)) (node (lf 5436399631) (lf 8265060178308352278580) (lf 5436399631) (lf 5436399631)) (node (lf 139104127590605) (lf 1153030365385375752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810733704834072708) (lf 878307490117713936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543145) (lf 9371864802941729341456) (lf 4362543145) (lf 4362543145)) (node (lf 121510330671253) (lf 8265096220299510841420) (lf 121510330671253) (lf 121510330671253)) (node (lf 65428660084791) (lf 1044916484389994516) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 9298077833243826683932) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 114357464334368) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 1107999865461932064) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2751602697) (lf 3359035) (lf 114362497499206) (lf 2751602697)) (node (lf 15772016811) (lf 963880284506996808) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 9297978763947629002798) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1130537662458789992) (lf 1892455) (lf 1892455))) (node (node (lf 18143082831881) (lf 3309929) (lf 18143082831881) (lf 18143082831881)) (node (lf 134702322573461) (lf 7527028265980833103888) (lf 134702322573461) (lf 134702322573461)) (node (lf 663625) (lf 7896071254737473241142) (lf 663625) (lf 663625)) (node (lf 139654017663206) (lf 666609712812425228) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3825393685) (lf 1135014318145765392) (lf 3825393685) (lf 3825393685)) (node (lf 1007677) (lf 7527028272577902870556) (lf 1007677) (lf 1007677)) (node (lf 103367511432038389123694614) (lf 16844587035) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310421719) (lf 1153051256911921172) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15369281669) (lf 1135002774548742190) (lf 15369281669) (lf 15369281669)) (node (lf 565315) (lf 7895990182247599030312) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 16845668388) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 6789149506826970382372) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 8781478932684030279718) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1135006070465912884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 9371765736944066543656) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 1130533261190987832) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3375437) (lf 8781713142954398154832) (lf 11476770955)) (node (lf 131403384971431) (lf 963886874261880899) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 8265096203806836424750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 8707529810309797806088) (lf 1908841) (lf 1908841))) (node (node (lf 114358941237388) (lf 3506557) (lf 114358941237388) (lf 114358941237388)) (node (lf 93694038668630720082395158) (lf 7896017190651223769104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912656949392) (lf 9371954895824997842998) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443662547) (lf 17181016076) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 954848888547205148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 7822230220953321111580) (lf 4362575901) (lf 4362575901)) (node (lf 679963) (lf 1130534357749841932) (lf 679963) (lf 679963)) (node (lf 140753999036600) (lf 1071946878649925664) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 108863999754296) (lf 11074084997)) (node (lf 31338833158153) (lf 1135007169977540662) (lf 31338833158153) (lf 31338833158153)) (node (lf 963880284776317062) (lf 8265060171711282511912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 16845946950) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 3490133) (lf 8781713156148537688168) (lf 112710479093899)) (node (lf 4362412049) (lf 1144031964036055126) (lf 4362412049) (lf 4362412049)) (node (lf 130306155323533) (lf 7379562419573154644020) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 8560027915313891016712) (lf 16040943787) (lf 16040943787))) (node (node (lf 3557007381) (lf 756694357259911184) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 8265006115321614434320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 129751902421006) (lf 16980549845) (lf 16980549845))) (node (node (lf 4362346525) (lf 900827139132686376) (lf 4362346525) (lf 4362346525)) (node (lf 4362592311) (lf 7896071240443822080028) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 1130537656821645332) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 1044942872669356064) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 108864805060676) (lf 9597689991)) (node (lf 128105521160329) (lf 1008911880586788928) (lf 128105521160329) (lf 128105521160329)) (node (lf 12101424440460528091144) (lf 7527082325669036064814) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6778560549) (lf 15570108443) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239499) (lf 3440993) (lf 3154239499) (lf 3154239499)) (node (lf 31339638464533) (lf 7379400270195359711248) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054918) (lf 8265096207105371308084) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1135037413930598604) (lf 127552476479496) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 954862087519248516) (lf 918813493921603600) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639157) (lf 9371900831738748370960) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 9298122895628379537484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386390102) (lf 140747420729364) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10773348927599102173218) (lf 864786796906020910) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1581121) (lf 9298113862040845713436) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 2056224) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388959) (lf 15972810784) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 130855172161606) (lf 79791760605864921497911300)) (node (lf 15906349221) (lf 1135017070347386952) (lf 15906349221) (lf 15906349221)) (node (lf 1044949476249747592) (lf 7822284274044454305838) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986864231) (lf 1130537662727225452) (lf 7986864231) (lf 7986864231))) (node (node (lf 18143082815497) (lf 3178869) (lf 18143082815497) (lf 18143082815497)) (node (lf 101716973625493) (lf 9297915697060171284496) (lf 101716973625493) (lf 101716973625493)) (node (lf 663569) (lf 7527172402059630149686) (lf 663569) (lf 663569)) (node (lf 139654017630382) (lf 828739301008474124) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2214764553) (lf 878294296783290396) (lf 2214764553) (lf 2214764553)) (node (lf 417819) (lf 9297915703657241051164) (lf 417819) (lf 417819)) (node (lf 135804653068439) (lf 1130494775062216712) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310192311) (lf 1107967979624333334) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724199943) (lf 1144021519413788718) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 6715425583125804515368) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1130504672680280102) (lf 1843297) (lf 1843297)) (node (lf 1157564759124213952) (lf 101166076067876) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 548875) (lf 3318163) (lf 114360215797796) (lf 548875)) (node (lf 100617059377319) (lf 864790088998453300) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 7896017203845363302440) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 1130531060959739942) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 110510650499205) (lf 3178821) (lf 1153051260267364422) (lf 110510650499205)) (node (lf 129753781928076) (lf 963882476215304259) (lf 129753781928076) (lf 129753781928076)) (node (lf 5167996939) (lf 7527172397661583638574) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 5239505895649074839560) (lf 16040927463) (lf 16040927463))) (node (node (lf 44532435656713) (lf 3211639) (lf 44532435656713) (lf 44532435656713)) (node (lf 6936804533563976614036) (lf 7379481334988652527632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448785) (lf 7822338321638029361206) (lf 5436448785) (lf 5436448785)) (node (lf 7449944145) (lf 140746883858444) (lf 7449944145) (lf 7449944145))) (node (node (lf 1261025489326342152) (lf 810733699330375708) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 1548459) (lf 7379481341585722294300) (lf 1548459) (lf 1548459)) (node (lf 1108003719927611542) (lf 9127026696) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001705) (lf 114359276273686) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 1153035864956862502) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 878307492667850806) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 8265006128515753967656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 13153894427) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3539277) (lf 129757942218856) (lf 1155085)) (node (lf 1071961176664260774) (lf 1135023665269669972) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 9371909855430677545006) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 747672307484590088) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7379517363785671557136) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 8265042170506912530496) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 828740400520101902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 120958896808084) (lf 1008913529384468508) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953559221) (lf 7084369465202851627036) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 16845488142) (lf 2056413) (lf 2056413)) (node (lf 1007731) (lf 1044926379994693664) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 127555697705016) (lf 11074183301)) (node (lf 7046766601) (lf 900827140743299136) (lf 7046766601) (lf 7046766601)) (node (lf 44535120453701) (lf 9298113868637915480104) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 1130538759688732742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537279629) (lf 3490135) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 1135030264486920288) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 9298023803242437673012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 1153012773199069192) (lf 8389501029) (lf 8389501029))) (node (node (lf 99516339626131) (lf 810737552788455440) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 8265042144118633463824) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544200348022960848916) (lf 9371954901322555981888) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461525) (lf 1153003977911222292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4362346513) (lf 963862690173468712) (lf 4362346513) (lf 4362346513)) (node (lf 8523341871) (lf 7896107269240841109532) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1130531059885998102) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 13288128544) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 129755526299716) (lf 11208351879)) (node (lf 1044936279962468488) (lf 1135012667535679552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 9371756733043346669614) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 16846274670) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 3162467) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337380) (lf 9297861653864642740240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879004368910) (lf 9371909858729212428340) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1040495) (lf 17180983304) (lf 1040495) (lf 1040495))) (node (node (lf 118209782145171) (lf 963849490866397200) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 9371954874934276915216) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003847) (lf 9298167936022699835476) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 114359142055956) (lf 16577880247) (lf 16577880247))) (node (node (lf 11342749829) (lf 918829986596020270) (lf 11342749829) (lf 11342749829)) (node (lf 106115624304824) (lf 9298167905236374257692) (lf 106115624304824) (lf 106115624304824)) (node (lf 794719) (lf 138004682096672) (lf 794719) (lf 794719)) (node (lf 9408965512754617893054) (lf 1099005860212703264) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 134151425392676) (lf 1204357)) (node (lf 127005875314855) (lf 954870335466537012) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 7084369471799921393704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 1130538757541249062) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900799099506311300) (lf 3342661) (lf 130855843250256) (lf 900799099506311300)) (node (lf 1433647) (lf 1008918479804039244) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9371846805035894243374) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 76974940848136) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 9297942718657935556624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223377) (lf 9371864823832450269238) (lf 6510223377) (lf 6510223377)) (node (lf 893033) (lf 107761535320076) (lf 893033) (lf 893033))) (node (node (lf 237595) (lf 864776894858919964) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 8264925057125391384604) (lf 2056383) (lf 2056383)) (node (lf 761939) (lf 1130533257969762312) (lf 761939) (lf 761939)) (node (lf 17248985273) (lf 129752439291926) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630585349) (lf 3522835) (lf 134151559610406) (lf 4630585349)) (node (lf 7046766631) (lf 954863182198366262) (lf 7046766631) (lf 7046766631)) (node (lf 6912925767) (lf 7822320299542938452008) (lf 6912925767) (lf 6912925767)) (node (lf 1876163) (lf 1130534361507938372) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 3457359) (lf 130857722298476) (lf 42333143932933)) (node (lf 8781505959233624260750) (lf 1144030862041055299) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 7084369478396991160372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 936823494652723208) (lf 1925227) (lf 1925227))) (node (node (lf 14161436819) (lf 116561319460899) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669463) (lf 8264961079325340647440) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 7896125303430559924288) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 90169483231246) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14966513807) (lf 1144003926019784732) (lf 14966513807) (lf 14966513807)) (node (lf 1548469) (lf 7896026204447548293148) (lf 1548469) (lf 1548469)) (node (lf 1728715) (lf 1130493676355878932) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 12348489760) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 17181376568) (lf 2617319431)) (node (lf 128104447402149) (lf 918841539252813888) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 9371909852132142661672) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 1130531063778312272) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3440987) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 1144052852273938499) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 9298059832039456702516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 107761266884616) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670533) (lf 864770297587589136) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655849) (lf 7896125277042280857616) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 9298167929425630068808) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 891794094777696276) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 1008913530189774888) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 7822338307344378200092) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 108856349032475) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 1062963868517138464) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 17181474884) (lf 13356032135)) (node (lf 1400971) (lf 1144021520621748288) (lf 1400971) (lf 1400971)) (node (lf 128107132035269) (lf 7822239238048180518958) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 2097403) (lf 16443547813) (lf 16443547813))) (node (node (lf 783705509597364358) (lf 3342691) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740181) (lf 6715371526736136437776) (lf 101716973740181) (lf 101716973740181)) (node (lf 663629) (lf 7379562420672666271798) (lf 663629) (lf 663629)) (node (lf 8523735087) (lf 639588115048153100) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870385950048390) (lf 1008913528579162128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 6715371533333206204444) (lf 516157) (lf 516157)) (node (lf 12618104422856248672278) (lf 9372081014206750490710) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 130851816718356) (lf 16577781975) (lf 16577781975))) (node (node (lf 125905424130181) (lf 1008901980485607470) (lf 125905424130181) (lf 125905424130181)) (node (lf 140750441922744) (lf 6715398561528040243240) (lf 140750441922744) (lf 140750441922744)) (node (lf 1040479) (lf 1130494776941264932) (lf 1040479) (lf 1040479)) (node (lf 17249067233) (lf 140753461166112) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 7674674288259443916838) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1008905279020490804) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 7896026211044618059816) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668560) (lf 1130517868027969592) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900812294115631236) (lf 3408201) (lf 8707908152260916215888) (lf 900812294115631236)) (node (lf 7449468943) (lf 1144026463994478659) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 9298077843139431333934) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 78074452492296) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724123619464) (lf 3416479) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 7379508356586416799760) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085524113) (lf 8265105215404137693238) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986913395) (lf 129751768203276) (lf 7986913395) (lf 7986913395))) (node (node (lf 85837127537679366701088780) (lf 918820090991370268) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004373065187498) (lf 7084360458003596869660) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778315) (lf 1130511268005314572) (lf 778315) (lf 778315)) (node (lf 1153056760913526968) (lf 828752495148040224) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 107764488110136) (lf 4630814725)) (node (lf 3825541157) (lf 1008906378532118582) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 9371846801737359360040) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1130517868967493702) (lf 1892547) (lf 1892547))) (node (node (lf 9731940491) (lf 3391829) (lf 135255903092846) (lf 9731940491)) (node (lf 4362461201) (lf 1135024764781297750) (lf 4362461201) (lf 4362461201)) (node (lf 114912724033677) (lf 8264961099116549947444) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 6125057697579801018376) (lf 15906726091) (lf 15906726091))) (node (node (lf 3556941843) (lf 734172510832263184) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 7527136352371890192400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 7896161332227578953792) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 114358739402766) (lf 16443662549) (lf 16443662549))) (node (node (lf 14899724430) (lf 819747502097350696) (lf 14899724430) (lf 14899724430)) (node (lf 2072765) (lf 7379562406379015110684) (lf 2072765) (lf 2072765)) (node (lf 1810525) (lf 1130517865612050452) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 891820483057057824) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 1153051259327840312) (lf 2617434119)) (node (lf 101716168319113) (lf 963875884313002048) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 6715425586424339398702) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1130537660848177232) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 6641530507245635469328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747471) (lf 9298077846437966217268) (lf 7449747471) (lf 7449747471)) (node (lf 16980484325) (lf 114358336749576) (lf 16980484325) (lf 16980484325))) (node (node (lf 954848892909928580) (lf 900799095143686160) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511056563710617616424) (lf 7896161305839299887120) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 134704470204565) (lf 9298113888429124780108) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162455) (lf 1062930883167911956) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1400995) (lf 810743601377476654) (lf 1400995) (lf 1400995)) (node (lf 1564847) (lf 9371864809538799108124) (lf 1564847) (lf 1564847)) (node (lf 16980353237) (lf 138002668584992) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 140751447654432) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4899086345) (lf 3391803) (lf 1153035867104346182) (lf 4899086345)) (node (lf 15906201765) (lf 1008916274136809539) (lf 15906201765) (lf 15906201765)) (node (lf 1044949476249747652) (lf 9371765740242601426990) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986815079) (lf 1130538761970434152) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140973577) (lf 3285391) (lf 1140973577) (lf 1140973577)) (node (lf 103916265447589) (lf 7822176171160722800656) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436416017) (lf 8265006136212335362102) (lf 5436416017) (lf 5436416017)) (node (lf 1144045712696983726) (lf 81373255860236) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2214780937) (lf 1144003925214478352) (lf 2214780937) (lf 2214780937)) (node (lf 516147) (lf 7822176177757792567324) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 2056219) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 1153052356423565332) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526037914533249156) (lf 1135002771931029550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 8264925063722461151272) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 1130534359360454692) (lf 17114587351) (lf 17114587351)) (node (lf 17249050817) (lf 91270471270436) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335435) (lf 3244301) (lf 107763280150566) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1144013272338382900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 7379562412976084877352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 1130534360702631992) (lf 843843) (lf 843843))) (node (node (lf 13624254603) (lf 3391821) (lf 1153051260938453072) (lf 13624254603)) (node (lf 131403384971407) (lf 963886881576763476) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 9298113871936450363438) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047028777) (lf 8781316786604770230280) (lf 7047028777) (lf 7047028777))) (node (node (lf 114358941237384) (lf 3539325) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 8264952072126085890064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734800) (lf 9372080996614564446262) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662515) (lf 1153049057351761932) (lf 16443662515) (lf 16443662515))) (node (node (lf 103914386137229) (lf 954870333855924252) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 7896017197248293535772) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 1130538755796418572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753864818872) (lf 140748494503968) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 114361557975096) (lf 13221568645)) (node (lf 57728185999397) (lf 1144014371850010678) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 9298077839840896450600) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 1130531063107223622) (lf 1925283) (lf 1925283))) (node (node (lf 13758472331) (lf 3359063) (lf 1153051262549065832) (lf 13758472331)) (node (lf 532521) (lf 1144031961552699459) (lf 532521) (lf 532521)) (node (lf 130306960629957) (lf 7527136372163099492404) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1153011673687425032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704491029) (lf 878294295977984016) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 9298023783451228373008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158341) (lf 8265105220901695832128) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549813) (lf 130851414065166) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509830173) (lf 918826688060915747) (lf 6509830173) (lf 6509830173)) (node (lf 4362592303) (lf 8265006121918684200988) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 1130538756333289492) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 1062957271447273504) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 1153030369411907652) (lf 10134560903)) (node (lf 828755251310133384) (lf 1008911876090257472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12101532530700077023240) (lf 7822230230848925761582) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906709733) (lf 16846225512) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448974183116652550) (lf 3473761) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 7526974222785304559632) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 9298113875234985246772) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 918841536031588368) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 8265105194513416765456) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098995421161226388) (lf 9371909871923351961676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086116386390070) (lf 7674674278363839266836) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10773348921001831055364) (lf 864786790463569966) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362575929) (lf 9371900838335818137628) (lf 4362575929) (lf 4362575929)) (node (lf 16980353181) (lf 138004279394336) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106334) (lf 16375513120) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 92918464454791) (lf 3440961) (lf 134153707094086) (lf 92918464454791)) (node (lf 15906152589) (lf 1144024264971190339) (lf 15906152589) (lf 15906152589)) (node (lf 1044949476249731208) (lf 7896071250339426730030) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449927719) (lf 1130537662861443182) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957193) (lf 3228021) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 9371702673355143708688) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 7822320307239519846454) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 882782497342226444) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825475605) (lf 783715955829489692) (lf 3825475605) (lf 3825475605)) (node (lf 1007667) (lf 9371702679952213475356) (lf 1007667) (lf 1007667)) (node (lf 135804116066455) (lf 1130504670667014152) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 140747554947094) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88858040197222780681601030) (lf 819754099167117364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1130511269750145062) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 8560118002699601379364) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 127554355527716) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 918833290969448500) (lf 96218610196615) (lf 96218610196615)) (node (lf 55531042086981) (lf 8264952085320225423400) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323032608) (lf 1130533259983028262) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 110512261111941) (lf 3195205) (lf 1153052359779008582) (lf 110512261111941)) (node (lf 129754989936780) (lf 963882483530252364) (lf 129754989936780) (lf 129754989936780)) (node (lf 15772262603) (lf 7822320302841473335342) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 630578716770140168) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957257) (lf 3252619) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 7527055287578597376016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 7896125297933001785398) (lf 6510223433) (lf 6510223433)) (node (lf 909417) (lf 91268860657676) (lf 909417) (lf 909417))) (node (node (lf 1261038684136980500) (lf 819740898585133084) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 2056381) (lf 7527055294175667142684) (lf 2056381) (lf 2056381)) (node (lf 1108007568553853078) (lf 9127813128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249001657) (lf 8781587010278994346006) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 872488965) (lf 3457297) (lf 127554489745446) (lf 872488965)) (node (lf 57727112241189) (lf 900827140072210486) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9298023796645367906344) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 16845930564) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 3359055) (lf 130857453863016) (lf 15944059559947)) (node (lf 1071952929991475342) (lf 1135023662652096579) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323595) (lf 9298167915131978907694) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241449) (lf 828737101985218568) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 7527091316375616405520) (lf 105015777091751) (lf 105015777091751)) (node (lf 7718215763) (lf 9298059838636526469184) (lf 7718215763) (lf 7718215763)) (node (lf 2007157) (lf 936826793187606542) (lf 2007157) (lf 2007157))) (node (node (lf 120958896808076) (lf 1134996726765027356) (lf 120958896808076) (lf 120958896808076)) (node (lf 1581245) (lf 7379517370382741323804) (lf 1581245) (lf 1581245)) (node (lf 1827027) (lf 1130534357884059662) (lf 1827027) (lf 1827027)) (node (lf 1007723) (lf 1071947978161569824) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 129754720993336) (lf 13221666949)) (node (lf 57728185999369) (lf 918839882200645667) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 9371900844932887904296) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 140754334302278) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3539287) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 1144037459110920259) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 9371810779537410097204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 7674674271766769500168) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670547) (lf 810727102260609040) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 9298059812248247402512) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509879316) (lf 9372081002112122585152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461493) (lf 738671705165398036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509830161) (lf 963877533915988008) (lf 6509830161) (lf 6509830161)) (node (lf 12953575607) (lf 8265042150715703230492) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 137999715434528) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 1044943972181000224) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 130855037943876) (lf 13355835527)) (node (lf 1044936279962452104) (lf 1135014321366990912) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035271) (lf 7084369475098456277038) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 16846323828) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 3195235) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 9371648630159615164432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 9298167918430513791028) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 1153049057083326472) (lf 8523735087) (lf 8523735087))) (node (node (lf 12282159239) (lf 963877532305375248) (lf 12282159239) (lf 12282159239)) (node (lf 12416622761) (lf 9372080975723843518480) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 9371954912317672259668) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 1153035863748902932) (lf 17114783975) (lf 17114783975))) (node (node (lf 15369314469) (lf 954858784151855150) (lf 15369314469) (lf 15369314469)) (node (lf 1153027620231151800) (lf 9371954881531346681884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8523620447) (lf 138005084799008) (lf 8523620447) (lf 8523620447)) (node (lf 17249067261) (lf 140753058463776) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 135250937036836) (lf 1335429)) (node (lf 127004935774343) (lf 963869287243235380) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 7379517376979811090472) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095056) (lf 1130511270958104632) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 134154378182736) (lf 7379454313395251101828)) (node (lf 3154468903) (lf 1135019264605519939) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 7822338317239982850094) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 1152998479547695112) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 3219847) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424645268) (lf 9371729694952907980816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 8265096208204882935862) (lf 123709085556937) (lf 123709085556937)) (node (lf 893009) (lf 108861046964236) (lf 893009) (lf 893009))) (node (node (lf 221203) (lf 878307490923020316) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 9297942725255005323292) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 1130534357481406472) (lf 761931) (lf 761931)) (node (lf 16443580601) (lf 130851950936086) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 135251071254566) (lf 2483134469)) (node (lf 31338833174537) (lf 954870335600754742) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839052807) (lf 7896107275837910876200) (lf 5839052807) (lf 5839052807)) (node (lf 1876131) (lf 1130537660042870852) (lf 1876131) (lf 1876131))) (node (node (lf 9887580933094851559428) (lf 3490127) (lf 134156257230956) (lf 9887580933094851559428)) (node (lf 4362461225) (lf 1144030866671910996) (lf 4362461225) (lf 4362461225)) (node (lf 130305886871693) (lf 7379517383576880857140) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 9127067656) (lf 7449976939) (lf 7449976939))) (node (node (lf 945853788350218387) (lf 117660831105059) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 100617327796375) (lf 9297978747454954586128) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 8265060184905422045248) (lf 16309199059) (lf 16309199059)) (node (lf 13724936101522781798452) (lf 91268994875406) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12751913102) (lf 1144000075715338268) (lf 12751913102) (lf 12751913102)) (node (lf 12685058205) (lf 8264961085922410414108) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 1044936275599491104) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 8707908139066776682552) (lf 4764803079)) (node (lf 101716168335497) (lf 954868685058244672) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 9298167911833444024360) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 1130533262801600592) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758472325) (lf 3473755) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 1144052856904466556) (lf 12282388627) (lf 12282388627)) (node (lf 6376005703) (lf 7822338320538517733428) (lf 6376005703) (lf 6376005703)) (node (lf 16980484331) (lf 1153029265873731592) (lf 16980484331) (lf 16980484331))) (node (node (lf 117110136348821) (lf 864780748316999696) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 8265060158517142978576) (lf 4362543157) (lf 4362543157)) (node (lf 117112149942421) (lf 9371954905720602493000) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260759) (lf 936830091722489876) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 1134999476013858856) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 7896125283639350624284) (lf 12819292335) (lf 12819292335)) (node (lf 16980386013) (lf 138001997414432) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 1071971067906097184) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1122313) (lf 3178809) (lf 1153049061109858372) (lf 1122313)) (node (lf 1925291) (lf 918844288233209928) (lf 1925291) (lf 1925291)) (node (lf 114912455598217) (lf 7896026214343152943150) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3178857) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 7084306408210998558736) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 7527136373262611120182) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485231) (lf 7674485122781442850828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214780949) (lf 1134996725959720976) (lf 2214780949) (lf 2214780949)) (node (lf 499763) (lf 7084306414808068325404) (lf 499763) (lf 499763)) (node (lf 12618104419007622332438) (lf 9372081019704308629600) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781943) (lf 134150351650836) (lf 16577781943) (lf 16577781943))) (node (node (lf 12148056197) (lf 1008913530592428078) (lf 12148056197) (lf 12148056197)) (node (lf 140750441906360) (lf 7084333443002902364200) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101321431) (lf 1130504672546062372) (lf 15101321431) (lf 15101321431)) (node (lf 17249067201) (lf 140753863868448) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 101166210285606) (lf 1335431)) (node (lf 8486322024707362447522) (lf 1008913530995081268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907571875973) (lf 8264961092519480180776) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589652176) (lf 16845832248) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1006739467) (lf 3424585) (lf 8781695128555888640080) (lf 1006739467)) (node (lf 61026049777679) (lf 1144026468625399884) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9371864819434403758126) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 666607513789169672) (lf 15503777959) (lf 15503777959))) (node (node (lf 936828446616682632) (lf 3441021) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 7527082309176361648144) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 9371909859828724056118) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 130851279847436) (lf 7852679251) (lf 7852679251))) (node (node (lf 85837127663781805736280084) (lf 918841536836894748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 7379508363183486566428) (lf 1548349) (lf 1548349)) (node (lf 778267) (lf 1130512367516958732) (lf 778267) (lf 778267)) (node (lf 140753999134904) (lf 11006148640) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 1153029269094957112) (lf 9463472261)) (node (lf 2751766537) (lf 1008913531129298998) (lf 2751766537) (lf 2751766537)) (node (lf 118210990497927) (lf 7822338313941447966760) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 13288128539) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3424597) (lf 17181818990) (lf 112709673787531)) (node (lf 532527) (lf 1135024762163740739) (lf 532527) (lf 532527)) (node (lf 130306960662733) (lf 9297978767246163886132) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 6789140484234552836104) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 702640711203520528) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 7822284257551779889168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 8265096213702441074752) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 1153035863346249742) (lf 16443662517) (lf 16443662517))) (node (node (lf 122058542596238) (lf 864783498371137576) (lf 122058542596238) (lf 122058542596238)) (node (lf 16980091037) (lf 7527136358968959959068) (lf 16980091037) (lf 16980091037)) (node (lf 6510321749) (lf 16845537300) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347516) (lf 936856480001851424) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 1153052358839484472) (lf 4764917767)) (node (lf 128105521160357) (lf 963875879145463872) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 7084360467899201519662) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1130538760359821392) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973575) (lf 3375457) (lf 1140973575) (lf 1140973575)) (node (lf 1482805) (lf 6715317483540607893520) (lf 1482805) (lf 1482805)) (node (lf 6375923727) (lf 9371864822732938641460) (lf 6375923727) (lf 6375923727)) (node (lf 15906676941) (lf 8781587002582412951560) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087519248530) (lf 900827137522073616) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 8265096187314162008080) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364932) (lf 9371900864724097204300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 1071938082556870676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1466531) (lf 810743594935025710) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 7896161312436369653788) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 262171) (lf 14832803997) (lf 14832803997)) (node (lf 141304358953199) (lf 15570108448) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 127556637229126) (lf 40134926016521)) (node (lf 15906201741) (lf 1008916280780783688) (lf 15906201741) (lf 15906201741)) (node (lf 936859236700815496) (lf 7379562416274619760686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047274567) (lf 1071986461069115419) (lf 7047274567) (lf 7047274567))) (node (node (lf 2214731791) (lf 3457393) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447573) (lf 7895963147455695224848) (lf 103916265447573) (lf 103916265447573)) (node (lf 794705) (lf 9298023804341949300790) (lf 794705) (lf 794705)) (node (lf 131407344877742) (lf 1153002877862707212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825475607) (lf 1143993478645571600) (lf 3825475607) (lf 3825475607)) (node (lf 516123) (lf 7895963154052764991516) (lf 516123) (lf 516123)) (node (lf 135804116164759) (lf 138005084799003) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323415) (lf 936831191234117654) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 1130537657895387172) (lf 1827031) (lf 1827031)) (node (lf 141304224555201) (lf 8560036937906308562980) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597579) (lf 3293453) (lf 108862791794726) (lf 1597579)) (node (lf 1384489) (lf 1144013269854871604) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 7527136365566029725736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876611) (lf 1130537659237564472) (lf 876611) (lf 876611))) (node (node (lf 11476787339) (lf 3440973) (lf 1153052360450097232) (lf 11476787339)) (node (lf 105015105872015) (lf 1008922875703066708) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 9371900848231422787630) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 675614713043927048) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114358941221000) (lf 3359103) (lf 114358941221000) (lf 114358941221000)) (node (lf 93696104703966975552176150) (lf 9297969740255699828752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329702032) (lf 7527172407557188288576) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880275) (lf 1153051256375050252) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 963856087936163868) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 8264952078723155656732) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130494775464869902) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 828753594659684384) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 8560226100085774745656) (lf 10000375941)) (node (lf 57727112224777) (lf 1144014369366499382) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 9371864816135868874792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1130533262130511942) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720901) (lf 3408215) (lf 1153052362060709992) (lf 86321394720901)) (node (lf 335889) (lf 1144031966183538774) (lf 335889) (lf 335889)) (node (lf 121509793800333) (lf 7822284277342989189172) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 6789149491433807593480) (lf 1941613) (lf 1941613))) (node (node (lf 5704687637) (lf 783715955024183312) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 9371810759746200797200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 9298122889031309770816) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 17181032462) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342732817) (lf 918826693899681832) (lf 35736342732817) (lf 35736342732817)) (node (lf 8523358271) (lf 9298023790048298139676) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 1130511268676403222) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719085) (lf 1071964470836232224) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 114362363281476) (lf 11208302727)) (node (lf 1044936279962468516) (lf 1008913531800387648) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532530700077006856) (lf 7896017207143898185774) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443580645) (lf 15838576667) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3490145) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 7822122127965194256400) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920481182422974478) (lf 9371900851529957670964) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 909419) (lf 130851011411976) (lf 909419) (lf 909419))) (node (node (lf 5838921751) (lf 954852740864573456) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 9298122862643030704144) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 9371954907919625748556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 101165002326036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414891845003001860) (lf 878307492130979886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543137) (lf 8265105201110486532124) (lf 4362543137) (lf 4362543137)) (node (lf 9298167940976408625308) (lf 138004547862560) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099734106302) (lf 16509747232) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110510650499207) (lf 3506497) (lf 135253218738246) (lf 110510650499207)) (node (lf 15906349197) (lf 1144024269602144328) (lf 15906349197) (lf 15906349197)) (node (lf 1663051) (lf 8265006131814288850990) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 1130538762373087342) (lf 7986798663) (lf 7986798663))) (node (node (lf 2214731789) (lf 3277173) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025301) (lf 6641611572038928285712) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 8265042165009354391606) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449976937) (lf 936825693675978764) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825377289) (lf 783712101566103580) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558540946620442) (lf 6641611578635998052380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951430) (lf 1130511267736879112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249001717) (lf 101165136543766) (lf 17249001717) (lf 17249001717))) (node (node (lf 88859811120685952419553314) (lf 819754092724666420) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600452128) (lf 1130512369261789222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195139) (lf 1153022670682914852) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 129753378816036) (lf 1106053)) (node (lf 127005338443943) (lf 918833285130903604) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412128261) (lf 9297969753449839362088) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345490641) (lf 1130534359494672422) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110512261177481) (lf 3227973) (lf 127557308317776) (lf 110512261177481)) (node (lf 1062952877562298508) (lf 1008918477656555596) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 13758980235) (lf 8265042160611307880494) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 6789032397843495747592) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436088337) (lf 3277175) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 7895990169053459496976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 8265060179407863906358) (lf 53331750363153) (lf 53331750363153)) (node (lf 909393) (lf 7674674273965792755724) (lf 909393) (lf 909393))) (node (node (lf 1261038684136980488) (lf 864776894657355804) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 1564851) (lf 7822203199355556839452) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 16845438984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 1153035863883120662) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 129753513033766) (lf 1409359877)) (node (lf 3825541159) (lf 918834384642531382) (lf 3825541159) (lf 3825541159)) (node (lf 5839069255) (lf 9371810772940340330536) (lf 5839069255) (lf 5839069255)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932939) (lf 3408207) (lf 135255500439656) (lf 42333143932939)) (node (lf 1071961176664260750) (lf 1135023667417153620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082829) (lf 9371954891426951331886) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638012073) (lf 882780298318970888) (lf 15638012073) (lf 15638012073))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 7822239221555506102288) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933395) (lf 9371846814931498893376) (lf 5704933395) (lf 5704933395)) (node (lf 68727329415253) (lf 9529720846) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 990895282651824268) (lf 1134992876326379548) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559197) (lf 7527091322972686172188) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 1130538755930636302) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 140748628738080) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 130854232637496) (lf 13221798021)) (node (lf 101716168335525) (lf 918839888039215168) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 8265105207707556298792) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 13959299099) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758505101) (lf 3359067) (lf 13758505101) (lf 13758505101)) (node (lf 12282405043) (lf 1144037463741677664) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 7822320306140008218676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 101164197019656) (lf 8389501005) (lf 8389501005))) (node (node (lf 117110136283283) (lf 819744752043212816) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 9371846788543219826704) (lf 35737953558569) (lf 35737953558569)) (node (lf 12544308434414017740820) (lf 8265060189303468556360) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664330421) (lf 828743699054985236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6510092321) (lf 1008898686447255592) (lf 6510092321) (lf 6510092321)) (node (lf 12953575599) (lf 9298059818845317169180) (lf 12953575599) (lf 12953575599)) (node (lf 8389369885) (lf 138001057775648) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 140750776483872) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 134153572876356) (lf 11208417415)) (node (lf 1400875) (lf 1144019869408149568) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 7379517380278345973806) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 16846340214) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 3260771) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025196665124454420) (lf 6420223621556246741008) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 9371954894725486215220) (lf 5436448841) (lf 5436448841)) (node (lf 909359) (lf 1153051256106614792) (lf 909359) (lf 909359))) (node (node (lf 14429642887) (lf 1008895936393117712) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 6420223628153316507676) (lf 12953526441) (lf 12953526441)) (node (lf 12618104422856248672326) (lf 9372081013107238862932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783959) (lf 127553281785876) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517145063557) (lf 954870335063883822) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 9372080982320913285148) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778327) (lf 138005219033120) (lf 778327) (lf 778327)) (node (lf 141304359002337) (lf 1099008059235991584) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 17181212708) (lf 1597573)) (node (lf 100617059360903) (lf 963869282075697204) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 7527091329569755938856) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589668572) (lf 891813885987192859) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900812293645844612) (lf 3227975) (lf 135253889826896) (lf 900812293645844612)) (node (lf 3154436111) (lf 1135019269370642508) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 7896125293534955274286) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 639585916024897544) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 3375485) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 6715425569931664982032) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 9298113876334496874550) (lf 114912724066449) (lf 114912724066449)) (node (lf 860241) (lf 1153035863212032012) (lf 860241) (lf 860241))) (node (node (lf 1286173) (lf 900805692213452828) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 9371729701549977747484) (lf 2056371) (lf 2056371)) (node (lf 761883) (lf 1130538755527983112) (lf 761883) (lf 761883)) (node (lf 17248886969) (lf 17181098006) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 17181229094) (lf 4630618117)) (node (lf 57728185999399) (lf 963870381587324982) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912794631) (lf 8265042157312772997160) (lf 6912794631) (lf 6912794631)) (node (lf 1925351) (lf 1130538759554515012) (lf 1925351) (lf 1925351))) (node (node (lf 9887797105876965343236) (lf 3162451) (lf 135255768875116) (lf 9887797105876965343236)) (node (lf 3154452497) (lf 1008923970718318659) (lf 3154452497) (lf 3154452497)) (node (lf 121510062301381) (lf 7527091336166825705524) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742795) (lf 1044909887320227848) (lf 7315742795) (lf 7315742795))) (node (node (lf 1220629) (lf 138551552344099) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 9371765723749927010320) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 9298077853035035983936) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 107761669537806) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14899396750) (lf 1144021518205829148) (lf 14899396750) (lf 14899396750)) (node (lf 16980091061) (lf 9297978754052024352796) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1130504671472320532) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 1071957873766367264) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 8781695115361749106744) (lf 2617368583)) (node (lf 128105521160359) (lf 954868679756505152) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 9371954888128416448552) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 1071971067906097179) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758603405) (lf 3490139) (lf 13758603405) (lf 13758603405)) (node (lf 16308953267) (lf 6198808649475800924176) (lf 16308953267) (lf 16308953267)) (node (lf 7449747527) (lf 7896125296833490157620) (lf 7449747527) (lf 7449747527)) (node (lf 15906726093) (lf 108860778528776) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136283269) (lf 864770297789153296) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639465) (lf 9298077826646756917264) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206597) (lf 7896161338824648720460) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 9932374036) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351843) (lf 1144006675268616232) (lf 1351843) (lf 1351843)) (node (lf 1564855) (lf 8265060165114212745244) (lf 1564855) (lf 1564855)) (node (lf 15101304989) (lf 114354578259995) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902398014) (lf 1098992666072973344) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4899020805) (lf 3211577) (lf 1153052359644790852) (lf 4899020805)) (node (lf 11745452171) (lf 954873085252239432) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 8264961095818015064110) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 1130534363923857512) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1140973581) (lf 3211625) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573477) (lf 7379454313390888255504) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 7822284278442500816950) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 78074720927756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675913) (lf 1134986279256612880) (lf 1543675913) (lf 1543675913)) (node (lf 499739) (lf 7379454319987958022172) (lf 499739) (lf 499739)) (node (lf 12618104422856248573974) (lf 137998641618964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 8781713109969049321492) (lf 16577650871) (lf 16577650871))) (node (node (lf 15369412773) (lf 1135002771930857507) (lf 15369412773) (lf 15369412773)) (node (lf 1597507) (lf 7379481348182792060968) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 1130512369127571492) (lf 17114603743) (lf 17114603743)) (node (lf 141304358772929) (lf 140753998102560) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 8560118003799113007142) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1135006073083625524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 9297978760649094119464) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3457353) (lf 1153049061915164752) (lf 9597722763)) (node (lf 96218744414351) (lf 963886879429279828) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 7896161322331974303790) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 81372987424776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 936828446616682632) (lf 3473789) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633159703) (lf 7822230214356251344912) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 9298167919530025418806) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896691) (lf 135249326424076) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663781805736280076) (lf 954852741669879836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575925) (lf 7527082315773431414812) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 135256306679992) (lf 1044925280483049504) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 7674737348549831868472) (lf 10000343173)) (node (lf 7046766629) (lf 1135007172595253302) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575462789314) (lf 7896125290236420390952) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 13288562758) (lf 1990891) (lf 1990891))) (node (node (lf 10537246859) (lf 3473749) (lf 17181868148) (lf 10537246859)) (node (lf 385041) (lf 1135024766928781398) (lf 385041) (lf 385041)) (node (lf 121510062301325) (lf 9371765743541136310324) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946329093) (lf 878287698908119056) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 7896071233846752313360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549861) (lf 127552879132686) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214830097) (lf 878307491728326696) (lf 2214830097) (lf 2214830097)) (node (lf 1564735) (lf 7822284264148849655836) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1130534358286712852) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 13153894432) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 1153055657374416952) (lf 4765048839)) (node (lf 128104447385737) (lf 963877535526600768) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532530700077023300) (lf 7379508373079091216430) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7852564517) (lf 140754334384208) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154255887) (lf 3408225) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 7084252365015470014480) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449665551) (lf 7896161325630509187124) (lf 7449665551) (lf 7449665551)) (node (lf 16980484301) (lf 1153035862943596552) (lf 16980484301) (lf 16980484301))) (node (node (lf 954862087049461892) (lf 918813493921341456) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107974313) (lf 9298113855443775946768) (lf 101717107974313) (lf 101717107974313)) (node (lf 990909030104334484) (lf 8265105227498765598796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 65427854778423) (lf 1098959680723746836) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1351717) (lf 819750800632234030) (lf 1351717) (lf 1351717)) (node (lf 2089151) (lf 8265096193911231774748) (lf 2089151) (lf 2089151)) (node (lf 16980353229) (lf 1007648) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887647) (lf 15838576672) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4899282953) (lf 3375425) (lf 129755660517446) (lf 4899282953)) (node (lf 12684927117) (lf 1135017065582231619) (lf 12684927117) (lf 12684927117)) (node (lf 1044945627757707400) (lf 7527136368864564609070) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274535) (lf 1130534364192292972) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957263) (lf 3482023) (lf 5435957263) (lf 5435957263)) (node (lf 134702859493557) (lf 8264898028930557345808) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223377) (lf 9371810780636921724982) (lf 6510223377) (lf 6510223377)) (node (lf 139654017663150) (lf 82472767504396) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3825393673) (lf 1144021517400522768) (lf 3825393673) (lf 3825393673)) (node (lf 1007679) (lf 8264898035527627112476) (lf 1007679) (lf 1007679)) (node (lf 122609976533143) (lf 1130480481410842632) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323383) (lf 10066591766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30239724216359) (lf 1144009971319988270) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 9371729708147047514152) (lf 680003) (lf 680003)) (node (lf 2089183) (lf 1130538757407031332) (lf 2089183) (lf 2089183)) (node (lf 17248821441) (lf 1153012775078117412) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 114360350015526) (lf 1335443)) (node (lf 2751782949) (lf 864791194952532022) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 7822284270745919422504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 1130512371275055172) (lf 942147) (lf 942147))) (node (node (lf 13624270987) (lf 3457357) (lf 1153055658985029712) (lf 13624270987)) (node (lf 131403384938639) (lf 1008922871206674499) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 8265105211006091182126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 82472499068936) (lf 15638257865) (lf 15638257865))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 9371756716550672252944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229187940496) (lf 7822320312737077985344) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 1153052355886694412) (lf 16577880243) (lf 16577880243))) (node (node (lf 103364630315148) (lf 1008895937198424092) (lf 103364630315148) (lf 103364630315148)) (node (lf 8389107765) (lf 9297969746852769595420) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 1130511268139532302) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 936839987327189024) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 8707800052675719594040) (lf 11074117765)) (node (lf 3825541129) (lf 900825483422728227) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575395639430) (lf 7896161319033439420456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 1130534361642156102) (lf 1990819) (lf 1990819))) (node (node (lf 9731940485) (lf 3424599) (lf 1153052362329145452) (lf 9731940485)) (node (lf 532497) (lf 1135030262339436640) (lf 532497) (lf 532497)) (node (lf 130305886822541) (lf 7896071253637961613364) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501035) (lf 91268592222216) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004465157) (lf 783705504496336912) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 7527172381168909221904) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 9371909865326282195008) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 1153049057485979662) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528777233) (lf 918841537642201128) (lf 53328528777233) (lf 53328528777233)) (node (lf 4228309039) (lf 9371810766343270563868) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 10066550806) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 140750642249760) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 1153035866970128452) (lf 13355786375)) (node (lf 1044928033423917192) (lf 1135012667535654947) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614661) (lf 8264952088618760306734) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 16846258284) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 7895909104260166680592) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054862) (lf 8265105214304626065460) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8523735143) (lf 134149546344456) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282159251) (lf 954842291477438480) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 9371909838938003128336) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653250196) (lf 9372081008709192351820) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783987) (lf 107762072190996) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348927598900822020) (lf 900827139535339566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779568160) (lf 9298122869240100470812) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1826911) (lf 130849265942555) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 2097184) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261111943) (lf 3522881) (lf 17181491270) (lf 110512261111943)) (node (lf 103365502861452) (lf 954875276826345539) (lf 103365502861452) (lf 103365502861452)) (node (lf 630859) (lf 9298023799943902789678) (lf 630859) (lf 630859)) (node (lf 7986798631) (lf 140754334629998) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957261) (lf 3309941) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 6715398548333900709904) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 9298059833138968330294) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 9395503116) (lf 7449976913) (lf 7449976913))) (node (node (lf 3825475593) (lf 878297595318222876) (lf 3825475593) (lf 3825475593)) (node (lf 1564861) (lf 6715398554930970476572) (lf 1564861) (lf 1564861)) (node (lf 999917328870719638) (lf 1130512367248523272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577896681) (lf 107762206408726) (lf 16577896681) (lf 16577896681))) (node (node (lf 88859811084653856798556166) (lf 864790088797028387) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 7527082322370501181480) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348640) (lf 1130517866820010022) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 107763145932836) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p41047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fc8e7432986520862916c3f10056102a915c6b10de948a61388392a44f07343408200849f1a24127522587ae488e2fb81b090a7234c42952218c8e1a7290fc68b0ef618dc37d51bf852207fa2c2c3fb08c646fa2c1c5830b4a16128b2c06b22c94876295858091c70fe44715219862e486240bc67d0aca10c219dc8d3102d0ce619c8387067548660e69218a4370a2c37b4905839a0a3c0ff80db109e208e4828822a43319dc0298200886f0fec21b521780ca10ea186c1e7029e0c2618683810611450e2e4890d8bda1832481c06b22852396286920c8eb3188c3ac88e5121a240a90acfab242705f47a74fed9fda3e6c16f8f58a4233d3c7d581711eed483e0908150a41b1724306520b803202e487052098342048487052078cea1a72902c54d0b61480e1bf92018be206ca8ffc5cb23a9086e1e783d3043541062e791d4a07f0f34199503da07a410437e903ea3fb226c48988a6a3f71ea437b51f98792433c0d891f78242055a8fac10701ea03f477651f3812e03aa8f8c3a523af0f248eb50f7a1ee16c28ecc14523b147be0e891ed8d26086a8f5c7f70c2547a61e39156a3cf03ac1358097050d478e1fc91e2a3cb0f241f151e38b92172c211461586ce024a309c6150b3a184a8f0c5f50af9477e18d91dd9246219e4848866a3b70fe433484230baa154c0d151d98baa068a8ebc36707c546760e2919ca3ab17c430651d3812e0342296c52d0e4547460e9826b0045473e1898200a39b0f1c1f151cb87e6015c21848fd91e623f28e4c1d10d1e190a8e3c6f9102921664828858a38b1be447651c384d20a826dcce1d05b236e28e0c541122a22d648488b4a37f00ec21049118c861eac38e85b083bf072c89b81de9013244440491bd91ae17fa8ddc5b90f6510261f88408911b242c44651b9a3723e8c10f8f96a37308dc1158f90a36f0c4c60641db8396076a3dac79f0f691ece3cf87b28e331eac38c51b587e2192c227840890db1bd413483928e331c642d8484b9096242c4364eeb9dd603fc0778f249dd73bac07b8efca3671d1c3e251b18242054a8d7c1b107ae0f4c37b51ad8bea06d28d5c5f707ae1f828d4c5d1081a130a8d3c3cb0f521d7c3f687dea343237446f887c894317bc8d0449b8936163425051a58b6a17ea8d1c7a70ba61ce43e451a18f521fbc1e587e0a33f16740d9519d836e070c5dd47c78bae1f1a38bc4f50dc642720acc7a70f8a1f1c38b86630c8505560aa800b02b10fb60e780390cd60bec12981f287d70ec40cf409387da0dfc1f540918126001c04847ff808a10723fec0050ffe1ff28cdc6b7091110fe034843ea33318043e89197923a23528cac8d910632424418443f87f615ec348843ea3270f543f151918cbe106a8c7c66104961aa2127c1d1064e093c10c518d8c9a076a8c5c3cf036146262a5854f0b61461e1678392a30b174426351838e821e5a8c0c2c7066945fe022815690df2104437517d824205aa3f1c7a90fc545ee22f9170a2f30fe40e78047004545de29585b091ff11848b94803900623fa8bac66d008e107a420c90d108145ce34391709093048c1c94807900e212221cc3fb087145c61fd843aa2df1a3434a82a2a2cb0fec8b2516d83c6008a8b5c2970725436e2f287a10dc613843e888aba1b622aa8b4c6b10de1459e3d4821b0d1e1a4c3f151658d2a10ea8b1c693043145860e8821aa2bf1434306515d8b9e20ea8adc5e30b76136c30088a5914a247c46a515982960514011515784d20a9a8aac5d10aad454e1fd843ea2a344f4300514f87f61a5421f514d83a21a5410d514b8fd61fb43f28d409037241440d5149923e22928a3c5cb098545163d387c6910b243444251438d2a08628a0c8d51177247c45d513f906a235a406c80d115544f686a88d69187237c461480b901622fa434c8c311be21a289dc5d922730e9c0d251379112234c4235135874a442a863c5d9218d44ce42f8909106d44ae2ed912aa26309a487e47dd8f521f72897c885121a23ba896c2bf056a2c0a895c3b5034944a61de83c318e9449e42f89091229449634586f0a24709a4151512184d21b540f28280a23f18c431b86f0a23b189431386f0a237203c48c511981461af48855117829e10642af48f5901a23d288ac91d121d444e3d085eb0dc61f32888c3a507c5443e06581a4a21b074c0ea8392a1931e842f583bd0dc643241ef510b84d20a12884c0d30365432686487d0a20f121c2d851058f4e0ecc36b87c8a1bb1e7c86e50df8772437a881d0e707bd440643c8835922620d287fc3ab04d2078487e84b9050143f60f090fb875609fa87cc0e9036543de09481b090bb244c42e50f587fa0ffc2d850f38a4615aa878c0cd03da0a1a877c12f0e4a1562876c2c721d709a41d58392a1d3062c2e38194a1cf435443c50e58a4216c2871c1b903862b62870c1a503420eb40ab50df858a0c6a86ec5c70f6d238e334842090ff20fc37cc90b10951bde37b862f0df12046408887e8ff71fec4718622a1b723dc49250d98242008a86bc52b0ab143564898910923b247c48e50d387c60e0419a4813923a2494409880d121e22ac3dc90d18b1a137a867c361219b0e8c1f150cb87560a02864c91d123e21da863c0cf10770ec40d2480f901e20ea862c4f52187178c3004605831616ec1cc81c10329180e30285890c05) (ReplayFast.packedGroup 6 0x4c6e0238420a633128c2d8531788be23aa98ac65f08d623aa471c04511c523ae02088eaa5d3092c97451bf8cf646fa989c2550cc24c4617c81f291ff01ac47f530b85b64c2a987c06922e54c3632c840888cb1a1c232530b8cae077235dc4850d754c261638336a38f471c0ff446588ca485a936c10f24da022a983c02d03b54c16029831124cd4c0e04a8904918f22d446353018cd607ca97fc59d0b014bf63129170a5f70eac88552f9818e131297bc05d011d4bd602d808ea5e70f1c86752f18e82156a977c05925db00d404552eb80720a0a974c6890cc24b9e10c821721da07ca972c66d03e54b8e1d283e325c30e2414252df80b6022291ec05f24794b761e78392899719dc11881fe898b13142d084caa56b1be4448922700324ad2448c68100ae1be444881fea5b70a7c3479160a38b04848e250db853e436a96cc3cf066d46d6477888509da46d296bc5ff1052235a96ac2cf0a594b4e49087d0a5a309c432145538aa6108a967c62f0db14b361e483e8a5971d042aa52c98d0648aa963c55502ad207e40f80daa58b0f441c952c3a23e1dea960c38303490c8e191816aa467014c91952bf90e620ca95ec5c90aad4aee1eb92b98bee06ca95bc64b0d394ad6187816aa567051c09652b18c921a72957c65508154ab614781fea55700ec954c65f083d4a9e0d683cf07a6084a952c3a703454a8e1e781aca5430b24096529f8aae16ac261529d8b4e183294dc41f083a19a42ac52998be206ba471c55311c54a5e02f8438a52b017c485529384a21a2435452918bee06d2947c48701414a2632d86a8923f247c8015271809e0a3c33b81fea487199420f52138d061aa43f5911ca36702c4011518d879e48028b3c7f70125445e3f58612a21f173c0d050f98bde1fac2e58610a1bf16942ac50db8d1e085a48fd00108863ffa489c6950879242e343843c921316ec2ff48138f3e204a482c04f1209241e33b927091ef13d486d48f383a2459a475c3f925110cc6033833090a7015c429481787e6205a474c0572485239e0e5918c91bf05fc90948dd8f4e46ca469c5d1222d06560c5819491a3176488747bb8f3e1eea0ecc1cb03b107760e581dc832f062c0cb4199831606620c9c18b0325233e1a090de83f707340fd443187e610c20ffc1cd03fd07f60e681fc91030f4c87c47d38f421f4a3e7c7a10f9d1f363d087cc8f6f1e7c3db47b98f3e1ee23e8c7a10fa1047e440811e90d72204435483d910220f2413c881104d20ae46f882a9173237c46e48ad91be22e2450c8df115921d646f88a0900b21d4402400591a6001240ec8d31039227e47b889e912f23dc44b482591ee209244ac9091129217e484885e9053244c414437d92260df2400c9131001226e489889a90e7247c4394863923e218a466c8f3120d14a648585288c4723ac31148cb91d2188a464c8e70c45166e468859a918f232c2cd48af919a166a439c8c70b3520ae467859a905323242cd4529915e14a21bec87306f9047e415811e900320a408f400590020012402c80500094a363468436a44f015c913521787f6485a10dc1d1043514b63d5852ca3370ff48cd47c78f4e1f1a3ffc3f90ffd4a2e1e39110a3230fe48c8518f8d12463a391c7ab0e451f6e3d487da8fbf1ea43ef47e18f521f8210bc1d1042d08560e8821489130ff424441f3839e07ca109c1d1042510761fc841c88470fe421146bb8f5a1aea3e2c7a70f891f0e3d387c28f831e9c3e0443d87f610f2169c1d505a514de1ff85368f931e9c3e450dd8742437220fc3f9083d106e1fc841aa2c7019c8b152558d224952127c067049d46ae3d491aaa29b01ac8a6517587f245d2882c5d722094a26259841ea50f0e341c48334a50b14ac2be51c581ba008a481c7390ff10a261268902840319dc0e691c504010a0e141838305114a0e2319170a503017c8a9527f80be49f63469170a4f71ac436c44bd8cca12f2876c3cd21d949e6093816aa4ef1a3c378433182420cc2194c05d049a0ca2919c22f246549d61e981b286630cc40b55273890e131a190c3210725464e2f99192a33317948cc48bf8b3622fc2b55271845e473c8e2d1c50d3949be044926d801203aa8b1c1d10662458a905c5d924150ca60e88328a4d7235c459c9131165453e035914ea4d304942d852058aa24812205c3f10815499e0e68200a467073433b9232a3db019c0e8833123d9240e0e88902a37f07348df52658b3622fe45f89091195240e1938902a4c7026c2d8526180ca454a92fc0fb00f149762a188b31226235c2fd525b8c92481a194c6930651496635985b0a4af44bc903485590aa188c43a88eaa4ab0fec034857b0879494e2e88558a4a31a1c21dc3fb00be10ea927c6830d51493632a853f0e5d207e485881ea49700dc0474871923e21c41be52498d4a190a923c6370de949161e481aca4870c449135241806e022a91fc6a7011548f61fd868708d210ea447c1d11205157e01b80888ab7156c2cf855e88430fe421048239046223a91dc5d5034148e631386f4a46f16ac2d3857ca46b0e9c0cf52338622080225ec3f9008212f217ac2f505d60e4a8e7c1cd239d48c6191839291230a2c075485387e60c5c40b922710a6224225ec4bf083d12ae25e84ab0b6122263af86428433074410c480390062222917c75d11f224064858900a39f)) (q (ReplayFast.packedGroup 6 0xa9c04b93b8a72b0eac9ca8304a9f30eac1b281e1272a4f22a7bc5c7032d53d65d980a91a3953ce2ec81a4a9e31b5c3e354ef8152065a444c76511114a461eb9290863f12a425d85b0863b0c7c1b9831c86f71a548a985f50437086c0d8437986f60de445754ed86e20dbc45754eb8bce148ca3cd4790ad153a609193308997012c2654553808a154aa73c46d0076023aa72c46f24a1538e02d917ca9c31ac4a6fc68d0de153760039170a9b7103423d54d989621b6289bc659226d535e06386d8a26f00cc89b54d5806619640ed5137881244dc0ed54d3827a04ec56953178cca4c5aa68c64b0811529622f94a4a99f117ca665151a2a21ee2a66c4b122e9532e34686f4a49b1de419e480390064932a64c73b0615531e34586f4a98b088c03c54c38b8e0e843dc54c189620a12a5fc48d10e552f624a949ea9771d9c2be54a38cca00ec23694a2a9731fcc1f454b78fca1f12a5ac7310f8952ce8d090c4a96321fc8df54af86b20c1aa56c6830de14c8e11b9322a957011490754a9809a10c2a53c6b12391529633294a38962107aa50c31317f1077e0ef8408a93f025407780ae90af210442b549d809646faa4dc689042d23762e983af11b94cbe34a806b265d526633286630aa9525e2fa876f02d21602a4ac3b906320f7ca49c86710f552463d686b70b61523e0e981d1054152362ea809f012e16c41c281a4a91716ec9cd414f829e4bc2a44d12b007a5162a43c16102ce008aa42c5e50f42062c2dd8828a90714ac2ab548187f20ff4260547f8b6e509aa3ec3cf0bea05a40d8547b8bc2179469f547989b651de40688c0a8eb0f3c0b281aca8e744fc2ff5471a27e1802413c82711c1032e06581a6a8df16ac2d38580a8db26240df894ca7f31e7c9fc546b8d661222a34c3b50f89519e2918544a86b176ca1a54598bb651629ebc38306fe08149eb458780ca161a154c7670be61f7a152c2a907120a92a32c20306714fe69fc87b8a8c7080c94382a2a8c311fc9c3545f8bde1fac1ea87e0a8bb0314895545b8b9a17bc3f38610a8b30ed40d1545792461f3aa2ac0c5034108563498214a8a7028c0cf54518fe60f9aa27d4330c26172c28c53d18fde0ea42e693d10f8951361d49144a8971fdc307544980c6084aa10d4211229511e2f7860e90271b8c40953c1825e4f02a22c5c30f711c7638e8536a8870db418c544180ce084aa1fc3a72751449e89382e2a87b17249bd543b874e04bc0cf513b87824f52456c38306fe0e0410182a30faa0cd2430c0c522751666172885b10c221c445685990a8950e61d494378fe64e0aa1ac3b5228950ce2f787eb0c1d50c63c28582a85f19ac3cb542d917250ae27a85faa85304bc2a1542788fe1272a12c7f12715508ea0d890ea84322d42a2541f82b615aaa0ec877283724749ea5419877a1f3aa0bc6b10cc61b629eac5eb27a9505649388b909d217eaa09c39f0e561edaa08c8c30ad5503e1ad83e2a81b1fcc04953e18b9a0ecc2f787e707a245143ef87e10d9a4f82a05c47f10e55026212857ca80f14442e5860ca7ff02fc9ff540588021552a01c1e10605500648e93d4a7ff02cc01153fd83c2096a9fdc2c7060d4fe641589188667082419953f7858a4fa29fac86906354fce2ac85ab098d4fc61d987f10b9a1f129f7c7b927db4d9c24b51dd863647743e753eb88fe125a9f4c72b27314f9e2f787e70c1d4f963638496a7330e7c9cc87b6a7c7173c0d153d387624f4a9f0c68b02b14f7e48e87d0a7bb144430653db8bde18329ecc52f02594f5e07182a0a7ab1b8c3e853d38b9e4d829e8c3cb0bde0f9c3c087dea79f0e842e393cd8d7a1ee29e5c1e127921ef414053c983c20c129e3c3a527054f16295857ea787030c89553c18e4a0c1a9dfc0c3033d4ef62e6937aa77711fc26f53b980c6008a9dbc27507260b4c9aac62926a94ed628c86129027204c3e853b3923222e42fd53b1818e0a129d7c72b27321ee29d6c7ed07d14b0e34592c2a7570f141ae83e2a7530f149d3c35d07cd4de61e99378a74b22ac26c53a38fee0fa29d0c5eb08fe4e5a9cfc0a30d7a0a129cec6eb0fa14e6e09c8194a733449c17253978fa222ac26f5395871a0a029c9c3cb0fde0fa29c8c7f727194e3e0a681a2a71b0d8c049538b8e761f129c4c52110514e1e4158926a70b1ce43e25383878e0fa29c0c5cf25494dfe3aa87cea6fb1fdc9bb537b8bda183a9b7d36f09314de60729200a6ef1724307537581ca0a9a9b9d11d249d4dc69af8180a6df227c41c536d8072023a461c8c3124d4dae348843aa6d31d2c3e7536790ea24629b2c917113e12729b1c401092d4d8606181a4a6bf20d4417535d84fe4d6e13686d8a6b315549abc04524854d5631b86d8a6a70f141aa90cca6a3080c150534f8b9e06929a6c06908714c1e32c9306a69708cc983529588d24a5286cc06121b14d260928022a68f1a040ff534582460b4a96dc06325b54d0e2fa81b0a68317bc3ef533f80ca49f299ec6610d514abe29f92aea677137c99cc80d115d436e03190daa66f19dc34e52478c62491a98dc66d26354cd619d8078a627010c98953338bea06ca998c71b05a54cbe336804725cd4cb610b90ed04314cae033832704314ca6021866b060207ca993c8bd0acd4c96020841ca647193498353218cda011c211531f8136466a98ec87907bd) (q (ReplayFast.packedGroup 6 0x59767d383131f61596e3718feaacb31eb43589560ac3f43b43d587ad0c8557a6b0f91c8a65b09a43d495e921da4cb4ac38067252159461b19650acaf3b0c1158ee4abab0e84aea5651a51658fe15f965118fa0abc15f965118460d94b1f556f80b655baadec38d059256f2b01c3a12c055956281849cac6f028cb1b565392361eeab28c3632c7d3de60ae8f78ac9f06c403081b2ac9b0eac0a480c9033d592e0449647006e067ab24c90f123a4dfab23c035011135ee6bd82411b1157660f083ab0742576495683030e4a04bc86e911b21d157662e383a1071a53ec87e86bd2bb1591634287e2ac870eac184830703da565ab20c38d04fd58fe15f963eac7b58f463e563f87560f8cae3563d855e308aa99c5d52a6547ce02c91f2ac7714dc2d84faf8dc63eba9b8c3a126e243a2b1cc2ed072549be02c926eac6f203ca095635875658ce0f68149060558c60bb8ee2ac5f0b1c3b48334abe731f437287f92be558b6afe962b80b605aaae9c3a12ba5588e15f8d4106c6588a433c867063958a601a827eac4f07bc9ca5625916620bab11c2bf1a820eac8f2562180ba0862b0fc7ab2b2956f687e80b72b7958761e490ceac37110434e51ef84ca097402e91eeac3300dc1845617ab5a190c3b1820b06690cce0b28332ac2b218c41655f187aa57c2b09c3d321d55846064827eac1f1dbcb06c169066d582e0ad81b0aab31754aac56098b86124c3dc5607800e084a10ac215229a084c0338582aa5b0b1c39f90ed0f5654b2b02c3b906920f7ab01d0e921ba5536097954ca7e717449f95601abfa05aaaffc35106923052479c5f707ae23caafec2c902420c0aafdc349175957e61cd87b6abef1de43f155f58bd2543aaf9c6f71fd554b616390ed079a1eb4a965529875654a41815593ab2620e2af8c6ef0dda5652af7c5031aad507e3a5941eabdb43d40ac55eb83ce0c0aaf4c3d50dde0a8c349955a85570f542fb90f50c86568c37782aaabcf146c7d4539d8bd64e72af2c2030669578e353879aabc3550c49453b9870e0e349dc55dfa63657762cf85ab0991576e0ea9596a6d317ac9b455d981461ee4aebd11b2825575686a88350b8e504c3dc80a30d7a4beaae9d0d5106a0eac2e393c128261ee49cfc38d273d56b63d695ac8e7f0eac0f7873f0609574602c808cab23033cac8553b87ae54eaae7c4f3084e136aae6c5c70f71572e86a87b8ab930b2487555c38b8e0e84ae18194ab4703a4ad155c7856e31f2065c1490195571612e805d04c9570e88d90dcab83034c94855bf83da474aadec0c90045520e2069482ab771c4c40155b98366025cabd55b783de0a1a10bc067042d56d60a18149004556cea4381b0ab631ac414055af82d606c295cc4872af523ce4798063257148e63129238ab5b09b41c955ab8daa103aad4cfeb1fca1bf47f455a78b6643d2968c38d07064b42ad2c38d07060c12ad1c0e7004556860d890f702d5567e2df87b8ab3b0b2c391559b853e4ae2401c803255d566628d9280a3271d9c8c955978592008aacac3ab21d644341658642aa6b174420695350aa9564e44f954aab2317640d3554d8e4a0c2a3bbc7772a99563e0a18022ab1b0a8cac382a6ab17010423d52d1a21a4b441c9558587765612ac4c06508ed561e0318218ab0b0ee4637558385960e4aac0d529061555fe1c9910d04da190aab0c3ab2ac155f661c94ef16ed55ee0d881b300c203aaabcc041084555de00c816aaaeb0ae41598bf2aae7146c7e955718972146aab7c059252155b615f83652ad70af4611528188f64a04239556980ba084aab3d501298e46aaab2c1ed0505558e27c8fd2aac30a04aafc2e90725557647c872eaab717dc1eb87e2aab305340d3555785f20a0aaaad0d52aa70e6ca2255518dde190aaa7c2e9050d55363b98642aa331754a8c554b89da509aaa4c26d0d75551e09787252a6155161dc9102aa8720441ef5541a1ba04bc392855aaa7f21fc933553d8762033c142553b81a64ae2a9cc6ed0d7554de3b49500a71f0eb49c755358b561302a99c3ab029a033c0d354458d8e5112207c40f0cdd54c6206855aaa5f0afc6a1552d8c861d8c1088334aa570b1c9565529871a0a1a3b6c2ed050d1d8e3b1876d0c854b6616392d8aa4f0eb40d1552583c209928ccc7a123314a4e2389292a417002490554af8e8252baa87c3c3273953f62ea950ea9171784879437b80d60deaa3fc4e928fd4f260dd948aa7370e749cd52ad87564f22191c1270645063602792ac823f063408f452987ee14a2400c18d10014dfe1e0937ea9ef0ebca7e5413874253da986c03326194d1e02b9346a7cf16fca0952af80624aba9b0c3b126c14e3e2ea938ea4e317349f34817845649c202ac055102d548e1e49200a9d30bc4a7445538cd2154aa34c5db28d14aae23792aa922701ac489552187aa1bbc1039122aa3f16dca8ec4ff0c01546e2f8860eaa33068c0d2809722b1545e0a581a6a95f0b1c0a694aea7830e842e3883521aa06549e090dcaa2b16fc09d83a1032940fe101903ea6ff17a49bf55138bde0f443ef54ef8b8a53baa88c5e50bfd543e0a6950d8e8215629dcc2c92771542e3b48336aa131784484550789ea54160e38602aa0717fc8cb87cea6a30f349a855018bee0f5c3ef54ff88fe16f42cd54fd8e761f0aa7dc38d0702078414053b98546) (ReplayFast.packedGroup 6 0x5c7c4d1573986be5ce2b0bc26926a203a407383d30406448c1af80ed2e86474c890963f223e5d04b0b574383c600d412d57418c6a18ec378561786be008c1669616ae7f18f401082d2ae7b006400580d0ae7758fcad157398ec65a54a325737824e06c2a07c3a5078e503ab9ac72b0b7e04f49cc471b8e364cc4b56800b23a55cce36d87cc85c30d1417054db8d4e536ab98c3c5281d5a6e2f4969aae5f1ce488256eba1d2437409796eaae5b04f45eb572b8682345ab94c39f28895c9eb6b911b27cd5c962fa921cae3f0e84b8f5723869a59bc9cd52d3998234ec86985e925a55c6eb8d8ce4ae432e741a68bbaae3f248449490d32a855c760e781d104b95c6e1a68d40ae335914b8bd1f1056e2fca9d3c7f3274d4e162e99384ae2b0d74888571388fe13b426f57118dc61b9c653570f8fe65bca899c14122655c360f180cd05055c2e01a80d0827f057409f5709859a0cdab67c39d0b8e5b3c8745707874a0fa2b82c83f0df24d1ab81c4f909b15c061dc83bd1a315bfe1af8334adfb1b4444456fb863e1552368c5d70da11f062e2954a8da31b4439b87c0abef0f44afb56f98d0e190a171c72505c55bde39c87c0adeb1f94a9b4ec1879e3b02b79c36707c95bc63538262addf0f443b496ed8fda1f7ab75c72521ad5a0eb418836adc30d141a68cf2a1a70e84b70480584060f24869413f87821d548ef937e826b04d409f8804adcb09fc33396e4add30b341c956e78cc207cab72c03903e50b8e0eb82e2adc7198414156e1906a435487482dd21b95b7e20b866eadbb1cf43999550adb7171c9cd55878d12561ab6cc2df21b95b5e1ce85c1028206529f4c5c702824fa2b6ac8792da70ee41ef51198742171c41a90d522315b4601b8150ad9f20dc41e885f12360b843dc81d70d7a0a02b66d5d92d97446ca225119a82644643dc56c9824e0b4ab63c04725c95b1641b885f05c15b0e1e383e4a26744cc17256c18016004c04456bf8e7a190a75ec5c707423af4a095301850a0a0401f9300ad7b0adc15e8bf2ad77006c00680d0ad73169c26156b787fe0fe42aa538b875e4e2aa28c3af06c65142b5ac3bd27a955463769550ad67059494856b1800e054ab57c30700860c12b56c2a1054e58fc8e456ab875e1d1c2e987c8ad53174426485ab0ab943361e990ccabff57fc679834b18455a9e2198478817309bc05c928ead4b14ac2069154ad47019c15256a1abc21f42b4fc1d303a20a8ab4ec5f30fc55a6e3aa87d2a4531eb491456998a565a5e2e8840d0aa95a560b2815f00455a4eb46969180ce0a82b47c5d121ad560e3d59582ad1b0a9c150968b8d1e0862a5bc3af0e7652da8bbc5d122ed3a867578ea3044a3a82b44c00701d55a1e2ed94352bdb57b435891aaad0b1cec3f29468aadf55bc04540cb8bb20eb406555eb875a0524af54315862a060ab41c8310309563e9c783ad0bb22344905958f2a4d5a06392812f28cd583e1e7960e950f2a1c5458022acff17a43aa937f0a460574a0856758e821754b3a567d860619ac183567b879e0cd2b3cc06902d50cce1e78332a5bb0b1c96e5677825e5162b3ac14d21ad59ce01b8152ace31fb4a9b566392424f52b30c0590111594e0388180ac1b439c86e5593858e5832a06c3c903654ee62e884c09d8317d40b481b49d7b20f4b294eb39d7a3acc11d8ec0a65b598c1b283ab2ce2598c99687a72b26176cb3087c90d9a1b4ca0692ad2772565615f8a5ca7730b241c381d504d259441d581e104fe57149dc86832b2959c6a069645857e571aae2c0b72b8a008aafdc5f721e9579e3419644ab27598c1b2932d2b2659848828bcf0a0650345dd80ed2cc64ab416395fb2bcd564e15f932d2ce21af4b309105281a598c0f08d2d0b8a02a4ac9959b025e0d941845671a65a5984b3183ab0f92174c1b281e107564ab418495a505920a1c01e8152acdf44041ef566d84d20a02b35c6bd2a954d7e9af8188accf1704b3353978bd64e5ab34c5c10732599e09d8194accb016402e82a0acc75034ab5c2bf2ad5598639d932cac7b0e341778280abdb1e9ca8091ab0bee1a2caf65575aaea58f2a06c3632819597e09d9466acb3108c990804104fd59461d581ed2c2158fe31986390de158a61d581ed2c51588e2fa816703691d161d587450da61f0aaf9c27b060957a60088212a81b5034996559b8152064a996d32d07a6566aaecc3a129dd566e99683d7057e566caf98d42ab7b0e84874559d8e4a0c12acdc3c9265955b629887610e6a5672996d63f2ada4cb4ade959b2c8556f69968359265a55b4b1f82692b7a1a3cb2c86f0ab7b594415f8d432ca20afcb1f8269054e33cc1e0965ea65b594415f96232c7e55b4af487a914b2297499690eb040a56f4aec8bbaabd3594415f8a5914ba58fca96963f04d2594415f8d4319e60f04b2f82a72ada588cab5868f14b2297413483ab03c25764102828117761ac4ade873f2bd1597eb28963f2c460afc37184f92cbd587e8b1955aaadb587cb28956cac8746ac3c2955aac3f58fc13482a122460afcb288a5914ba0eac07480e72c3e1ea4af895c903de568c140827f007a198cb21561f857e594452e8a592c7e448c13482a109f21b6cb118d43223a597c1e08cf3058e0cd4345961eacbf17ac0698a5914ba0eac9ea9397124211fcaea8d2d177656440a481432b45)))) (q (q (ReplayFast.packedGroup 6 0x53c4a1a94690cc6176c3668a5914ba52541af87630c861a843cc54f1876a4b32207c40f040d448686a9444881f103c7a1cd411a8603b437184f9218e34b428d86c7213a426c296d11d24f5103e1d383c92de50cc61d994f0840f081c7a1956a840f103c1038331057e452a198c2072e323d0c20782bf265a33045dd8fcf2e4e34b469a8a5914ba2eeca90826925760cc437687d52dba4484321852d07020b44ad194b583c63efa890c1e50d4a1b54b6f433187aa17dc0d88a5d14b24484660955b2c86464c89183312dc204e47a3512187aa080c7ba876906be5bfc45682cf22425542a4ac3b32969103eb8c8207265a03b4a4a87a907aa558c8d586ed2a0217dca9082692a6e0aa4a9792bb2c9e06c4444829f03ca1a9412e825f0f0258ac005956f081e1b543329598aac744341d98abeaa5f2b0cb9f94e187660e4aa4ac2bf040e5c648d586ed2a023d0c99680ed19822eec52e8a5909f25c9c7e78d351a5a3f4c44496dd0a3a079435295aaa81f494c2d5909ea76f027c84f50e9adb243a284fc5d10992427c263533184fe1ac498ec6670db144ce1ce91332dad4b4e1eb87a9221a57b48a2523fa66248a600c91df802603aa8cfc767243942863b487e2a13f103428e4f43ae2e09a410383cb074a1ea4996839305ce2ddc84f8c15180a17dc1e587ed0552469c62382d302ba04e409181271e850c6e1a2831aa13f59c410342e7874a0b9a82fc6bd0505408e1ce81391fdf5b149cd4fd183ca1b541414fcf87425b327e0c03d02a13efe066827e85cf0f2c3f696f2840f081c173952e9f0f1c8429982d285cf081cb8c8c4f074a0f1cb87932d19ce35b41d28be504d204e4a078d19058a0d14b674207ae32081c7c387a707a60ecc134839305864cb46028b77073a062c3d085eb1f6230e4abe85c5015211fc2768833107220dc439889f10be552c24c86bd23460a0462081d7028214ec1734fb187661b5c98091049f0f081c6268f87265a30145bb8c23077a5c7cb5a8c229f0f081c6269719074a0f4c5bb85c7265a30141ce826902724e6c41b883d10be246cae686bd0502075cb8a8c15058a0b827bdc2cf06693dd610183cd22453c3e1de96a0881f079412f82830116103c8e9472388ce022a29ac5350e453b5e1e0969b0eaa05748ef4e579df203fc7d44d57858a3f3a3dfcd5701522f7238dc5570ab21cf420f43178a3a3f4a103d71923e2081c1d987f907020f4c38d8ed703c63c3c72b831707823dd48ab86db0f7d3dd6b8c91f1040e0ecc3fc83811dae078c787871b1cae3dd47bd4e5784a6395a7bdd71910a6078c1e991232c7e447c18b80e70ff23e9c7d8965d06223fbc7bd868b290e1dea7bac27907661fe414f824b2b513c3e42983d304d2080c1af9351207e448cb1f815f2b453b5eb8c91f1040e1c6c1e9826905063c3cb8c91f1040e1c6c14183b30ff20f4c1458ed722461ac4a7086f10d423e9c7818f9b1fca3f1cb8293229daf0a7cb2d4e579e0603ec758471b876609f438d485387a618d431d86f12d3d1efe3fc932d1f6206ccb90971b0bea0afc969471b8ff203b4ba586a70a3a558a35dd23f04b50c5e15f8cf2840f5c641e982690d761e9c1c9910d0e36442c13f86cd03c6395c10391571dae0a82103d32d07a609a43d383932e7e1b4c36686d7221a03b407395a30912146c27c97390256049c32182070d42448ca70868b10a61efc2d885f51f3e3f047ba8fd10aca0c5c6894853a70a42848118f87212e41ccb2c8853088a417a72bc3d304d2080c9a882cd2e76448a38dd32d07a609a472b871b22ae0a841038fbf0d9a1bc27e7c34129293efe13483d30f4e0e4c7df919f0f913efeba493308e3703b472b83d304d21e9c1c9932d0e36448c88f82d30016049c09191d329e244143c592108e374cb41e982690f4e0e4cb9f910d01da081c7df966d0dae1b34369851b09f2474c321871b2006010401e8721213e1efc2ae8f4d1f9e48a47da509fa70a427c82f8f65245314fc16f8cd89caf0f4c3d3910d04d20e4c101835f26a20b3489197432e751aeeb8c91f1265a585c9148e572e3209a488583d30d763c3e8ab82a10d623b5e10386f08d771fe4b8c826904fe079488583d301da1aec28d84f90db23c3c35880fb1dae448a35dc26907a6073c0f195a32e721fe40f286bb0d9e448cba28643024e048cba34e57ae3247c4b0b8e56a453268c50a8a5d158628d41ce83bd22320d0498e4fbf81d2039c1e9826903ca078c06880232e721aea72bcfbf2b2a395a7dfc2bf14b1395e3fc971907a609a499680ed1f7e395c8ab82a10a3613e488f911d1e6a529c079966d1daf092476b4e5787a603b48e9851b09f2002c0f18e57276e59b27dfd71907a609a489080cd01763efc8ab82a1223e0814b56802324525d2609381ac9f7f5c6413480cd22421fe41e995a32e721aec8919745024e048cba486b129c212fc37886a10d163f947f78fa71ef63f1c7df844510a55d26b8c83d322461fe4b3697472e920954ba5cfe50e163fa2ba4c7f9268603b43bd87990d4e095c28e84f91dae3d940b78f86ae8f1a84345879904a63ac47ac816f1ef55d161e98de907251aee1348207053e190c36786baae731eac1688392ac2f0f4c134932d04064d4489180e70db65d14b0b910b04fe1ac40e781e503c65ce2ba2ca1514ba2b0c2f583bd0fa2) (q (ReplayFast.packedGroup 6 0xaec5fe46df99725f1c3b486270c8a1b7c693911d0dc6404416d90c08dbf349c5208a3f206a415c8298ffd0e521b1c35f930d11061fec36f86f120a95f1e60d8cb919d60d0c82541dfa06a414c7fe86c70066077abe2c8352f87235c86257c18b9650cabdfc5cb0c1d5c6eb8d9418af7b17242aa57bb8b5616842aa57b98b4a182abdbc5d10aa95ed6282850b167d5ece119900ead63004cb5857b1818e0a0abd7c4472f5b05dc83f92551f1d5ea62e497a8af571e0c3c38092a8e351c40c957a98aaa169430747c387521f0aa33c5b50bc2519cbd3d26b0bf956ce1e495b2af4b1fd43e255818b92435aaa7c3ab03c25602a4cc3ab071a553a89ec5c70bf644f486e5259a9321b643d69258af470b1409f43e987521fd41f4544d8fe65132bbec73b2f195de62dd97792efa16d4b978adc8d971f94b7086cb2a015e868d08602ac2f1fccb0b47dd87aa1f72bcfc687086d5e76a3e8ad4a8434f9c3959420ac5f0e740ca480586b62012acdc3592c5d47d62e2959a9dd747d4775473787661cdaa9cc2712a714e761e1939ca95f0eb4a5753c98b92546a29ac39d27910b461688534a56b018495a53f987364fe29e5c3ab2795471603091c4a2a316e48a8579587823192b13c3992f29197632e9626a7bf1dbc2be53498bca4f7c2ff414f8e825adc0a792cb2692156abcdc3bd07760ee463957999d96113c76c5029a0523cb41488f3aaf2f16e42dd89a8ab970e6cae55795acde065a744c8352826028c1d58285071a4f02741c0f301de03dc74440ff820a03fc74157938d2a190a75cc4bf1d7157468b1857c9d1f574474781051e495c66b8c9793020a3a4abc9d7191e655da6bb38ecb2ed23b62baed75d1db208ac75f57918c4a10f2bc7d255035d5e361d787c8ae375c6c49353dfa7be2352bc5c38706fe0c1277ec4951df95e260928152aedb073cbb65787838a071c4a855bf87560a04adf8284af0b176c3e45783877a4662bc0c5b90b6e30eabbfc09d07255df62dc85bb15c555661d69558aef7125453652b38a5e4acabbcc5bb0b6e2b6abbbc1bb126d5dd60398186aee7114c82e4d7b9af608fc1218e16aee356d40d1576f8732065abb3d76720c2111c83a576d83a60a02bb5d7671d965da62228eceaecf11342299058aecb16dc2da8d28aec716dc2da8c8caec316dc2da8b48aebf45d420d87ff0cd20c22baec22904864092badd75108395d6632f8420aeaf2efc69880a916793b1674380ff1d8958f61d5963caeab16dc2da8a80aa071794a815753918615a2ba8c3ad029201040cf574f9d0a5b3608396ccac770b24b1d574d8f160c2ab1dc38f059658eaba5c3ad2bb60c1c18281cf2b695d2608381011da55d1e8f6857cae8b073c0e8826084371a4c8f6821a9feb073c7fa40c18182008a959c2c92565574607980f71d5555fe2dc85bb0b6e2f42abcc5b90b6e2d3aaafc3ab2afd4b162dc85bb0b6a2f6280bc38702593fee043811a9feb074412d4ff1a0e2421c2268ed29d93199420d4eb98cca55e275ac3d10ee63dea759c05f00720232179c0392ba10916179955e845f1ea416392c4844b3ae41178eb5044a08f4759422f9d7209141178eb29d6b3ad41188ff09d733ae4764822104723aca764d01704463b2275ccffb1fea08b475c5743ae865d14112823d1d7d5d1675b82311fe55d0e8028ed904464092b9fc5f9038e46740dd8ad69d0b3a1477e80fb1d553a1607f81051d0918c63188536ae7716e42db8d2eae5b0eb4acbd10d2b2e0e4ab95c05f02355c86149828f1f495c6e45c8600ae3303cc07b8ed2a0530a4c1479028a9e70314a79571784564d1ab8ad0150522411ab83c5b90b6e16d46a94aeb86a20d2457556fd9172180ab7bc0730a0e1162b79c5e10acd55de0089576ad7f17549b047338e665afab70c5d32ded09d613a81b4ab9b0e8441a90d528265734051905ea22b543c88a9444adbf44543dc42e58e4a0b924e3d1b9138d5b662ea81a4ac8b0d6c1b082d2aad70d7c101928726a13d0e033916084eb0cbc1c94207840e55f4ab5827507ae17dc0d892bb040e5a1cabe91ab2a021ea4b2286ed05360ec4863910d07260cbc093964d29f63d0c31586d8ad9f5cac672561183c65842b5ec5d50aad5a1e1eb87a9076a4434b43471f87ae54dc154816a865f0cbc38f4207840e5af48ce56cd820203f474456c5933e06f452c4207840e0874b5e956aad130024b4456bd84ea571e1e59706aadf5b04b1554e98072022239bc6d30e6e1f0a7a1d5a3298d1b2e36596fc8e3f049c38f82d2881f17ac06b956e84eb0afcb508f43081e50d4895827507661e9ca3494592d7a53a41c983d32b8d5af63d383cf07260b3416393852a5d103eb50919d081d5ab62e985549e87103cb50919d057e3d0ab50c3a5259956ce2fa95b2ab230ec4ac8440f881e5a84ab555178baa0ec40649516ad434f1c20796bcad370f04b4d565d82725cb2b21c0a322554e9e1d483c5274d585e1d49384881f08742074855859a558a207c2bf081d07360e6885503f957b643b95ab923a5ad2ad4c39b0f7124463488910a573169c95c5599827a519aabec3a7259955be37597128f770e7c3dd556386be40fa172c12f05c954860be9466a9e31bdc34b440f840e103ca9094f128d20ed42ed87a72b8e0f4c134839329d2068aa97d4592912055aa90c207081e) (ReplayFast.packedGroup 6 0x1e5c3358dc39b86190a6f3d7d71b871a346ddc7051cc536b63828e509223014c48894a49b3b1dac2be4911852638e4224870b2fa10a4e71c84451c4907f63828e7e83f7043c0d9405384ae0a4c02981fb1c75014e1498257043a5f8437c82531c2e092470180531b8622343d48057268e489c78c91bf05160c3c6d68561243e39ba0fdc2570492094c14983fb043a5f8437c8e171c06014c6e187ad0b5e16a42d181cf03f639bc33d829103fa367418989111ce53676737866706231c0473641fb887e3672029c7ad0f52014c9828311237e19c40fd92b71cdd0a4e1498c678b520e2c0d84293843a092470288ef110a0a4c338867718ce5f6a149c21d04a65f8437c87ab0f520a4c73d9267061e36b46dd86910af61dea6ddc88d043a1be48df9267061e36ec0ff828b0f561ea46f394e30ef61a2c6db817b1bc5379e3d687a90ac210c4a174dbb8f561ea470d868b0ef615842bd84311c2136b618782531c2a0874bf086f9237e22348e78e7d1b3a379c7218f190ac2538c0bd8dba98cf09241fd80390f5a1eac2d185ad039e5f5c3218dfb0cd607a470492af258e36b2149c293087e319c73d542fafbe38fa73dc2491c010a4e12482931c02319e02b8e389203384402b8df885270924129803905261d744808c672fb1367612983fb04ae1eb43d581cf0d1a50bc3214c679202319c3878e1298cf0c4c3878e549203016c08787228ebb16a41c581b285270e3c1c5824904a60cd4bf086f90f5a0e443d4875d05422404149881705221bec6d242938f5a1ea46ce82930df6381a480c21d03fa319c6ce8467010e37fc07b8afe8ebb092410e97e10df21d740fe8e008ebb09243d687a905161d7470582911cfa1bee34686fa8ebb0924700824904a65f84148828b071e0e2c19a805b12025f8c04383fb0f5a1eac3d481cf01d655dc2b084330eba190c37d87130cd639eabf1c24904a60a441c7838b066a034c21287a91a0217ac9ce8925101a1c3c27057e1843a09244768e0529494b1e09092c6afbf1a2c37d57d78f5a1eac0e783f90cda190aa52c2571cb54ade14586fa839b0a4435681cc9c0b00e43d687ab039e5f5c1fd8e050cda190c346870b0e0a1c3c73b94a51ca138161fd87ad0f56073c70286430ce21a3495b97dd8e0a38aa702c6670cd65f7433b870b1c095f7638592b11cf15f5ebeb8e392f5e3892bedc6750cee37f2becc70f1bfd5f5e385870f2fa15f563828e3eafa71c3c72857d19cbe528c7244da39c02205c6d157cf8c96192471657cda636143499057cb8d02087c0c6887f29a95e961d497a4af7f55dcabd4e8d9e06040474657b389fe1b1c8a857af8c96111490357ad85da4d12118cea1047a08c47c857ab82765a0cb3341bd837a53bab76c6e5233157c63d495f0ac630e9488c5425875e1734a1254e5827606ecade94c5a27e5422a5ec3cb2dd942de2f883c9036123fe1d590eb2b5a1bd22bcc05b249506ae3c197af035615e4474c251205d15e62bc844120221e0c474477fa97a41fa0d5c7830efe4044bd7857911fe110483590b7212206ac474d4bd2f5a3b8a0d5c21d04ae403c019930b107e1be4474925520fe1a040c68f3d021e146428e81ab2f7d23a6985883f0df23e3c474831100a641fc0fd8465051e3cf247fc21d08821394a62930d04ae094492a902f20d642dc8078f8f00660c44029930b107e1be48df81fb216a0a3c99f8f3c8af35ebc3c197b30af240bc12888ff2f5515e6bd9878321221e0cbd994e52f564aac0ef8441007610842e897af04ae5f2410e90110efe42dc83f900f05b6195c0ec883f0df2489c474830f1f1e15e42ac90d70a5e58aa2bcd4e30f064044b1885791f1e05d47ef56318a9a4aac18f870d216153968088783088249547c794e52c615f263c18e6aaf674c54bd797b304ae528c14157c781da1462427c18d293e206c42757b38f064044771817f1fbd5ebe22081df0d0a1aa2bd5cee320fe112c848530da61a41faa62cee320d6114484854bd9dc6111c835530da0d6110c84849b3936626d41a089b0a4cb0164045525f80b6022a928c0250452497a8e5c0292989415e025822900f140d693285709e331a048e5464585b607620efd0550c8a077c3c1907e83bf1e0c35186610cb6197c35281df20aa41ac81a8843103642c48078443006642440488111021e3c64a5e8f3ca06b1e0c330865f206a415c83550c1a00e411485680332615415ea6a900ea0ab197c3c1906b0f063b8c3c187870d46077cbd7904aa06b1e0c80886612f6540463c3878320953ff62138ece8dbf0b6c83346458d4649420efd7ab0d461e0c0ef86450e6e3492322c1df0d4a1a8c3c182bb0e6e30c21a3c3d70361077ebd586a50cbe196c33086a30c8a1e1c3bf86850f064e5436f90111ffa2ff40ef834719593ff680887830d0a1dfc3c386a30cc2196c32f86a52f564e5436f9055181a0d0481a90531ffa1b1c89b50558f061a143bf87870d46198432d865f0d4a5eac9ca82bb0dbd40463c186850efe1e1c35186610cb6197c35297ab272a1b7c3b49011057630ca808c7830efe1e1c35186610cb6197c35286852f564e5436f876f20220aec61650118f061a143bf87870d46198432d865f0d4a5eac9ca86df0e9640441cd85e92832248449390d511724f9ca2282bb185630a4bdd97a9277230bc2729504a023))) (q (ReplayFast.packedGroup 6 0x241c1f68e650e2644746be81f31b6a0b5440149078c9607a43d687a91c2a241c93b8e00920f015c48342f3821e0bca6bec04326212716382890187ca396a463c38507160f8a1f2c661118e0f942878d710d3e1ea43d686f11cc6073c3d586430dc624021f2c8c71afa0f9433080270f5a1eac0e7869f0c86003cb7385a9084a16b43a5857d138a15946e08da51b260d8c6cc8e149b4b08a411f8e01049e38524e2c9c5057a25926ccc38507160f8c6cc43e5918e35f433080270f5a1eac0e7869f0c860e141c58e670f061e1c1f28e151b3308fc6c9c93b057e26da581c9710d8e256a480c7a70f522a5456686c71cbd231e4638901004e198492781e907220e2c3d4918f05462dbc6c982bd1605364e3d486e5057a2d1a5b7cc330dca2fba480cd7d004e198492788c703d2073c6f187ad0f56040457789550452190c3448e06918f009c330924f1afa013421281e9070a168c3ae810d034a231c34486851b26381c73e8d991bc608a49288b6f102a064437c8db7239e4c4c4804d938eba07a43d486e701ca50ba6bec5a90716361c0fd80271b0e11c40484a25804e11c40488391070a28926bac69f0c8535c63d687a70db1231e013933c83d335c40f480272d8e110498d88c71aea4c4c6c38dd902fe38520f4c8c703d22442260c5af0b46130c13d84c09aeb168c2d6950c9ae335c446381e91c0a38ea6b8c1e9118e361c6b7c44d1c7129c68ce973f167206e45704a2582220a1247dc4cf1b49231e1c588c700b216a402d81b491f3110404748c78882009c9b646479c72396c22497d08623009c1c8838503e6199c14241eb804e3acc0298391070a389cbeb91750d1a031c7378285294629c20f4c1e900a607ac713824b80a60c42001c8f911f61fec40d8003015d07ae0f48de7243e5f720f4c1e903d6073c3d587ad07f6370a0f5c1e908a6110497e805f1b0d07a672d8053839e1984b7c4027804e092c02981e91c760c04bea41e9804e092c1238647039e2244333866b118e1a540f581e918ce1eb42d187a90b5a1554512870b0e0a1bc473b4a259c2e47dca5248c780a6009c12587ad0f56073c1fc866d2392224471f87051c7522463d687ab07f65e4a03cc7a90de1014e0298079004e092c6c487ad0f521c1493b8d8c80f3009c12580791cb50c063d687a924ed01e6013821d0f5a1eac33a844d00f20fe433691c90602102e3d687a724421c3c3828e5129b239da180c301004e01e4beb8693041a082c226867511da2234a548561081605ac09094a48817370402a8e668603009c03c87ad0f5619b41fc91c9048e1c1470d4079804e091c10e80790602383470e81e114490c0603c844d0cea08743ce889100560c046ba817d08150c0610e8a25060200ac22686750f3a05f46b7840baf5e23bc4768885111a102ca6894a90b7a148c2a2847f0bce231a512c66b0f561e9c3a485392f5e44bc205489180f238b433580270f561ea43858e290e0a38acb1f94a680f3009c12380791b92383203cc21d004e091c448844d0cea0134015840b29a214ec92d88ed11e2223419d94a900f246d451281011b8d28960bf80fb1ae211fc2f385bd0f3a21cc44c870b09392246324844d24ad009e0138e008df709ec08e4027804e191e0298d8684ab111495741fd8f5a1e9c387870b1b0253646c54027944a35f401386f911da07f422682551afa087490382fb8c92399212ac78b1cd507f601386f911da21344428d7d144a08740fe82fb04aa5f5a0fec1fd05f70becbe7933708a61c1473d42fb8f561e9c17d866b0e9214e43c58e310817192c229922c83fb1394323840b0f1607f2323c6770c8e586ca6646478c8e117c3858e3c8c8f19b41c88385099723ac14242558e1e38cc3468dac804f012c6be821d004e114c226825483fb07f490f8e448817191c3248e791ca6533c7204255a37e39ea013cd7d144a087412a80270f1638c4015840a804f35f412a8e0923f6012c10e8d7d04aa23c419d925111da22348df88170cee499c18784cb051638ac6cf8d93012e38bc90c8dbd00c21bec70f8f1911221584076917d00f2009c6d846fb8f5a1ea437d4e2f9c561eb43d497df1c5d47ee6be82551c1223c419d84cb00560adc82b4e09af9e087499b440b8c961eac3d382fb0cd61d2429c840b225e4cda12ac04b1afa08748df82552fa635f4265828b23f5095610e804b237e5f5c6be8a2504aa38243458e629c131c2c02591bf2fae4b1c3468e08a58f5f5c34b94cf1ced3826beb84cb05161ea4a784d7d944a095472d4311afae1a347378d7d1b2e09ec1884d7dafae1a347378391070a028c14294cf14e31c1c7254a2580a6098c35081cf0cc25be46be87ad0f565f5c3218e390b520e2c3d4838f0b5a389422397c9066a38243538a7d144a1d542be8a709c13382c1c8838b0d4e4d1c1518e7d0522277a6bed2c700a6073c6c486610d425f5c6be96f90f5a1eac3218d790f5a1ea4bec93051c115f662008910adf31eb43d583fb2df137260bf8dc8a94b05f46da542f8dc6322a9a3c7a92c7d4c161c8838b0db60a4415186a713bd4b1e029869904c54ade24a8408a43f1eb473fc7a929bd39ee71c8e251cc61a34beb4e098de23632702ce5b089a361a488cd871c72111c71249019bf2386c48091be80a7319c0298441122249541fd94a504a6095c3d687ab039e) (q (ReplayFast.packedGroup 6 0x4ec5b4446f88de19d40768111021e3c2c797809509820924482901a89830444785810f1e5e135c83280950cea00e407684c100fa3cbc71292bb120a447480d868f25cd1306797890525ee406a237c70f20b9102e7fa89b481eb3da40be904481e703d475680f31e4d03d608080f51d25102675c8553034d0fb61d39518865319443ce43119faa3f242248fc284971c3485141fd8fb21bc20fdc4b10cc6106c2a7854b0f7a4964303851483d31734bd240318466076a015d32f004f00c4724802b07220e140fd802700565b1c3a0802700565b1c0f4866d1afa168c2d685592f9a4c6c990850f2b220d8c3d387a90ff229c46f441e980560e441c281e903f74c8425994c083d300ac0fd846b1cb600ac0fd846d08d635ecbeb81fd0d261a2c22f86710cda07a412a840b11da1be41258dfd293a38fa125c8ed009a1be473191bf1c0107f601581fb08d6009c8c196c683f700ac1c2866d0722533426541eb886615f2029c3a12206530a018c70f006200ac029846f1cb5014e01881eb00565f5c013804703f6023c02c89bb00a507ae015840108c607aa018c03100565f5c387824b03f738ec34187071c7d00c63d6802b07f21eac33681fb23925f5c344870f006107ee01597d70cda07ec0fe87071b121a0c6c641fb8e1a1c3c3838e6300565f5c33881e90f521a0c7368e0304f6365c012921b05e5014e26888fa8063133c737402b805607ec029803109ca130438686491c7907ee018802b03f638ec19487091c7907ee0fd8e5b06220ca43d68e7f1ced0ca601884e509821922188c703006107ee72d8709006300ac01883110d7a0ca41f684091c7607ec6c4440980a628946bf43ed865200c401583ed1c7610243c78e44881300ac204869f00560c443d687a90e021bc471f44099c2219840f480270f5a1eac0e784090c8608fc4dc44099c220e2c1c786850d12390c4838dfc87db014c194921f1cde00c43808310865300c4385831083f7009c2d4838b03f50c4601583111c3e38f413d8d95005e0ca471d97d5004e09ec6ca802f065238ec32581e90c92122ca688887110a206c477949f1b42436c6fe822b266d0ca613d8d950cce07a43d687ab0f52073c6b883291afe03ec1f68dfd0d12463c321850f2c7e25dc3718e3e87db03ec3d687a90452012c82b88150df246fca568e3e865307a4013839107161ea42389293249e37f471f82a316de089c722878f1c210c460f480270f5a1eac0e783fb00a609047138e6d04f6199c6cb88910c8600bc70186710d1a39bc14882f31b1200e402f8467011d0bce11480fb0096471c82b42418f5a1ea4a6f8dba83f7119c0fd8eb280631eb43d384c1188600ac7198053185900ae015803105e61d3c4808e4b07da394c4df81e9004e09ec3338243048208ac6c08e131bfe00e41948d7d062239542048db2937f1d3c0158e4d120230b21f6c243048236041f68e12920300ac26086611ae21d3c0158e4d12021c0472849018f5a1a0c03c474f8f5a1ea448094ad00561304324874f0e1a39b23a7c02b098219244808391070a26ec3a780a3050926ee3d6839107161ea437886f70d1e0a823a7c0310056109401390db137600fc4df82430e9e35e24dfc22b00611d3e02c810b0e9d26ee1158d909203133c01584c10c921c3473b440985aa56ea179c02b09821eb43d384091c4e198417984091c4e00ac71087ad0f521bfca568e2a8e9f11cc0464409805638840188027099e13447158d9f21b608ac6fd42f38db238a2018c02b006213043d687a705e64c7471442f3805600c471082f30e12389a179c661005600c471087ad0f56073c37f8e2b0d064d1c3214031805613040f480270f5a1eac0e78c3300621984615848f186230a2018cc3305e604bc01584c1004e168c3d385ad006219ac2ae84090e12394c29f89008813392c738848f0a7e30d2018cc330ca20bcc018802b09820fcc0f480270f5a1eac3d387a9039e35cc725848f187626fc4dd8c3d08121afc32188830dfe19c437c8e6f0ff647243458e031ce61d3c9134d738e1630ca621d31d1c9930ce01584c10c92397a179c0270b4616b46da93290aaa0bca618c9bf1ae930b63858e4a85e70bcc615c02b1c91240662186c718691e7601792b68c931eb43d3931c85e736d401584c10f5a1e9c324848f05e6198436c8e5e85e71244247802703d20bcc3ce8c2b080e24046168d971aee0134bd788f1236a4cd2616c27b1c32362c0bf8ddc9203009c2d4838b0af206c23cec02b084a11ca179c027265200ac21281e90f4e35f417c866705e639e2324c027005613044df81e9185210943d687ab039e11cc3308d7485e711cc4e242558e0a3632100c22b048237e2015c1e905e630b461889011c4a38541208e151cce35cc32486750f3a4ac447788ed110a1be44468255005636d46c382011c021a4c3d687a90de236ea100c0572466080478c8dc1061e1584a7148bfa28217f2015c675005648b40bb94a90812148c2f3847f0b7a22fa618c2f31cce39943be8e6a985b0bcc73387851cd527166188c2b0e562ff21f2c1c50bf90bce712890107ca271401385a9071606cc17985a9071606cc325874b084a07a401385a90f5216b42be8e631b0e090c61690db009a30cc70087550401241e19a822d236d0f964e283e5084a07a401387a91cb6389473184770072) (ReplayFast.packedGroup 6 0x172c14d82aa90ff0fec48f90010caa11044b0810f02223cc4786881710fe4c8a48fc3fb07f2416447c821d0caa095c83a844f0cee41c44df80ed021e044448f49bf87f60fe482c88f90caa095c83a8979889e41c4220896187f638e483f892d9116147248fcf0d26063cc2483c3fb07f2247a47cc00f002e23e432a477f8efe417422290868eff112422190608cab1dfc32a8907125924be9358542925b19541fd83f92072111c819490782fe24ba3bfc3f907f61954bb3878f0efd220e2f985b08eb31ce4357465587f60fe432a976b137e3b6236eca8b0d8e2b0a357c3f907fe5ab232ac3fb1ffa27044b083fb1d9e3b7c32a89790dba2ac454d853b120e178c21487cb12c22ac42da892d110613941fc83fb2ed63b646c18d8507de1dfc0d591a50fda1f9477088d511ae295c55b87130eb221cc86a839b0d5e1ee2498c1bf0149241e55e86390c66241a36ec63307f63b7c76789c10c720ffc5408ee10afa17cc3788edd0e2619f432a83ef0dc624c436e875895030fe41fd976b03563b624bcc62b07f20fecbb58ed90c720ffc61a85550b3a174c36c8edb12f206ac2be49c187f23b2a4dfc7890efd25e654286c7156d03562f980d492c30fe41fd89111106222c3bf492f87f60fe47db8fc3088e3ab2483c6f10dc63b72441c3fb07f2220c7658ecf08863b4a441c3fb07f2220c225845120b1220e1fd83f920ba111c838479d8fda5a822b5c3fb07fe4f7a25bc5d70ba21764010800f02a626a4553813b1b520fe47a483fb1e96172c5618ab70bc2148c0c5892f088216cc1f784f508563d342fe9467096a12dc46a86551ea63bc445d88730f3a1abc2b588830e261fea480d195030923ee05287af0c7218ac48089070a1e1b6447d8994920f241c0528311126e146c25b892b9dfe03ec7564907814a0c444d18471120e146c25a8fd70e163f52483c7af0c7218ac287808702221b644ca89790bc65ecc1588395221625fa480c0a50622268c325c4f51f910c4605287af0c7218ac188864b0b96173c36c89950d8e13ac7e5464ba3aa0c463258311014a26442e7874f14fa18e4319890111161bc4b2d49018c960c4405289910b9e1d3c53e86718c7218cc338464b814a18e4319850d0c9626542e7874f110e2a54338c6f10dc6378a325c7af0a1a18e431586d90d8e3fa46ee888a862319c418883fb1b9a11143258dda86233f7c44583fb0c960c42445c3fd07fe181c30485b0902b0fe461940a587f23edc052864b102a11147ea481587f63f0a325c3fb1f86192c7ef480390fe4c2a325c671088e1104319862b03561e243c78ead1fb63f747d5867d0d52087412b82511f2a3e840198057062654fc985455d8aba56f22eec2c70756500a29ec8d70c0514a638a84cd8a525572194c5c727da530a052c64b014a0ca437084cd1542063c010800f02a604ec7b144cd814a1b841948aa12e4e289433884cd0742171c0c7818b0f5e1e7c31c862b0042005c007801d0a1e2a1c2ee86d908fe5114363890f1232377440790f52b7a177c29e88728dc3192c3708fc90c123f7a370cdd9110d0ca640a83288a970f4c0d8442f83c20a0a194c42f014a0ca4614442f87f20ffc8aa888518690ca61fc80a5099a0e842e38021002e003c00e83290a1e2a1ca228919101e56f4097855b0e824e6c50a4329814a14e432587af0c7218ac4df854b0db204d6363908881ab0fec1ff94ba814b192c2e390c31502241c338864b099a0fbc1fc88d511ae452441a90d5120256f4a0990dd298604bc05183290e4a1af4441888b2d521314495850f12c21afc05285e301aa1ca4505954f057a270206ac65510061fec09a86e101aa10bc2704a818ce22a0446b883521aa504c24a94c29503192c2e390c2920f192c2e389070c02177c6b949078ce20fe446b8901120e2a026b9c3fb07fe18042f085e5150a52ec54a4c298042005c007801d18522a1a621c0a926dd30d62e896b69867389487a4c31913e125a325c64b099930b641b88b50a8526fe550854b151522461de83de8c9713d427283f907f611cc23a8017001e1a9c0448891137e172c32549bf8f5e18e431586d9031e0084007881502a60e844df883d123651145408c2b82763d3a4dfd413014654544df8a80912313943d786390c56008400b800f07f2007461586d9150e2244363906298570fe42a58aa12a2a20f448d94c30d7a4be24dfc891137d30a67e7896a944b25ac9968a14937f0fe44df849389263eea4dfc3f91df526ee285895a920f20d486a95412b7919d63538088899b19d42668a6e91231244247854e8abb446ca6144cd87f60fe47db8fc3099a235c41a90d50aba504ca6185d12ef513364488a750b8e180c26685fe8ceb224453a85c7031e1ebc1fc85391f6e376448088d70c0617fc27285df0cea177487a4901906a4354ade853f21b9224644885cb14da1ebc31c862b0db223ee3638fd6912318e4319943314fa1bc43718de3110f17c487a481587f20ffc2e488150aae2216392812f2b8520561fc83ff2f791f6641e94fe8e9f1ea42f790f48abb0fe41ff883521aa56f486e812f0e4a157233ac64b0b96178c53a467187f23eda325c3fd07f2520426186bd0c93028c2a7d5d72985152e1fe83f907fe17442aa93b909861c9435e80a31d790c9601a958a86430c9419044cb827a04e45b944c19802))))) (q (q (q (ReplayFast.packedGroup 6 0x182423786e3217e1b1c53684710a263ba458180d101f23c7a237c60914fa2a5423885130d8e3b9c0808976853717c431c862b06a61b640ff83fd07fe183c2d8829b07df009c1c8828086a707fc31c86330de200b41fe83ff0b96143453e86e30be2398c2d841ffa3fe07fc56686e30c2618e431986f1151e13ac7e69041135206e43fb8a6483ff41048ea83110c2618e431585cb0db21fdc1a981ff0372292a1a9c99503ff1b1c275908883570f9c016835303fe25540d58a4314f2070c18841ff86a606ac31c862b07f6003c1fc801d08e614341f386d907de11bc5258a650d8e12543d4874f1116173c06881ff1319125631c86330de229ac37190bf1cee222a237c50d057e0fbe4a8895b12e20e6c1889445121e2474b5a89770e9e173c0dc893687cf17343d3888686a706ac1fd83f90582144c239431391163faa160c02d14864de415a89de835706ac315863d0fee17c41e4860f07ce17342e483a30e921e6a14dc385111506ae0d591ea83ff02a478e41ab87f6005c00783f9035611dc28983670111076e11b821f204907362f6857e835700b40d5895506c600b41b389b90c6618ac00b800f03e61fdc1ae8219237206dcabe8990835714440d5810d2a4506ae1b383630c7218ac00781f305060e9413f86d907120fa20c6c3c9266502b612b86a880af0f1c8e140318be200be2e7860e805b02b41fc865511f200b43bf82510062406c02b8259005e095c483821d07f6063498683f90f121e0c833906905b6473c189884b06a506361fc865511f202b4016877f0062096401783dd1f6d00c61fc80ad005a23e432a877f04b200bc12b890704a208741fd84430066407c02b930d03561e2484781d9211900be8198443207500b601688f90caa00bc12b900f015a00c402b802d0caa23e40178251043a11041fc906b1cd65354be5883f1e7a1be408791bf053642d2018c02d0caa23e4474802e805b00bc3c1878911f2195412c825104ae00b4056821d07f200c4340805703b607fc4268841031a3ffc81990670ca619120c6c8f9043a1954017825104b211043c180ad005a095c3c480310d02063402b81ff109a21041fc81db07de1944a6a8df11e563fe4805900d021e1c4c189829b039a40220ffc6390c6646fc0ff828b0582473c37a9714858318e431986f52165076e8319007215e4114856803303b3200c8e7418d815a23e40168655005e095c12882590f121e0c0188681043a0fe40c6884d10820764860906283b302b447c802d0caa00bc12b825104b21e243c180310d0208740c6884d10820fe426b81db0ca60764be586df2065076e05688f9005a1954017825704a2096431987890f0600c4340821d031a214446686391ff2402c806831320121c4c3ad87cb0de100c61f783f9203640547f99027205640b40e58659006600c416d87130cfa20fc42287fb11fa1afc396402f87f200b4056802f088a1c2c831402f83b602b479b802f09ae4292017c02d2146076c79b83f920c202b447c821d0caa110431c86330de21bd4145846f01da04447ea8f11058200bc24a90250d02213a160c21d049a0924821900529aa210c42c83dd058111be28c851d0b961d3a0edc1db0caa043c40d8441125a42a20fec77d2355076e00b8655021e007407580ad088a1954087881b07f211040ed9065053e0a6a0edc02d07f202b422286fd20c500b632a8441005a044425c86ae805b11bc25a844107fa0ffc43f85b111ce21bc1fe846f096a0ffc40a887f0b6218e4319802d214a17dc378402d88de195408788f901da21bc1fe84b507fe21fc2d8848b015a087431c86330042005c1fc825704a2096448f802d1e2a3c1478492c903fa1bc4ab58f170be605ac1898979146100b604a83f9005a3fcc3408904805b00b4a4f881d108e076ca6a8617109e406a48fcf2f1e763bbc7958f2d25924c1c145970490df205405688f9043a19541fc891f021e21bc12b825109ae3cbc7778f2b1e5a4c1c02b94b090df21bc056491f87fa11bc25a83ff10fe247c2d849799e2e159477b49618ff23f7a48fc44111cf17c428e487f870a0e4442bc02704fd205623784b5015a111440a86390c660fe438290650de21f5c835446f88de215a437c4d71e6d215e22086ae90370fec1fc82931cb51abe3158d7110fd11be05688f90caa0fe440d846f1f6e3e5422282571fa911be40d86390c561b649e1846f0d5e403a237c8f90caa02b410e8021001e0fe4129825703c2054442b844508dd215e821817b1ecd206e31c862b0db20ecc0eb827f07121954087844124021452357c6390c561b643d3844111161452056c8f9043a195431c862b07f6008400783f920b2215c80e824904a2400483a8033089e41c443788431036239c076810f02223f0c7988f0d0e160254a4f907f20ee02b4245818f03221b647b087bd0d5e054a473c65511f20fec42b901d04a241d41fc897920b121fe28f888b276921be1fd83f920b200cc473485787f60fe482c891f200200cc47c821d0caa215c838844f20ea096481c8fc307ba41fc0d5878920fa41ec18982db261621bc1a9485787f60fe482c891f2002196447c821d0caa21fc83a825920722584076810f02223f0c7988f0d07ba0a3c9a588570581258632a8441002e003c045429b8c8218e4319862b0042005c007863d003a147428c80eb0de2) (q (ReplayFast.packedGroup 6 0x268e1b587b891f7569c3d389068c2f185c56648e9804e0e441c282808de30ff41fc85d9019e130a36ec6390c6604d437846758bb21b7225bc1c52eed11d61d383e2826b06ac07a80d58042005c2fb83d701aa1fb44dc40d5919a06740e380d507ae17dc31c86330042005c09a8a310dea556c3b495ae826b00b406a88cd07ae17dc2fc8021002e04d40d8815b0e3e1f944d188fb08ea12dc28d413589ea00b42fb87a90bf218e4315877f11d21b6428d847514f204d453644758c660fec00b800f07f24a0433a84749463039495d49bb89fe26ea32ac6550c0928962dd892c942b0d7ca3249ed91aa180a4e5d12110f10c4618891aa938325fc05289f4933716ec2da899a937f13fcbda49b98e3e06c24d4d66702764d7a4d1c5f90535265644f88da868f1c7c1a34979884e13624b5c53b10e5256e45285fa92ab46841ef492d8376241248fc3d70551241e2dc85b7151d24162fe88f9a27e14d2474c5d921e91b7e0ae97aa868713ac23f936481eb23a450a80f514ba0d0c4d183a707f20ffc9d58a35058a0d1447c86df0fe62b0cb9a8aa10baa155236fc0f50dbd23e607a8a5d0686268cabe80f514ba0d0c4d183a70f164792474c0f514ba0d0c4d18859874e14fa426c73b0fe651a207ac0f5109a070c0dc885912d5213607a81c3037225ac4d1884d142a0eb4a7986390c561b6415a89ed0186442a426c0f5109a06e44d1484d85aa0c4c42648cd8f5257ea443c20306be097243fd39912360dccaa1484b8e563d5a189c021001e0ec418946dd818a130a189c0c32d7e055c0cf40f581ea18e4315884b13460c4c43f8ac307360e7c52e8a15144a218406186d90dba3d4caab92e28627212c4d186390c56008400b800f003a221c1898861150e21fc56186d90dba51147f4890f0fda2332473c4eb284d233648e884b13460e9c56393ab227628d243fc887109621669e189a28627212c4d183132786221a189c88706262164443884b2d7e268a42cc2d51586212c4d186390c5618f455087490e5621642ec936086272b0c443884b13460ff41fc8a150626511454585d9018a1324aac86bd2b3e2a82189c91b1022297456186e1146a243c48e887f0c7218cc3b492bb0626556a443c96b040e221c3f9896b1096268c31c862b0042005c007801d218e2a1c36c86dd0a06222e28d8fca910f56544b5487fad6a2b1a437c51b1f99216636c86dd1fcd2146ad58832909f1f947ac481b858e206a425c84b068629741fd83f9005a29d43538477010e213615f896a90970d0c52e82bb13950d0e1a189ed108e0d9c15889ca908f0e948f24343a78e0d0c422c35d25150d0e42289cb146a196450a8343058a063c07a8021001e0fe43f98ac30b8e4fa49cc8aa10e4a05442ad484586ce4a2a421c3a306c60f8a32cc3a30a7f0d8c8f240f581ea04f429f8aa081eb196400b80f5001e02244b58a15144a58740e18a5c8a7f1964422853f1345196642186591345210e29f812f154204f450a83ad277d14fe097853e81eb03d44e583fb07f200b453a86a708ed03d609780f5108a268c421813d0a7e2a82421c0f5108a268c4b58071142a4e3c421484592d604e40db8a24908725ac550813d142a28940bd81c314ba0d8c76340f5825e0fec1fc802d14ea11d423b850f0cb2268c29f8aa1027a285407a94590c7218ac36c86dd1db514fe1fc83ff2d7903d632c89a3005a29d4287812f07fe53f455080f528b218e431583f90db21b74856853f20c503d609786390c561e3439d86d90dba03d232cc12f07f2196409c855b0e8228520d3c3b5034d1cb61d1872c903b1764a2a481b8e760c1e1d78306902b0b1c1e8950a9007111c75747fb860e0e1c1f1477f8f4e176c87a475ba9f64ab23a7d10103291cb61638355060d1b861cd96048d5f1b84b5086af13451b860dd81b90dbf5a8452e46af838e2632340c36503c20c22338d13f0c05196609d8aa08cab029409d8aa68ca70f0c9a4429b94f2264414d8a748ca313d4bd34645ae2645244194617814a26ba2b5c8d721aa4f9a24ac3d12b35123627a860088df140430043e78bca50621a9c1bb027651c2189c0e50de906760d58a5d033a29942eb8a4b09fe176c4c685d314a216cc1898a570bc2148c2fd88d706a61f94535847f29090d4e2d981ab14ba067453285d7149613fc2f085fb11aa174c52885230bb626340c58e6928150c4e0d58a5d033a29942eb8a4b09fe16cc2ce83fb07fe03542be856b14d61d2c51185e507821f3c160d1970bf50676160819c86231e0caad42c1835629742ec898d053706ec052419d853606ac52e87af0f3e16cc31c862b07f2292c36c86c720c6397485887f901aa295c2f085fb11aa235c86a91bb298626342ea8a510a4614fc4398f69091a0674789429b835613d452e41ff8a46295a0d5c3e703fe445c0ff81ab0c6618acbe0829b0a261aa416087eb0c290a6e0ff86390c561b6414d87a9111642c214dc1ab0a3211c400781ff0536007406887a9005a2c0c44583531e060c441898a8e86231b1c18843539606003c00e80d11d1a03f458143138dc22652188c0a913510a6e2e7874e83ff18e431986f1035600b40ff829b14f22b3423885130dc625c41888353020219c418943539b1a222a188cfeb02023ba214dc3110c7218ac1a986d903fe18cc37881ab005a0a6c007801d0b9e) (ReplayFast.packedGroup 6 0x43cadc4055846e01546c34237804e08dc1158dea80ab16b42d4857d004e19cc47788ed10821be402a8def1bfa4c8c40b8d951b4204449774055911a1be402a8e011b46370408792b4892312446c391651cd61e142d4838b1bb206c40338327071616a40d885ad0afa45f40bc8db4892316a41c581b100ba09341c8838b064e1242339d3370d3a19cc70549379b0e115472449318b8e589a483cde30e0a376a25ec5a30b5a4a6a179c291004a0bca1f7c02707220e1413f84bd07dd23ee4668e5b0e1e3922466c78f1cd521be37386e31945206e373942e8923024424895688eff04449764759806e497a38bc12521ee0dfc0d146f189ee430a36ec52b0aa9064e09d81928d5f003c1428281012e45b232ac3cb2d3919061c68383060518f602392fb25c918ce34290550d51030600780b50181132e00780bd2365130626584c08c2f003c33394a6896f12dc75782291f4512de121822b1d4504d62b28fc281ab50b4493402d91660076a149458801f003c5584017923222e4862400f801e005c09a9786801f003c09a80d514d6179400b89510a16180c46a891d003a12dc3e8401d826a035453585e50a16180c46a891d2a1e277436e8a23057a3dd44db400f801e005c06a82bf12ed003e00b83bd003a003c4b885b9073654449a488d721aa1c043dc400f802e003c49b86dd0efe0ad415d8941127600b47ba86031292235448e937f0bea25922efc87d11721232052d5ab13d900761de801c805b139437889ba803b1794285801d0c05008648e939c801f04d400b818f1502008400780a502a600b46158a50805b0e6405280d5026a005c540802d12ee2ab4b33883511ae12362858602805b00b40c78021001e02940a985bb026a005c540951111ae238441a88110a6a18ac19f83992cce0d24505881b145900b605280d5026a005c54085bb031e185c0168654814b04d400b8a81014a12343ac82bf12e1123609a8017150202943ac8a6487ff03941e9915687fb0e5c1a683de87f30f4c9ba402da27e544200bc02d002d07fe282819d8582543a0a7c5f50ce9005e00b8ab081eb17bc3ed401781ea04d406a80171486053c36e84b709ea3f320a7c13501aa29ac2f287a10bf21b74272850f096e292c7f58ddf0b6e547c23f87f923322354439875914462944a3e81fe802f035407a819d0b3a177c246814f002e4d8430b4017802e17fc06a8759155a235c41a93612cd226ba0a7c017077a17fc00ed40111a9005e3208021002e003c1fc83ff003a18cc0a785570eb205441fe89068c675d541fe899a891b035407a8a7d062616e42dd85b714f22644a2e8a6c86270ef414dc6e32691067606a80f50cea067453e89df077a0a6c53c85b90dd64d2214dc7a70efe43d44c885b30ba60e645379511035744fc6b8419d8cea03540d587a70efe43d42eb85d30bc6067446a88d7123a20d46ba9669155a4e744f341ab81aa06ac46a88d7123a435414d83fd11f60c4cb5a89f886274e74566839b2bf21ee41898725055a1af4a7c89d0853718cc30b41ab81aa04d42f185f9033a0ff4bcb86010ff235ca0cec8fb091903d609a81ab01ea0a6c0e3819c85374d8414d43fd8a1e0ff2315c399112112de09a86e314d50fee2d185a90c210a6e09a81c70376263209ac63d026a06ac31586af0fe600b409a84b7074a06ac31583c907c61abc1fd83f905361e3c239810f08ed18f61d28021002e063492293ab02d518e636c8282826b06ac07a84f52d421fcc3158135035603d425b85e307920e941f197970c020d9c46a8d77123a18ce9ce89c08c5712dc31c862b10c24f0c3194135826a5a843f986168c671b641e484b7074a0f8c31580c3062648d4141842f1af912de31986dd0c7a362c25b81ab0a361c5a31ec4b7079218e4315801d0db218f4437888b8b3a55ea437c633096e18e431586d90c7a25045818c2903561b7446689770dca146c84c463d874a18f225bc1ab01ea431c25b8633218e24dc0528d9f12e118ce0d580f501aa30a46cb81ab0c7218ac319886f126255f43f986d9152a222a498c021001e007406889af0c2e2adc3f9961702a62ab409d8ef490df431c6cf86168c6721bc8638d97079236941d286dd0c661fcc6cc89309b4b4f1c19889309b3f1fcc1984d9984d24a2c9d583672b1921be3718d9703561b744374d978356071407a4d938fe655f2498c1ab01ea142cbcb86171b1a24c254aca950d8e2b3231ec63d251536462f2950e9b1b0f0cb7649f5878e448a4bfc0c304fd24c64bf893113e911be2f2846e9b171fa48d54d8987521fcc9664d8586d64f526bfc363219935ee1d391d69af30ea4b874717835603d436e89770fe61c5a6bbc3c90dba18cc07282a7248a0a941c1932b07c535d64d7939d12fd35ce36e83fb1f8e133c7f54d718376599a61ac8090f7130ce84c8705212530a60d584f501e92b1e1e186eb01ae4e5a561c0271be12af62df8523027a508255bca95135e02a44bb4ab1835603d231ec3c90c560084007863d11d209a414083932ac259140f94aa781ca3b02511c3bd0782288a550c3c123312a6e0dd86710a6919d6072927489230394b46448f8922123c78043fd87fa0fe433a4a8f867e4c22545d0c70a352a162e88514950306fc0e0895094eb0e949c94a5d8fd20cc252bcfb51dfa3f2a51ac12f0146064a4dcc36b2889))) (q (ReplayFast.packedGroup 6 0xd047024e178c7618b486383b10db25db2709c2b713b138463f5944e9c1b478c48691529c170ad4429893c9c135ad450d4e078b9250ca702d5cd2da91aee0e8800d002a073c35d971c9c072a8c4cb8aad155137fe3f5891e9bfb18d400a917a9bf71d5418d4df983a207541e781690ede0cf26fbc35f0d4e1e5a6fac3d50de937ce9f390e707f937c62e4860a9bdf04ec09e89809bdb14343054deb8fe2546a6f3c92727a937963f893bc9bc71ce486b4ddd8fe2376e2e6951a9b9b0e740dc97229b9315f42bf874b02b647726e2c5f3233d370e1a28349140136f6006801f03aa073c18283030e82054a6dcc7a7076a44326dbc50d208136ce50b834d14c136c60e881cf1f26087c7ce431b858a0c6a6d7c3cd04d20a9c1d88393059a0b3c30b80b70192008a6d6c4eb277536ae44692ba9b53080c8c040ff9d0603fc74880fb1dd9369e153875d054136969968b429b470a9cb4f888c9b43004400380d09b375a0cade43e987920fa26ccc2492c41365e36b953c9b2b1e7c2df8828936f17c44db4d8f87a64802322c64529dd362e21384e09aef0f4c07281ac9aeb0f4c540482588fe13b4412889f101a042424c84db00da100421284769ae71fac5354c35874e173c9a78c35034535c60d9964f102d35be2f089dc98cf0d9c23a47758a6605842c047718eea1dc42674c35a16e290ca9148098bca16d440493e6985749ac2a2461784d2185a614c26922ae185e150910b0c2e09fa606c4270ad12ff635e91a28e9f0e643a7862a97df20d486a96ea96df1564a558554960717c44404acd8806125a55bc4610f2d2ac623f89958c02265424b4aad877a2a560dc83970b8e5c8a540c5f12402003c0d84a7d8d7a513253cc5970ad129be41a90d52b7a43bc3db41598bde17343ef81590fc129b61de950294d7173ca234a65849e0a242394a51864e55a2139c27304f20e4a525c7c50b3a1f7c88687629487025c01e800e945b06cc511c37f0349282e2e685f1076a068c9a79489240206c404b800e93f30ecca4a8737228a1b3426741598d164514358815893db1da4a8949e780ca10e24efc6b10d1a133a38cc71923121d224eec5b50bfd27460dd8c2a938b148c2f0856893830e3c3d38385004e0c0c3a449bb8bda4a124dbc5cb0a2218424d7c3a92971266e86f93769323010475c84230cd21f224c6c6b301361222007c00f21b10fb600783ec8d97003c3654977801e56ca4b8c00f2ee12596007974a92a3003caaf4949801e576a4a0c00f2b2d24ee007972c926f003cada4733801e1cca488c00f2d2923ee007955091e3003cb6e48ed801e563a463c00f2b89223600795a29113003caf8483f801e4b4240dc00f2a591dde0078776902f003ca8c4763801e22223aec00f294d1be600787628d3b003ca434673801e4562326c00f27fd191e00793e08c87003c8e24579801e4742269c00f239105660078158899f003c3214023801e008a248d1710c5e12221f7c5f30ece1f6a19dc33b1e76134483c433b899e134c79842dd80b601640d7400380061cba149c05f250509562dc85e5186908ee8718b31036e2eca100c5bf284107ee01d841c811b0cec6e240558042243a025c3ef03f6023402a804b1c4a45940138df11c2a08ec3268e39240e23bc42094d483f7023402a81fb00aa02348b286991c723814385864683f74594149408d80aa012c735808d092224dc7008e150402361c0138391070a114c7328e250cd207ec47582868403009c34c82611b0e009c1c783850e4a0c14100844d1be238e4014825526160b7441f92550df248cc6e0449180aa1a640258027011a098410083850b461e9c1c785ad09220c1473289c507de155225ec4b126ad124602a86990096009c04682610402124460d804b00aa080434c8027011a09841c7838b1cd61df419a8c0d06923852248c04b118d0bee1a096d2811b01540258e6b0922009c34c825d04020e141c785790606023425e824117fa0a4c92a82fa897b009c1c883850f4e1eac1c78579060616b42d1808d0aae1d243318280811b15e402d83850b520e2c2d187a70f5200ec25e808d07c64f743fc44919c2a37640ba8dc084ab095470a433b9b8e0b6c6f242fb871e009c1c2830515860b761c7838b066a38547008e670442528202ace5b05ba012c0138391070a015432d828080ab1eac3d6805505f618d435442fb801e1eac3d680552df2190c34483ef07220e2c92782a30f52244440d8e6280ab003c7fa805485bb396c0258e6b004e0e141c782dd0f120c1216ece6b0096396c633878300b60b7417d8dd907ba385217dcac307160e141f187a9198a16a41c785ad22e615f465f8e151cce08cc3aa8bfb19560944b7f42dd8f12009c70a8df104ab0b6c7324241804e09046f68df505ba36aa120cdb905b60b7c6d742378d120944b1040558d424922025c04b119a396a025c055009609046b7404b9cd61e2c17d87850922009c466805500da097c11b85a907161ea433988f10676012c6ec810103662bbc07286f68097009c1c8838b0f520a8c5f78b6f1c0237cc15b804b2395015624888fb00aa487c12a83910716487c151875d00be49b202ac8fb00aa361c272870b2fa20a4a02ac49111f639ac11b80270b520e2c3c5878505f619cc47788ed10821be402a8d8f1c1637dc72188172e2e4c8c6d3828b1b36) (q (ReplayFast.packedGroup 6 0x2acc51b97228c7f070431f8a0910961814a728835141a21e43708df913f518fe0e097270b76070442586051b9a20d41dc88d7145254246fc8a9685ef023470f83d9157e284454e88df2e4d023617b83d91b7a023217bcac90e9618fc70f89cd03720f640468359067e003400f8a3b02a6273c39282f70f16570c71687db15512b2670f81b91c6618fc70f8ac913991f6e2f687da95930f640468359067e0e64006801f1476054c4e7872505ee1e2c6fe8e81076e44324e7c3d9011a07540e7830b06fe38c41ec808d06ca273a51dc3d9011a171c1cc85c90e82435c5f7812f10f21d3c6ff96d3147528de1de83b91592371c51b4da38e4a368a4e6c3d9011a0d944e64e338c7e387c1ec808d06ca1d9c71989cf139b0aec4e649cf9c760aec4e74e3b867e0eac7164e338372387a718c7eb055125461d58e308ef701cc22d463f8ef60f5c31f83d9011a1ea4316863503aa25426d4c3571b511dee1ec808d0ef60cfc6de4e3183aa073c717c305110a0c0a710c2bf12d91dee1ec808d0c6a18fc710877b06b236f61d58dbc9c43387c0dc83d9011a007c00a8e2102d6387c1d58e2f146e2acc56487551ef138be1ec808d1c5a38bc55c4e2d877a38b2717ca3b02ba366c554c1d5039e04bc09d830b0e822aa2716c39903aa073c2e38dfd2a9a1d3a710c1d106b226ec19c4e1f9c420ad470f4e2b87560a1a714c5b90de138960ad92249c430afc4994e1f943e25ea4c0c981038228426f9cdf306e65cd2705c2c52e6938260e881d507a25bfa701c5b92bf137f6b0683de9beb0e64b3796689bdf056c2b44dc7879e07440ea81692499370e2f6860a9b4704bcac04a1f83a2074c1e989aa94371ea41eb910c909737bc4258a08834f176c0d349d39b8627ec1a68a1e9363144c90649ab81ca0a82115cff3045640124d2c1d303aa267e1d28392932f1b5c1d9976c92bb1cac7b6494387920ea488648df91be071c0dd898891bf267c0dc8a588e931d24763817b1d2d1d2646f81791eb9102e205817302f23d02205ce9702da3a7a1a3c5f126f90b7e0bf81731ef90b6628991ea846302343fb8e29011a1fdc1d28ddd03a6073c118861305b25db425c827e85b318ec31681d3039e5aec36c8286846302341d28ddd044b18ec31681d3039e5db4a6b827e811b3774006801f011a08c416c894d140208949e98151131204e44d2422594c22804316800d003e18fc3a48157044a293216cc2d9011a26c216cc40b046202346ee862d001a007c31f815105b21d2416f834726f20ad44e94347868e04f4425c139132d0d1e7ab872b068e380a16fc9431266257409c884a85b3102c04685c928660b644a18933155a25ca16cc5c92866007c006815108160e6c1189741134a368c50d82d905be04e44d5834d21910b7e4c08e090b8e248438595ca85b3073c7f082d905bd286e2e48a1a9b4708c470f4a1b8f1e1e243c190d71376484216ccfe505b23e5a16fc6e314350b6616c82df1f5a1e2c7f149a58b9250ccba082311bba3d647aa8da3134a3d426d1c231039e3d142e481d10f1e1e243c18f4721ae3d5c6e189bb05b60ce44fd49bb83a2005400f81d52cf605aa4d2c63b0c5a1c0c37e8f4d1ea6144436c440b846202346ee800d003e285c4b693d302a2269409c840b0b9250cc56497410dc63d52205c231003e00340a8840a936b172c28891d48817377450b8aa3027a3d3a118c08d0462102c4d8c5cf28664f4c705440b846202349e9894c846302346ee800d003e05444da89bb13620d1c1188da2868f1fac1a34231837226ec9bc89d90272371c31d86350c5a1f2c372840b0de6172c1184dc794c206e44d24da394ce06e44d549bb929a06e449949b5940206e44c0440b881624cc4d8c98926f211ae15a897a881718ec3168aad027225348ea97410a221b8c118c6d9148e1b1c7b74225827a212a046cddd0c7618b400d8e250fd617c40468225038638845308a670b9e36dc3cf86d91c563874ba084890b861b1c48c86e30bd611fc73b8e7521ca20aa112c0ed001a00540458e25011a37740e18e21140229842e79041044a087420587eb14ce0cfc3c2878b06be287cbd182c514a65cd452689bb1bfa1b72112c6350c5a07440e786a92e8626d2046c5f11c4a1fac0768635002a0894306808d009611ac28c9171136214ac98c8230936338943f580ed0be20894ba0800d03a6007c00d81571bea068c1bf89b088d738942f887eb01da00340e98015003e006cba0846a811b17c471287eb01da00340e98015003e006cba0808d08d711ac0b583cf1363368cabd446b8be2005400d929903620f4c075408d8fd608942f8947d011908962e485cf1be902363f5863b03a2073c00d860d0a1a1224046846b0dba14ac118878b0f1216c423382252e8a26cc6e3446b801a007c0ab8e271be908c636e877d13750236306850d0c5a074400681cf1bfa11b42358423137608c429587850efa16c4ba2808d136138ae0e18a469c4b3894714c5f10b9e003400f937702ae389e1d881a29c4b387c710c1c3036e262270fc5f126ee0d1c00f800d02a2377470f8def1eb137d600f800d02a237746fa8e1f949a380c5044df59bde3d3a3edc63b0c6a1f6a1a3c015003e17c41a347db8fbe37d43ed4e1d94025ca4523423184623a847d182231f2d386e1e98e129c333e6c10f8fa69c0b) (ReplayFast.packedGroup 6 0x1b1c1a187b890e324449534301879a09a4150830122ad214e1e682690542083c3d383b310a65ba4326485387661e9c1e68269230e30a2425d7c52dad20fe1e6838d059e369a40dc7ab138109ce0138272902b06eca844813878e319a0c9c5c103251f9e1a297a28fb7009c97447d78b92370a3eac5d31bc51ed601b92de8eeb17d43ba46dd9b72282a35dc3a52d8519760dc96688c7f172436e463b86b220520dec3990379074e1c481d28c731fac4f644ad895a263231ac6cf2a9118b6233927e8a9f0e84b7542f78192231a16dd64f2b410b5e2f5881285530e74874428d875a25c213ec3971aad09162f395ce84670d6440d4231a71e5d6a113c65b0cb90896013824483ab0ecc96941d3872220fa0e8c7e52709073e1e587ed055105669118643257502362dc97810b76431c5bc40798a5e155a00fc9550bfd006e3f38158802b0ecc36b93b0801b006c00a800d1c2e01e4112801f05ee25ec0db893c803f007c50d885280f3385c1d283ab003e287c70b8231142e259c4a681c11265007e4bd89d9038202344f44015801a005400f828b056a074200fc01b044a0eac11881cf03a61bcc00a88de8037074c0ea823307b500561d2976d0d7a01e44a182251c2e089c00f94c3121e247415b939d12e500360e981d5001a006c4e9863b0c5a0e94bb681d3039e09fc4f0801480f3074c0ea87a907960e4a00ac07913e20054113c2b712d901e60e981cf074a09fc051976d0d7a153c4bd8225003f0adc499401b801a074c0e7801b2eda0a0c865839507660ec403c801f03a328444a640798c7e028c70f808d00f20acc1dd8227018e212c6d9818b014607440e7879f282620cc41e891b21ba0b5c16d8871051a3e42113c08d1c3e073c4b6896712fe251a03cc08d1c3e073c03c401b801a006c31a822704f918d60e981d507b609f613e82b5142224f21edc7a729c109f60e781d30de608941d5863f056a08941d581cf03a61bcc0468e1f00f327c44f4897f0fb6275a00dc6bd0c7618b41ed807914c2006c36c407984fa074c0ea807887b71af40e981cf04fe0ecc1d883ab14c2262450085c729862464407939a80f31e9c4d9401f839e074c37989892eda0a0c86583b30146031c5309413107a246c70e401b8146033c2a78988802b0e94112400d802a003400d89a5074a1e9c112401b839e074c3798989003e29841ed801b107a291c48d80c720be530a00fc1d303aa274a00dc3a12d960f6a006c015001a074c00f81cf003601e40c789cf05ee2984ae688d707b620f448d94c321ba1af439282832196034450081512e4e29342e8823121ae2964a848a5287b7171c0e981cf28264e6c05190fb14010bde0e889f5134a1ea4ba04079946e18ec31a81d105ee27d403c89a485ef005431d862d03a6073c4fd8988802b074c0e78a1f002a0cfc1ed82f7146e387c1d8976d04fe1af405180cf1c421ed448b889f0d7a0cfc1a886bb127226f42e1954a85ef005419f8a1f031e273c17b89511c410bde1ec834d0c7d005650f8a05031e273c5028a1f002a0dfc1db976d0d7a014c7104015940a063c50f83d903a6073c31c8e210b8e005435e94c31232203ca0980a304fe0eac9cd863e802b074c0e882a3031e0f64046800d002a007c0e782832196028c0a882f70c7e504c2e8883d123643743928fed0ff2435c3eb87d5036226ec0b5878f06be1f6c4e346398c7618b40e796bb0c71281650f863b0c5a074c0e78a371c3e27ee1d8976d04fe278606786d893a71e9c1d989b3844e0e4a4cbc3d50725212e0068015003e006cb13884b0b762a1a4a3c7db128d25fe1cc8e048f6b003400a801f03aa073c00d87b52b521c942dc85c3060a08c454346f3876225fa235c6e71fd508ce1138943146e27ec9e188de844f08cc113837f128628dc1eb8a1f079e11ac37989b3076e0dfc0e981cf132e09fc05182b513c11bce31d8635146e287c379894303a2074c0e789d9140a5c84794899704fe291c08684eb1f9911ae51b894308d64f0c4c4446b946e287c51d846a9367274c54b873b13652a5e0ea81cf067e274c18289b294cf5c8479482911e41274e19f81d303aa4f2c4e949e193c2212e2e2962684670dfc9c289fb1476250c006801f03aa073c46f81531eb253244254227928607440e78227147627ec46f8e18844f28dc9e18227128607440e789fb0f1e237c8dc4227928628dc0e881cf13f64f0c46f8db10466089c7c84a3ba78628de4e78943146e25346dc83d3056a24f251bc2bf128628dc70d8db8946f03b44e74a298e76441250bd6c501da0724a3649a5878e2692508c2bf1c25283641a88d72a3d28261ce94ee939f003400d89cf132e0342502c9d90dca299a4fdd4250461273e0e981cf076609fa4a1c7a71285273628596ec93971b9427f9782938716ec86249818b9a475231fc63f140120be09c8d9a8fb718fc70f8df90fb62ab429a94c515711f6e6fc83cf0c7e387c0e881d50ed2382419a833d067e056c3ed88e1105e21e441a8534905f16ec1cc81cf07be0dccae6882f027254248118181046a270a3edc83d0a6918fe17b808d1c3e073c4c08a11142e18fcae688d68c7f18fca848df9141918fe1ec89fb13a60e64b69887910fa22e431f8a050ba22fbca848a0c8c7f0e644e596d285ef387c1cc82f7038216ec31f8aa3142e5b5c41a88d72a12)))) (q (q (ReplayFast.packedGroup 6 0x1542d985cf1c9627de15a89f69c971e841fb83f50bd61b8cb5a89211052062c72784eb132539263718f0e9c8b38144514e43869239060dc8df494a750a40d148a391461434272805507b20fc41fa8a5312b2371c4ba927112de35961cd85c31ac938fea9d84dc9b8f17ac6e34e3d8b9e0ec48ae8c4393f6068a451c8a31886260482089a69887228c621898100aa228c28191ff1519310e4c0896e8a07140c6214e3b87e20fdc616c5c1027630b432e4e33825e04f4a938a189c630b1cb074e2d877a36969ea88ab1c11228e52988a29acb1b1c9f74a53857e0152324c40d14a61c94a9a97bb0d7a19248d448a3a08224d40c5911712ea17c402a8cc70bd6359202ac05507d2228c716896f1b4a0fc41fa8e3109ca143456489589c6347ac02a4e2d85b20152710c4eb272d387e2e385c11549387654088bd0ad1369602a88a31b49385e48b889f093d36964bb82d912690156451894f0a26385c451894f0a2617c49068a4f26f2276c1fb83f50316170402a8a630b9a516c4868a6914aa1e842f493872be901560c788a3129e17c49bc89db1c3a29a46638a4900aa369270ec8a3129e381628991169bdb1c943dc86bd2a69228e4518ded23d6516c5318e1d131617bc6638e051491387645190409c3722f470cc8b30a8537b645191eb1bd9384e4bb89ac9bdb37b44518a6314d2384c70bd0411315384e2f5879f0316171c54088a71c1317ac1f983f50dc65c0a702c3f107ea140c5644df98be2173c3084ded9302228e272850d1bda228c1f483f307ea29a452487a10bd61b8c26c88a7101a24946fc85c513161b741db93d49bf3226c1f883f5150212640c580a32256262a451c3f107e60fd44518a6314d2381452448a387ee0fcc1fa88a3151a2a4c4bb879f0bd61b8c4c984d90316171c99c48a387e20fcc1fa95231bf2034c2e280a9093222644519149107a136c2f58acb036e5762702c5c30d8e1b8c2f5849723fa13626fcc9771bf21b8c4d64ded8a1a13949388ded09421b6c3f7850d09ca0fcc1fa8e05151a25dca91879f1326034c0c585c709ba229c41a8a810bce2a0ca1e8a7f036e5452702c4a10db613941f883f307ea38142e280a9093222648a484dd01a6548a702c4a10db613946fcc3f107e60fd44bb9523134e034c2e186c709ba47f424b4deda4e20fc41f983f514c629242e186c7092e22648a492bb01a6136c2f38dff14a9310e1f883f5037a17146214de7950651744ce4de38dc613e49cb4dc787e60fd44a78d751b875ad46dec6e3274936e628184989b670fdc1f987550ae136c604394da9b5f0fc41f98fc31f6e118c7564d6587ee0fd46b24dab8b9637b26d2cc29131535d627584f912b135c61f883f707ea170c439889927c935964ac85c31aaf1b1c9fc4cc78b96457a633c6e309c530d62e385c3132530a636394c295931b1c1944abf9056379a55cca49129e51744c54ab3ac2e257a2a4c5f52789151e038834f031108ae2a3858b0a91076e0ed822a95531c9486a8e029547205c0da4a9d9aca35b45f2972719cd0c1e1638306952f128c934917e950f27042c68ac695030fd41fb882894c30f34a314a5987424542529c5d12b86437409789192c6e4a7a526d3e7040224642c888b913b9291e1cd95452bf1242e032890a8927132c96080a0891f124c2474a438be223ec0d842278d4207848658227272a09b439a84ce947712c47644a37878a40fca328203071a1d2cb9982a28e2f1c5c2d846718ce25452511c5b708dd287e1b1961702a9286e49e92f4942f36946644223a0f215947c6422184423b1c1118ff8844308841168eb684733fcc11c90149423008c0a88157016e5b62505c0432dcd281607282a49403280409c813d178128065ca813b198d25fe08596469273092449c400d801a25fa42ac00d10a9214e006885282b300340ac49fb801a290a4efc00d13bd1dc6006877093f300344fc49f1801a35d24f6c00d1501006e006801a93d300346d749e1801a36aa4ecc00d1ae125de0068c348d5f003435744cb801a132a060c00d0181003e006800e87db00341f646cb801a1b2a49bc00d12ed0a36006828c9223003449b4733801a1cca47dc00d122123c600688fa91db0034478488d801a23b217bc00d05ed205e006888c846700341194777801a1dda155c00d05551d8e00688168df300343b1469d801a1be233dc00d0d3919ce00686728c9b00343264647801a191a321c00d0c85133e00684ce8047003401142f38cf60bca4ebc59d0361274e11a8ec2939f08a475d49cd8ece556a4e3c3ad29e5123e2478efa8927295c247849293830f0c4e649bd878616e44e649bb8b724ecc9f349b3875608ba4d2c3d307b526360f2966c931305dc75644b7896e1e3c75882291f4d25fe2ea867321ad25ee44795d092e7175c3e440758d3601d422e497183da252242ac0e901ce008c488885492db098c01c825c92ab01844aa47db80d61f6a4b3c2471af9255607581a92efd254612c8090929b14aca4b4947876a5e124a1c1af035a1674511493d8016001c0b5493980724bda499c8d71029237e6048b7b189e312c463c535227e2052438c87126f209a49a883cd22ae0a8410781130232523c33a92a7257616742d3815f223e4474a7380a11b4e132401180830a2921c61e6948f04d20a8410780bf01664d4443843438b86) (q (ReplayFast.packedGroup 6 0x235446b88bb116615a4328c16d0a8512862da81c70bc20fc41fb83f3244a056c4e288bd101622cc46c85430bf604bc25087ed103912863f6898a82e301541fb83f302e2268432889ac82e312843f7817100aa2b142f085bf07ee0fcc72a88931ade28743a588d5117615a40ad815d147a0f3c1ac930882e305c4529481d89ee13a44a7881d1491294e8d586db2a021d2c1fb83f307ea179c2b388c1131f2034a9d84e291270fdc1f996f3228235ba0b8c7ed0b7e39541f883f702e2150c45988d71ade01544498a1282e316fc72a879f00aa0fdc1f983f502e2280c509839b0bc2277496b88d511c20dd445d88111ccd05c644985e102e22772449c3ad00aa0fcc1fa932d12d24894a7992bb02b62a2406984eb29d505c61fb83f307ea235447088bb10e620442b4837506de056c0ae817107be18ec51047ef80aa0fdc1f98ac1159619462f089dd11aa22ec71285688a0707dc18e44a187e20fdc2ed83b5094217842da865114a5128602a8ac503d34894895945913f64aea02ac1e9094201547168a7b157629ac4ce44a18a061fbc2e083f107ee3864250450382761fba250c1e914f6140c02a8abb09421b6c70988a707e60fd471f41e99c26140c3f783f307ea548c44990b680ab1fbc6f580550316170428190b702b639d202acdeb0bd238b40f48ddb00aa263c28183f51c3e548c4db88c101a624d440682449bb725dc28141e98a06376c72881e912ee264a0f4c1e91bd617a473788991176387e28183f707e6387a737ce1307e20fd49f24e518a0625dc4d34ddb9c5a376a70fc56902b642da0f4cdeb0bd2384c1f983f503d222c48a48e1e83d337ac2f48e1307e60fd40f488c1101a387a0f4c7ef0b7e16cc6f585e91c5a140c1f883f707e6159c3aa8e51075207a4392822b025e4a949d489849ca3269ca1f8a389bd7140c53d8deb0f42384c3f783f307ea062c2e085eb1502229c70f4e2d8fee140a709c5030fee1394309489382b6034ca7545038a0629ec52a88931316062c3f785c102760fc41fb854311620fd47098a630f3e179c4394e138a0629ec52a88931316062c3f785c102760fc41fb85431162276c9388a6893b70fdc1fa87a10bd221ca449c7ef0a06015452083f107ee063c44989db117a230445988970a8616f42df8a63157239bc71649db94f6140c52a8e1314d217a41fb83f30ad2056c0ae85f113b5384e44987ef14f6140c52a83f107ee0fcc1eb92250dba056c53185bf0a8622c445d85e70ad1224e2e787ef0a0604bc09e952714051fbe3f78503112629a47038a4e8fdf0d1c3f74d7187ee0fcc72847ef91262aac9e88aa50f3e384c4cc87ef0bde062c53d8a9923d6139430785cb14fe179c6b84e1391261fdc0c78a6b1c25224e44985031cee293c4c58503271e280c82084e50be229ec2818a550bd20fdc1f983f50fce28841e781b12402056c06994789cef224c3fb85f112ee4ddc4cc4e1f8dc613626f5c9771339224e449818b0f4229ec1a38a990bd242dc1f4815b1c3e3872449c5031126293a4edd18b1441224e53d850314aa17a402a8a4103161e841fb83f51bd6298c2e388291242224ca8789db26f2253c2848e2c9bd717246f54e758f4217a470e4e71951a21844b74e6f8a0601542798a409c8b12142674da5ab7a171c95f4a7b8bda29ec2e7860f0fee29ec2818da527a6253a6d2c0ed1b4a17b453d85cf0c1a015428c4c358146126255fc5eb10e529ee2818abf14f637fc5344a7b8bda369455f81cf152626b453d8c35159529ee02a8e4514f52afe2f68da5157d30d62e687f50c1d2afe61a8e6f157d30d62d98c350c1d39be0c583751aea264a55fc6e30bd61e841f983f515022afc45383b72212138a61ac503186a1fd44c585c5149130d661a89a70b8a2a326d2c5ed0b96183428885031cde253ca3e8a211bfe29a41e08da49cdf172ca254e1d87ee0fcc70e4a7794ee2b2a735c0dd0ce620726d1d0d5106a56f46d190dc92a751dc271450392a639bc73585030be226d454989930fd64ddc7384e738fd626da735c7cb1cd647fc3e58e6b1cde140c4c985f1241a39c671d8a7e94ef29dc2788dc29cdf173ca198e6b208139b6a798e55075a283a735c50309ca14446e18a929ccf15a40b883de9cc7012c2d84e118fe20cc24a9c2bf00aa254c2788e1112ea370e2f583f307ea370a72fc43708721894003841e89fb13f47164e5d8d22485a72ac3f107ee4f9c39591c09ca701cc7694e5195024c9a726d22505b655dc8cd4e2d87e20fcc03984589b7b00ec02f808a9acb0fc41fa8d6495932aeca5b8a0e8a072b242818dbd24e226b41de8d749b7b2b24245805527a614643f88df89aeb0fcc1fa84eb0bd636f49ea4ac993ee140c4d38d75159216f455285f107624f4c4ec896f07ae38b45654d758a0627dc4d38899123a35d2725c6db1b8f1fac8d54d758b9e0ec48ae80b7034603244f683d72d6a2b2a564c05514ee13ec1f883f50932028c8ae49f787e20fd436385c30736511448b889f09d6125a281c50309160f644fb8d751b8e2b244ba927112dd27de2e2818b26f2392c93893791c9a27da725c4eb1592392a726c3bd157f1e841fb83f50bd62afa564c3f107ea2b22722c6c71c89392e15a89f29c8b0fc41fa84fb0651228ea2295ab121d01562f88cc71146144c8ea88a30be219d472286f70a26) (ReplayFast.packedGroup 6 0x38406e80228f8f0f4c40b81ac893f16fc72a402d805a235a1f6c22b079e17540d681b302be169c26584930acd08ae070947482071584081822b0bc2127c0ad815d07da26644c283cf0f8e262cb0b89a70f3e16e4b38835d135a29f43a5930914f60e7c4c14a7d8bc20fdc1f996f31ae2202c1ba945694f7262c1ae85b902b60ce4a1585b90f3e0fdc1f983f511aa235c43990d50f6e1c9453d89131c1e05d46e54a7b87e20fcc71a8ab71c451f1e24f83ed02ba26141e787c704550dde1fb83f50bfe0ddc46a837114430dbc43949fd8b720e6c1bb499389ea370a3e3c15b07e648940d6899313590fb611585e1093e040c0ae83ed144229ec0ad83f30f8e28ac91283cf155606b44c9c3bd01a623da3e3c5e1038e05744fe893b0b6e056c4c981ad0f8e2a3411882bf12dd264e2f081c702ba27f449d85b7079e289c51c945d132527f69c7815b143227f43e392a294f7071c1fb83f50f3e16e45294a2182b6293c5109225079e29a40d687a10f8e298c2dc8a7b14e707145394a7b87ee0fd4529cdd525ad1f1e1da87c70ec5177e1de85df07f9264e1da91a3057e1b5c4ac493b872e0d341bbc3f707ea007c1ba837725ad0fb60ad83a702ba49143e383ed275628aa3e3c06500b20fcc3e381731f851f1e1f98ece893f040c11587c707e60fdc2f085691016236445e889b07e20fd449d81c5038e294c89580a3093e2ae42db84ff0931127e24f88611565127e1f983f70bc215a44058923093e29fc4ac912b28b202c433981e901c251d44c9449fa256028c2ed83f307ee17842b488bd11360fc41fa85b714fa127a529ca53149e29ceb5f894e94a71784a1585b70b7239c24c9ca9326fe289a4c8c4f712bd25ce11892ba927708ac2f083f307ee15a440588d9118b13d430147c787e60fdc2f08569101623644cc87c71316071c43589a7118a26b4a8885b70e7244144c948c58bc20fcc1fb8569101623643e3898b038e21ac4d385ff0b6e1b2c4c9486b8b7217fa3e3c7c7127626b42fb83f307ee17842b488c510d61fb4b0b9671297a269c4c2874b0f3e35c41ba831b271a260a49dc3f307ee17842b4880b11b2248c45e90d51cea0dd41b79617134e1ee42fd86ff0fa11f1e2dc9617134d08ae081805513422a7c1158ac50ca317dc1eb8585876227622b3c673247513f63fc8206845701549c78a1309fa28cc2f483f707e60fd41158ac1079e159c4918925101620342b4815b035a034c633456780aa585cb5a8a5a89fb17a41e0875502ba36cc1a282c527e908c60708e6a8457431c02a938f142617541f883f51512170cb5f8969046213b41158a5b2272028c24c88991c46276a118c0551512170c9c78a130bd217541f883f707e60fd407684ed0456296c89c80a30932226445d89db0ad237547238e3502e629ec28b422b8b860fc41fa83bd03860ff443c883b113630d20b8c3a707922762081c05507ee0fcc0b887a10bd216144d0810304562b042df87c7151208c44b486510ace167452981c314b60f240d8815b0ad238744608dbf112e13f4539423180aa1f1c1158ac10b7e4d842ce85a30462234672a8a12846314e499083f107ee0eb4ba8823123b623444588543025e0c2c0cf8387071a02c4b27893a91a317a41fb83f31176276c2b48dd502e636fa3e3c05504562b042ec865112d253cc1d68abd1425194602a822b158216fc2f4856107e20fdc1f9856714a6070c52d92a5025e150c45888bb13b615a46df815b248a279c71a456780aa0fc41fb8dd5265a276c50988b1027a150a115c5e90a7201541f883f707e6176c1da86510f8e482ca7981a3225625a40978eb900e225cc4e48725045622c448e88bb26fe15a42b38a3302b605cc3a583cf265a06b4a978a1523bd1f1e1da85db1322069c0228553084619944a34651876a176c29c8055034644ac75c89910f8e25cca7988e312d21fcc52d81c31b5d040e02a8585134205c429c856107e20fcc081865120b23b2c02f8deb0b7a16fc5448ac1076a360ca7988d112d2592c7bf81c302ba05d452d8a3306b640ca6f5c5e90f420fc41fb89db1c3a22c42a1816d1f6d23461da9459241623446edc8fb29c519461f88e22820701542c289a102e219442de85bf15122b0402a83f307ea51744b48d8302e6040c07894ea9b070fc47db46518bd219446ea8a5387e20fdc1f9817302f2386c2b446518bd21e841f883f713b638744588e188b0b05c41f88a531c4605c452985390ac20fcc3288e350b0a360c7098dd48ca305c452983750ca217a41f98dbf1bb611846f58e589c3305bc2a14e138b6a0fc41fb83f302e605e470d89c49bd716d41f883f70e064d243e881791c3224826edc3f31c6936fe71a8a7b88c6360a529c5b50bd21e841f883f707ea276c70e88b10a8605b496b458580be5e442c246518b6a05c42f487a107e20fdc5298a7b13b63874458865094f70fc47118e4707e629ec22f8e3494f7294c0b885b50bd215841f883f707e638d492e816d269a36fa529c1710b6a17a42fe88d51baa276a183c359060d20761e489d725491286459942882e305c402a84a114a62b140e396a114d1128602a84a1158a268495d80d3244a01840ad805507e60fd40f48ac129d616fc72a8a13111a1fbe2758a88894305c41f883f707e607142f081c70b6a12844d6897514d2218454984e90bf6))) (q (ReplayFast.packedGroup 6 0x82c0528ab5003a379a1bbd6171326295200ec3b50bca0fc41fa85b709fe00742fd892f153102962bd80a5113a0294105802d07e60634a3e80d314720f0447b40a5805a082c2f2857b014a298c0e383e7151a16dc49d837714320cfc1a48e3114710f9e0e383bd0bca1f2c2768aa510f604bc0a683e7143121ee2ec948314ed13b62ec81c71c6612fa052c02d041617942bd83b509da04bc468887b038e029425f94f31322071c32a95ed09ee250a052c1c70149250e1de83fd128921ee1de812f0bca1e841f883f707ea21ec4a185b70bf6235446b88731136125c35e89470aa6388a4a1c1c7097e180c53f88e10caa20441fe8a0690f70ef409785e509d2071c25f8a7f0caa281c1f3c34d07fa21dc43d891d10620f9c0c2874b02b65c92468c02d041615ec4688a490b6e0ed42f283f107ea13fc00e85fb149e24be46b889b17fa125a468c57b2256033c2bd44eda8b215ea25fc3f107ee16d449789dc841700b42bd810300aa2abc10580551286296c25f8ac100aa17d40c683c902e206c454f816111a225a48638a7b00aa2a241fa8e551426593440b89eb09da2b1a468d0c714f601544c1964d11a1250e02a84bf1582070c4b485f507625afc0619361153e067c2d0849f1426050cb2686b59306250c0d9867b0712028225fc055113a296c1de81c312d251746ba8a888417015455784bf0416015419f86b51426213452d83491c6228ca35ac055069a0d1452d93a71465082e02a8aaf00aa2b0425f820b14260d1424f8a33129a2a7a105c4bf067e01541d6932d2ada25a44b98a5b06920d4451989c90ede0b1c06190fd085e1cfc35a92870416133a4b9c33f00aa21848e68a8913d60f0c6ba47ef872e392225fc0550bea25cc09784bf14b622741e48ac102e206c454f815b0f6258940c244bf897e44ac1de8973025e17d402a8ac107360f7c43b887910f6247445988310f622a7c0c2815b26d2487225fc7ef097d1ec61f883f70b7e150a25fc05515820ef41cd83df10f2435443b87a107e20fdc1fa8fab1baa3edc7ef878b1fb612fc7eb87b1157d12fe35e84bf14f656a23f7c05507e20fcc7d58fc31f6e3f7c3c58947262e12fc3f78fc892e701544b98a9f28b22b042df8e5514260eb4996819f018625a24b9c5f500aa25cc0b88a5a92e714ac2ea80550faa435c5608725292e28cc523959114f524d633d9724916f028ca1d489d8bea06341e4912b28b21fee4fd81b08cab176c2958747029a15622c7c0b10cf512861dc801e83930f5c3bc9592805b15ec0818055005a0724250853d0b1e2abc0e78a5a8b1f163c52a85958fda55f22c7c7670b72163a29ecab5039e298a250c0550a7a2b0455a87670b2a142c55b88d5229212822cac7670b2a2a344b780551582556c4b992bb0db62a9406985e30b6a319a2cac055158216dc2c7d55b25761b6c06985e318cd14f602a82bf0a7a2abc4b48055029e0ad44f5453d8a7a150627f8d648a7b16e429e85b9218e48940b48a270bc6071c1a483768a7b2a0c4b189731cda2a62204c8d522921022250d55b0db610261f983f50bc613620e4c1030af600b45658abb0b2a2a4c02a8ac5094225d428085b907e20fdc1fa853d0146126444e889b116a235c0e48a69074e102455585430a8204bc392872b143a0d8c3fd41c98392180a29ec53d025e0faa29ec055158a12844ba85010b720fc41fb83f50d8e125c44e889f116a245c2a18aab081256a453444a180aa2b142dc853d14d2015456283f107ee17d41e4818d02e206c4b2780d31556058426584e90b1e48d425088a68a7b0154562947d147a071c1a480550a7a2b122cad0c70af514f62f189fc881317d40b843ef8a6605840a192a0805b176c1da83ef0a7a1f9445b8a93157617d42ca8aab00aa2b142da83f107ee00b420445958f4e14ac39c96fb234514f61f783b500aa0fc41fb9469270a1c94b438ac515262aec55585b50a8222cc46b840914d2482ca448936881301545628ab728ba25d21f7c3b50bb601541f883f707ea122c29e88b7286a51a49c286bd0e4a10244cc865507de2abc2ca8a98916f1fcc3f28a688a7b0ed402a83f107ea22dc3f28ac50b6e13fc00e8aab23461af424b81c7113614f200ec5b707e20fd400e9643093100761f883f7113a22d400e48b7876a50d4a3493850d7a1c94b4386558916266402a83f107ee0fd45628aab0b2b150427f8c31116d0fbe398866307e20fcc1f789df20b115ee32a857b02062674704880d124a165232ac055134215ec081899d132624d44c58055134217941f983f50bea0f240d9814f01a625f4375939d1156138a2cad47d227626122bdc9ad0af6015427a89a08af715ec4c5865500aa16544d0465580aa071c4d045958c0623548a492bb01a6163e1f983f50bc6136a2bdc103133a01544d083f3031a48942c7857b0fd2269c2dc85e30b2915eea80857b20fd1656081899d00aa26841fb83f307ea165432a857b1c6e21cc46a942a8b2b034c02a8d711341163e081899d031a034c912805513420fcc2ca858f186a556c6b8c6db18cf0fcc1fa84e309ea256a61ac57b1c692ae63a587e52a012ade0e4848c956713a41f883f50bf6235c44d83b128a6126253ec3f107ea385cad4481d82b6207253dc0550b72170c544499980aa266454f85bd1511250e4c18942933316d42db8a7e9307) (q (ReplayFast.packedGroup 6 0x293c4498a5489db1dcc0008a2b112628ba271c57b07e61dcc00085410e9600741cc853d2da60d042718893154a1dcc00085410e96138c44983f30fca13b41988a7e89db1dcc00084ff0ae1138e271857b10f61dcc0008ab5141e1f9456494f70bae1af42768a828b1f1da42a0d55b0db60074204c773000216ec20443f38a820fcc2c784bf14c60afc15a896f146227ca2c7c53d097e1dcc3f281d12dea1b2c46e8395144e292417d8a0687e71dcc00e800107e60fd427492bb01a6456a2a0c773003a00042dd818b07ee0fd43cf83a10b1e22dc45885410bc221cc41988d5121e504cb0486008a8312fc000854114a922de00085e30c3700741d0879f0ee600042dd818b07ee0fd4439861b10662354487812f2826180486e87b90146139439286bd27e522c63cf84bf0ee6007400085bb03160fdc1fa8a831492178443988d50c020ad428589e3146225622c7c773003a00042dd87670b1d14f643e88b90ee600744e18000897f12fc29e857b803a00042dd818b0f3e178c3b9857a897f00042f184bf0fd21dcc00e80010b76062c1fb83f51cd24b5a25fc87b0ee600740009617155604ec2f184be8a7b00042f1887b15960f643b9801d000216ec1fb83f30bfe235445d88b102b615a429e48b190f6489456548af8ee6000427686bd0766468a43fc7412d3121ee000801d0b761dcc1fb83f5290a5f0a3b9c01d037600022b8c0010bc2007400085bb07ee0fcc45f96f289c7178c00043f18ed61d8426740559c760072000c05500022b141f88a9f0bd615c21f8c05507e2296c0008ac510f62b0400e85c709c62a242e881b90732062c3b9887710f2276c5f78aae8ee7015443d8773158121ee02a84e32e5e2a22271c05507e2296c00e81b90732000456283bd0b8a373450984e315821e9c43d83df056a0d244f590ed146521ee02a83f100022b1452d801d0b8a138c56081b90732062c43b887913b620d45578195025e1f52271c05500022b141f88a5b077a00742e28dcd14261b1c53e80a309c51dce02a8001158a00741f88a5b155a284c0dc8399077a1b841ef8a33067e0d4416389c90e824ab22b8c05507e2296c00e81b90732000456287a103160fdc1fa85c1257e599a1f8c05507e22a7c2b8805500022b142f587a1003a062c1fb83f50b8e20ac493913b146618861d293aa8c3700740c583f707ea36922b8d61715810fc600e813b0b820fc41fb85711162150a2b8c05500022b143d0801d03160fdc1fa8abe8003015430d8aaf00022b04912815b0bee0f5c0d980d30fca179c1fb83f307ea54048d5874b0db6254c2b8461f930606ca30ec3d10ee61f8a30dc05500022b0430cc7e5123d138e02a82b5057627ac89889c88003015427186db116e296c00e887f0bce2abc0dc8001146605a431d8dc514265c9c54f400180aa22dc52d801d11a206e42e387af0c42187c000861b0c3218741dc834910f637346fa8a470006589a43fc01d0b8e1e7c0c583f707e60fd44c788ae89c7015446889692ab61d2c3b38aaf0bce138c43f86e702b627ac072929091a3015445b82bf14b522de02a81cf155e1fb48d595010db61d2c271c01d0b8e1e7c0c583f707e60fd42f388af10fe20340ad95c109c521fe00e85c70f3e062c1fb83f307ea40d243dc05514b627dc56047fb825e069a3d8c3c90bea1fec0c6473d869a37ca0cdc5e91e1d052e0cd814b004227ec3b180650a911ad62fa867b0369163eaad86db081313d4204457b950246f2276c3f107ea16dc27f89948987103428797bb098500b60169458893f0e6c2dc887f1c05102620490c486ef0f5c0ac420b8682291a081c5f5271e14ac2ea802d21ae068c2ab81a10e7a0dfc1c284130e3206c404d867a805b17d4295814502960084a46867b004610d42a440218bea14ac2ea81af036628b433d838b24c50076081857b005a082c010801c818b0ec49df40a58bea260c0d7858f1459008605285b90bca1e841fb83f5018a294c2f281c506ee17d41e4818d02e206c44af8161093e2514276812f02921ec440b88b1004224fa276c5f50792593c0b8895f093e251444689590b722aca1bbc377246a02f4276437786ee00f4276c0b1126d0dde0978861227216742ea84ed14fe0f240c6814f06ee593c06e891089db44e42ea859d025e0fd4a3e83c9031a053cb2780d301ba24441bb8a2b13ca0f0437584e9272d0dde24f87b113aa008445840c5814a031424f8377038e0714501894f07cf17d41d683ef018606940cf85a102921ad21bbc5b907ee17941fa87a125ae0dbc12a837504631c049a440c5818a293c0e38376818b03140e38a72818b17543d085b9014a17941f883f707e60fd496b85ff06de235c46d90d5112e1edc39283770bea5ecc524969914825bdc4a780c5046228b21bbc5b907ee0fd43d085e525ae0dbc2ff88d721aa1edc470881106ea540c30f861b0c3224ec370922f0e5d02962f287a1014a2a0c1bb8a0f093e0e7c54c97b30baa07149b0896286ef1e842f280a515060ddc9c78a990b720fc41fa83e709d217ec46b889b1166126445b87b087cf071c52a43778f4217940528a830b720fdc1fa92d706de5eca052c5b907ee0fd40528963038a294a052c86129e629541d681c71276283a00ec103014a2ad4105802d0af600744b181c50bca0ddc54c9677097d0076081857b005a) (ReplayFast.packedGroup 6 0x31ea159c03f067201548ce82b30f5217dc1eb92252c9e204c45882bf1c52235c41a8535197e22feae490ed02d522c615f8bb8902700fc02a83390566467440988bf1161204e5dc86ed856a2e22159c5b9233a1fe46f482b310261bb446888d711c220d440885350dc224fc876831319c524fe1898d14902713dc2dc8bb928f634fc40986e30a6a2a8465f90ed19e10ace2dc86ed127e0acc65185e50a1613b249fcd3f138231ea45fd2bb244a0f5c2fb80552af60274abb89b31c52235c41a853505663172458d2bb244a0f5c2fb80552af60274abb8e2911ae20d429a89b3197d204e2dc94728ddb16e45dc8be105662e2427b8e292f06238415c86db10222dd43708f7517550ce601f8055057e34f201fc3391ad20154376803f17ba204c15e8c46807f0f242e383a1036e4cb466f83a504d24e6c41e891b0f721af488588e9050200fc1c981d70586408c1a78345188e344c42a93508ddb0ce402a82b7193d103e20788ab27390ce645888bf0672165402a81c50bee16e4b3887ed297a469c8d587650dda23c427b81df05ce35fc15e8b750bc6304c7e78a590d7a250a19cc055117e22c419c84f7038a431c444c51b1f910ce628583a5038a0ce40e2911911ae234219ccd7f04d20e942dc83c917c22e6c2f286e3218a0e7cbd99151154223545e686bd1756247488588e906ba444c05d80cd07261d2c47d82cd11120ce245fc8bf0fda46ac2fb94bd2ce2469c3d488b7127d250e61b8c032e4e0b141a28c3f20461ccc20b81d70cdd24fe1e494c70d720e9449dd5ad04ea48a4169492f856e2e2245fc8b100aa22fc49790c712760adc651493b838a17944de8c5d191e24d61cf97b2925f142c0e285b9125e2f8467188f911a124be2f2860111ae20d46c68b890a6a317245fc363079211d41b183a3038a22fc46888d7121320d486a93c128264e7ca6148d1838a38a245fc1c50b722e244e08be0916322c402a850b0fda178c45b8ce12afa28945ef48b78fda4e32458c055038a35ac4578ca11162204c15e8c489163142c6b585e5038a2f7c2dd860111ae20d429a8d7f19c122be27b8a86912737b43db4889841e008a3b8d11911ad163e16393c0859f442c13f8617059e09ca109d4490426019c92241d58b9e4d3c0d1803d10f501563b88b3703aa01540dc858f15bd21ee1e78a43012e48023b8c1d507ef0f241d293a283ab2d6c0ea83f686c351644fd912a83ab07541e5836115be0e9c9d6436180aa06ec5ad41d596b601540ea81c7166d07561b08b0716b62d7ca1c8b5d03aa431c5a585b7078e11d48638b4b074e0d8c9d58b1916521b1c1cf96df227507560ea8ade86c32d6c1b083f787ee2cda34cc6eb09d24e821fbc1c700a90d865af828b16b6075456f86e51b22248449290d511ea1dc45ae85b9218e2d2c36384ff288a1ecc1588711073e1c9457a869916320d840f083f723de1e5a3b8cb5b03aa364c56f43f7878a0d6c23a41d58376015200dc3b30035015602a81d524e201541fb8b3703aa2d7443d877115bd21ee02a8d7303a91f7e2c485930e8e5aac2ad86bd26c51dce3f8803080ab01542f58b5e8a7b0eac0f082c71c5d0fde1fb81d580aa178c5ad405583aa2d6c29e83e9166e1dcc56f86dd07a601523b9c1d516b614f41f48b37056a2c1c1e9826907b60b0c1d9942527e21fc49c28b190e4a2d4c1a691328a7b07545ad853d15be25dc59b858f8b9e0ec48ae81a3019202dc4f880548a7b2d740ea8b5b0a7a2cdc2c78b5f0ee30ad4583826907ae171c2f886390fd62ca43ef87e107720d243af8dcd00a6589c4788b190d7a028c0f78e2a8b1f0ef49ea82bb12425c7c57a8b1903c2573229ec1d516b60fde53a83f7160e10263fb93c687ef2d7c371828b0dee1fdc7f541d588120fdc0ea858f0a791d161348f7526a21b6c30dc0d31b59163e59b85f90f960c4c2da85b716a62d2c2b8c33112064412196c32d0a83049c271453d83d22d7a204c1d51b260fde0ea8b5d08122cdc1cd97b307ed10262048b5f0bee2d742dc879f03aa17e40b88b53218a13d446a88d7218e226c86a8b4b0a3611fc3638dcf092e25ac8dd440996ba16e40ea90c71696547446a891d1b0a5eca0eac1d508121f9420481d52ef22d7c18987f3166d138e033816a88130754bbc8adf16ba10242b890c509ea2c6446b8a59106a435435e95bd2826437409780a30e4a553c57a87ed05762cda204c1d50bf22d7c3fc8409160e138c6bf8b1883ab2b7c2a08b5d06622d2c29e8b5f23560754a8085d316a6547c46b88352dae2c643a288890af71a2c91594f68a835de456f853d16be46ac2a08b0704d2431427a88d714b220d435e9413014615c458c83ab2b6e22222b8cadf2ef2431446b90d521ba1c9441a9413014656f409784f514b21af41d097b3169617e4b93940f16a515062a082b5166d150629e95c716bd14f6bbc8409160e4f1c1898b3689db2964380978289c72b7cbbc84bfa8e614d2204cadf273a249c45c890887ef431c5a543f584d2365a1f9c50d0c91015615a8b06803b1dc449a400190f61dcc00e80010b76062c1fb83f507e6178c02a840915961e7c43988d52a3a186c549440980aa1ce400083f310f6178c4579105152501561f9887b097e29a402a8aaa87e700741f987672ab61b6c20443f387e612fc3b980010b1e15043a584ed09c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133a534c5b90b6a2d5a531cafb15d22bb452dc3bd07f9295e134827e94ab0dbc6ca496b86ca25aa529c91d2225293e0139638949b0ef4524c3c32f29288e05b8a22948f0e6c674404983c60122520d17f006e11da50fc69f0d46133a3b0c7610efa287a51ec3d3154528e61a4834d196d28ce09e8a4c944f5c9451391a2945f12442d84a2ba92218d21f8c52b0e660fc420b97b6944f1b4c36683f09447032433d4a218b42028250cc2691431287e4ce8946943b0d7c12d4a198762584217dc39705f526f605b89bc93fb16d44fe4a13859a0f6a507c3b10b3e14cc41d81a30192055a391c05f0e4527966978d2927ce32ea13dd0c705da17e42858a0f0d3217d42ed94592256522405b8a030cf606c40d786f701d6279403280632ada1cec9c5977d0da61b3413d84cf2f161dac3c78696941f1fe4ab94a078712593c2bc4a038bea0f4c0d981b102c2205a4fec5b71aa9274e16281f70631201e2748b508813452406b42ed8bea51f420483b1218e0bb41e98269036606c407383610cf60324b26819f1076010c2d1828707264d549a242ed88120bb42fa83c9036205840c689d3100e11d24fbc27f0506196c9ad49f38bea0f240d88161031a274e1e4964f076203acadc8009142248d2403c5f5079206c40b0964f2c9a15e4adc9139246a168c17a42ed838a10240e382ec8d330ec42ea883b0297052c0d142eda18e0ec4a3e85f516422ccc2db88070d322cf43d483d703d24894b2789d916762cd43cf8969162256e44aa819f05da178c274847f23ce17ec35e88d511ae226c86a849723761ee429d8a208d33201c0698b0128fa2c841df90c70f961a62403d47d164217d40d981af100e0e2459a898b0cf65224b268b3b12d22c424c5c0b70142168441d4969868a382a47bc0b70519201ea8b80208d332c0459e869916651efea0a8d90881317d42fc840907a606cc53880d325160cfc0e789af1afe0714a3e85f503762b545728ae315a6178c1e088f7058a1094b9a8dc90a562b72204c40923e25cfa311c8070c451aee1588b0088df274c7fb4409838a06ec56882b1159d0f2e46882ab274e0aac46883c91af20f2cb0b80550bf227c4198896913c6262c20486bb1afe287c28d8f65057a1302204c5f912d226e43df89f3081227dc2378d8d11ae325c41a819293ef358468a813b00e2064c1a5935e931701544f1898a879727c4a9b88d1079627c415583a90f4e26b42fb95012356469c4e0857b0d7224ea4b1c74b10091efe3df89691372258c05489f39ab6363464747bd83c243f414187bd2b4927c615587f311a127ae8cb8d9093cb004c003815681e33cec0788edc93c70aac6c988d093b71b8c9cb48d191a2377415549d587664e124e4c5410541270639b86f8937b032401146d18fca46aca8086d1133126b63f2873723562664a80449b8802126a4ccc75f11e1264e09e8184930b039c33948d180aa234402a82bf1309263e1a49626930b01544c28999055626b44c98d3f00aa51ec4c2898f055626641fa8d2b1446235448e91491a5644ec3a28cf093270154285899913260aaa4dcc5bb0b6e2f324d6c4f70f4e2ee42dd89ad1a7e1b8c3788aa111ae33c441a90ed0a6a32fa4d6c26907a60f6c2fb92251102049cb7a816a934f01c41a781869343019c45f499d8da61b342674999838a070c69d433386ae0784163833325b926561af873b2a55264e3f283312ae50cce32083332c6a09ac0a1802281af178c06b89918dce36b24c7c2bf057a30824c5c2bd16e9261615b82bf18f5219e433892292fb172c303850d1cc525d635e95dc92e70dfcadc449988061262159c3bd056522c61dd88b08e3b1c742d8496f800a0002264d6c70991258e4b18be092d707841308789061125a628595ee92c72f744e08b8888132fc46c68c4a8557015401f82ab057e0adc69e84091941257e35b82da91fb17ac78748c9877a0ee468a472f8e5e23f4464492f8f56461a465d49911fd000600088ca8c47000431148c980022322002c00100091ff600087fc867309ac47d42ab86720aaa1f9c3b103a90aae155892f07e525661e383a504d248c494549538d8e5952247c48f14ad24be497803f00aa06dc2f887f7271a4ddc0aa8f59027204ec66b492f807e10244978054902736b46f188a706d644821f9c03f00aa0aac5dc894f1a5606dc2f8881307a62c0c0d889531a7e0fcc2f883d30362056c90080e7160606dc2e38d21009601cc45f8cbf02724e6c9b8883d068a0d3c48d8cf11842530c52186bd2e19254e3d488bf197e5c9c3f593771a650fce1f98d332a2a5c9c4198cbf123a08cc89d8cf0929f06dc7e749458d8e170caa58899113e247448b89b927a90aae01f82ab1287363c2f883d31c7a06c249fc3ad03a90aae01f8977102500fe02a803f0556234615f8d3a91630ee463642ab85560ce615f805485670eec65142ab86720acc01f82aa8dd30efc18d42ab80aa07142f184f7102609a471488d511ae247444d90d5116234fc1558cbf073e1ba2155c5e30b721e7c1558d2b0d8e5ecc23f947f0f66125c1b780a310e6556429d8d3285570f4c3d495c904d20ec4ac189b3072617dc06795910bb254cc06597ad2c76205c1438487090a4a4436a894100ce0aaa458c2690bc64f541b586e9a2a25ecc35e953d1a5519f637487cd0cfa1362409c055056e) (ReplayFast.packedGroup 6 0x17d41d2835d06c61e3c49b95b9140e027cba78907156e12d414249f396965a244f985f90a36474cba74b5ba1ba1ecc3638bd296a748547564b4b831a005a59bc625259d08b610a8fa91d5608b47cf4b2998662c66380870b21292c1e9ae828295eb0784ad290fc95bf47c400b4acb9dc608a48174ac984423afa562cf631da605bc7c149f393e6196400b4ac184fe35f455fc2850cce09fa55dd7390d9d2ade2d68f8707252ad62dc85b71925262e135898a94231c148434689a29a1e0c3448f430b0527ce00b83a50bea0f240d8964f1446058491a8a110086295c4f9801695670e7c1ce8bbc8f77449c3dd4ab18a564b2a552cbbf1a8a5d5ca094a759a722efca8a8d44943f3f3c6a2447393ba44fca8a428188e600ec23c4017802e0a02177cfeb0c6a287c37e8fe4828b0eac8784017802e0bbc13483ab02890a065528281002e0bb42fc87f9145223e2325c4f52df90a0600b956d05de464c47881ef05da09a41d585f9050209fcab8864a9457134c94343178bf213d418b4955856a2b9a177c2ef1456005c5148a7485df005c3b385f30f520eac95d83d7244a556c4aa95b9071a0eac13f828505d20bbc9648796950713d45414aaf87365eca555c99d29ed2a961768a9f8bf2146c27a8fd294570bb447cc5f90d23146c32546858d221a1423c484b8a5615f4034921c855355b429596ab153e26742198d9c84170c4c64a41eb827635520a2ca0303da3efa00bc14505da0aa40f59779002e2c4456b884b166a431446b88352c5e04bcb528b33162204bc59a85e3073a1f54bd98b3a802f005c552814503d65de447c8a2a802f2a942f182a9002e14ac0a281eb2ef20bb42fc8903292e2b8c56a820b05f61c9443e96991172547456d4aa583d6051456983990bc60aa400b82ed0bf2240c58e8a272f662c5200bcaa505da05140f580171556235c470883510225b5c17d947d164d2aae0a281eb05da5de48624017aef20bb456e801706262b9200bd7790c322b8c00b93e6954b07ac0a28ad32ef22aac515c2ed218907ae51582ed155e0aa45528a2b057e051417685e30bf2240c5de81eb1c520e7c46b90d50f6e1c94b4c97b317692a961768a2b154a2abe2dd88f90de12a961768145057e28ac5db85b50de2235446b891d21aa4f9c5de947d0c322e8c89d8bbe94570afc27b8145172616ec17685e30c02235c41a82a90bf228ac552890319852a9651395d9197528ae15f8cbd057e0bb40a28b9309ee16ec2f1860111aa235c41a891d14563314a3e913b195528ae5c986192a2a330a513d699110a5a92481c619076614ac9c28903144d24161dc8dcc83d716cc2fa92c52afe14acb4c8a2b07e207ac39945178b7613b2277c42509c10aa60a282ed0bf229fcbbc890516622c4456b84ef0bc6180446b88352dae2cd4b17812f21aa0e7454f8b3b05521edc5f787250ba2156c28b91752005241627a8904954713bc5894905828a29fc1768aa3120a2a92555c8d7106a1dd4302490595465de42f18904954b5de417685e30c02235446b891d106a5dbc3028aa50c325ad458f4aa5825e028cbbc82ed0bc6180446b90d5163a57e4ad487250d7a1dd429592530ab645d41414aa3aef22b4c2f1860111c2204417d979c953f14ac2e983b30e721f548d1910526b12a662dc85bb17792a4e2dd85b5176d2a36b9283f18ed60fc2545cd39198a5b5c5df4a898bca5c6a543d5df05052a0e28e8fc894ff0bb42fc851d09ee3f224d2c2691349283e6988cc514122efa505c1550eea3d624cbc99716b126fe01d924292071fe448185d316dd265e5728b1f2e4e2d9247bc39b07322b8a401c8f7132e111440149979f8a114c75448f79f663ee42268ea6896b12d42d84775a9a62b7409c8b1688d31ea4134899685e3459480f427b8d8e56a20a2c27b028a0bc413d85f30ece0bb4234877490db178c6d6476d850a0a0c021857885eb189443642f184f61d9caad8167144605841eb81e90be61ea41d885f911ee26fc3b68a8b05ea1a348bf846111fe0bc4175879685eb431c17a49bf85da1dd247bca2307d521b6314862705a621b23bac5f9218e147c4df8fc8828b37143b385f30a5615f403485d52cea545c1d88e27028a2842351c08b1d5511a62c088f7141d0bd63b387752ab60f5c3d482f50d4e1a8c2348a7f0c6e55b436c8a0b05050bd623d80370af2055c17a839305e21e5a3b6ca230eda15f253fc47b0d46287c4ef8a7d84da0a12531d2c904c1285604f84888ec3098499084768cab436c19e42f7ab4a09fa13dc3b105da09ec8638a750bb619545a885b705ee14ac39c91a30aaa1af427f84010bc62ac217bc27b0caa2d64176827b218e19545a88a7509fe180c470881111b220c43b08b3d05ee2c7c1cb834d027a0ff4b69818507762cbc15d815b161a285453142f78bb60ec4bbe956d07de267415d82b515f62c340f0836514ae1a8417b465584f6431c53a8a7d14fe19542f282ed062616dc58a89f9872e1b8c1a68f0e8ec3176c3b5876113f12a0643e88b92a3d0d061a0801e94ff29f413d90c72ec20bb41894a7d84f6431c59985e505da547c46a891d229244ec5908ec101a61b8c6d64a7b86b238c247bc58314e610d447b883a94ef2cd459d93e7162129d617689618bf22582539c59f25fd1db62cf883a8dab0e343b6433d858e0cf2367c6d50d9e)) (q (ReplayFast.packedGroup 6 0x4d842d183b10186067ca3e83e707ae48940ac89cd02c2010c17a8b06826317f436485b70bc65474470881102622e345c7820b07360ef454483fd07be0f3c0b4874b151e2df2098c5b70bc65474470881111ae435441a88d508fe15840c586050cba4e6c098852919523184315834914f631c2364c3bb0b6e178c23f89cb2a3a235446b88e110221b245578be68d930ff486a88350b6e15840c583990c0a19741ef813106921cbc294c79f2b5257e443986c90a511cbe6748a7b1a3517f600b80ed0b6e178c23f951d11aa235c4709149106a43544088a0b139a1b6c26c8c3700a20ad410586052ede04dc09880a701b620843fe8c2913dd082e5c686e116fd02960528619042a02c42fe82b5170a16ec10545fd8c32085405885fc8e2b19749cd8c5a8bfb16dc2f1951d11ae20d446a891d056a1334302865d025e1f5429dd6b519391336b5a8b8e892f197463542a987325b4a10ac215055202c400b96bf07ce2a0c24b8d311a5e34a44048cba892f02c4b9d947d07ce178ca8e891f11aa2924a0d44618e261cba10ac2a9016211842f18c7718fe08545c04461855202c424b8bb51a5e178cb9d85fd125a235446b8cbb123a20d4a0995bd2a2a028c0978d290a561d042ad85590b4611849ce8d3088c31d0429585f507ae1d9c4e6884b0afa296493e868d08c21af44658796892f11fc2f1973b0bea02c42b085fd11aa24748a484970a7614ac38a8bbf0a725cec23f84cc8e2b0f0c37587d309b21d2ca0444cd8bc624b40c585fd11ae435441a88d5123a4e746a2879f2b7a44f4a6192d702621c5432784cc8a7702c4b9d84970bc617f446b88351b1a29d224bc5e30bfa23548a4847f0bea1d9c4e68a0b11e61b6c61b84d901a61094948815b250a17f446b90d511362aac5de8bb7288a1b1c1b791bb092e14ec6ca4aab8bfa236441888d721aa24b46148cc31a6e33d409d818503060cfc1a5806d27fa3092505c5f52bee3b0436d8a0a855302941548bb50b7631dc0588d8d0c3234c2154c0b10c320aa464085b70dc62a84a3e8c64855318642db80b1055236345df42a9a8fa18642fa80b10552186437383b3270a178c2db85fd11aa235c41a8aab1b1a2a2a555d56d27162aac2cf914908fe178c2fa84d9084a3672154c47f0bc6062c2db951d11aa235c46c891d229220d441886e7273a4e6c26c8cc519ee10941548d390276064cb3380a306e221cc290857f02b6061419f834b0f7a309a54fc13b1979277e33d81b0814b17d43d380a48163071c05840218bea14ac010948d01c204342b3491f99ee277c6a240b1953e02c42fc891f011a2a0c3fc40218baa17d401080bd14592a0e1f3947d0bea5cec4e683d72576489436d964f01a603740b084cb0ace2b7c6768d2f197625a4694491f81622a7cb9d808d123e2dd4b5f83e70bca2a0c63f8c79137631525bac1c528fa2cf467b8d4507ce33144b496bf1a712d2e33d81ae8b331e7c3958345058a04f42cc4a9f81625cec54f89cd25761b6c06981bb176a2b7e2f1895b92b636b254fc0b12e7606ec5df8b811507178c0ce48f98c9a0a12058c7a70bea2a0c052c5db2256522447c808d0162029433d87170a6612b44a3877d0b0123e647c808c950718640dd8bbf176a2e04510c5e30b6e0672505c0d3186d277e69c8969198925961d68149033d23e62fa87a7286a176c8959489095a1c5c052469f83660e245108a2c8c6b03ec75242ed84ba098c01c808a811b005c04682ed278d12de0b487792e490bb600b808d251617d400b808d05da503407389df11f108b6a24822c847300e411c42ef83c2549411c825d00ba259405b8af4847300dc3209628842b0e84bd9408d842a023456f8017074a0bb40e784b70dee2a0c54f869f0c6908560468adf002e0e940e793a90dee085411c82ed062e2a7c34f90c7141655b436782ee8ed705547ac44b7a7520852116cec12bd22dd2046cadf18ce0bb411c8adf002e073c5a58a830fe6023437b869f0c6a08b40c6926f096d1a7e219869f0ed52a0e2fc8a82811b2b9c57d808d0ca52d2e00b87f3039e2b7c11c83a505da29a461f93ab042a2d2c93784b723c9319ea3e8214845b005c56f82ed0bf2146c27a818d28fa49bc1164c4985622c3261fcae715f6194e3728652986b4534ba34ac1986a1bd23b5c76b0d2d12d6121822920610c86ac880cf158108461348211096a0c82412c0a9104a20e261bc5e32775198e331830a986b09b4ad84c33a32a5dd24f4c057041e27a2618c20f00ad220e3d4888286a716ec1a94c1382ee3e0a601c65b2dc504b61c6812d0af129f69158a7c97fb17ccafb4bf198a24f045bd4b759d82581c35a4827a3b226f2084c603104e0422564c52b0aae2b240454b5f9abe28246744b5d84d60282471d24311c61f222abc03b006e155a53eca7d0de92b2602d805f278929fe8f6857e93e71c04845473389660a0a177c2ef1fd112d63d586cf11d108e600b84b52d4108865648221047118d6b4c86350e65241e987857c896b005c25a8b4b01ce241c94589df8bea0f1c6bf8269039e0e941ae83670f0a2adc2be81b1126e25ec06689f5226a2afc88f89de920f2d2c25a801705da29fc13480e901ce17e428d928b074a0d9c3c78937064a3a14a74827e896b2d2c56f96892cc22d2c00b83c9074a0bb44f983e32d1248a40e786f70792) (q (ReplayFast.packedGroup 6 0x22fa4accd8319011a262f085b7079225640dd84ff0bf623544318621176205746d28bb1171e0efc1d283e3067e0d8c1b3868892b3256453f8da5171e1bdc3738ddf14cd29fe4ac8da50b6e17842ff88d7106a4354614939b03160f2437b8a67195251446314a6788fe13fc2db85e10bfe23548a486e71bc236b426c92d701a65c842b1924523da3f724acc5b70bc217fc46a914914fe25641e48b8f0dee1b9c6d683a501a60f8c5338327248929fe2db85e10bfe235c86a8835273630a453f828b01ca366253fca7f1b071bdc3738fd893430b042f085b709fe1efe2fd88d511ae24748a487a108fe1b8c88993d509b2158c1ba8828858316dc00b82c11a7e2f841e481bb0bc6547c46b8835074a4e6c1f1836319c50b062db80170bca0b045dc84ff037618046c688d718f620d41e980e50cea35dc134939b0b520a844d08cbe858317942db80171b0606ec27f87bf17560b0489d47bf802e25640dd85e50f7e2e226c1c5e51b3a547c46a891d1b06369607283c9074a09a494591e900ae365488f911d0eba091cb364d83a276360a6cec5e50b6e13fca8f8d8d11aa235c48e90d51b3a4f541b59445274e2f7a6ced51f11ae20d42db939b1b3a256633a8d770b5225626ced35318b936662db939b1b32214c53f4d9999d2020c6544d97835e538c08941a1879e06cc0d6859d03411efe2db87be9b2b0394b498d76834308ac1f6815f0996438408980370341045ea4491f728b101f603e81169b074e746364d7d857e2d426bac3bd0772342a678c34d19e135c6be285349acb16ec1894d55a73632ea689c3b91c8133c61a48cae99bf01c41a5818699af1fcc9c54c6795b64e6c58a4c3f995e14d45d34c378376071456d43538b6e2b941a98b58986b33dc69c8cc513270d144c94c17972630a46614bef85762bea5bac5b7038e0c4a00bc01701192d4e097840125e128de1ad8a36802f17d433a801683e31a3c8d6816102ce0ecc88f81f09633021c08e4ab58806418a559cd9902251bce13486f29557037c0718022951f43f460b42cf879a0ec413480c3059e455a544c35f0406021cb784a83957e369a53ad1491b59294636d886c92b724d45d048e3a73632da277c8d711c5020e1aa90cc802f005c0e78083002e256c52884ef037607145c28b05113a0f9c2fa947d192631640b88c6912d23232528c95b0106005c0dd81c517a62d4444e83e70bea51f46af8cd502e2342c4b48d5489df023400b8d89002e06341e485f5036205844c180d32c9e0f0c2f28a5109961bac91a87d1006e0114492880d079217e4abe8475023a1e3c272851509de11da528c5e52afe274e06a939c92b7020c00b89d312b606ec0e28b8f161a22741f385f528fa32a4631817118e625a464e495b802e063406984ff0bca16dc371895a93a7005c0c680d30b6e178c45ac4e90dce256a2a2c1bb038a2b4224ec5e505821f321a9c13b06a6064c2c98591107220dc44f88b5093a151435e8a508d132e844e98b7a8ca7020412f45038696061210dc34b0a05020e041821b002e194c3444a518e4a1f0a10dc21b002e17e427a851b039e29d210dc083002e194c34480170bf2073c37b84f50dce3fac7e687f304361452329c083002e194c52897632c2e2ad2528c4f50dc62a8452846538bca005c1e186eb0fa2249440686530b1a063406984f509bd2946a3e8c68941b31649cd8b848d13073c64a408389d2020c04642f3a3ee067a116c8d50db62a0a041c017039e1bdc52883c90bea06c40c680dd0cf6020ca3e84411fbe3f6411687050d123f52148c5e3141908b67e48ead1f423f6408682f31dfd086e1e485f50362063406e867b010651f4b278dd91fbe0a4410d914d0d1208b461a923708ee0d9c867859f0e321e5a541d14910d929462fc8a5094ff4d4c6314a758dee1b9c7e64a5b9536318210bc68f042d0a467d082911fb1294628a8fc883e319344ce8285050609b42bc81f1099d254e53f857c91c7178ca8f4473837611ca190c3b106411dee02288e28a0f141c3bd433387620cca338c1bb0ce1130e2e884c28a13170c4a9422786ca089a03ac50900e9293e3868b1894971d245a948278762209a17fc2ff149d27063f289c08dab0eac36a4a43879e290a4c4c175131120861e088209493071c52d4a47872e2aca1e5c08d0795118e2318dbc92ff01644bf4a0b84d24d424f7c24d14a1272e1e68da893370f046e447198cd21c624cac3a117dd24b63f28a4a923f0e646fe48cb91d25582410c15d1bf51ff62e4899a8fa70eec1dc8c688e5f0eec1de8b0c8d9316e41cd801e8bfb0e6c1cc8bd08a530eec1de8c94880f16ec1cc801e85530d24154440583762eca00bc4f5002d08565f38b7b17622e84afc81e106ca0b1c1d5959c82b32dec4ca8bb08263101c202896e816309ac1368488814b0d243154017814a0854058813102b2005c64a8c93156a0ef42f2860111c220441fe86e118b229ec63440178bc60eec00b85290c02235446b88e1123a20449ce82ad07fa357c61e8cd507ce0784ae68bd28a5355fcb5f970682b304c40528215016205646498ab50bc6180447088110dc231a425b8c8d146629ec62c4159856a0852098c0b1042a0294098801707ce51f40ac979b0a525e841fe8c530dc23182294d47d07ce16dc2f189cb2a3a28e4470881107fa291c1ef4159802e) (ReplayFast.packedGroup 6 0x61c0c282ad06a707d42ed806d025e2bec4b5938a86730ec4061964d26c2067c2ce81431306365a146c30114720a32180c3b707725e6c597826901ca030c6ca82a10de60924089428d838e16dc14685e1003e0e6c1cb8ce927862c7a146c1c700aa338c9e196bf1ad61cf46b0420982b2069c06b80170411083e0728675045635dc2ce85a702be124c1464209838e16dc1d882090bc217fc46b88b3041e0c049c78b5917de0c1e163835703c20c0cb4092ac8603030c1d8964d1076067c11585a302860d4a107c2090b6e17840e385ff11ae435410783cd04d2068458f972916ca0f6c16682bb15f60ace50c88171415083e10485b70bc2071c2ff88e11022235c86a820f163e1cbc1fe420f838e083c1fe83bb27865afc654873d1939083e2db93c304f633a2104c0550bc60acc1078ce304120aec625420981860d5c0f090fd0c8209ac488807b04124ff2159c1a10565083e0e38a8107f9056606b82bf034e035c00b81c70b6e056418083070bc217fc46a88e110c6204415a820f15ca2e3c5d8826907a603941a483b902ba0a84b6981f52885083e0e385ff11ae20d41d58399032e599c051820f06720edc1dc979b165e344413480e52d56560c54143398732071c2ff88e11022235c41a83df067e0d441a4873b12b23062107c399038e17fc46b83ab041e0ee4bcd91191a35083e0e385ff11c2204446b83df06a20d241078d1a860f16dc18081c717c2232468a839906925b4c720887910fa358441a889b21aa22e4302812f060e09ec6b5430789fe1f7ca8f4301838e28e418085e10bfe235c41a83070772238c5d84307838e17fc470881107fa007c1cc8ba08603232419c4159838e16dc1da82c7060217842ff88d7106a05641f287a7060e584c5c743e58b6e17840e385ff02b2235c86a82c707ca2e3c5f3961307361ee435e88e887cb0e640e385b70bc217fc46b8835032e028c0ac82c7075608546548359278108561d5826910ae584a0acc2c7061e0ab410a8159038e17fc46b8835060d08560e385ff055a0eec46b90d505aa08542ff88d7106a0eac1cc8605003e04bc19f830303c22fc2180c2c700aa2f841f28ca32c26039418043e587ca35ac204c2c7079e0f6c13583ab2b5a1a221f2c4e9058e19c46b083590e824ab41568c4a876b16dc1da85e1038e17fc46b883508120ad42db85e1038e17fc46b883507ca17e40728a0b0576237a204cb1f0a6a2b921f2cc630a6a2e3a1dac1c70b6e338c5f0829127350ce66718dcd17c10c1e302812f060d0bbe0e38aae85830ce496c420fa1aa0e6c70187b9003e1c9435e833f0eb63a245b541a796ea035e00b82c101ae2344a3d87bf103a069c10785db075e16dc468947b167a14041f288d91062071439d977d076a33dc30a8c2703c20d94bc595a52b06267435082ee876b071440d420f8582035c00b88d128f61efc40e81a70b6e2cf428083e511ae226c41a81c52eae1fec69c966b2d55069e16080d7002e2344a3d87bf103a16dc59e850107ca236441888d7113620d40e28a0f198a083c1da8cc519ee05741a28c35030a468c39c812f0d7a069c2ad80a30935083e2db947b167a14041f288d9106207142048c81041e201c61344098b6e14041f2840911a920762db8b3d0a020f9446c883111ae435441a88d5117607142fc87f91a8a2a94b9486c7198a1ecc392881b19ee057430a8c2703c20d94184812f029a060c69c90f300e61d2c3c9cd270d4e1e4a40dc2c706b214fc9568c268ff72efcbab8192841f0f3c13483db059a151c3fd8269079e03244de8817041e0a82403ca1910aa282a183c73b060d14fe1e78359058e1cfc1d595ad0d3a4c240af816502b601c40c1812f27f60c0c3a0881b03da0d4e2bc92dc81af0b043df801706a6278c2f085b701ae07146bd880715f617ec46b90d51b262d94b948b1f1afe312206bc01706a6278c2f085b70bfe23548a4853f103a35fc4d089351af6035c5fb49358b6e17842ff88d9106223548a4861501ae31ca40ec5b70bc217fc46c8831134220746bd8d93126920760388615103a0d3c65b4935981224d4628453f8b6e005c1a989e30bc217fc46b88b3074e256c29f8b1e92b717842db893516ca1fccb0b946916b21c94acc461582ba337a1a9c3530a0207142db83cb0bc20f9446a88d7229220d44ad8d7f0c2a035c5c74615a3ea576409d82bd16be1fccb0b861518892d7e1b18c511ace1d044ac495b91ae20d41e481c5002e17e415e88df1af22d7c4ad8be696bf57645af43538b6e005c5728055031606ec40a85e111aa235c41a88b321aa201c6148b650fe6585c5ac83530a4604ecb3383718a860dc4a5f4a218eaa504240ec189030e04bc40e47bf858213fc51085e50b6e1efa142c28505060e3413581e314ab23ec19b4a21802e01540e283ca8583005c1608a211b3251ec69f85b709fe17ec46b847f21aa4f0cb5f8d451a7251142918a549b33005c512c9a11469288616085b7002e179451284ff0f7e288463d8a7f8cea16749b04a2189fe2882512c0170582289451ac3c901864d8491a859d2c9e45f40d84a2593420b020d0c0e5034126861d393aa92b3078457a8a3506111a261ac873b0e7e5abc34e88fb26110b0600b82c10bc226843448bbf0376205427f88d7144a43546628c291a8a1e9c4ac83d301ca35dc1348a67ad22)))) (q (q (ReplayFast.packedGroup 6 0x68600b804d010616e46ac97072afe0e9c9c78cd30fce4eac6844083809a005c2fc849b06e2235446b891d21aa4dfc041827b0ff206842748d08834301341b888e11022235448e8d91034234bc6498a6d057629243a58c3b1396334a0d0c04d06e2235448e88d721aa36441188c7703420134599850b0bf2146c848427b8106005c2fc827b146a1a4213dc9a10107005c026849b06e2235448e937f11ae435441a808304f6138c274c23119d909ee5e88d2f0cba4e6c30282bb1aa6334c097827b1875138e86a88351b2208c45da848118ee0b1c87683ab004e0ce2041c017009a126c1b888d5123a4dfc46b90d5106a020c5d38d092826530c6c880a30d7a44d46344083809a005c24d837111ae20d446a891d09c62f449cd8d9119a6020c64944e3809a0dc446b88d5123a36441ae84e307460fb41198b8489c7013441a928b1419126e155849b179a28941898d2a893735642f2849b1a560ef42768aad056a1c346678c8f00a608cc1a48d04893713d48628d8d11ae58c46474231877a08c4ad444939a12120e9bf815d144112066aa8bb487db0d642c743b782ba43ca197c9ad07ae46aca8092250af6531c19795ac860346aca80868b0bee0ea43d383c92a6e0ed44e089ad245609b4ad687c3247e09d217fc1392d050bbe0ae875521e502f611583ed01ba1d8c2b38673070202f426588fb27b10b0643490f2845b0eac1e78359058e4fecb5783052b5a1cfc17f869d0581064e1a2882e81af1d043cd404d802e035c02681930762071c2db85f9045a17842ff88d522920edc28d84f505de09a423484810602034c43686db2356556c3c18a1089030ec423482690bee0f5c3b4892f059a556c1f28abf11e10f9606480b711f628f2177c1e9056a0bbc15f8b0a87b71ea43b483330c76125410b955a876f0dbc95d876901a62944aad422d87b223441b792bb0ed2034c2f1951f045a556a1b8c5e10bfd0dbe1d8837086db2124011435386ae4fea0c9c0d7009a071c0c987e51fbd0c061eb89c92521069e1eb87a904d2572407290ed2522138c1504193809a071c06b87a90b6e005c0d385e10bfe235446b88d911c2218c41a883110220bbc18083ab032609a4b0992dd05860d4c5d782bb06920ee40ae831916f2061c0fa836500da4ff21a9c26907325dbc051960505762a3a0c9c3290b6e17840e385ff11ae22cc41a88d50326181409782bb056a2fd413d8c9a860316dc2f081c70bfe235446b883522920a4427f82bb06020d4c3a28b7886a706f49cd8b1d180e0394505430186020ca615a8b8c86030ad452d42ef8bc20bba148c8e110220a445d782fb173d0a46470881111ae20d41cc939b2c0a32d213dc7410d01069e0e387a905560f5c148826901ca4a441508067117e13bc0e385b7106a435413d81a68523071c2f1951f11ae435415a8290809b013407681c50a0217e444442f382ba1ba20acc26b136655da08fc7ed1fbd013606b87a90b6e005c026835302b2047c46885e107ae17dc95d92252c9e034c45f88b51601047e00b80d7023e59341d580c306ee067a0acc04d06a6035c00b811f076205644688b1107ae17dc0f489d916762af459a415981ae16dc00b82092576034c27a87692ab61b6c56f411f837616dc2fc8a71177228c495d85e11702034c45a404d81ae16dc00b830102b20bcc19483b711a22c842f0815d0bfe235446b88d911c2218c45990d5106207a459d86c7288a1ecc1b5836d06de1c94026868115da0d2c0c38229063101363cf88bb02ba17844a585b7025e05340c18b350a462714a4587270a8621cc08f804d0eae12042418130876f0eac06b801706e3030c91292bb127a190c0cf43298602056417980d70f52005c19483d70bee4894b279577117e55ea194c0d7002e48941eb87a9065209a40728a6686530f5c1da83ab11e60ca40f0836506e10ed61d587a90fca1ceca7b87370d9a24b2194c8f30b6e0ca42f085ff11aa235c46c914921aa20c41da83b707ca0d2c0c383db045240521f2cc2518522db21edc06d159601b43c7975c876f2e8c6148cf4876b056c0ae929118ca034c4c8432997720ca469e4371ac5a096a179c8b701ad056618080d70b6e005c1a9815907620bcc2f085ff11b220c41048b21162205744c98b3507ae17dc4ec42f382b20154104c0c307624894b5f893d05e505662db83b502b20dc42f0826907aa17fc46b883521aa039494882a10412019c93c83da876b234456b88c716210dc62db81590bc217fc46a88d710c622ec41a90d506e2057410487e513aa54043a590f3197a14d418d83bf17010dc6655853517450d4e3ce80d68673435441a960283df07843d483ab25ba09ac1e882c72b5a07bc0f6877711f6556c32a9290865313fc61483a10ce21b1c48c97b31a66203c2c995bd16a60ca2148cb89185232820acc5b705220562180c0d70ed2556c36d80d70b6e13d495d80d315bd0a3647d92248413305c29a97291779064e0c585232cce064c09d8370834f2f7c9cd8ce082b32ee49cd8cbe81af035c15f8159034e035c00b8209038e0f642db8301051a0ce41da88d1165e17841a4815d0bfe007c46a88d906da0e6c431883106322d940c3818505760d4a1dac269018643f41e98d9486730c040e383d9067223445868b2f0bc20d240ae85ff003e235446c836d0736218c418831916ca) (q (ReplayFast.packedGroup 6 0x55fc1b888d721aa20d42f082091a1233b45d38e030c0a1c94097820f067e0d4418481e1181d083e10480bd022e013400b820f080d0d4eabf828d017a013400b8d591a0a2f34695839b03760d2419cd4b32da50a3610488b7022d083e0d387d28413045c10481e9002e047c10489e30bc202f4026820f06020ce46578cd3197616e41cd828c86730c044f1835502ba0d141a982fb10fa22e419c43538602278c2f085f91a5e5cec1a98b33073e0dc42ea88d511ae236445d90d510621edc4d381872eea06143928c1d00da347409786a70ab214842b484250a3611e21aacced057e2c92180c1c7038a2cca107c2090b2a045a104c11f017a045c026801704120c044688ab9041d0c061048117023e1fa41804291974e0edc5e54209809a047c61b80bd022e005c2fc803f2afe0dc446b88e1106a20446338209090217f467884f52da6126c54d8ba6841355fc1b888d910621fb41048caf02ba337c1738bfe841355fc1b888d91062231c5d3815d068a337c5b883672095047e05e8117009a005c08f81e90fca5a84a80874b0412083e0c985e1041e32bc5cb8cbb0b760e64146ccf10941083e4638ba7176a057417d9493119d082668289b9179a333c4828d2a8327071c0dd8bb4823f02f408b80170412045c026811f038e06ec3ce8bb4823f55fc08b80bd009a064c1b888d711c220d4408811f09020a443708c3e8327005c02680bd022e35646828bcd199e14d409c883510f21b8469587ed257648947ac893d0c8502f608b87a9009a083c0c981c7038a4aec05e83ad058e4b740d0809d16660a341aa9632817b045c107819303d207140e385f7009a005c2fc80bd007e2c545998b4f157a05c45a440bd822e083c0c981e9038e013400b80bd2ce20d4e6958d2f19762af46944193832607ac08b41a1a44a08ac95d815f099625944c14193841e045c0f48193041e045c026801706a6120cb83837111ae238486a881113ca0f942fb867503420ad464941a1856a0682241c0bd0672235c47090d51022120c1f2c3e509260afc5a744938b7256a21f2c4930d7a17dc1d8846922160b341f2449389260ad462c449387fa0eec15f8b04890702f419c88d9106217dc65d8b330762545c15b8c7708d2201c1668c1d147a056c4d343538556356466780bd1466353a19cc3710c06142cabc43338c9621f213dc1d11a9d083e08b804d041e071c0dd96711769083e08b96f5041d08c61188b97027a2f2a118c13902763332107c1170f52013400b8193041e08c45da827b056a43b45c2427b97a255fc1b888d721aa380c39295a90d7a23844088835172e1cf41fe8bcb077654dc3b48a0d2ab64b5447882bb16e226341af88ac8463045c0f5823083df0b1c0f783ab067108c6abf8017009a045c0c9820f06e2235c41a939b19760ad415d8a0d17fe282c072849a841f55fc5e68d71199e07ae3b4955b092a1a3c16383d10f5223fa0c9d671022f013400b80831ab617840c98d31038e083c08b8d0b1aea0d2415f8b51080e4f0c5e94117809a020c00b8d5b0326083c3d38d3103d62f4c08b82bb066630f208bc083009a07ac5e980171ab6064c698820f038e178466a8397069a0afc5a880bd022e27f4294801e83d7013404180171ab6064c1078d31038e16ec40a839911ae20d40ca939b057604bc0f58cd5187a0ebc3a38352841f34c40e385e11abe0e6c43588e11022581415a82bb1a16325461e8a0b01ca35f20c9c083009a064c0dd8bd3002e07145128b508327005c02680831ab6083c685815d032608c45e985db07924a94a28812f19aa13d41a289010c0508c60c98017009a020c6ad85bb102a235c1e488352736514466a4193802e01340418d5b041e342c0ae8d5f0b720dc446c8831032628d45a88cdf1af630f20c9cd5f0b720dc446b90d511b220c441a88d510c605742f08a9117a62d6c23995bd2826530c0c98725025e04dc05186bd0d861afc66a954f226a30f464a86150437086c3a887570005083e9d38017009a020c6ad8d5f0b720dc446b883521aa26845e98b5b2b7a4e6c392812f0e5a3352041c04d002e1794041820f04f608c40e381bb1a5633b45da87e70906516465d8523029a34a2118c04d002e08c42718ced1aca2e9c27483130b6a124a274c5e519e21fbc65744e38bca0f043aa84830b16540a249d38f1a0508c669588d1278608c213dc04d041e020c13d81c7037607145da93c3166509ee04184090106083c026827b092613a49e184e3093513a602684ed2eca02f459982b709d231da276c04d06e2235448e8d9118ee045c59984e9857a201c60e4117817a045c6bb44e38bca27e224dc2bf1629124e107827b0106005c9e188d084f709ec10780830812179402684930b762ed44fc8b9689270dc446a88d7123a20d4b5a848084f7083c02680171a5608c64dc8312841f362404140d58fe64e32041c5e5009a005c04181c70376071406a8d2b2e762ed46978b33041e33b49bf87e702ba1d544918cbb10164e3c8798d28841f179405e8d2909ea2af42fd8cbb11aa083c48e8d9118ed035604181c5009a179400b862101aa08c451a8b2526fe1f9c0ae875512462c54405938f21e62d22118ca35055503560dd85e52afe2f345d380d526fd06866468abd18b1020e02685e5002e020c2c585b91ab20684b9d84932e0e55fc05e82bf2af1) (ReplayFast.packedGroup 6 0x22c47218c96818317dc3a081ef0c7612543b4835907a20cf40b2868f042e030437a830d0d721cfc47d41ef8d9607043b189c311c220440e082a918e20aec0f7453b8ef21d4446a88d7123a20d432e853a8ef31d0411681c10b764314bcd8399038216ec470881107be0d241898c72892f0ad424b477782760aa46354763838216ecbe14497a8fa07043b18605025e1d444708811041a0aa424b476383821d6e2dd97c48ea307044e14745810204721d7c365075d06860d0836e8e874684a83473f93064a3a39bd17710fe212c93e92368e63071c102433d82be4aca0e4c3d71d822ff40e4877902d20cf41ab90da88d717e43fc86f708d51cb62f1847284d709ac94746a58bea1d04546852b10fe0fc44838790828f1d04297814724a51a5e2dd934883df4354701872509261af441a85b903de1814bb78beb025e028caa744578802109c22b466b8b7216ec5cf44c5838e13121dac3d70769131605e84c5057e0ad45148afc898b09242dc82bf056a2bf41e5820506e22bfc46b8aa904590fe615f8b1c84930afc15a8b0a841b1d04b4742058bc20ee41cd85b90692007a0f9c203079a0d7c3b48eb52ad6519453096ff11e2037c07181270d4a008c040826283e313148c284171c8904b6bcc8ed280f7011420f40398d6e462200ac1f1145207c488280c70dae0a0c335801504d609b419793c30766442c19891a30f161cc43c4877d0dee5c440aa8205099e00e40f9808700f60924543812d0d2e19ec9a64205a08e3dac0be8edc83e30ecc3d381f1041a09a41fc80e507a62694ac186170542572405f864d0d1e0814033899d147a0bfc2ce978c841b3624106472785de230cb4d420d841a13ba374c0bf2ac90b2616489832575159e8d881b085970aec627420d83e21cec1b28681255a2bd416480c3017e054c46e96ab0e8e1ef4956864d059601ec4ce820d27f913be277856683e336240f84541927a483a280c00702a107c628089ad0dd209a41fc80e507a6269415081f10a8235da374c0e510a51406374850119e64f0c63e832f1a8633041a282c50dca3b5c69d8bbb0272240c0aa86f71ed502c605885b08dd34f0c28095850dd11bce2b281848cab1b4c3a189468a0314043798c7d1a5a4f0c1e7947d0bd634ec23f8bbb0b8a062c1e187a12a1e128449080d3105206cc0d685210a46167432a8d348de714049e183bd0dd30ad43748c908a031404b7a8d428a035bd428046e99716317c348c5c51b990c062e9830085df17a417745258a4a25ba160c5e910421d540ae82c08d1717d45a54689980a0b1460a46738a1e3fea331c5eb14e9195639c8b6e8c9714ac5b7464596de5c9208ac0870229190e2eb8cd68c3b06e4af682a88c23039410193512ad62814138c2712249045628781148bfb13c46c545b7a48e18722c7c4fb1599162eb4d88ab09050e1e1c3838d0596369a2bdc39b2229159e61182b118f914a623f84eb26c50f461e890a08a3f13ac9f54501856a329a197c7e507660cba27fc045001d085e1e891812612085c3f144ef85760ad45f944ed8bce4cea274c5cd0fea1842273c80b0add132e2f8922507ae18e46ff97be82cf480490192990712059c0b088f8894311fc3718e2086870e6c1a141a78c72069a24cc5bd08fe139c24c44838bce11fc2738978890317d44ef440791ce227c48b94c287cb0f34101835f0d3a3dea1dbc3a114dd0ebe0f090fd15ea2214320427b84f610da1b5c3ad2a4e050c26581a486a75784a0c430187661f24b55930085ff58f49804291a2e2485cb95427b93ce09ea146c269079a284a13dc68d22ca0a92130c36b0c89086e583838d0cc5069e3f591ab1bfe173c0d3420f876211a20e8c39b1145069e2fb83d70f5239320c9d7bf2449042617f939a817b045c10481092d0a0a340268193051a082408483af017a045c02681a70bc2083c0ae87e5296e0744a8085b30e960dc446a88e11176204414890f3055234a2107c1a7051a082408483af017a045c0268ced174e0e6440a88d7106a599c0e88d02834f0a341048109075e02f408b804d002e34145e68d2b07720d24720827a821301340d3828d02122d3c15f8d2e8213013408b80bd041217e400b81a7007e0a34180820f043605742dc837111b220c447088110dc22ccc30a8c1d06a60d941d681e10a1604249489577127a57f4011962b00ce0984353851f1ca63472084cb330a1630740f083010b720dc446c883111ae22cc2fc80d3021204bc0a681831a5201cc28d85230a8644dc801410983c20d942dc837111ae435445986810e4a1d048dd8d290d7a5484a9480a302110d561eb92252c9e58021a9c365030e5dd40368d1d0d4e549210dc3010bc234246768b250b7221ac46b90d52b52380c15c86bd0e4a53e4607420f809a069c14683010bf2005c01f8209017a045cabf837111ae236447090d51062204495d92252aee24f400780d1041e086c18086e116662ed430a94c321ba307435e87252a9d083eabf8d0919da2c94ad48e0305721af4392954f181d069e05e8117002e0dbc146804d03260d4cabf828d009a0dc44708811041e069c10dcbd1055234ba0d3c15d06e2238440888d721aa20d446a886301da082416a8117009a005c3708bb5148a5394a0995bd2986437405181370d7a193c35f81a7085e31dc10d8c1c841f013405e828d06a6))) (q (ReplayFast.packedGroup 6 0xa1625a9656844f0b5401f82270f5217dc518922511020f4c136c08d117d089e2fc822706c61e2c88287f8844f0b5401f85f9219a28a43fc420b83ce5862104cf830aca41c20e9c05d0111047e8a7811f05490726a71864082b305640dfc7010e0a428a0acd0ab0e1642920a3c38d1391007629585d11106121400e411f8542447c88e868d03a5032e07283d304d20eac1ff80c72b06185a05cc3d307de032c40b80b90d69020e4ee8bd480eb17444ca97c2809b45344a9403f823e020c01f8075009a020c08f803f00ea31544308b7d0b7606ec86288d52d42188448e87ed18a644ec631407580ea19640ac40758cb2271c2fc8b81037628a463f807519021fe42f2847318f21d041168c650416138c63d4075938e2e040dd8a2918fe031c0f583af18ca2fb41a5872d18f21d042628c7b1386057446c8d9b106204bc0c3953100ee31d201fc11f007e01d4026c04d18b101d608f803f15fa142c0e281470792072463185e5041231842dc860111ae236c1d290c7037e20d444b8b7d29ca138c52c913d2b7a504c62d8c530d7a1c9409780a306ba54c4b548c57080201cc03a845d17d21bf424e874b050908266cf8146839300fc1048146807f051c08f8227022e190c1d185f903922c3458585b9011a431c01f854515a20dc427188d707da2bfa0e4c859038a190c1b183a30796072446b88d9116620c413685bb1212071465484e318e214fc1168bf50e820c1c64d426d838a2e3c5c684e30b722dfc29f822d16ce1d041838b86844f22dc0a341c9838a12320a3c11f010631540a38159809a31da0a3c147011a17dc1eb8b010a16071430188d703922e04912964f057a0eac1da81eb02b22fb463f893d12920d949e041c991b220c446a88bb11a22c0428581c52b22033ca9983db025e31e4632946702ba1854392818517da0cfc95681e1067a1b520a3cc81022e2c0428581c5011a2344271860318ca235c1ac8147170228a4ae98c7e828f2c0428581c5011a234430188d91062235c45984e318ca0eb4a578c790b6a14fc1838bec823f047c3ce811f0392051c0418227218e2e4c0dd85bb018e0cbc66183a10bc613d437390c508e6454446a88d711b632f435e9149117620d486a88970ba206543db854f025e1c9465f95312d5232e4200842708b213640b78a78844f013465d41978a1e224a08fc11f0792051c1d283e3032e0ac41b38c08832f045c08f81c910c24e7449388b9023e051c1d283c907c60d9c0cb82b116d1047e0a38083198a364449388b9022e089c66185b9218e047c5c94227828e020c08b8cc51b22249c45c81c928ba065c5c941bf811a0f2c0df8b9a840b1c8416941c9828e020c0e48205061a0adcbbc8b1115a602f452e8b1d079617841b8847311ae236c58b883521aa225cade941321ba530c09780a30e4a1af4b548401081a2c4c113842708b201dc1738ae884130e942fb96ef234e1fb4a5e85f707ae1ea4ab3826d1275081686382088393051c04181c90a7608143f98331022d081618683cb061a08142dc837111aa247415b85048a77431c08b45059b222c7a281d68924c912de6ed8475a3e64912186c1bb038a2b4a113c4f71545081658e830d19d1072615b8b108343235c6b74147840a020c23a922507ae17dcb2781c9034202f40f5822702d6051c1da88b7056214120e4c3b5116e48940ad83e7002e07242628227152614ec0dd85e3218a236441884b71a6e33d4612813b0a0512de23984b68a770ac45b6450596da307c61094e5184913162fb87a9139a1d9c39b422783d623cc11344b78562307a0d5c1ab13b9125ea0994c3014625d223ac2050bee0f5c912957b011a0562113c1e106ca097418892c9044d0cf618788f302ba522c0c1874b00da298caad4337880612640c88542842f22e445090d10bf508160418205042e196408b8a29022e271c5de85b9022e271c5df85e513a5085e1028083017a28a410b8337067a11ae86380bc867b0c3456b4337817a085c5df808d167a142c2fc87f91a8a16e40e282ab28f60dc446a88d711b222ec45988312b2254cc0978d3928ce148c3928543045a33dc0ae861521e627140c18185184e1d2c223833f0f25085e19b85e5042e4e3c9ce830d124e29a4a164217866e17949ce8927117213d410b433786c60f2423a82b715c90c360e288ae842f180c2fd81c52ef108362ec92a50f620692105c5f50d4a1eb42429176840b081451480bc840b19640dd846a832f16ec08fc1bb218903063a0822c8107030415a84c5023e082c15a80c1038e16ec86288d7106a1c5404188e110220aa462984b718ba0aec5f48605025e0e640cb80a311aa452427a85e3098a047c2fb83d72dea1da41e8835f18c21b6c89e8a590e4a1af4a9882852e1a315c1c085fd066e034c13588fa81070ad40608c6301060814105d0c716f908160e38d64803b106420b801c83df17dc3d481c18a5645dc2428767139a1bd4346857c82cb0384b5940c1817a13144e382b50182071c0b28b8903820ed45c6820503d62dfa0e0c9c7099a465ca834165838e271c53d81650c322e3410585b9296505964e385f5038e0f645c78165170e16d418941658bf21744106887f156214ac5c1804b063e481428296ab09461fe484840c1856a131424b853b018207ac0e08165102a235c470883510221ddc302416598da) (q (ReplayFast.packedGroup 6 0x32c20c3c0e510e104ce86288e110220aecb028b6914162e42084c66b173e43141cc88e110220aecb028c07141632d206cc00100de020c00e83cb0bc2036427a82bb244a4aec07383f90736454439886bd057e2ba4587970d11f503661e585e1000201bc235866b0106431446b883501b20e6cbd9849a81b32c7466981bd173d020e00e85f70cea00043ce806f198617e4588850b017a178c71488d511ae452441a90d5079611ac5c98a5928264374ade86bd01461c94097877d2576427cb5480d308fa10341228cb880df007436880bc803b00fc000c0bd08d61e740848001038e06ec95d8a3109ea034c5c085e30dce00745238a99177a26ec5db81ef1772153c10b84051232065a00ec10900021e742358a310376071c3e587e50c320662000c001000b1d6c29a400180de16e405e8109000a02840728001072e11ac04181fd01b200742f184f5218a454447086bd10220bec099401d869a02f4295801c826709ac5d540d9800a020c0fe800100de0d342dc810901ca4a440ad80bd08d60dc439888d711b6236486a88971062124c0c286bd025e1c343859531018e09acb5484571749020e0378a3302120014072929102b602f41eb8001072e11ac27a80c704d2178c8a882a10d7a07d4885827d05760e045d485fb16e501be0848005017a1b44000846b0e860bec15d8baf03e62de2002c46b017a00040028a330cfa07bc3768001000a16e42358397146619f408480bd0bc20dc439886d711ae2dfc27a90d50ed21bf48a887b705761b6c35e872516ce09ac6fb80d30a9e2e0a002c0050bee000408480bd08d61ea41718373218a2f7c0e092c4800b000408480bd08d61ebc30c86cb05c60dcc2f180828003042405e846b0f3a0f5c00080e50da2028494884f5148e2ef42f18a3322a22edc35e80c707fe09a40fe95390dde0a0c150826b00ce0864b8681e50046134c37c82d080031e7423585f7021202f43d48b810636291c54c8bbd14662edc27a85e3218a454446b86bd0d861afc86a87b70e4a1ca400081c117710006235879d017a431446a9149018e1b9c2f1800101a6137c2a7847d076a2eca000c56108d61e7405e90c511b220c446a88630dce261c16a929102b609ac2a08ba32a620b141a282f3077e1d5c18c8bb3030e061400081f90a9e01bc09980d9000909ae1359291018e23ec20c96a900860a0a18dc46b0f3a1f2c3f2861906362ee2084c46b0f3a5cfc3de834d244a056c19485bb02110ca6235879d2e7e0f2c235879d0bf24aec19480e7017a1b44912815b0f7a5cfc1fe81fd0f621cc413787690dfa23ec96a86ef08320334367842c87fb0d3416a88c511b220c40c282bf0ee90ca6235879d0bee0f5cb2792bb244a1ef4b9f80bd257256e4914871f0fca02f42fc8329213e13d435e950511ae238486a881109260ff41dd8b8c86530ca451987a48f7b11ac3ce973f0f7e11ac3ce80bd0f7a1b4452392252e7e0b5456b84f5177a178c5199151176e1af42e881fd057a2db4b8689e102522dba3dec46b0f3a5cfc3df846b0f3a1ef23dfc8c707951ef656b87b3856e2e023d8c2bf15c51e9615f8adc8f470adc63b479384d6025c9db449f8b6a35bc2918c2a834320d40d0401d8be61ea48bb801d2f7645540978725093d1bc643080bc8a8730cc378442daf76427a215c3c926850c6e3208b81177e2e4c05e95372a021b2c5d1874b176e05741df89932c2a0c6a0ccc7a7177e02f4a9b85f723560f5cab385d712bd04c6291847f031653ac6d6842d0856229c41a88b3100220a40cc85430f461e9405381308efb1dec54f41ad88724d3403281ac8ef704e409e8bb689cf139c4544779a52e10e43bbc06502251d8e2ce81a48ea30dcc01f88c70ea22f9c5de87e70c422eba3a8d72f01791cfe5c787e716fd0dce0e380bd007e231ca8382e3872e0d3446b88e110ba20441fe837307762e3406382e28daf0d340e383bb0d91032e06580bc8a9f153c1c642e38dae0a0c17191048e6f031c36b83b322151cb62878db08e430d3400f4715a8ba02f237ec5f707a11b5651886b58c423692293c03f193a5c9c65445258a4e1492352c5d10142031c41a90d5223257341db82790a5e125c31e93d722f11a5e5268c81077e33da2acc5d30ab21dec2aa467d856a2e1a1f6c75507d9163e2de858e8bfb102c7a7438d8bce17f217fc38d05fd040e2df93f6805b00b408145fb86be17ea314c5c12cbd0f9631483e48c8717c42c242a983720aa2106c3a70419081601f8c5e825704ac102426b817609aa320c2d5007d12be2578a968b330e7c2cc46179482055a30ac5eb0cf918163738b8e803f179400f456b8ad635ba00fc3bd003d17ee1ea87692bc9153e452853e8a8b2ebc9f38ba88a7f178ca15453ba7aa2e820fec1fd11da556a0fec8ed03f9141615a8b0c899b2efc9bf8ba2898b2e849bf8b90896b51f4468448d89ea1b8c24e447389ee2b8a22cd39d09990fbe89d8cea87db219c9bf43db838a06ec57243158782128214dc3c1053509be15f8ad483130184b5140df8b6a2ea205ac315031101f6287807c814309bc06f8487016a02821dac50f23510ebe36388e687470ef434b4147828e0e4a19ec26905cd089e11380bc866345bc9304321889641d2183cee11d3e15947674243847e090c7d64227844e3f7a173c3d32d2606b2169c2690641) (ReplayFast.packedGroup 6 0x33142f190c50356238466e88110ba20aa40958a0b196d007600f801d0daa020a00ec11700de16ec002801d0626330a0c2c313197d045e00f8083017a0014000873719d104260379631010501d628b8707074501be2358005003e020c000806f0d6a2e4a037c46b000a0074335800106262e8200ec083003a007e037818504d6007a037c06f003e06142dc800508d6020c0008ad30a160f2c08b84e302122e42037c01f030a0014235800104d62e8200fc1850b721ebc00f80010bf21fe403a85e500de0e8405e85ff04aa235c35e883521aa56f4a0990dd025e028c39296a9081a0c5a03ac005000201d458f4185800a020c0c285bb030e06640d08b1d0796138c65a848d0e960af44028c068343007cb0b8186833300140008187048a007a0c3c185003e00140cc81a1017a065c0c341a18b7600141898b10833300040e08ce8830f0afc6614185803e00142358b9f2c2e01be235800517260afc569401f803e01bc1358185003f01bc2dc801f0bca0014235808300022b4c28583cb0c02235448e84c5057e2e4c08b8109842227d436d82bd093a258c5b4406f821216ec00f85e5000a020c00085ff11aa235c48e88351166045c0c381990796138c037419999b63614b33406fa20a01bc39286291961061e0848185830e11ac0aa8184830f16ec00f85e50bfe235c41a80050cba0afc58b4185800a274465e4109800a11ac5cf808d000200142358117003e17945cc85b515a6142c30088d5123a020c5cd84c500de0014235800117260ef429d401f800a11ac0008b1f1742007c674826b00eb0afc662401f8002001458f850b08d62e8466e81170c06235c45983cb220a1c943144017857e349a002c0050bca061c0848017003e020c0008da4803f005c084800500ea17942358a47030a0d1400f8e491531007e00b8109000a01d40c285e507820d1404183d309c6068407291ad08d6291c05e85ff003e235c0cc8bbd21aa174429581e50f6d06862358bdf0d922ee20c2c5e508d62ebc5d183bd069a1b22002c0050212005c2358083000206146d28bbe830b0614235800117ce0e7c2dc810917620d1419c418582120014235808300022ec41e98185135e2efa0c2c33305f5042604180170daa005c05e81090ba2020c1e6800102671844095c0e5018e09a41ff82a1223e4474269875d090a1324bd84109821204ac2f2846b258a04cc2ff412b800a005c2358083000204245f3812b073e16e4000846b017a020c1b888d721aa1ee435e80c7226a2efc15d861116f504ae5538be08213005c03ac083003b1cdc05e4017802e17940c383cb003a04240d08017030a16e41cf85e50bfe235c86a87b70e4a236c44b88d5123a095403a846b26fe2b5400081170d7a020c1e3846b04d20e944748393025607e4b4b8ba483f3109c3858506830b11ac5d784e3079501d62f2846b0106000452380750b7217fc46a88d711c2247486a88110f6e1c940c284cd055602f42958a0308325eda0c2c34d112101d623581f91779005e00e8109034206142dd8241118e0aac03a8016830b11ac0008bb115ca2f9c1a2839f079616e4000811708d60dc40ae88d711b2150c86a883117921edcaa3818484d7020c1e583a50ee25422120c00116ca13dc54d41a184820682108c3a504224a2a120c35d2516020a0fcca4910fa22e4239860283430424000896082130074b0b81f9003902ee4828b2e80df0ea4084401d80de17940c3846b003a4b1403785e50bfe235c86a88d5123a02ec2a2937f079504ce2358198817711ac00e92c500de17942ff88d7106a14d41e5846b003a4b1403781a102aa17942ff88d721aa02f40418133176e2f641cf82550f6e1af4392835d04820f3413483a5226a0e4c06680bb059a205c6188022826711ac96285e50bfe236441888d51176247404188090a462b8c5de813d0a8e09b451b941f100901be00e800508d600045ed8a3317cd0076235801d026611ac0aa826b00dd04ce0d085df2ef1042613497311f6101be235877b1e9d007600e813307960e5c235806f0bc204241dc8340826700741ec84b508d604cc15f801d879611ac03787af000217842ff88d7106a0074545426d88d62dcc2b58b7884d70ea4a1b8082821311ac0008bb102123442122d61719d107e600081c1832e045a0ded6a505ca5a6206cc4d9084a266a041c0830bca00fc06c81878b7612fa06cc083038211ac0de818709ea2e3437185b9154218845bf4083838211ac0de8001022e061c01f82d501b2328c5c78083195210ac09c85d10a5607beae181e58e4a2dba0e0cd89037b00fc0de81c1149221e441a853508d6000443b891d08b107062358187007e00145c041bd88d6061c01f800101b232046518b8f0b7614d46e685e3106a5e6c46b816913ba1dbcb928c9c83430e5c390419991ae238441a88110a6a29245db8a331779065e00085f90ae1061e0008d82803b000408b88c717ce2f6c2eb83a9003a04f424f413380022d64572810983425b5a06cc03f0002231c5c740838002149c5c7406f800216ec2da8bda803b1c943f987c4800300043d4801d00de17dc1eb803f244a2204518826c80df00040378a31007d01be0e380010f3a0714588401d844e036400e800100de11ac335808301ca04241cd813309ea178c05e80010736061c338860111ae238440896050d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x3302202c00119c90ff60008ce687f3000462343db800230121eac00117e50f360008c148797000461143c3800231321dac00117750ea60008be4874700045e2437980022f3a1b9c00117390dc60008bd68683000457043398002313a19bc00118810cce0008b768653000461c431b80022bda18cc001185d0c5e0008b6086270004648430d80022e2a17dc001193d0b960008c7c85c700046a542d18002350a14dc0011ab909de0008d6c84df00045b1426d8002329a135c0011a99095e0008d4684ab00045a1424580023322120c001190d089e3f89376842f000410b8ba3175a17b49be421784de00045d69379056a2dfa108c7470ab1079602c9588838f039c47d40ab8156282c101835f0d4e038e4b688548157038c10881c71eea089c0f282171806107c055838104060f34b7f87830506095c000848f2e9e04743098b4c844f038c7ba80ab0702089c59b85fb22d1089e50582691eea038c10881c7042e0a0c8ba80e5079a089cb32808a844f4cfc401848f2e9e2cfa10bcf7501c6078c141820324f6196c1af896c838f038c7ba8a0b04061464087821703c6071c141421794163dd428c810f01c602ac1d8838104d243f41af9563241e292a108c0e31eea282c10881e50506078c42a421181c63dd405583b1074a282c44381e301ca29c40738a4281c7201c505820301c609dc50e81ff812e042cb8541f9877a24c2071cf751416080c13483cd03f2038c32682cd08d20e4c88e927b11d107e604b8da12e7a474cb8586af03c6071e93d865b04bd02ae1349331221501360008d410be2501c69781f91a6e16f40558d3d0a4601349bc8c7f0bce34943738483114e071c9e98bbc83f300046a085f1280e34bc9bc8c7f015634f40268d250b921b9c241880d124a57d4a198d44815700046a080ab0bda183c0268d25280e34bc10b8d37080607e483540ab800235040ff8d450422085c026939d0156249a10bc0011a8217b42e4943d0a56501c69787eb1a8a085c63f83c30942034c92c8166842f00049bc8d4084234de463f41ff80021fac6a0404d800235040ff85ed198e34bc0008d410a26445c00081ff1a82144c48684eb1a8a1b8c2cf85ed26f251f463f804d0dee33d4810828f062904c637385e70b82148c275847f132220341bc94ed026107fe0008d3d1a8238140ff8d44840f1714275847f09b2158c2cd41ff800217a43d08d410a2617c40ff91d526f226d49068bbd0b6631fc6978d3703160f0c372852328c21f420ffc001208235020fcc0011a82172c2e4932108824c94764828283cb196c93d41c7831611fc44d88b310520cdc6eb40ab80021e8469b8d25114221d452f8d41038e13942888d2f0b7a100c24c847f0bd61b8c9f584d91b5a1b143608051085202549e98bbd031602ac292882a838f00046a08d251a6e184c3f58d45038e34f448685cb0b9e34bc5de840309f604ec82e87ff1ec5071e00088a11a8226d437184831a5d07162e687f10c1507063d587ad099d06ee575834b1641068615b81a083570af45b641a1857a2fb20ccc7eb033206761ea934083332664a2f41978c6a3be20c3c37f25c106162f385231819015e000805718dd02b633080ac826f173ca934135856a0812099d423185104b609a8fdc8257000427e4117825a045c843845120c1045e22a977282130ec42bc89bd04fd037e0008b1b16c22cac0818b54819700046608d4119e60e7c16287ba803b000400e8b08817b0004b67408d968a2d5c5a78403084e4162041c001040d01d6b2487b680df173c2f8910f12e6068a02bc00100ae346201fc001007d015e2078d06807f350c00090c7081e34b200ec2b51671000e00082071671000600181c7000206ec0014001800200742358057007e1ad401f800300de35fc186406f807e000c00083db0f5e01bc04682aa80df000c0e287e7108a2b5201fc03f073e00041e485b90dee14fc1d296a111ae0f8c3c790d5279a056202bc46b00060004b9f8bbf017a01d45c98057170219d40a783d30b3a2ee43f381331745015e00e87af08d6000cb9f80751726291c0008bbf0bca02f42dc950f124243549f387b7176e1c9406384c303fe101200fc06700ad007600181c5003a0004235801f15c62ef435a86e309ea17945c68d91124e01bc5ef80df031901be2f280010ea24b140ce401f803a11ac00f806f287200749d3808300021bdc2f280cb16fe13d45c486e32276063449380df81a6085a065c6e50fe642d2041c03f0bca00043f3873f09ea1d4406f819c80df5de49d38ad52276249c45c853e803f007423585e515ae01d45c9801f17461f9c5dc814f170227ac05e8197152650aa00fc0bd28fa2ee427a8737003a17940008b810ea22a4c0ce401d80060714000801f003a007c000871500de2efa03ac0cb0c8101be6cf80bc803f00045b28ae51b262cf200ecd450de22f9a002c269075608544b8827e8007089c0008083003e1ad408485e500de007400f80830006045c553807500de16ec002829b1955045e03785bb000a0612001c06f0212179400e83a1035616ec00f80bd091603b40028083102a095446a88d70d861afc48e883521aa0654a0990dd07fe04dc36d83a30f9a27fc3a9874d0005042600e806f003e00140418001022e053c084893319c5045e0028001003e01bc00e83a1010603941e985bb017a) (q (ReplayFast.packedGroup 6 0x450c0108511170231dc89d892121aa30a4113804c8267040c9bc947d2f3626d40998c6b18e631a48a1852b004212842898217096e034c3488c71240608446294133936a4de4a3e979b069204cc2898185193a32542e4852b00422e3c0dc82a90d22171443c8c63076e0eac1088ca8830b4de41a481330c3a06149e98b86830b26d49bc85f1004211d41138b8c8267450c8208c9d170e1b8c2f5839903723c3a081d3d302060b040c283751bca4de4a3e979b0a120d247208b8f171a04cc23a4509af3614245bf4375a6f2328c1ba93d317110dd6428865c858306140819379244a056c6ff8639074e31b45c48349073206e4bd541858a46040c9bc85e7030a1bdc16085bd08fe17fc28983750ad21e8437196b51242398441445698a264de46458ca9080630b42b4437588fe16f4aa986c71aae243c48b8375123a227c9ea858f191517fe0c282c108fe13ac2de93790dee179c29181030bfe18049e98b8e8c031e8437196b51c9e4e1a2ffc18b037219746e887d88b330ef44ed45698ee62e3a0c2ce4b020615a4912815b2576034c2f381851c0a516c95d80d326f243e42cc4185830a51dc1c645999912320c181c3031b5915a6912815b2576034c1eb85e726f21394289856908fe53ac2138dc70db636b4453883521aa1974aa98b830dba32222b4c5110a261394912815b2576034c3d485610a724de42f88c830b320614a7588bd118211f441a880d0cba0e345c286db0b9e1c5c38e955a8583179c291856102064de42f882c10a26144464a8c830dc65ad42cc8727124631a440583cf2c1615a2160d379058226d464a42c182064de4b5a8921106a19744da90411709040e9bc85f102060f3ca3e81b1240231ec0ad80d30c72320437b87a10dc60b044da8c768583148c2f385bd09d611fc6d694eb114e109c2ff88288267172c288890c82074de46328103058204cc160804d26f218044db8c770d8e14e48d595670c4e1ac4309851318ea106c55a46018fd60b04081937918ca04ce6408697026659fc63d4133a6f226d463b8c81009a0f9c0998b8085835094081d37918ca31540818c8112d249c40264103a6f2315409e8c65068a0b04081804c8583319462a82c11bca31ea2ffcc750a26393a2fcd3790be21fac7029377190916669bc8427191d16562138c968a131974720883306922474b5a8c7288eb5ad449090d508ea12deb5a892121aa554c4948811056a51f49bc82a918d111d6aa99379056a4f4c5c243bf8a1a07120d3c5ef07ae069cb27888c874f39cc0d34303aaaa229a130c7ed07f908363f68082833f1fcc041417184c21282067c38f004e0c0a02bc345058a4eba00fc057003e0634069820d28fa25dc06784f502e2073c1374171862a145a067cd7b074e0f2400f85f50362288c0cf8161031a034c106889d28fa25dc0a789830426010c4fb859503b60ce419483150799015e07683c9003e17d40b8964f031a0e9c067964b00ae24dc04b91f9033d051e28384e312d20812067c0ed003e0f242fa81b1041a25dc511851b2e9d015e01b80352469007e4d083c9074e007c49e80c90ec606c200fc3c9074e0f8c51290c7003e26841e483a70a12015c23a85f880af0e9c1e489a10a1202dc512801f12ee015c4fd836100c24a9425b8317137a209c2d985170a16051c25a83bf04ce16641b1842880af0e9c1e489a10a122894863801f12ee503495d859d254a048402b80cf003e268451289e312ee142c2fd826f0dd64e3c2ff401f93420f241d382690a12032405b81470f8e26f440b801e8a130694284859d2c9d17fe39384b48bf7145c21487e704dd17e64bb83c90362146c922859d2272489437b856b2452033c27a84eb1f9a3b540b98f848bcb0c5c36384f48a13067c0d2917d13ad015e02b8516896f03b405b83c911164a920a3c3c9074e051ca0681b1024e003c1c985a32549051e1e483a70b3a16a442492a4819f033c07680b70792032424083a7137a593c2ce85a90bee4a9428d84f90a1212dc13480e913d2051c3e344b78792120407686f70ad612dc0808ed48a13033c1e489bd01da146c05b80c909020f6428480d3248a3a3ca3a962a8a13033c27c80ed0a3614241e4964f1e4a17dc07486f70ad63f32284c0cf09f214ec0518083081a116423f85090a4a0b44563831505ca131440385e3857a0f2a284c50926ce5ca2159c28d056517868638a7085c30b1409c82e08bbf1ea4163853b233a57ac1d69225257623ec04e92dc8ae30eac1c9894112e202fc2b845d7856a0c322ddc045084516e659b92888b6b293c59487070e1e42e22bcc6c7062515c61c0964083a709340e94001800259722b5c0012e21153e000868889df000427742cb80020b2a00ac0010029151e0008a9c8a8b000450b454380025c0229fc0012bfd14ee000932c8a6b0004aba452780025612292c0012295145e0008b2a8a17000458445078002329227ec00117c513de0008b3889eb00045a644e3800231ba26fc0011759133e0008cb2899b000468344c9800233f2262c00119e5130e0008d16897f000468c44b580022d5224fc0011aa112760008d0c8937000469a449980023262249c0011ac5123e0008d48891b00045ee4483800234ea239c0011ad111ae0008d4088b3000469644578002348a215c00119a110a60008b1a884b000466c440d8002) (ReplayFast.packedGroup 6 0xffc53f82690db6447488f89ab0eba1a3c47480a5141643b405782cb155a0aec1ed40af85760cca052c39b014a0ea426f96b50bd60d2449082bb1e1e435418c95530ce60de2052c2690b8e029425f8aad2d6a06e426789211196574a052c543014a028c0dc898e814b2acc141407d827e28c41e980e5012a0b4453f8269076a029426280252276248486a8c2908b2031c03e81152d19029609f80e514160f2c553848307fe0f4c13489ab0d1e025453f83b50b8e005451887f9004a447488f9169038243b4206834f157a04e424d80a508b21b1c17d90531ee2028c4b38282814b031c28781f0812b0254518813f002a11ac13b96b512522044057809505760f0c53f8a8909fa072405284c2812b005404a813fa3e21e7400a813f04ee1e8431084c30782007c27e818b0792210c20282c5073a44ec490837d04ce0f0c6ca82b10a0d04fe3ce86210d6a04fa189c1e30ca504fe1f183a1079204fc27183f710862484102885d21aa0b8461494c303ae0c4c35e97b0827f1ebcb50801f079204fa1f1c7af2d42007c1e4830d027f0e9442183e3067e1e2c3c28367027d0fde271913b04d90e9e81e83a720a21c2482743a7a07a0e9c381904c874f1bfc81e437788923b62190c45506410d4e82381751f190ce6389862286174c8418586650b750cde19b8351069633b219bcc1d0692303a19ac7950c661e6a194c7e30f0a1f820b7c40b02dd0c661e581b9066505be2fe8ead02de3dda17dc6c7080d0b3e91c927a85831b8c3738c94854f1b8c3738c808517260c94c42578b424a72120ca73121908ae2e596b9280d085e1de835283e75244a6540b3856a149c1868a95040900e601c80252a6e1e3c1eb85f72bce1da437e8165042e463c05980e503e64a44354815f0c9a300a059d2c915820a0c1c080b3017e295210bc335250e0e0416689ab0c9a29f201cc02500720d7c51884ee807300942fb81310cea00e20c8cabd093500e63b4879702ca1bf493e83d70bee1ea42db84ef007202040c888fb2e12008a0c8c0dd257500e6bb4826504c619a498d803909a5051e08792ba817b010c1bb40af804a02bc1ec85252d4102be01292bb002a039404a4025804a1ad401ac0bd002a02bc37b856b004a007c1e4803502620e9431083e3067e0d9c3c58785027e09b410284e3028e0f5427887e709321a6c17d852b2e4a2dbc5429094831314ac8f0413f85620ccc1ed854f06720f341e183a127d204fc2f59115066e0fe419485d10a56191205ec0af004a0f243c79110815f5a84012c0150ff200942b586f72169025623582b50a0d009600a87f9006a04c414583d301ca0ffc36d911d223e29fc13482a11b4e4594012851509e241cc79a909b0e16425c9b980ab012a0de436384fc812b1fe404a846b04ee072405e839909aa3c3a04ac51509e2426c0c486c708b1009609880ed0916031cbd88939231e090479f90811e363b940288095004a095c05741898a2a13c484d86c708562ab414d4035806a1b6c1ff856a806b196400a81310ff200d437b81890321072623581b909f906264e386f7002a1fe427781e103123faa0c8c515042d062600a808f08d60ed416882e50b8e0e849ce85eb222a248422c90d5279a5ec2047c2b503720c3201ac0150ff204c411580e5054a459484283d3054e19d46bb814f0b3a06241b580350236044c77485150966111c8374035a2ca24e401a8203049a072201ac08f249600d40c84257903e2062120c70b21061c2c2268ee68457447c88e80e507a6012c13490eb21da369ca7d8d94842f13c484e41919fd642147b98f1f0322109c24641c5a036419414a8f2e830b3b7475f82951d2504ce2cf91d48263085c09885cb038a14449ed4131842e0fdc0998d1d042e0fdc09981c5147e48940ad92bb01a6040c2f883a7030a37fc5d98d1f1a4204ec09841338266085a0e2c2171bba0712112c5e71b59085e00a82e3042e09041e980e504d20a840fa86d508ae29fc1d1822504d64a440ad822b0992282c15d8318845706e4154827d10f25754122422584d2012c00a82e30456132415481b9155a21e4ae68245044a574a115c01505c643b41678245155a0e8a10bc22b0746007c10b422b802a08ac26482e30742085c3ce826b0bd64e7488a892104ae217486a94c30d7a5ec40eb865905c20912115c621042f0ad422b41c5936a040c1fb81c502664e7449090d527a608466928d1d18522eca0e2c2b51a4d04ce15a810380421fdcb5080218266040c9bc8211193a008464b85e918f217c437196b51242248c49290d5101620341158c850a2626d40e28c8d2aa6326a108c5f1042214449064211842e08442e4813300424de42f882c11946322c64a85e709e2109c23f82271952554c2e186c7121e245c8a4889f09b6239c06980a3253228b49a68b8f06eb06e47e142c184224de4b5a8925101a248c405892121aa17ac37185f1058208ac64182272aa63222160cc8f044e554c650422b89e2109c1c684d901a6165c6f79298842f0844099802126f217c46408c7b18ea089c906804d0a2231dc37b86e30d8e162c855842718ca2cdc83c822b087904ce7038132842317c44d841858fd64dda099d22502b64aec069802102064de464b85e71ce63234275847f0bf21fac2ca950109b61d2c27340219bfe040ca3e93790be204cc63c8c651902))) (q (ReplayFast.packedGroup 6 0xc9c0fa815b067e06340fb8479011a005c24784c907da09aa00bc24f03ee11e40c6832700ce04c400b861323aa168c138952307920f840b5832322d648a2138d041049e11e4133c1310475005e0c6824f03ee11e4098808d064e07d40ad833f04ce09c45a391eb002d09c6098827107d20fb4155427187da2342133c267130233fa133c131164641045d28fcf23fe33e2046c32700ce0234b45961e811b093c0fb8479031a0c9c123836506ce24f4abb813111a2023422b80ff857e0952046c8f307ae17dc3d484790fd64f6ca2d90411b8e06646f895010b66172c96d829914021e0420e80d104ea19bc07f83950d7a2d040468b2300ae2c4a109c0672d16458c3ee944083ef0c9c126962b13de5b040c9d379004906361278327088207c41268a1a828b14ec072c0e50a2e0d040c684f714e20e641dc834903264aec0a081eb0f5213dc13489ad01ce0c5c1338a9500a610a435e9613028a25220c9c4f7219209ba0c6c0e50a2e0f240c684291afe0d8c28588b704de1b94867821306360d2c0fb86f7203106361d283c901ca06342fb81cf0fda4e0c0c9418d8682039428b8139068a0b1416a83c904de0f046c483170b8e1f9c06f939900aa1c942fa818d0a5606c40698b6f0942174427a40e58682188427b80e508125bd4214826f077a09c434884f483d70ad428540e5862e188427b834114e20a3413792bb03d60394214850b07762a52146caad085208b439287412b8604ec25a42719b3e28a4b9784f7085207f425a426789ee1ebc2f28052841f173c88781a325da016490141fd8b8237320a0d22500c24aea095c01f06e50396b38812701ca51f415585f701a613dc18b85e707a21b6c18184f504d226cc0728127068210a418b85e12e4e489409c84b5038e15740fe80cd08321af42164127857e000e012812701961ebc2928002824f032c01284f7024e28a41fa972f081a0ed424d8141233a05547a7412785a2116409581270196269413483d30bb620ec1b08a23065a0a82103c7e70989049e22c82d1024e032c09594890f8d04ae01284f7076a04ac8ce853b14121032095c18b0dc617ac3d0802509ee20cc41e891d229244ec3e69713098a081c0698ec10905049e06587a707a60a34ae484c5081a049c2fb85f505a21f9c241412787a6032cb9b89a48197009406583b509ee04ac0f0820f0bee4894440883b024e26f2065c02509ee063c065919d0a75032e01284f708d604ac4a78459031e13e420680cb012a07f409c92250aba1af415e83cb2e1a483ca98851d1e99032e1e9840d09ee4674065947d0906099c24d812b0bee1612133cabd08d5032e06584f704ce17dc095426787a6161210dc47f1b71078627b81e1043617542ec822504bb13dc06582b7057a0b9405583ca844b593415b8a0305c9086e8ce853b0449078627b812b0b3a120c10d840d03c2178c27b421b89ee086c2354225876a11ac7e780950ba2116210dcabd093617542e883b5233a3f3c22c41e1875607841b285df06a9047e198811e83e33fc419083771d9d07b68b79170839305545254191854209c415241658b9a005209fc46f043e273a049c35d01261fdc09f4161960206e45684135966a06e456e41198efa1dec5c94115a5da4baa070cf81207205dc76740dd86920d3426740cb881a11ac24d89690989031eb9380c592d2137a05ec13b0849007600a801c815f070c29d40a58a6a13dc28582ad0635025620683b509365c9c235408f96262d049f38b44806b0eac01a828280fb0eac37481ed006b086c13f4025804a01f437b813f00fa009400a87f90ad642d2012c025002a1ea41eb808f006a48941b783b1018602940b083e7160e0bd44e64035812a01f401280af0069023e01a802500fa025404780af02ca489406283b10186057c3b640af8bae06e405782b50af1029605e80c4811f009400a808f0df900d6012807d012a04fc00a84590d8e00d459b80a524561bf2052c3d7002a131405282730cce49ecaad874b0ece120c1b783b52986243c43180c703da0b22063c2e505e61032052c8f30bee0f5c27780a506520c4412e40a5802a0b3a047cb3700fa48aa01ac13f006a030c1da80a3004a116404a80398b860bea01ac13f00fa045409f807d05ca1b9c04a813f081a0e7c14181d7004a11642e186c7002a00d4262834501961cac24d96bf076a0b8442f8915185100d604a813f004a1164b94890f229204fc95d947d01a608942414025818e01f409f84ef016600d4012955b0ebe1d9436780a4804b031c2fb83d70f5200e409f807d09de02cc22b82e50dce009407080dd01a6025486383b50742171c9239239011e1bd42698683014a1af43dc890f22920e342418313090102ce2878b18814b031c91283d7027e01f4277803905ca1b9c01280dd01a6025486383b507425ec4217970d03ae103424088fb0906131455e82e10936216c3969149071a115a047c6b70d721ac42b8970d081a008c24090f7090617440c84039a18e01f40478038804b046495d850f004900e6863807d0bae431c03e8095014a04d4059813f007104d604a807d018e02bc35e813f022b10bc27740af8b8e0e6c3dc855d015e246c0978811056a0aa415d84e307aa0d5c2ee40a5818e01f409f80a4815f157409c8134814b143c08e808709dd01f6518802500fa04fc1e980e5012a) (q (ReplayFast.packedGroup 6 0x13dc214834d08d20b0cb9a808f062d023621480e5026212d455e808c8263015c27b8429069a0e5c098826f03820c5cb5a86e3124223f486a85e12e5213d20e0c13100ae03940e085fb038f1a6446841c181ca0ec48d186cd2e5e13d432a813104de015c27b83bd0d3a128415d80d306360ad4ab5850a8263194407240ff81460d0a047d489140502360f4831680af007c072403581fe015c0e080ff00ae00d411d8219011a0a347e78d24806b03fc02b8d1d08ae172c01a94331a4d01d629184ec806b015c07f8131166209ac02b80ff043202342f5804b006a32e403a8725045a1e840c583ab21da0fbc49090d5011e347410885590b8a11fc9c4408f81fe015c01a8cb900960f4cae480750e4a115c11688d3102e480201ac05701fe023c11d805701fe00d410d82451a4217ac11d805701fe04c459884570432023437184f90be20f3cb6d8139106620dc2ae891d229220c435e93d5222644a4133834f183606c4900970d038d099e07f805708ae0f3c2f886f309c2034c0da8a0b02b6594c60d421b8bd6086404685c700ea1c9407f805708ae08b42e4813116621e840c58d1d29ea576423f8839107a166c44f8521280a086a01ac245045a03fc02b8035078208640468d210eaa08ec7ee85eb0f96115c3e789212792434c96187851f5d08ee10c805704cd01d607f805700ea023e69280ff00ae115c047822c80eb015c09882190476015c07f82451a4217a410c808d0b8e0e8486e8075121e246401a891d101e03fc02b8219011a5b6ca878cb9046631d2122c22d026203fc02b84570432023429594970476368c49083ee845b0864046805701fe0a3469283a1048a348468f81310476599c41988bb05de00d410c808d00ae03fc68f813b048a348455e95c319721c941164245848a0a3602b80ff1bba115a122c0570262086411d824484d70adc63a42458432023402b80ff1a4a0e8468f966710662474b938cb914f60fba02bc219011a09ac122813100ad07de2e5951a80af09ac1a3939100ae0fa41558219011a06dc5a08b45157a2c4a02bc26b04320234a3e8035051a0fa43fb9391068e4dec0fb85b30b9604c40db8b3f16822d1458983a10d8e015a146c26b04320234122c1b7048909ae146826b0fee08641a381f70ed50a369c8826a851302a43e0427dae7a3f02135c2450432023407680830a8a04e40cf82e32b7a20cc3f6891d04d6188489d80348433431c10c80ff003e115a10cc2190fee03fc4a18c75056e03fc0e042758a56496210cc1310a3237e207fc131225a0afc07f937904322d1c3f59379289d09c60ea825586d23a92127c3570a79086615d813104320afc5774219877a093c12a808d283a04c410c80ff0c560afc19f96b504e238445a24271924204c41de82192e3e574c5894255a18e093e12782bf02620ef410c8b45167e0e6ca22891b225a204405583df069200d2127cddd01fd086609883d9047603fc4a1912c83f31f9404141f7825e4e0450041f58e820cd20e9c15d06925eaa0e0c131166106ee2cf97b8829f06ec57640df869632aa05ecf5b2006404c10f84c0815f169c3074001800202f41b940a18d7228aa046c3a3011a37745e3408f8fe21ce4b7087fd2f5212f4309408d811a2ecc1d1808f011a2ecc1d180a117862af405740a1811a2ecc1d1947d006a0284057c347178102860468bb3074625a4047d3911729023615f813115b100d6098803519d60234591801f036e2e92046c03519d6132404683e919fd023601a8ceb011a007c5d2408d806a33ac2649391068e32b4b938cfa806b0afc59140178142093c046847b029e00d40e08415002e0c9c03380de806b0c9c127808d002e053c0339161006a0c945014035802e0234050824f08f611e42bb8573064e023c0578067029e458410c824726f2410423d890d1406450c2e680452e9e00d43ba8f670e1e3d8a06fca0322c102be20885cb09560c7c939867a811f023c05780e50142093c0468017029e0c9c033916114060c94ba740af811e093c050808d002e11ec1938067029e458419f8a0308260c94ba894892e9e037c214813d0969023e00b824f0142023423c8577029e0c9c033867522c10236050824f011a45940f8408da2ca053c1938067043207d40ad808f06ce0234122408f802e17d404781330af9023e1938067029e45849bc80170bea02bc0c7821903ea056c19f874b03a60c74432883521aa07dc0db823b25e6450c274808e83ef18342d985cd0b924e6c1b2818f140256f466541d3864e019c0a7916126f202bc10c81f7067e340459181b703a617342e58cff19f202a40fc836719d5074e4868016815f0c9c033814f22c2005c2fa80af03a619d412a41d3a0824de456c40af80ce053c193821903ea056c1b381d3011b115c05781c30119074e82082bf1765053e0508017049e0c9cb5386950d2607c42fa857d0b3e053c00f827103a618341d14271803e04cc09880e4848b04c412a41d38b3e17d40e9860b0105074e076801f079217d4a0683e102665d3cadc81b7052e051455b414f8bea183422b80ff804a03fa050c017064e093405085f512f50286126801713de053c00b852b049a4cac31289ef0512093c1408a650cf6074c0508422829f053c04841f7802e0c9c95d876725b6556a0c6c02514e10236264845704fa091200bd14f049e) (ReplayFast.packedGroup 6 0x302c1a28bfa81bf0d3c06f43ed81da02421f3ccf506963092144c6bd0511015e02b8eca874f026c1d343e5808212cc8e942af96da0abc5c043e3857e2fea1f0c2bd06690f7e495810107b703f474543d581da0afc0d043d1857e0b9615b82e487971b8c61343c38fd606721ddc1eb1d9d0ede65e82b918010ebe60882b919dd0e9e25384888747025c50180ea872f17b48bb438d837607321c3c0eb00c242da1c0c00708410df694b89e702350dee7be90390aca4122084c0370242016c08481508257067c095437780ee26a21b7c5f10039061e1c496e5030d0d661ac8fd486c307ac7e143599f860bfc7db43578bda15fca18859f0c1d0d5683d908d05f6419a1a6c5c90e3502be2d080ae8343068435d8aec8683156c295925325550cd615f83ca865b1104218403588b600d2194c45d00690c8634d8034863f114c01a431d89e200d218dc45100690c662278034862f113401a4313889600d2188c44900690c0e223803485ff111401a42fb888600d217bc39d1fdd09e613c907485eb0eac17b41d38372074a058c391016108ae288822a8437086c7ec42f3831e1df2059c2d901650bbe2e183ae85c30e7417042e3817e1d12167c38105fd00860108024859b5e6c34b42cb8c6e0f92164c04d1675033e1c280ce8207040c0124099a84a0262161c5c7076d0ace1a6834917f10ab62e7910f006e438214ed2972f3e045a135c0130a0109764689617055507ce46893d10555032e6ff80ca83df13842c984dc8197032c0e7c025028b0afc00e40cb804a00740fc8145039e07bc06590c704b9032e012801d039e07e40f085f30ece1ea4295826b139a032c0f941ef839e0ed4012801d233a0514206813903de0554427809483df073c0a2840d076a04e4012801d233a17cc3b3921d0a56020c3f2852503c207ba112c5bf0b8e0dc20a2cdff039e0a7400e81450a76070c11242a5841a40ea150d21d0a56241a0a2c01d233a051214ecdff00490a5e041801c852701842c3427b8a76007213ccf890aca429a096c12d1eed09ce13483a5078e0e4a0ffc5cb05065f34263416380b207fc286877e82470a9c0e1823a81af3b3c0bf9038816704843fb812301661ed41b3801f2da2035cb3940b38166058c108c477026214342a941638fee10fc3cc8363003e0d1c0aa40b38fee1e6c1ae83630165048e8b3835d06c61e34059c01f02aa15042e4864a813f1b8c302407380e600d2035c4f30069011e2539176805700ac13d916508be1a54149806b02360072015c04722ca117c3ed802b053e027c2da406b8cda011c035916508be1a54706409f8d2a49840919321097600ac14b829d04f6009c02386950166169404f8279157502ce25d84a9004e16c429886ce80570dec8a686950056058c930402b808e048c990827b004e459422f802b0d2a01ac0118097016649cc93085730aee0c7a059c5cb01660072091c27b004e011c8b2845f0d2a0a4c15282ad0a9a048c159800e82470ab42a682a5004e011c8b2827b08be00ac123869505261f6c161829f053a048c04fc06b00462aac04f801d054216c2091c12304e60e9c108820c85871a540358027008e0a94156854d22a6459413d845f0056091c149914d0566008c166960e8567025c04f85b10542047400e42ad8056091c34a829314950a9601582470d2a0a4c2a88a4a85431a5403585ed22a509ee13d916508be00ac1238695052640ec14cc1051d8d0a364fd8a4a84f70a348b2845f0d2a0a4c14c820d2e3209ec4fd817d1ec50a668b2845f0d2a0a4cb8c810504f70a348b2845f0d2a0a4cba4827a851b459422f869505265d3a07dc0fb1d8909ee01582470d2a0a4c137ca4b131227ec74e426b8a5648dc2d8423b8dc61b9c5864165802a059411d951a84cf4634b154261824a04a40b74245ad6205ba11dc7f1002908be0bc8edc845b12b4244809f0225086e7c681731db9086615a82a6840b08145df42118e1a1c1c855420d98263b4a08bc11708f600d2103c4fb0069081609d8d388133005404c41f18b5614cc5ae802283d7109c01a419f833e18840f5419f83d6067c0db853b099e0f0410683fc833f06dc29d81f1080a067c0f541f1836e14ec0f882b7040907c60db853b03d60e94041911912424f5413041eb836e14ec15f840c83830f4c8b781ed04f6485cb1140fb820a03ec783407780ee00d2098c47903e200d2093c40d0906081c16840d5aed200d2050c1c30005026600e80d5056e049c29d808d83860b9202bc4030069007600e80e5011a0eb402b822f0c76125403380a1122217dc04e80990d3d028604680e5003a0d6402b8769075a08bc16393fb2cfa1cd4050955a80af09bc046801d06b20b1c07283ad00ae0c5c2ed912b0e7657ccbbe4057811a039400e90c709ea08cc28585eb00ae15ec27b401d80ae0394046801d0f5213dc1eb82b50576142c18d95c914322782047c56f0b2215b200ec0e5003e09bc27b95ed003a0c5c27b839b0a2e1b842f088a309e9007628b808f026203942ed808d2efa09bc1e0808d0e76441427a86d30f4e1284069801d070e584a098c0e5109a0232047c0e52d0a023602b84f7085203941a68397011a09bc1de808f07be0aec2f082b50636142c50c8a0300aa17ec15980aa811f023413780572bda13da046c05709ee07ac02b808d11a204c425a80e50762)))) (q (q (ReplayFast.packedGroup 6 0xed2041c025003a02f46bf80c70f5e020a063c3c7135e13f2041c19301ca1fb427e83a90106137c1e08373073e0b141348001068a1f9c24685f50a5617ac9ea899b1242070442e90d5037a51141bc40a18fda0392041c025003a020c15e8332810703ecb388083014202f615b830c81430d6c1e28203100a06443c180e2812b00040418015036e03140508073027202549b88181105a247415f852501f9025604180ed0ba205744f890d70aaa09ac0228094814303140db80ed0272000405083450986570c7e7855d21a61c9426686bd12421744b8680bd0a56435c5138b6f04d601ac045851d041902f604180bd0fda12fc19f80ed055657d494584e2818b06dc000961703f2031415f8126818b1ce42e9852b0faa09ac2aa8045012a03b427c8888812b03b4b4c851d09f201cc3514015833e0dca000c0150002031c062809506e1031e04a8372818b025406284fc812b06dc07d400180020dcc0cf80fa8003000400a809501ba031c26184fd068a0e7436f966708e620cc065891d01fb44ec13b40dd89260dc424e8425044a5b6c2ae82c5068a0bdc41986bd0d8e075c48e849f2f62007404187ed2276151a04ac18d012a037407e849306e2127421283b9152903f607e84cf1a260dca07ec73d098613f41dc81fc802b005400e80830fe606340aa8001002a007427c8f4d0a36005400e80830fe602f47a3878b220903ee012801c81cb007c04180e481ef128c90240f386be282c165820310aa5c344b686a10d9d034600e81c314e220ec89581e0814b029422c40bd81ba13141a2840c814b103c16840a1868a0d3c1e64057857a0f8405083d500ae003c15f894316da02946129515107a246c06880f3075602f2079c269079e0e4c9e788e881a30b1c05ed72717f502964a18b6d0f4e17344d283b321da2fecb6b8839113e029416787c8814b09a43d390ed1f620a2460e40a1857a0f5402b800f079e028419a82bf183e30943d386dd16da09a44d2864721da0c047d88c2707c61b4c60e839d107e53bc06988330796198a050c33507aa015c00780ed01422534468894304660afc5b68bfb0742171c7e7939b027203cc41c883d0aba225c48d870d0e1602942868892814b01cc0f580348143003c31c83d5183e31144a1823316e62ab41db4057801e015c29a83f3038606dc157405780ae0282007c0bd07aa003c02bc1c3036e250c0d5400f817a0f54134800f0be2065a007c3d504d202941b483ab001e09fc1748214801f003c02b80bd0a1a03b41ea8269014a0da44bf80f7012e0eac0b782f905d60bf401e90cb01a224449c7806506160d5c23b88d10f0e04b207bc09904d238f40da95bf01960f4c59b91692b19029602b800f017a0f5428680ed01ee03ec07480e7000a25fc05291d281f702f44a183d481ef0acc7d540bd801e03dc07e80bc81ef03b42f0851a817b14fc7d540a5807a292a007c0ed001e029413482e701da003c0528269017a0da407e80f72ca229c205ec0bd12fe041207bc0bd12fe003c07680a506d203f4080810707a6205c6c095c8817b003c29f80ed014a02f4b3080fb2d9a03f205ec2690a7e03b40048007029a53a4002827f06d20ec45388e56801f015c0769117001e5b0405e88d12c5603dc0449647001206ec93783d304d20014198836905660a041bd82372586448a0ddc00f01da03dcb238eea823f082484740f7801e016419e83d4817b03b402b9117001e0f540dd8269023e184c05e805b0266073205ec05701da0224b2394e90abe08e4140827f05661e2411b8341076203dc05e41bb84d2223c21a84332c8e53a413f828306fe45a4891411f8bda003c076836907aa09a4b14808925be017ca1881bb0afd003e02b80ed2e32003c2f6810506d20f541d582692286184c099974f023e1e3c14983250745047e3c287871b56182c08b96590b9e10548e98abe820b5c6407b82a5149627ecba7400fae32015c07688d1001e0da41ea8269036a047c08281f5060e0f4c19841f58d0a1e1c9308130823f015c007836901da5c6488b83d504d206d456282eb07a6584c08f88cd026106d603083230be2250c10a816b198e5cf2007d71901ee0a94abb893d001e292a07ec0ed04f60da207bc0f7020e03b407e82b3036a08e4b308f26836b03f4082810709ca5c64137974e81fb0a6408384e51cae03dc083897f1e45015e02b807307da01ac769405780ae5f1a079c2bd1839015e02b83ed01da03cc03985e104f60952079c3d504d2015c1f685f1032e039c07480f3019a03f20cbc3d32d2606d2079c3d500ae0fb407380e901e603f60028369032e040407e8e8681e70f5440b80f307a617c42e584a7097223a487b40f387aa09a402b83ed01da5c6407383d301d207040a681f501e6032c468806b03d640da0fac0cd06d20eac4a4846901e703cc098414d81f600141b440f3a6e6561c891405780e6015c1f680ed029a0f7c4c480f3019a0e8c0308e9e829b053415f8057057a302c039833f07da03b4468815d1d3e24f486391b11495053615e82bf18160acc04c83e70a7e0cfc1f68a4b025e05345b681b72b7a20cc48e81f50fd644ec6134057857e0acc19f83ed00ae1d0415e82b922ea0c249ab9394857301cc2ad814d16da06dc756405780e60cdc15f82b3067e0fb4baf8057075e0d2c60f42b381be0ae415940df81be) (q (ReplayFast.packedGroup 6 0x5262868000828b1fc400041438fd6000209fc613000104ee3078000826f1834000412b8c16000208fc609000103ee303800081bf173c00040dd8b9a000206dc5cb0001036694480d582ca2cda068c6b30459033e00085ed0fae1e0c15040c78046120433d9016816f1fdc000403da8660002014cfd702f23b6a013c0010b46009c0d181a5007a02dc06840278b520e2c063802901aa033c01b8567004e0e3c3a0830481ab00042d485af0b5a168c3078101005211b40638513004e0e3c1b296c12e9a0bf42aa96728053361c00085af0b5a16a42d1860f018e376406c8db505aa04041c58ac302e605fc0148dc11c2a0bf473286570f1e396c11e81dd108223bc06a8e01064e480496d8dba81ab19dcb0d40c7800216bc2d685a90b46183c4be81010a26009c1c887a701aa03640638db481b337640bc8d8681ab009c1c8827f00020e2c0b19200818f09f40aa9259050d03164de80a0817b00041d893e2814f09e4387811e80d701ac103801a814b11dc06a405380a2014a050d15d000102664a18000812b1a34046d17100be1dda041c05f00b650c202cc1cb0cae0ce4985403f827e1e3c11040358df6097a00fc6870521000600080fa802b5d64001c03b0289000606e803f0a7603b414b800313e2007c05e80c7002a0adc05080df000200d404c83a504d601642ae96db1f9e1af441b88e910be020c17087e703ae59b41364083874a133427183c9010500d6076803f003e031c001853b002a028405e829713e2000404c80592b861574b6d8fcf0e4a1c2c3868701106620e441b891d112e20c40468345027612fca9885e900e600d43e68565030502367a3878f1ea1020e89a82690f2600f41b6405984ee1f9c06f84c2807f06dc05280bc8007032c02c81c3036e02f400f803f0006023202cc083057e0162041c53b0bea037c06580ed052e1fcc1e4801f0106031c000852b014e031425f82772b863f3c392829b2d2e0252062c52b01da0a5c3f9913b273a444c26184e30e96570c7e782690afa212c392813b2d2e07b2053c0df0a76007c000852b0256020c1ce80c701da0a5c3f985f5019624844928835101a5b6c0ca8277098616342c484f90dc60d1416280d88133031405e405382863a7a028c2df1f5605dc7bb4039a23a16d200ec3a1288a245c47a889f121e452448e86c70f3e17140c5847f09d61b8c2f58039222618549ce8dad27d621cc38884d9014e0bfc2b1805101b6208c196401b803a17c400d8b3307d22d3c0298b1501322c94a3e805526fa2af45a4409980a62c5400d8b33003a0fa45a785f126fa25a45a44053803a006c9c88b328037007400d8ddd169d006e0298b1500362d4400e814b155a2c941f98ada80a7006c5a8801d00a62b6c49f938f075a04dc5928b49269e00f4b3f805514060ad45824053813206e400d8b510f5e014c1a48351164a093c578401b803a006c0a44053969e171c55683bd0732255c00e80530e9e390448f864f025e2d243929581055617a40cd82170d5a19e4230414b80362d4400e8aad12d22b6c3f38b490b9e0154321837f02964d3a00dc3d7003a0ee40d3801b169e06e41a482a91c8221e45a48da3029e07ca0d3c01d1ae62b6a0a7c3a1003a053c59281d31c0e2d220a7c6390039052631c8b24828b010408e409981322d3a09dc0df09990386070813b054a0c4c0a1c9891d8d037e31080dc818703cc05540a5803e070c02cc00305c900961a98fd8801f431c061800f014a009413d400f818604dc0d381430292003c0a289830516064c37b80672052040a007c0c3026e050c49f83ad269e007c02c80df014a250c4de81cf25325124007814f1d4a3e7411481cc839f250c02c801f13f6019c007814f1e463e741478ae704523a920a7caeb029d037e061904100b204dc17c82eb05fa05240a1938f075a4d3c2e785f1137a281c865830b0a32183c3c7847703ca01a494c40c3803e015c0e780a5003e037c061801d03be2bb44a1895483bf007c064823f046a21ec1b482432dce3e4a061c0c3039d037e0e780c3014a007c00e805907620fcc1388aeb01bd073e8ae81c1003e015c00e41c1a7a60092068c5cf07160e144f681a280b3016402d87b52c8e443a02cc5f1253206c402c837f2c95029600f83b1218e0704012801d01a2070c0e7808d014a007c0f492bb244a078462141cf803a070c00f800283830ec400f894303aa4f4c00781c1039b255457641c1a7a6007c4a181a185760682063c0c7017906d60db81c31769067e844906305f641da07ac6830d524dcc90981df01e9024e0da809308e21a0c056862d021e067a049c4710d06094411b86a90126447431c80dc837b144401241b58c5a06d40ddc513004906d683190a305fe41da0d5c7012169067e831900720ee3ce4be59026833b3ab47db83031f85065e7639033060640e20c8c30320fd063682e8ed3060641c2080c6091cc503d607a819d247100861ec82b5004100463128101002245c20c0c633054105361538edc828b173c1b5413b9f023e0c1898e9e8273035492190a320ee0c5c76d412d9db6418c18f90a2824f3b6c831830320ed041e3c1857c820b06e41a883768203189c20b848881fb2f6409c80e599b604ec5cf40e39ed205ec82240dd839e000c01283d10039031e09c819e817b009405e408f83d6023a05ec083028a) (ReplayFast.packedGroup 6 0x5f2c7de412982f63daa071c0d1025204b406881bb037a043420d80410f1e02bc0a380e31fae1c047ec4147a08e1c0482240e382f6038c3808025028e3daa071c17501c63e2c0a3c037024209dc8d8412d835642c2094c041247a119408940d1825203440468158825303440dd81bd021a106c0528111812a0562068c1bd01aa01e40dd81bd021a106c09380090222034485e4111837606f4086841b0222002406a812700f21c140a34127837a059493d411183760564385809302590436086911d0222049c09486250376058485e90bb147601e4068c0d12102043c0bcc4d71e7d0586382810d223a044409381290c4a06ec85f8a3b00f2051e83782ff210904a638587012179049e0208c028223043488e8041037a06ec0048c0302b1043612181932471026e12b911c812b064c0a386f6811b01040dd809480f301040dd808c80a7058c0a581bd0376043c0d7812904ce002c20f8078808306ec088804100a605cc07d809b2f3e057a04dc05301f6026a029c053023e058c06f8041022206ec086815f22e64c3c122410d823e026e020811103763b8c854831f20d5014e04d805281a30584840905b063e3b4204dc1bd263e044406880410376026c057c1270e0204e204dc0af074e18bc0de931f0222034404d80410376124421b806928de1e0c09681110321014e08881bb021a04ec3c78179261e014a0bcc11102f200f402081bb024e1c040dd8111008204e40cbc1930ded04e683c82b320c904360bc8139008204440dd812d014a04349a6928d03231c0410d410d80820444052810d0ae6072a0b0c16105fe0c5c7664179837606f4004813a827306ec080813a80834c540dd81bd0322010408881390e1604440dd81bd262a064499288eb0c4e0e9c0868ed91e6e41d47ea8e5b02f23d9c90284d7029e4474852419191d6189c1d393251cbe061e0b981d30a5604020b0cee5060641b20afd06b03223b8a0a6c193235608640814129a9c600dc1e7815f0c3d033e0da801a817f3b84853831720f902c6156903880fb3e047bf82ff1f1100460b081b703862e02004c0b100fa051459b843b0022002203ec145166e01f452593570162045c0c68783086e4c3c12040b18022146203ec0110f1e14640988117053a3b22035cead1faa0c7c7db40599d5a0c5c7e14011828a050c296806b00b200443c780a526ae040c37380519fb200661178f6a802305149aa801101f60164068810100a2006403e853700d6050c29680b7149615340ce8193032e05fc1ee814c80fb004402c80510032051403582651d9202943c787890b72292c0e08153039202fc0f382f480b300440288019028a03ec0e08111021e016c13382652ce602c40f8808100fa01640d940b18022043c0888145023e03ec08080b10d661b640cd8abe803303ec00c812928d60402028c01101f6014408781ae80a30514008806b028614b407d935501a2040413080cf0a6e05bc028854d0cb60292028c16f00f602943c18143014a1e3c10d8051060e064c43740cf828a01ac13285831d921e0c052406b83822cdc21d843722e2099403482448023051459b8291002101661bf818680230164008829280b3000c9214011828a2cdc32d87830f1e1e242dc86d9043a0b8c355841f031a0a5c0568251063a400c82e8033211e423480f867f00b1002603580ce800f041c72f804b0a5605cc0b185b10022107c03d80070011041e8c8841b03f6107431294dd0261033e15782c502e6033c0838292858f05cc16340cf82e6033c09881fb058f058c56440cf819e4642162c9f1027d0abe0f59070831b06341578ecb05f63b3a15cd2951216046a14ec1a51cbe0a72159c3031db90abe0c683130636416207cc0f91de50ab682182ff206508a60d281d30a5614642518228852b409485282951e6d0aae06d8518820f04fc099810684971c3c12542a59ec23d7c17f8f6685370bfc854400982c60a240048a2e8533036c883427589d613e400d426582e609d2131c52b050d00ae131802b04c909d60b18274852f40e481d82fb20650a4e149905d20b20c448304293852641c417f908685270bec18c907481eb400c17d9000800303d4000410182020002147c35700010a2e1c6800085130d340004287a57a0002140c397000107de0fb800084fb0e1c000427b8786000213cc3f3000102ce0598000842308440004277855a0002133c267000107fe0ff800084e3451c00040af815e0002137cdab0001083e107800084db445c000424184820002135cdf10001097e1a3800084af381c00042559c220002115c22b0001090e6e38000847f0efc00041338266000211ec257000108e66f28000833306640004227844e000211ac9b5000101be0378000846735cc000422d899600020b3c167000108a64be8000844b3774000402f805e0002110c87b000107560ea8000842f368c0004215998e0002106c2d90001082631c8000840f29ac0004203960600020fecd8f000107e66db8000806300c400041f587f600020f9c63f000107b6ac0800083d342dc00041e5aa4600020f0c90d0001077e9a7800083bb480400041d7a6f600020e9d43d0001073e9bb800083974a6400041a7a08200020d2d1430001068e47280008337480c0004183a3aa00020bbd1eb000105ce2f6800082c71724000414f8bde00020a5c5f10001))) (q (ReplayFast.packedGroup 6 0x1060018021000e00ac0488365015a00d4020800b06b20a3c00881091c4d0106a518158806b00f437b403189621cca015c003000e008401b80a500b2004401580fb00fa1462015c00300620042011c295038a0c7c0c2400987aa0022003c007001b279c9a681ca8013000c08e81cc800f000c0068023000e118c02f800325da09c409f80030116002408a4007801a0084003800d024d008e11e800d800600ac1b2851900461e143c5804b001a00d40aa8041009a16ac24384a5094e51bc034804f0092031a027c003022a1c8a026c0030056008c3c2804b06ca14643c5800d006a05540b9804d0e4604042b98080809b05cc080857302dd01060018519096212cc25181fe807f06dc5db40358006431c28c400d81b605cc295972510960a640068b6e8057000c01580350f0a02dc04880210072146401f806b00ba2bb40dc82b5159e0b4c573403f8006146408f80910966128c01f81730b025c94027816e807f05cc2b981008073000c01f8518806b05cc086800300420244003402b800602440b9802101aa000c28c800680431e3c010878f027e008e09980328043000c010979f029600e4135812b031a036c08340218006254200bc08500fe008a001c2350382064c001804101da036406e820d04da04140818021009a0a9c00b82b116da309c00e8c1c802f000c020808700561a9c10d8017006a16d2082c04104da065a014c0291d3103660208182815b094c048402b8006021c3538041022e00ac098407d8966077c1f583ad00ef03dc25740379cb6361c18b8e3880170d6401b80a50526010409682a502da01f402d808b001658ac029835f016100de14980a5008200dc009405382f60a9201fc2bd046a0006000836f0429000609280ad007e04f40a382bd00ee0534001821d000218ccaad86e3167a2b941cc810516b2014c06c414d828e0874056807700023b720a3c321015a01dc76c413d843a003a092c12500ee02b405b8ee28267036c0eb40ad843a02b40208149012104b60018090824b05240bb403f81ca000c10e812d1d6600fc092412d807e45940ed403fa2ca087491e86870d52198401f412781b60782092d1652eb9047610e81a082375ac492041138dee3f62088cc7f1a8a34bc20782c8821f09d4086c0db026d042e05b81f681fb117c8f040f5974633d44a78cec80b301647ea40f183d248942a5812281cb052c10a406d80da02949a68f7f063e3e22071c20f006e1d6493281ca8027052c932808b035e004c1334027870a009a070d30f08ca072a003c117000e04c206cc3bb11a1035606d813a81a341fc14d906a815f098c00185490eb20292056c0db0305026e08c81c30ee90256101816a812704840218022811b0004046825a810306bc0d883d32d1101ee07282d5027a03f202ec1c3036e003c5b6405382e60602028c0f11fb1013e022812521c25e2201cc2ab027500ce0208518803f10e421b86250701005621c8437002618c2001c041003e08d40838163026e053c00189bf0076107c01c801f000608d495540038082046c00f804100060474019805102624aa400a8133027e1e3c3c4925313f60382019c16301b64c9200fc041009e04fc099801f031a046c08e82b902e61e0c3c7828d0b01007e020813f009e00cc085822b0012007c0cf870d13e61a0c0568282803f010400f804e806701040278033247a014a027c041052600cc0278f33210e4cfc040404f8082045c019805d021604fc115804e80bb3cdc18c8f2e80670104019813e809f0024125403380660104149805101b60df400480d302cd00ce03d923d012600cc26890588067010403d8095015a024c02e804f05f603d410f8033027e1e243c1878f06aa41f40ec8296812b024c06986870d060cea049c04101260254343868320e2135c84540958126010482e807b00ba02b480180952f9641c204ac093247a01ea049c04100f60a4c21d8041210e1a34040c705211501ee069807a80f3058c558405d80820174178805d00f20c64040916520490206069805d247a01ee020811a80f301748b2901a80bb0104149818d00f2017480d407980f201040c6829305f6017480e407980820634149901f00bb017412881932935014e7978f3105f63cca028c041026e05cc1be40418102058c02081bd03760144087805300f21de49b5862502e614ac90e85570512107c0908ab1145a5b42029c051037a014c95594a302b2014c0dd81bd00a200ec20f809b0101014e02881bd0376014c004811100a2043c0ee8095079e040c11b902880a701ec096808103a60144049865b00a5024e0dd807b0126014408780af05fe1c1483740af82f242f2049d0810e0a421203dc07b010201440de809301aa095c8b4407b80a202540d54051808206f40dd811301a2014403d815f001202ba03dc081008206f40dd80790ef218bc50a818680a30344028865f0cca0562028c1bd037601ec0408a4b00a2058c0a5878f027501460de80d10102058c0dd814b027600240df805081a3020412b819681030704040408da5b60a7c10486f6810306ec0688081000204340938041011a10bc0aa408d810202340dd80d1021a06f420d80d914961e3c0af40d9812a020606881bb037a038c06c810d0836002406a807902be09640408251015a043c0e091f1029a009483c91b1208e04a47938f991f4a) (q (ReplayFast.packedGroup 6 0x845ab800100360c3c1dc8349009a004457181b90b8a1a441548b1d10ee21e43a0891d106a065409781ed0d02015457c937f02ba2d940a195011f1e4044109956f05090136001802116ae0f64001823316ca4e3c58e87e7038d008600180010036008432e883d1236554c41a887905520aec5968af901560922010c0030002006c0108ae32aa6243c48e804d15aa25a456982bb056a2b3c56880ff226101360018209003d008611980210a72000c06f818309ca000400d803308fe166406980a104f2262c064868b0031008e001800103a2006a010c003056a0264586401fad6a2b9200ad6b516b1002e057800a8003018c0004011800623da000c2250006004400a8b65003e00040fc804d15c900060a580030002012c0088b65002a008c1e981fd1102039c863826905762b940108afb0b8e2c7c07980ba8047000c0088505000100861d5874111a6250200fc0030022007c8638ae4803f06e40004011802a008c00f90c7000600041ec804b0042034c0fe82b50021007e00180230096007c0d38031008f038c03580e10339007e011801f002a000402596b50dc60c740108921124624a406988951022011c1cd82bb11fa000c00082b50dc2013c5678ad501862b42027d0d5106a013cade94c3092e05f438584010651011e00181fd0491008e0a581a300290086001831d077a0f64033804711a211f4140401f8296089c00ac01528fa0084863814b0006085400083d901b6001c09b801f004606e40158ae315aa1b8c1a48969208e0aec56986f721fe2b3a011c14b042a0004003801f1f560d2402f40218472005200fc22500020054863800316b22b940dc865d132e20d453d887905522cba00ac00300aa000407280210e5e08ec37b801f0bd21f44492880d0296000c02a85e90096036c18e81eb09b211f42d8801520f1007e00186f70476015458681eb20f25e7c48989e7252e007c011402181ca0f4c0d68021000601540f583750001019e0f596b50dc6249440681ee8043000c0a580e507a606b4025805501b604dc2a5815b00ce2b940f580e300fa3b3c0368fc30042035a033c14b0006152c0ad80e50002015486380030bd22b740f596b50a465d4a02fc85100bd00060a580030002019c02a8077042a001c0f5814b00060f3cb2781ad01ae40e4920817b1ec101de072806700020f3c001805500e306b41b04067a8fa0006014800300022cf4031c0db007900060a580db0276000c0008029164217ac3718063000e0f040a287d10592248441a806700e22b5cade804f042e04bc29792112c56292a038c003271e2c441a28faa80cf000c2f583c10dc61f4449090d5106a0b243e58b3514ee59fca8a88d115ae02e408940638296000c1e0823f05921f44490883503f22b5c02695151669017e0018ad5164e5454596400180520002023c31d13b500060018b2101ca011c02f88d101b644ec49090d5000e078411c8a7700022bb487f80030dc603943e586f7208e05fc09490c702363b72023c14b00062c8402f88d101ca012c0d2804722ee08a42958287090e121425283f1151a212c049828280bf03943aa937f02ba248c405808e808f052c02381a4809f058c161404d82921922024c1430e3d01060c381a4807f009c6e94037804e07d201ac1b7174500be07789448053052c001884706ba00a40bb81e503d20f24b2780272aee0c8c139827c805300a405b93c68053052c00180b7005e211c1b1803702aa001c137836706ba07940f4817707923624013957b24de027401a87750462130403d80710d8e00a49aa96c9133d00d60a58003108e0d9c0f2926f079256e400380cb0dee02dc0178363006e0554137803f006a08ec7b9403581f21bdc7aa8ef1006a0b0201fc0030dee3a6c74a823b036e027a01bc14b108e001c05b826b006e48742a4878108be07ca01bc14b0a5602dc1358163108e0d8c003802f01662dbc131878101f900d60548071056e2d9a015c003026a070c01f40198006052c00786a70032152c0d78081245201bc05089bd02ae01fc032806306ca1d8200cc6a701be24f49048e2729c604848fb89bd2cf20d9403387608013000c5938ba91a1e253c6814007801204fc0018021000e0024098809106ce006446882930076022c02d8785014d00660018021000e002409882930076022c02d80830515002600481fd0006001c01080190056146405280370063052c03e402b800600ac0038021003202941f2800900660294258863d00620292015c003000e008400c80a507ca00dc00483650066036c25184b100560dfc020803501f65c3487b881680830e0c1bf84b109460d7c7e881ff00620664140824725860a8a01ac0a50066128c06d879104aa052c38c402b800602941f28a57299a442a00cc0030012001c010809106ce0d940fe800301c603a4932924100760a9400580af0eea0afc08c4009800600ac28180070042029401b814b0066042c004801906ca01da00cc0030042001c0159689014a00d42109239048601640018123003100d6001802b0066001c01080a50946036c0a5803704be45dc12e800906be0164116813b05b61bdc09187850352088c05f402b800600ac003802103ca016411681230dee3b7483c8317214900ae001802b01220934814851901b600d2015c1e50056001c010804102c6036c08f81fb01a1) (ReplayFast.packedGroup 6 0x5000e000c0078011005200243a4812100260054006800b034e009c00081230dee005c35382110f2e47b4b784017834e00cc018813880030004004874903fa039c4fd84ff014a1a9c03983da801b00040db81c3005200345df401582820122005c0010006052c0db8029044a070c5de800f002600243a4812100221f2c00a86e3019e006410a813b026e012c00b815302a203dc005813900f21e0c37b89cb0129005e0228043014a04e437b808d03f9004e000802900ad003e0a5800300020894014801b0026003c09680892d8208540408049038606dc0da801d177d004e0008011044a00a400b8013038606dc0d3826d177e2ed400ec0151779005e0a580010006006c112802901b6085409d80e30116490401d81c3036e005c5de87890ab6082c015809b12ba2e4a00dc14b05b9005e001800900b61d64045803b00a602c2009c033010a01fc0098001001206dc0e18225005202840da8bbd002a1ecc3638bbf03fa205c89882570286090c09081192bc6505c7b84013800200240db81c30052004c5018a230f65004e001822102d6538c05e973c800f00140018001000e004401480170026003c119835f06ca1a9c04c86f7024601bc0908617005a45f4b15806100a1004e000814b002e001c10a81b7038608940148013036a2ef43c2832b002a1ecc0e78037006a2efc1e98881005601244b495c91725005e0a58003000e02040d791af0362152c078922906fe0e2410d9661002e094c04b827e8023052c0018001005200440d781b10a960194075837f012e077c0e181b70f6500460a5843f0022001c10a8225002602640018069003601ba008c225001210fc03480110026069c01984670e92006e09080c4802700040db81c300522ef40da87b3002a09ec5df40118296000c000802900d2036c10a813722ca45cc01c82ed00b900260a58003235e03c40124005800a004c06f803d044a00a4004801100360264088401b802a0264027401580021b8c2f5847f005e204a009c0df007a00a4008800d80020adc04c8c808013052c00180df026e008401f81f900fa011a002c0050022052c0018029002a089400f80091a6208546a28021007e004c00d8fdd19ee008c00e88d1001a0d8200ec00302960854163921d05420072011c00100e634e41028040802b008400a401f804200a45df8015802a00f200dd47d079e006a002c001003e0afc0a58001004208940148005042a008c026894f009f1e8c000404d8296000400183a1042a00a402b86a70bd608940fe80d3009a09a40618ced078244ec16b89210d7a20d4adf96db1975013600085c7104a5762002c001000600a402b87cb000e00148b2804f0dc61bdc01280690099013e0a5800322ca152c440804da61e0bb2002c003000200a402b836111a20004a3e87cb004200fc1128029000a0f041668cf504d2280c07a94b500265c341d581890d7a0bcc2ae40058f9600143718112800b052c0008021007e089401481fd110209a450180d301ce078cb3188352b9a008c6f18013019a52d42c68189000a0e5403d81948083545441b88310169004e0a580db027608543c180131cba5e3a009c0030296036c09b821500b20d64251803b0b6249940098575035d008e00086e30bd61f2c0888d2f03fa034c0b8401f80020afc00f40218006052c272810e803f00040a5822500522ef43d9805703fa0f4c06180d317460c541e08bb51bc6036c10a847d0b2e04dc00d804121fe2edc5c98119040100760a580db026e012c02c806b0ae64c6200dc00300e2234200cc00301be036c06740159fbe047c7e44011857e0002004ca1f000300a400180090032234400a814b0006002400e8b11002217ac00c88d10002006cb94839f121e445448e8b012276152c0b48b20803b000c00480110002006c00f8b350b7a008416486c7003a2b5c1d681df01460bbc44c889f123a245c4d193d48043000c00c823911a1007e001814b0012006446880110002006c295938f034a2b5c01985c5003a0b24b5587470d7a07cc200845f0a3e15f444c874b14a500660018009044a0b2400f8ad701be052c09b80010066000c00886e300120894164801f15ae000400d85c30d8e17a42b080190f7244544878b012292186c0fe40198006002411282c900020e541cf81d516224e3c00c401f80060044000801d0035005611c82c88023000c0048029167a050c19782070006095c004802915ae0b243cf80cb0486000c36d805500122cd4000801b0b8a062c13a847f2a7601d2004c14b001203740a2813a8013000c000801b0022554c487891d0042007c0048add04660052004c0030002006c00895531236204448c880f0042063c0dc82a9009a017c00482bb049e2bca00fc0030002006c0089553122e227c2e186c70046007c0dc855d025e000c000801b0e8214a42ad401f8006008c9c7800100360044aa9890f123a095c00f40238006008c000801b0022554c487891d00be2b4cb5a804e80bf000c000801b0022554c48d881105520aec15a8b0f15d202ac57e40238006000400d80112aa624644078023009a013c12b8ae4809f000c0a581630002006c1198343056a028c5868a2d07d622044c2404d83725b6a008c00300222cb4026827915c501360018011165a08245b283bd00422d5c000801b0d22030458e40118006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41047 : (runProg 6 (evenMask 217) (s41047,get4 s41047 0) p41047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h64 h79 h80 h86 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41047 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R (R Z7532 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z960,Z4426,Z960,Z960⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨(R Z2459 u64 64),(R (R Z6424 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z179,Z3620,(R Z7786 u64 64),Z179⟩,⟨(R (R u86 Z1143 86) u88 88),Z4596,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨(R u45 Z1879 45),Z5541,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2591 49),(R Z6712 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 Z370 24),Z3850,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1353,Z4815,Z1353,Z1353⟩,⟨Z2045,Z5671,Z2045,Z2045⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6941 u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u12 Z586 12),Z4138,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u93 Z1485 93),Z5104,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2238 u108 108),Z6000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7363 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7608,(R u65 Z32 65)⟩,⟨Z991,Z4471,Z991,Z991⟩,⟨Z1762,Z5367,Z1762,Z1762⟩,⟨(R u49 Z2504 49),Z6540,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3677,(R Z7817 u64 64),(R Z244 u77 77)⟩,⟨(R Z1195 u88 88),Z4656,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1950,Z5575,Z1950,Z1950⟩,⟨(R u124 Z2663 124),(R Z6779 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z4838,Z1388,Z1388⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R Z7069 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4171,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),Z5126,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),Z6136,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z7708,(R u65 Z68 65)⟩,⟨(R u24 Z1007 24),Z4515,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1818,Z5398,Z1818,Z1818⟩,⟨(R u113 Z2520 113),Z6592,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z286,Z3721,(R Z7850 u64 64),Z286⟩,⟨(R u24 (R Z1222 u22 22) 24),Z4703,(R u24 (R Z1222 u22 22) 24),(R u24 (R Z1222 u22 22) 24)⟩,⟨Z1971,Z5603,Z1971,Z1971⟩,⟨(R u56 Z2737 56),Z6812,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z478,Z3996,Z478,Z478⟩,⟨Z1414,Z4861,Z1414,Z1414⟩,⟨(R Z2157 u44 44),Z5745,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2988 124),(R (R Z7181 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z793,Z4288,Z793,Z793⟩,⟨(R u29 Z1566 29),Z5150,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3205,(R Z7453 u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R (R Z7748 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1039,Z4546,Z1039,Z1039⟩,⟨Z1847,Z5519,Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R (R Z6637 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3764,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1328,Z4763,Z1328,Z1328⟩,⟨(R u39 Z2002 39),Z5641,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z6867 u44 44) u108 108),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u79 Z551 79),Z4024,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1450,Z4896,Z1450,Z1450⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,⟨(R u124 Z3028 124),(R (R Z7258 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u86 Z920 86),Z4386,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1645,Z5182,Z1645,Z1645⟩,⟨(R u45 Z2383 45),(R Z6335 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3261,(R Z7475 u80 80),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R (R Z7548 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z970,Z4442,Z970,Z970⟩,⟨Z1735,Z5351,Z1735,Z1735⟩,⟨Z2475,Z6440,Z2475,Z2475⟩⟩,⟨⟨(R Z188 u76 76),Z3639,(R (R Z7798 u44 44) u108 108),(R Z188 u76 76)⟩,⟨(R (R u86 Z1147 86) u88 88),Z4603,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨(R Z1920 u103 103),Z5549,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),Z6723,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z375,Z3861,Z375,Z375⟩,⟨Z1357,Z4821,Z1357,Z1357⟩,⟨(R u56 Z2049 56),Z5678,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2852 56),(R (R Z6985 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z4146,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R u93 Z1490 93),Z5109,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z6008,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3089 124),(R (R Z7377 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3403,(R (R Z7614 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u24 Z995 24),Z4486,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u39 Z1771 39),Z5373,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3683,(R (R (R Z7822 u44 44) u64 64) u108 108),Z262⟩,⟨(R Z1199 u88 88),Z4670,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,Z5586,Z1956,Z1956⟩,⟨(R Z2677 u120 120),(R Z6784 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z4843,Z1395,Z1395⟩,⟨Z2107,Z5718,Z2107,Z2107⟩,⟨Z2953,(R Z7078 u80 80),Z2953,Z2953⟩⟩,⟨⟨(R u79 Z767 79),Z4184,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1530 93),Z5131,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),(R Z6175 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7436 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3496,(R (R Z7716 u44 44) u108 108),Z87⟩,⟨Z1018,Z4519,Z1018,Z1018⟩,⟨Z1824,Z5406,Z1824,Z1824⟩,⟨(R u49 Z2524 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3735,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u93 Z1286 93),Z4730,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5612,Z1975,Z1975⟩,⟨Z2751,Z6833,Z2751,Z2751⟩⟩,⟨⟨Z502,Z4004,Z502,Z502⟩,⟨(R u12 Z1419 12),Z4869,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2162 u44 44),Z5774,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2997,(R Z7192 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z797,Z4295,Z797,Z797⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5156,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2356 109),(R Z6312 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,(R (R (R Z7461 u44 44) u80 80) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R (R Z7752 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4551,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1854,Z5523,Z1854,Z1854⟩,⟨(R u113 Z2556 113),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1335,Z4786,Z1335,Z1335⟩,⟨(R u39 Z2032 39),Z5652,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2804 39),(R Z6880 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u79 Z557 79),Z4031,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1460 u76 76),Z5075,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2211 u44 44),Z5855,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3032 124),(R (R Z7273 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z924,Z4402,Z924,Z924⟩,⟨(R (R Z1656 u80 80) u88 88),Z5327,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2394 45),(R (R Z6348 u64 64) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3294,(R (R Z7482 u64 64) u80 80),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7563 u64 64),(R u65 Z24 65)⟩,⟨Z980,Z4450,Z980,Z980⟩,⟨Z1751,Z5356,Z1751,Z1751⟩,⟨(R Z2485 u80 80),Z6500,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z192 u76 76),Z3649,(R (R (R Z7802 u44 44) u64 64) u108 108),(R Z192 u76 76)⟩,⟨(R u24 Z1155 24),Z4617,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,Z5554,Z1937,Z1937⟩,⟨(R u113 Z2615 113),Z6740,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z392,Z3874,Z392,Z392⟩,⟨Z1368,Z4827,Z1368,Z1368⟩,⟨Z2071,Z5692,Z2071,Z2071⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7016 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z682,Z4152,Z682,Z682⟩,⟨(R u93 Z1497 93),Z5115,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2302 45),Z6052,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7398 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R Z7622 u64 64),(R u1 Z44 1)⟩,⟨Z999,Z4492,Z999,Z999⟩,⟨Z1789,Z5380,Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R Z6568 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z3707,(R (R (R Z7826 u44 44) u64 64) u108 108),Z275⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4676,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1962,Z5591,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3970,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1406,Z4849,Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z5724,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2973 124),(R (R Z7138 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4262,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5137,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6196,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3175,(R (R Z7443 u64 64) u80 80),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,Z7723,(R u1 Z101 1)⟩,⟨Z1025,Z4528,Z1025,Z1025⟩,⟨Z1831,Z5417,Z1831,Z1831⟩,⟨(R u49 Z2528 49),Z6616,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z3741,Z295,Z295⟩,⟨(R u93 Z1299 93),Z4754,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1984 39),Z5620,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2777,(R Z6855 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z506 u76 76),Z4008,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1430 12),Z4875,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2180,Z5797,Z2180,Z2180⟩,⟨Z3015,(R Z7196 u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4312,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5163,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),(R Z6319 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),(R Z7466 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3589,(R (R Z7769 u44 44) u108 108),(R u12 Z158 12)⟩,⟨(R u93 Z1083 93),Z4568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z5530,Z1863,Z1863⟩,⟨Z2575,Z6664,Z2575,Z2575⟩⟩,⟨⟨Z358,Z3799,Z358,Z358⟩,⟨Z1343,Z4790,Z1343,Z1343⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5657,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6902 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z568 12),Z4044,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1472 29),Z5079,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2215,(R Z5894 u80 80),Z2215,Z2215⟩,⟨Z3037,(R Z7286 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u86 Z928 86),Z4414,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5334,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6376 u44 44) u108 108),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R u124 Z3302 124),Z7490,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,Z7584,(R u65 Z28 65)⟩,⟨Z986,Z4463,Z986,Z986⟩,⟨Z1756,Z5362,Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z6516,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,Z7808,(R u65 Z226 65)⟩,⟨Z1187,Z4651,Z1187,Z1187⟩,⟨Z1946,Z5567,Z1946,Z1946⟩,⟨Z2628,Z6759,Z2628,Z2628⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3878,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1381,Z4832,Z1381,Z1381⟩,⟨(R (R Z2079 u103 103) u120 120),Z5701,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,Z4163,Z696,Z696⟩,⟨(R u29 Z1503 29),Z5120,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2308 45),Z6088,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7407 u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R (R Z7698 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1003,Z4507,Z1003,Z1003⟩,⟨(R Z1813 u103 103),Z5385,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z3713,Z7833,Z282⟩,⟨(R u24 Z1218 24),Z4690,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1966,Z5598,Z1966,Z1966⟩,⟨(R u113 Z2720 113),Z6800,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3986,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1410,Z4854,Z1410,Z1410⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨(R u124 Z2984 124),(R (R Z7153 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u12 Z789 12),Z4276,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u29 Z1554 29),Z5142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z6224,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),(R Z7447 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R (R Z7734 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1035,Z4534,Z1035,Z1035⟩,⟨(R Z1840 u44 44),Z5512,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2532 49),(R (R Z6629 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3760,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1321,Z4758,Z1321,Z1321⟩,⟨(R u39 Z1998 39),Z5633,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2781 u120 120),(R (R Z6863 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z511 u76 76),Z4015,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u124 Z1443 124),Z4888,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2185 u108 108),Z5805,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3020 u60 60),(R (R Z7201 u64 64) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z905 u22 22),Z4378,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1606,Z5176,Z1606,Z1606⟩,⟨(R u109 Z2364 109),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3254,(R (R (R Z7470 u44 44) u80 80) u108 108),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z164,Z3615,(R (R Z7778 u44 44) u108 108),Z164⟩,⟨(R u86 Z1139 86),Z4584,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R Z1869 u108 108),Z5535,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z364,Z3842,Z364,Z364⟩,⟨Z1347,Z4797,Z1347,Z1347⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5663,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6935 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z576 12),Z4128,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u29 Z1478 29),Z5086,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2234,Z5980,Z2234,Z2234⟩,⟨Z3044,(R Z7305 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z953,Z4420,Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5340,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z6408,Z2435,Z2435⟩,⟨(R Z3314 u120 120),(R (R Z7515 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3326,(R (R Z7539 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z967,Z4427,Z967,Z967⟩,⟨Z1723,Z5346,Z1723,Z1723⟩,⟨(R (R Z2460 u44 44) u64 64),Z6428,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z180,Z3632,(R Z7790 u64 64),Z180⟩,⟨(R (R u86 Z1144 86) u88 88),Z4599,(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨(R u45 Z1880 45),Z5542,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2602 113),Z6713,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z371,Z3852,Z371,Z371⟩,⟨Z1354,Z4816,Z1354,Z1354⟩,⟨(R u56 Z2046 56),Z5673,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2846 56),(R (R Z6945 u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4139,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R u93 Z1486 93),Z5105,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2239 u108 108),(R (R Z6001 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7370 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R Z7611 u64 64),(R u65 Z34 65)⟩,⟨Z992,Z4472,Z992,Z992⟩,⟨Z1763,Z5368,Z1763,Z1763⟩,⟨(R u49 Z2505 49),(R (R Z6541 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3679,(R (R Z7818 u44 44) u108 108),Z247⟩,⟨(R Z1196 u88 88),Z4666,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1951,Z5576,Z1951,Z1951⟩,⟨(R u124 Z2668 124),(R Z6780 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z4839,Z1389,Z1389⟩,⟨(R u45 Z2084 45),Z5712,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z7071 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4172,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),Z5127,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),(R (R Z6144 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7417 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R (R Z7712 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u24 Z1008 24),Z4516,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1819,Z5401,Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z6596,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3722,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1254,Z4704,Z1254,Z1254⟩,⟨Z1972,Z5606,Z1972,Z1972⟩,⟨(R u56 Z2745 56),(R Z6817 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z491,Z3998,Z491,Z491⟩,⟨Z1415,Z4863,Z1415,Z1415⟩,⟨(R Z2158 u44 44),Z5746,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2989,(R Z7187 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z794 12),Z4290,(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u29 Z1568 29),Z5151,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z6272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3206,(R (R (R Z7454 u44 44) u80 80) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z7749 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),Z4547,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1848,Z5520,Z1848,Z1848⟩,⟨(R u113 Z2553 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z3765,Z332,Z332⟩,⟨Z1329,Z4766,Z1329,Z1329⟩,⟨(R u39 Z2003 39),Z5642,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z554,Z4027,Z554,Z554⟩,⟨(R u124 Z1452 124),Z4897,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2203,Z5845,Z2203,Z2203⟩,⟨(R u124 Z3029 124),(R (R Z7265 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u86 Z921 86),Z4387,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5185,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6336 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3263,(R Z7476 u80 80),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R (R Z7549 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z971,Z4444,Z971,Z971⟩,⟨Z1736,Z5352,Z1736,Z1736⟩,⟨(R Z2482 u108 108),Z6444,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z189 u76 76),Z3641,(R (R Z7799 u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z1148,Z4604,Z1148,Z1148⟩,⟨Z1924,Z5550,Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨Z1358,Z4824,Z1358,Z1358⟩,⟨(R u56 Z2050 56),Z5679,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6994 u44 44) u108 108),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4147,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z5110,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3091 124),(R (R Z7378 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3410,(R (R Z7615 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u24 Z996 24),Z4487,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u39 Z1782 39),Z5375,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z3684,(R (R Z7823 u44 44) u108 108),Z265⟩,⟨Z1200,Z4671,Z1200,Z1200⟩,⟨Z1957,Z5587,Z1957,Z1957⟩,⟨Z2681,(R Z6785 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z452 65),Z3946,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,Z4844,Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z5719,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,(R (R Z7088 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z768 79),Z4186,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5132,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u109 Z2322 109),Z6180,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u1 Z91 1)⟩,⟨Z1019,Z4520,Z1019,Z1019⟩,⟨Z1825,Z5407,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6608,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3737,Z291,Z291⟩,⟨(R u93 Z1287 93),Z4731,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5615,Z1976,Z1976⟩,⟨Z2768,(R (R Z6841 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,⟨(R u12 Z1421 12),Z4870,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2170,Z5781,Z2170,Z2170⟩,⟨Z2999,(R Z7193 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4296,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5158,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),(R Z6313 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,(R Z7463 u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z130 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4552,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1856,Z5525,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3774,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1336,Z4787,Z1336,Z1336⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5653,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u39 Z2807 39),(R Z6886 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z562 u76 76),Z4032,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),Z5076,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2212 u44 44),Z5862,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3033 124),(R (R Z7274 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z925,Z4403,Z925,Z925⟩,⟨(R (R Z1657 u80 80) u88 88),Z5328,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6352,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u124 Z3296 124),(R (R Z7485 u64 64) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,Z7580,(R u65 Z25 65)⟩,⟨Z983,Z4451,Z983,Z983⟩,⟨Z1753,Z5357,Z1753,Z1753⟩,⟨(R (R Z2486 u80 80) u108 108),Z6504,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z193 u76 76),Z3653,Z7803,(R Z193 u76 76)⟩,⟨(R u24 Z1158 24),Z4619,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,Z5557,Z1940,Z1940⟩,⟨(R u113 Z2616 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3875,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1369,Z4828,Z1369,Z1369⟩,⟨Z2074,Z5693,Z2074,Z2074⟩,⟨(R u49 Z2895 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z693,Z4155,Z693,Z693⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5116,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2303 45),Z6064,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3100 124),(R Z7400 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R (R Z7690 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u24 Z1000 24),Z4495,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1799,Z5381,Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6572,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3708,(R (R Z7828 u44 44) u108 108),(R u86 Z276 86)⟩,⟨(R u24 Z1209 24),Z4686,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1963,Z5593,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6793,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3978,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1407,Z4850,Z1407,Z1407⟩,⟨(R u109 Z2122 109),Z5732,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2975 124),(R (R Z7145 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4266,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 (R u86 Z1535 86) 93),Z5138,(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨Z2329,Z6204,Z2329,Z2329⟩,⟨(R Z3179 u64 64),(R Z7444 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R Z7726 u64 64),(R u1 Z102 1)⟩,⟨Z1029,Z4530,Z1029,Z1029⟩,⟨Z1834,Z5509,Z1834,Z1834⟩,⟨(R u49 Z2529 49),Z6620,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨Z1304,Z4755,Z1304,Z1304⟩,⟨(R u39 Z1987 39),Z5623,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u86 Z2778 86),(R (R Z6856 u44 44) u108 108),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R Z507 u76 76),Z4011,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1435 u60 60),Z4883,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2182,Z5800,Z2182,Z2182⟩,⟨Z3016,(R Z7197 u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4370,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5164,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2361 109),(R Z6320 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R (R Z7467 u64 64) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3591,(R Z7775 u64 64),(R u12 Z159 12)⟩,⟨(R u86 Z1128 86),Z4571,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1865 u108 108),Z5531,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2577 49),Z6668,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3823,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1344,Z4792,Z1344,Z1344⟩,⟨(R u39 Z2037 39),Z5658,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2835 u120 120),(R (R Z6910 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z570 12),Z4046,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u29 Z1473 29),Z5081,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,(R (R Z5926 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3038,(R Z7289 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z933,Z4415,Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5335,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z6388,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3303 124),(R (R Z7494 u44 44) u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3375,(R (R Z7590 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z988,Z4466,Z988,Z988⟩,⟨Z1759,Z5363,Z1759,Z1759⟩,⟨(R u49 Z2497 49),Z6520,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R Z7811 u64 64),(R u65 Z227 65)⟩,⟨Z1190,Z4652,Z1190,Z1190⟩,⟨Z1947,Z5570,Z1947,Z1947⟩,⟨(R u56 Z2647 56),Z6760,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3879,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1383,Z4833,Z1383,Z1383⟩,⟨(R (R Z2080 u103 103) u120 120),Z5707,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R Z7026 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z714,Z4164,Z714,Z714⟩,⟨(R u29 Z1504 29),Z5121,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z6096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7410 u64 64) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R (R Z7705 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1004,Z4510,Z1004,Z1004⟩,⟨(R Z1814 u103 103),Z5388,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),Z6580,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3716,(R Z7836 u64 64),(R u86 Z283 86)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4691,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1967,Z5599,Z1967,Z1967⟩,⟨Z2731,(R Z6805 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z472 12),Z3988,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1411,Z4857,Z1411,Z1411⟩,⟨Z2144,Z5738,Z2144,Z2144⟩,⟨(R u124 Z2985 124),(R (R Z7154 u44 44) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z790 12),Z4277,(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u29 Z1555 29),Z5143,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),Z6228,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,(R Z7448 u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R Z7740 u64 64),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z4535,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1843 u44 44),Z5514,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2549 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3761,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1322,Z4759,Z1322,Z1322⟩,⟨(R u39 Z1999 39),Z5636,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2787,(R (R Z6864 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,⟨Z1444,Z4889,Z1444,Z1444⟩,⟨(R Z2186 u108 108),Z5806,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3021 u60 60),Z7240,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z906 u22 22),Z4379,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u24 Z1617 24),Z5177,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2365 109),(R Z6328 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3258,(R (R (R Z7471 u44 44) u80 80) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z173,Z3616,(R (R Z7779 u44 44) u108 108),Z173⟩,⟨(R u86 Z1140 86),Z4587,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R Z1870 u108 108),Z5536,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2588 49),Z6692,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3845,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1348,Z4798,Z1348,Z1348⟩,⟨(R u56 Z2042 56),Z5665,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2839 u103 103),(R Z6936 u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z577 12),Z4134,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u29 Z1479 29),Z5087,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2235,Z5988,Z2235,Z2235⟩,⟨Z3051,(R (R Z7306 u64 64) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z957,Z4422,Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5341,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6412,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3318,Z7516,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R (R Z7546 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z968,Z4434,Z968,Z968⟩,⟨Z1729,Z5347,Z1729,Z1729⟩,⟨(R (R Z2461 u44 44) u64 64),Z6432,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z183,Z3633,(R Z7793 u64 64),Z183⟩,⟨(R (R u86 Z1145 86) u88 88),Z4600,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨(R u109 Z1905 109),Z5544,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),(R Z6716 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3854,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1355,Z4817,Z1355,Z1355⟩,⟨(R u56 Z2047 56),Z5674,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z6964 u44 44) u108 108),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z4143,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R u93 Z1488 93),Z5106,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2240 u108 108),(R (R Z6003 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3085 124),Z7373,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R (R Z7612 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z993,Z4476,Z993,Z993⟩,⟨Z1765,Z5371,Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z249,Z3680,(R (R Z7819 u44 44) u108 108),Z249⟩,⟨(R Z1197 u88 88),Z4667,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1953,Z5579,Z1953,Z1953⟩,⟨(R u124 Z2669 124),(R Z6782 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z4840,Z1391,Z1391⟩,⟨(R u45 Z2089 45),Z5715,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2946,(R Z7074 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4182,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5128,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 Z2318 109),Z6156,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7419 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R (R Z7713 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1009,Z4517,Z1009,Z1009⟩,⟨Z1821,Z5402,Z1821,Z1821⟩,⟨Z2522,(R Z6600 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z288,Z3724,Z288,Z288⟩,⟨(R u29 Z1255 29),Z4707,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5607,Z1973,Z1973⟩,⟨(R u56 Z2746 56),Z6831,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z492,Z3999,Z492,Z492⟩,⟨(R u12 Z1416 12),Z4866,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2159 u44 44),Z5752,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2990,(R Z7188 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z795 12),Z4292,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u93 Z1580 93),Z5152,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2338 45),(R Z6296 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3207,(R Z7455 u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R (R Z7750 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z1041 u88 88),Z4548,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1850,Z5521,Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3767,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1330,Z4767,Z1330,Z1330⟩,⟨Z2030,Z5645,Z2030,Z2030⟩,⟨(R u56 Z2796 56),(R Z6873 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u79 Z555 79),Z4028,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1454 124),Z4903,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨(R u124 Z3030 124),(R Z7271 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u86 Z922 86),Z4395,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1654 u88 88),Z5186,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2385 45),(R Z6340 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3291 124),(R (R Z7478 u64 64) u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R (R Z7550 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z972,Z4446,Z972,Z972⟩,⟨Z1749,Z5353,Z1749,Z1749⟩,⟨(R (R Z2483 u80 80) u108 108),Z6496,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z190,Z3642,(R (R Z7800 u44 44) u108 108),Z190⟩,⟨(R u24 Z1149 24),Z4615,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1931,Z5552,Z1931,Z1931⟩,⟨(R u113 Z2613 113),(R Z6730 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z383,Z3868,Z383,Z383⟩,⟨Z1359,Z4825,Z1359,Z1359⟩,⟨Z2067,Z5688,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7002 u44 44) u108 108),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4148,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z5113,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z6016,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3093 124),(R (R Z7379 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R (R Z7616 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z997,Z4488,Z997,Z997⟩,⟨(R u39 Z1783 39),Z5376,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2510 113),Z6560,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3686,(R (R Z7824 u44 44) u108 108),(R Z268 u22 22)⟩,⟨(R u24 Z1206 24),Z4672,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1960,Z5588,Z1960,Z1960⟩,⟨(R u49 Z2682 49),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3950,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1400,Z4847,Z1400,Z1400⟩,⟨(R u109 Z2115 109),Z5720,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2968 u60 60),(R (R Z7100 u44 44) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4187,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1532 93),Z5133,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7438 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7718,(R u1 Z92 1)⟩,⟨Z1023,Z4526,Z1023,Z1023⟩,⟨Z1828,Z5410,Z1828,Z1828⟩,⟨(R u49 Z2526 49),Z6612,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3738,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u93 Z1292 93),Z4732,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1982 39),Z5618,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u86 Z2769 86),(R Z6847 u64 64),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z504,Z4006,Z504,Z504⟩,⟨(R u12 Z1425 12),Z4871,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2171,Z5782,Z2171,Z2171⟩,⟨Z3011,(R Z7194 u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4306,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5159,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2358 109),(R Z6316 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),(R Z7464 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3581,(R Z7758 u64 64),Z141⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4556,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1857,Z5526,Z1857,Z1857⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3793,Z353,Z353⟩,⟨Z1341,Z4788,Z1341,Z1341⟩,⟨(R u39 Z2034 39),Z5654,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2828,Z6893,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z566 12),Z4042,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u29 Z1469 29),Z5077,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2213 u44 44),Z5868,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 Z3034 124),(R (R Z7275 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u86 Z926 86),Z4404,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5329,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2409 109),Z6360,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3297 124),(R (R Z7487 u64 64) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R (R Z7581 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z984,Z4452,Z984,Z984⟩,⟨Z1754,Z5358,Z1754,Z1754⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6508 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3654,Z7804,(R u1 Z195 1)⟩,⟨Z1167,Z4620,Z1167,Z1167⟩,⟨Z1943,Z5558,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z6749 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3876,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1370,Z4829,Z1370,Z1370⟩,⟨(R (R Z2077 u103 103) u120 120),Z5697,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2901 49),(R (R Z7018 u44 44) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z694,Z4156,Z694,Z694⟩,⟨Z1500,Z5117,Z1500,Z1500⟩,⟨(R u45 Z2305 45),Z6068,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R Z7696 u64 64),(R u65 Z62 65)⟩,⟨(R u24 Z1001 24),Z4496,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1800,Z5383,Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R (R Z6573 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3710,(R (R (R Z7829 u44 44) u64 64) u108 108),Z277⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4687,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1964,Z5596,Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6795,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,Z3979,Z465,Z465⟩,⟨Z1408,Z4852,Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z5733,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2976 124),(R Z7151 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4270,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1536 93),Z5139,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2330 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3180 u64 64),(R Z7445 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R Z7729 u64 64),(R u1 Z103 1)⟩,⟨Z1030,Z4531,Z1030,Z1030⟩,⟨Z1837,Z5510,Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z6624,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z307 39),Z3758,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1307,Z4756,Z1307,Z1307⟩,⟨(R u39 Z1995 39),Z5624,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u86 Z2779 86),Z6859,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R Z508 u76 76),Z4012,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1440,Z4884,Z1440,Z1440⟩,⟨(R Z2183 u108 108),Z5801,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R Z7198 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4371,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z5172,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3242,(R (R (R Z7468 u44 44) u80 80) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z160,Z3613,(R (R Z7776 u44 44) u108 108),Z160⟩,⟨(R u86 Z1131 86),Z4572,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R Z1866 u108 108),Z5532,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2578 49),Z6673,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z361 24),Z3829,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1345,Z4793,Z1345,Z1345⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5661,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6916 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z571 12),Z4047,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u29 Z1475 29),Z5082,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2231,Z5942,Z2231,Z2231⟩,⟨Z3042,(R Z7299 u80 80),Z3042,Z3042⟩⟩,⟨⟨Z936,Z4416,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5338,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6392,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3306,Z7495,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3378,(R (R Z7598 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z989,Z4467,Z989,Z989⟩,⟨Z1760,Z5364,Z1760,Z1760⟩,⟨(R u49 Z2500 49),Z6524,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3674,(R Z7814 u64 64),(R u65 Z232 65)⟩,⟨Z1191,Z4654,Z1191,Z1191⟩,⟨Z1948,Z5571,Z1948,Z1948⟩,⟨(R Z2652 u60 60),(R Z6764 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3880,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1384,Z4836,Z1384,Z1384⟩,⟨(R (R Z2081 u103 103) u120 120),Z5708,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R Z7030 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,Z4167,Z715,Z715⟩,⟨(R u29 Z1506 29),Z5122,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R Z7412 u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z7706,(R u65 Z66 65)⟩,⟨Z1005,Z4511,Z1005,Z1005⟩,⟨Z1815,Z5389,Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z6584,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z284,Z3718,(R Z7839 u64 64),Z284⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4692,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1968,Z5601,Z1968,Z1968⟩,⟨Z2734,Z6807,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z475 12),Z3994,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1412,Z4858,Z1412,Z1412⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨(R u124 Z2986 124),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z791,Z4278,Z791,Z791⟩,⟨(R u29 Z1557 29),Z5146,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z6256,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3195,(R Z7449 u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R (R Z7741 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),Z4536,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1844 u44 44),Z5515,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2550 113),(R (R Z6633 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1323,Z4761,Z1323,Z1323⟩,⟨(R u39 Z2000 39),Z5637,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z6865 u44 44) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u12 Z522 12),Z4022,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 Z1446 124),Z4892,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2187,Z5810,Z2187,Z2187⟩,⟨(R Z3023 u60 60),(R (R Z7241 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z907,Z4380,Z907,Z907⟩,⟨(R u24 Z1623 24),Z5178,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2381,(R Z6332 u80 80),Z2381,Z2381⟩,⟨Z3259,(R (R (R Z7472 u44 44) u80 80) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z174,Z3618,(R (R Z7780 u44 44) u108 108),Z174⟩,⟨(R u86 Z1141 86),Z4588,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1871,Z5537,Z1871,Z1871⟩,⟨(R u49 Z2589 49),Z6696,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 Z367 24),Z3847,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1349,Z4813,Z1349,Z1349⟩,⟨Z2043,Z5667,Z2043,Z2043⟩,⟨(R u56 Z2841 56),(R Z6938 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u12 Z579 12),Z4135,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1483 29),Z5102,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2236 u108 108),Z5992,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3079 124),(R (R Z7346 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z958,Z4423,Z958,Z958⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5342,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u44 44),Z6416,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3319,(R Z7521 u64 64),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R (R Z7547 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z969,Z4435,Z969,Z969⟩,⟨Z1730,Z5350,Z1730,Z1730⟩,⟨Z2469,Z6436,Z2469,Z2469⟩⟩,⟨⟨Z186,Z3635,(R (R Z7797 u44 44) u108 108),Z186⟩,⟨(R u86 Z1146 86),Z4602,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u109 Z1906 109),Z5546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z6720,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 Z373 24),Z3855,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1356,Z4820,Z1356,Z1356⟩,⟨Z2048,Z5675,Z2048,Z2048⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6984,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z4145,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R u93 Z1489 93),Z5108,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,(R (R Z6004 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u124 Z3087 124),(R Z7376 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R (R Z7613 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u24 Z994 24),Z4479,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u39 Z1770 39),Z5372,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z256,Z3682,(R (R Z7821 u44 44) u108 108),Z256⟩,⟨(R Z1198 u88 88),Z4668,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1954,Z5580,Z1954,Z1954⟩,⟨(R u124 Z2674 124),(R Z6783 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z4842,Z1394,Z1394⟩,⟨(R u45 Z2090 45),Z5716,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2952,(R (R (R Z7075 u44 44) u80 80) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R Z722 u77 77),Z4183,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1529 93),Z5129,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),Z6164,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7422 u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R (R Z7714 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1017,Z4518,Z1017,Z1017⟩,⟨Z1822,Z5403,Z1822,Z1822⟩,⟨(R u49 Z2523 49),(R (R Z6601 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3733,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u93 Z1281 93),Z4708,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5610,Z1974,Z1974⟩,⟨(R u56 Z2748 56),(R (R Z6832 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z495,Z4002,Z495,Z495⟩,⟨Z1418,Z4867,Z1418,Z1418⟩,⟨(R Z2160 u44 44),Z5756,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2991,(R Z7191 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z796 12),Z4294,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u93 Z1581 93),Z5155,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2339 45),(R Z6308 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3208,(R (R Z7460 u64 64) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R (R Z7751 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1042,Z4550,Z1042,Z1042⟩,⟨Z1851,Z5522,Z1851,Z1851⟩,⟨(R u113 Z2555 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1332,Z4785,Z1332,Z1332⟩,⟨(R u39 Z2031 39),Z5646,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6877 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u79 Z556 79),Z4030,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 Z1457 124),Z5074,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2210 u44 44),Z5852,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3031 124),(R (R Z7272 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z923,Z4396,Z923,Z923⟩,⟨(R Z1655 u80 80),Z5192,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6344 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3293,(R Z7480 u80 80),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u65 Z23 65)⟩,⟨Z979,Z4447,Z979,Z979⟩,⟨Z1750,Z5354,Z1750,Z1750⟩,⟨(R (R Z2484 u80 80) u108 108),Z6497,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z191 u76 76),Z3645,(R (R Z7801 u44 44) u108 108),(R Z191 u76 76)⟩,⟨(R u24 Z1154 24),Z4616,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,Z5553,Z1936,Z1936⟩,⟨(R u113 Z2614 113),(R Z6733 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z3873,Z386,Z386⟩,⟨Z1360,Z4826,Z1360,Z1360⟩,⟨Z2069,Z5691,Z2069,Z2069⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7015 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,⟨(R u93 Z1495 93),Z5114,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),Z6024,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3096 124),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u1 Z42 1)⟩,⟨Z998,Z4491,Z998,Z998⟩,⟨(R u39 Z1784 39),Z5377,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2511 113),Z6564,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3697,(R (R Z7825 u44 44) u108 108),(R Z270 u22 22)⟩,⟨(R u24 Z1207 24),Z4675,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1961,Z5589,Z1961,Z1961⟩,⟨(R u49 Z2687 49),(R Z6787 u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z459,Z3966,Z459,Z459⟩,⟨Z1402,Z4848,Z1402,Z1402⟩,⟨(R u109 Z2116 109),Z5723,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),(R (R Z7130 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4188,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1533 93),Z5136,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6192,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z7440 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,Z7719,(R u1 Z100 1)⟩,⟨Z1024,Z4527,Z1024,Z1024⟩,⟨Z1830,Z5411,Z1830,Z1830⟩,⟨(R u49 Z2527 49),Z6613,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3739,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u93 Z1293 93),Z4752,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1983 39),Z5619,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u86 Z2770 86),(R (R Z6849 u44 44) u108 108),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z505,Z4007,Z505,Z505⟩,⟨(R u12 Z1427 12),Z4874,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2179,Z5796,Z2179,Z2179⟩,⟨Z3012,(R (R (R Z7195 u44 44) u80 80) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4310,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5160,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2359 109),(R Z6317 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3234 u64 64),(R Z7465 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3582,(R Z7765 u64 64),(R u12 Z156 12)⟩,⟨(R u93 Z1082 93),Z4564,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5527,Z1860,Z1860⟩,⟨Z2574,Z6660,Z2574,Z2574⟩⟩,⟨⟨(R u24 Z356 24),Z3794,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1342,Z4789,Z1342,Z1342⟩,⟨(R u39 Z2035 39),Z5656,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2831,(R (R Z6894 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z567 12),Z4043,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1471 29),Z5078,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2214 u44 44),Z5886,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3035 124),Z7283,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u86 Z927 86),Z4413,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1659,Z5330,Z1659,Z1659⟩,⟨(R u109 Z2411 109),Z6368,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3300,(R (R Z7488 u64 64) u80 80),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,Z7582,(R u65 Z27 65)⟩,⟨Z985,Z4462,Z985,Z985⟩,⟨Z1755,Z5361,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R Z7807 u64 64),(R u65 Z221 65)⟩,⟨Z1186,Z4650,Z1186,Z1186⟩,⟨Z1945,Z5566,Z1945,Z1945⟩,⟨Z2626,(R (R Z6757 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z402 u88 88),Z3877,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1380,Z4831,Z1380,Z1380⟩,⟨(R Z2078 u103 103),Z5700,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z7020 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z695,Z4162,Z695,Z695⟩,⟨(R u29 Z1501 29),Z5118,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7405 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z7697,(R u65 Z63 65)⟩,⟨(R u24 Z1002 24),Z4506,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1812 u103 103),Z5384,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),(R (R Z6575 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3712,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u86 Z281 86)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4688,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1965,Z5597,Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3980,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1409,Z4853,Z1409,Z1409⟩,⟨Z2133,Z5736,Z2133,Z2133⟩,⟨(R u124 Z2983 124),(R (R Z7152 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z788 12),Z4272,(R u12 Z788 12),(R u12 Z788 12)⟩,⟨Z1553,Z5141,Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6220,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),(R (R (R Z7446 u44 44) u80 80) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,(R Z7731 u64 64),(R u1 Z104 1)⟩,⟨Z1031,Z4532,Z1031,Z1031⟩,⟨(R Z1839 u44 44),Z5511,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2531 49),(R Z6628 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3759,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1311,Z4757,Z1311,Z1311⟩,⟨(R u39 Z1996 39),Z5632,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u86 Z2780 86),(R Z6862 u64 64),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R Z509 u76 76),Z4013,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1441,Z4887,Z1441,Z1441⟩,⟨(R Z2184 u108 108),Z5802,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3019,(R Z7199 u80 80),Z3019,Z3019⟩⟩,⟨⟨Z883,Z4374,Z883,Z883⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5173,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z6323 u44 44) u80 80) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3245,(R (R (R Z7469 u44 44) u80 80) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3614,(R (R Z7777 u44 44) u108 108),(R u12 Z161 12)⟩,⟨(R u86 Z1138 86),Z4583,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R Z1868 u108 108),Z5533,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2579 49),Z6676,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3830,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1346,Z4794,Z1346,Z1346⟩,⟨(R u39 Z2039 39),Z5662,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6925 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z573 12),Z4048,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1476 29),Z5083,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2233,Z5956,Z2233,Z2233⟩,⟨Z3043,(R (R (R Z7300 u44 44) u80 80) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z941,Z4419,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5339,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6396,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨(R u124 Z3309 124),(R Z7500 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R (R Z7605 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u24 Z990 24),Z4470,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1761,Z5366,Z1761,Z1761⟩,⟨(R u49 Z2502 49),Z6536,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R Z7816 u64 64),(R u65 Z233 65)⟩,⟨Z1193,Z4655,Z1193,Z1193⟩,⟨Z1949,Z5572,Z1949,Z1949⟩,⟨(R u124 Z2662 124),(R (R Z6772 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z429,Z3881,Z429,Z429⟩,⟨Z1385,Z4837,Z1385,Z1385⟩,⟨(R Z2082 u120 120),Z5710,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2934 113),(R Z7033 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4170,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z5125,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6132,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7415 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z7707,(R u65 Z67 65)⟩,⟨(R u24 Z1006 24),Z4513,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1817 u103 103),Z5397,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),Z6588,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3719,(R Z7845 u64 64),(R u86 Z285 86)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4702,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨(R u56 Z2736 56),(R (R Z6811 u44 44) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z476,Z3995,Z476,Z476⟩,⟨Z1413,Z4859,Z1413,Z1413⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨(R u124 Z2987 124),(R Z7162 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z792,Z4280,Z792,Z792⟩,⟨(R u29 Z1564 29),Z5147,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),(R (R Z6265 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3198,(R (R Z7452 u64 64) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R Z7747 u64 64),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),Z4545,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1845,Z5516,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z3763,Z329,Z329⟩,⟨Z1327,Z4762,Z1327,Z1327⟩,⟨(R u39 Z2001 39),Z5638,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2792 56),(R (R Z6866 u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u79 Z550 79),Z4023,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1448 124),Z4893,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2188 u108 108),Z5816,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3026 124),(R (R Z7250 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z908 u22 22),Z4384,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1629 u64 64),Z5181,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2382,(R Z6333 u80 80),Z2382,Z2382⟩,⟨Z3260,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z177,Z3619,(R (R (R Z7781 u44 44) u64 64) u108 108),Z177⟩,⟨(R (R u86 Z1142 86) u88 88),Z4595,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5540,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2590 49),(R Z6700 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3848,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1350,Z4814,Z1350,Z1350⟩,⟨(R u56 Z2044 56),Z5670,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2843 56),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u12 Z582 12),Z4136,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u93 Z1484 93),Z5103,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2237 u108 108),Z5996,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7355 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z959,Z4425,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5343,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6420,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3320,(R (R Z7524 u44 44) u108 108),Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41047 ok41047)

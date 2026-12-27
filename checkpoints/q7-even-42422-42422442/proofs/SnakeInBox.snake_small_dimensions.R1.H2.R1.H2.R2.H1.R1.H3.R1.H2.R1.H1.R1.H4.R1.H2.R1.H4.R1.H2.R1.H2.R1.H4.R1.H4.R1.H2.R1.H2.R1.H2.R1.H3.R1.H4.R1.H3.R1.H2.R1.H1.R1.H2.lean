import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s30435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 1677910025) (lf 109961363914776) (lf 1677910025) (lf 1677910025)) (node (lf 2056363) (lf 792718756500865044) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 17181016076) (lf 942181) (lf 942181))) (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (node (lf 15369412773) (lf 7896017198347805163550) (lf 15369412773) (lf 15369412773)) (node (lf 15369576645) (lf 16846340214) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 1153035863748902932) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 954868679756505152) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709976289488437388) (lf 7896026217641687826484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906611341) (lf 138001997414456) (lf 15906611341) (lf 15906611341)) (node (lf 16577880279) (lf 13959299128) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509587) (lf 7084360451406527102992) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 1071941932593037320) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 78074452492296) (lf 135804116164807) (lf 135804116164807)) (node (lf 3473695) (lf 9003056033251550101540) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 1286299) (lf 6715389547731715719196) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 140747891441684) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 1153055654421626892) (lf 1892515) (lf 1892515))) (node (node (lf 10268778631) (lf 810737553727979550) (lf 10268778631) (lf 10268778631)) (node (lf 100617059360903) (lf 123155906297886) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 1130533259848810532) (lf 14430036103) (lf 14430036103)) (node (lf 893035) (lf 9002749780780306956310) (lf 893035) (lf 893035))) (node (node (lf 10671480971) (lf 14227767363) (lf 10671480971) (lf 10671480971)) (node (lf 96218744414351) (lf 123157382692916) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059750949006) (lf 1130534361507938372) (lf 122059750949006) (lf 122059750949006)) (node (lf 208914994790460) (lf 129755660517446) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99516071190661) (lf 117657408552976) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 792718755963994124) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510256201) (lf 127552476479496) (lf 6510256201) (lf 6510256201)) (node (lf 3375405) (lf 7674728336952530599984) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 98966515908636) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 1071941933532561430) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 17181032462) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 900827139401121836) (lf 11476787339) (lf 11476787339)) (node (lf 127555161342088) (lf 7822284272944942678060) (lf 127555161342088) (lf 127555161342088)) (node (lf 7047028805) (lf 936839992360697894) (lf 7047028805) (lf 7047028805)) (node (lf 7449747505) (lf 96768029491236) (lf 7449747505) (lf 7449747505))) (node (node (lf 44533509398541) (lf 7895891089861657165840) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605713) (lf 117660629778496) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027399313) (lf 1107994370387132486) (lf 14027399313) (lf 14027399313)) (node (lf 3482023) (lf 135255903092846) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 7822131139562495524888) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161190) (lf 140747891376140) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 7674728314962298044424) (lf 2056403) (lf 2056403)) (node (lf 3522875) (lf 1071984262045827128) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 900827137522073616) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 140750441922736) (lf 13154607172) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047274567) (lf 90169885884436) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940491) (lf 864790095440904244) (lf 9731940491) (lf 9731940491)) (node (lf 59926403915789) (lf 7822239238048180518958) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 1130512369932877872) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936845489248256140) (lf 7822131135164449013776) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3691421747) (lf 738675560167014408) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1130534363923857512) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375377) (lf 1044925280483213348) (lf 3375377) (lf 3375377))) (node (node (lf 118209782145171) (lf 95667712540696) (lf 118209782145171) (lf 118209782145171)) (node (lf 516123) (lf 936833944174329870) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 1153052360450097232) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 3825410069) (lf 117657945423896) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 882790749048438804) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 7305649320498383061004) (lf 843843) (lf 843843))) (node (node (lf 1122313) (lf 783715955829489692) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 100066161770526) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 747687708499165220) (lf 15369543813) (lf 15369543813)) (node (lf 1621353597059760200) (lf 108861718052886) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9961376916589078724614) (lf 12885426211) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61026184060967) (lf 7822284277342989189172) (lf 61026184060967) (lf 61026184060967)) (node (lf 129757137731724) (lf 138004547862584) (lf 129757137731724) (lf 129757137731724)) (node (lf 16577650871) (lf 16375513144) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465157) (lf 98965710602256) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337364) (lf 1130538755527983112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 1153002877594271752) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 9076861023945032040484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3277175) (lf 1335435) (lf 1335435)) (node (lf 1286173) (lf 7895981168451274506268) (lf 1286173) (lf 1286173)) (node (lf 864795044384964764) (lf 747682760361295894) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990851) (lf 90169483231246) (lf 1990851) (lf 1990851))) (node (node (lf 9731907717) (lf 954852741804097566) (lf 9731907717) (lf 9731907717)) (node (lf 11208532105) (lf 7822203208151649861676) (lf 11208532105) (lf 11208532105)) (node (lf 4899528773) (lf 1130537657895387172) (lf 4899528773) (lf 4899528773)) (node (lf 130307833233580) (lf 7305658333195195957270) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651750) (lf 7896161326730020814902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1130538759554515012) (lf 1712209) (lf 1712209)) (node (lf 17248821441) (lf 17181491270) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670533) (lf 6420169582758764707864) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 1130511268005314572) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549285556453179416) (lf 17180983304) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3408175) (lf 8707800048277673082928) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9463472261) (lf 878285499884830736) (lf 9463472261) (lf 9463472261)) (node (lf 105014031999119) (lf 7822284264148849655836) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 140747891458070) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 7305649321597894688782) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 11544059948) (lf 24740957888523) (lf 24740957888523)) (node (lf 7181033515) (lf 7822320301741961707564) (lf 7181033515) (lf 7181033515)) (node (lf 5436416009) (lf 1130533259983028262) (lf 5436416009) (lf 5436416009)) (node (lf 7047094321) (lf 114360215797796) (lf 7047094321) (lf 7047094321))) (node (node (lf 10035389090457605750792) (lf 6346382602065745772560) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879702701) (lf 117661166649416) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 1044949473161969744) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 17181884534) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 6641602569237720039448) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 10403037198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 7674737322161552801800) (lf 6510321749) (lf 6510321749)) (node (lf 3473729) (lf 8560226106682844512324) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 7379472335485979164702) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 13959913552) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 107762072190996) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 1008905283517022260) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 7822284274044454305838) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 1130531061630828592) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7852433461) (lf 17181229094) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 6715389541134645952528) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1130500272620437512) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1130537662727225452) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178773) (lf 1107975676205924388) (lf 3178773) (lf 3178773))) (node (node (lf 118209782145159) (lf 98966247473176) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 1071941932995690510) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 1153003977374351372) (lf 1843423) (lf 1843423)) (lf 3244363)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 10268885140) (lf 7084261378811794538524) (lf 10268885140) (lf 10268885140)) (node (lf 4094074925) (lf 936833944576983060) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 9002749775282748817420) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9739988966106397196292) (lf 900827138327379996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 105563719991326) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 90170355810340) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908937) (lf 17181098006) (lf 1908937) (lf 1908937))) (node (node (lf 9731956875) (lf 954873083104755784) (lf 9731956875) (lf 9731956875)) (node (lf 61026049777679) (lf 7822320306140008218676) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027382927) (lf 891820488761327684) (lf 14027382927) (lf 14027382927)) (node (lf 17249001705) (lf 114362363281476) (lf 17249001705) (lf 17249001705))) (node (node (lf 99516071190675) (lf 7822284257551779889168) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 698139315498287116) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951382) (lf 7674521149379438624776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326245) (lf 1153018272770555942) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 7084333436405832597532) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 137998776074262) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 107761669537806) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268844169) (lf 10940039198) (lf 10268844169) (lf 10268844169)) (node (lf 15637733513) (lf 7084360466799689891884) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874311) (lf 140754334023716) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 936831191234314262) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 5756068777307456864272) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 123157516910646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 1130517868967493702) (lf 6510223377) (lf 6510223377)) (node (lf 3195139) (lf 135253889826896) (lf 3195139) (lf 3195139))) (node (node (lf 7822122132367603810436) (lf 7822122132363240767512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 1044920335097200652) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955020955674) (lf 792708304966385672) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3359031) (lf 1153055656837546032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 774698305241579536) (lf 10000375941) (lf 10000375941)) (node (lf 999903581552459926) (lf 7822320292945868685340) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047669808) (lf 11141341222) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 1153012773601722382) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888517) (lf 900815587817930787) (lf 24740957888517) (lf 24740957888517)) (node (lf 15772000427) (lf 116559775957036) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1130537658029604902) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657384043480219696) (lf 134151425392676) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 97316511015049) (lf 7822122127965194256400) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702673) (lf 123159530176596) (lf 11879702673) (lf 11879702673)) (node (lf 8929188018558074372242) (lf 1130534362313244752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3326217) (lf 8560036937906308562980) (lf 3326217) (lf 3326217))) (node (node (lf 118207768879251) (lf 8264916047727113371672) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 747682759824424974) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820701) (lf 8560226073697495678984) (lf 6241820701) (lf 6241820701)) (node (lf 3178821) (lf 1153035867104346182) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 783715955561054232) (lf 4765048839) (lf 4765048839)) (node (lf 10773348927599370608674) (lf 94568603549726) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 15838961772) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 135249863294996) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537279629) (lf 900819991971561526) (lf 10537279629) (lf 10537279629)) (node (lf 130304812916909) (lf 7822320302841473335342) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906513093) (lf 1130534360165761072) (lf 15906513093) (lf 15906513093)) (node (lf 16443547861) (lf 114361021104176) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 1130511267736879112) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 1130538762373087342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375389) (lf 9002893903664964468772) (lf 3375389) (lf 3375389))) (node (node (lf 7896026202252887867526) (lf 100065759117336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 1130538755930636302) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 9395699724) (lf 1826975) (lf 1826975)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 237595) (lf 8264852999531353325596) (lf 237595) (lf 237595)) (node (lf 499757) (lf 1071941933398343700) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1153018271025725452) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143287027277830) (lf 10469531676) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912192639614982) (lf 8265096195010743402526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430052551) (lf 891802896575283236) (lf 14430052551) (lf 14430052551)) (node (lf 15906726059) (lf 7305649325995941199894) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 13423370312) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 8265096207105371308084) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845511) (lf 1044942876092203076) (lf 16040845511) (lf 16040845511)) (node (lf 17181884648) (lf 135253084520516) (lf 17181884648) (lf 17181884648))) (node (node (lf 117110136283283) (lf 7896107262643771342864) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319574692) (lf 16845471756) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167513) (lf 9127264264) (lf 5839167513) (lf 5839167513)) (node (lf 3260711) (lf 1153051258119880742) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873420) (lf 8264925057125391384604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 936833944711200790) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 129751902421006) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 810742501865848876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637815433) (lf 98967589650476) (lf 15637815433) (lf 15637815433)) (node (lf 57729259986953) (lf 882796796832153638) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976913) (lf 1153049058022850582) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361898505) (lf 6715299469142098378768) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288719405) (lf 7896161332227578953792) (lf 3288719405) (lf 3288719405)) (node (lf 1712273) (lf 1071965573368102982) (lf 1712273) (lf 1712273)) (node (lf 3285391) (lf 17181769832) (lf 3285391) (lf 3285391))) (node (node (lf 7822230220957885309060) (lf 6420178589958019465240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 1071941932861472780) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 8781442887394336833544) (lf 1810587) (lf 1810587)) (node (lf 3359035) (lf 1062963868517138488) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 864780748316999696) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 8265096193911231774748) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 458779) (lf 106115624304816) (lf 106115624304816)) (node (lf 9003074085041038983332) (lf 1153055654555844622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887652997285959254020) (lf 1008901984982138926) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 7822230230848925761582) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 138000520904752) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 11140530214) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559497) (lf 6641539514444890226704) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 1130481580922486792) (lf 106114751766673) (lf 106114751766673)) (node (lf 7852433429) (lf 140751448268880) (lf 7852433429) (lf 7852433429)) (node (lf 3293453) (lf 1153012775078117412) (lf 3293453) (lf 3293453))) (node (node (lf 118207768879239) (lf 7379481339386699038744) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 137998239203342) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 1153055654153191432) (lf 15101304989) (lf 15101304989)) (node (lf 3293509) (lf 8781695128555888640080) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 900827138058944536) (lf 13355786375) (lf 13355786375)) (node (lf 12148121765) (lf 95668115193886) (lf 12148121765) (lf 12148121765)) (node (lf 11953940559313576148996) (lf 16375832692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 7305649324896429572116) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 12214362166) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 116559910174766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513037) (lf 140754334122032) (lf 15906513037) (lf 15906513037)) (node (lf 2023543) (lf 135251742343216) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 7379481334988652527632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 1130517864806744072) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986667591) (lf 140754334679156) (lf 7986667591) (lf 7986667591)) (node (lf 3490077) (lf 8707755005684329529380) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 8265006119719660945432) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 16845537300) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 127552744914956) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 3825410071) (lf 8265096191712208519192) (lf 3825410071) (lf 3825410071)) (node (lf 2056347) (lf 1130500273425743892) (lf 2056347) (lf 2056347)) (node (lf 827459) (lf 6125057699778824273932) (lf 827459) (lf 827459))) (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (node (lf 15369281669) (lf 8264952079822667284510) (lf 15369281669) (lf 15369281669)) (node (lf 13490495621) (lf 2097179) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 91269531746326) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 963875879145439267) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 129757137731780) (lf 114359611818040) (lf 129757137731780) (lf 129757137731780)) (node (lf 16577880247) (lf 15570108472) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 7379508356586416799760) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 1130534357481406472) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1152999579059339272) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490079) (lf 9076843009546522525732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3162487) (lf 1335431) (lf 1335431)) (node (lf 1302683) (lf 7084324429206577840156) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 16845553686) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 82472901722126) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 819744752982736926) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875364007) (lf 6641611587432091074604) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1071946881670430756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892973) (lf 9076536757075279380502) (lf 892973) (lf 892973))) (node (node (lf 11745222795) (lf 14228676692) (lf 11745222795) (lf 11745222795)) (node (lf 105015105872015) (lf 7896071254737473241142) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855843971214) (lf 1098986071620747332) (lf 130855843971214) (lf 130855843971214)) (node (lf 208914994659388) (lf 130855172161606) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 117108257235077) (lf 123154966773776) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 85221546852364) (lf 1499191) (lf 1499191)) (node (lf 6510256153) (lf 129751499767816) (lf 6510256153) (lf 6510256153)) (node (lf 3391789) (lf 1153029268558086192) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 684626310546522128) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 8264961085922410414108) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 1130534358420930582) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 6125057700878335901710) (lf 6778560549) (lf 6778560549))) (node (node (lf 765696608578928779) (lf 954857684640227372) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 127555161325704) (lf 7896071249239915102252) (lf 127555161325704) (lf 127555161325704)) (node (lf 4899512329) (lf 1130517866820010022) (lf 4899512329) (lf 4899512329)) (node (lf 7315726417) (lf 11006312484) (lf 7315726417) (lf 7315726417))) (node (node (lf 44533509398537) (lf 8264825971336519286800) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477613) (lf 123158187999296) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1130538759688732742) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 17181818990) (lf 3514795) (lf 3514795))) (node (node (lf 30238650327059) (lf 8264852997332330070040) (lf 30238650327059) (lf 30238650327059)) (node (lf 1107989974220161174) (lf 140754333827084) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 8560172030501967134728) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 1071986461069115448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 954842291477438480) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 6420241643651337650206) (lf 1368227) (lf 1368227)) (node (lf 140750441906352) (lf 16845930564) (lf 140750441906352) (lf 140750441906352)) (node (lf 7047274535) (lf 91269397528596) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 900818892459933748) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 8264961095818015064110) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747652) (lf 936845489918836784) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2007157) (lf 130853024677926) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248256136) (lf 86871082516496) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3557187603) (lf 1130493675550572552) (lf 3557187603) (lf 3557187603)) (node (lf 134705007206597) (lf 1130537662458789992) (lf 134705007206597) (lf 134705007206597)) (node (lf 3408145) (lf 1062939679261130788) (lf 3408145) (lf 3408145))) (node (node (lf 100615985488007) (lf 7379508360984463310872) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 1044920335231418382) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1153002877862707212) (lf 6510338135) (lf 6510338135)) (node (lf 3260743) (lf 1153055658985029712) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286727) (lf 3178857) (lf 286727) (lf 286727)) (node (lf 3825410057) (lf 123155503644696) (lf 3825410057) (lf 3825410057)) (node (lf 4362575917) (lf 1130511268542185492) (lf 4362575917) (lf 4362575917)) (node (lf 876611) (lf 8560027917512914272268) (lf 876611) (lf 876611))) (node (node (lf 13745036271623) (lf 810737553593761820) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113556504708) (lf 7379562407478526738462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 1130494776941264932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908967) (lf 114359276273686) (lf 1908967) (lf 1908967))) (node (node (lf 9961448974183116652550) (lf 12886237248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060943) (lf 7896071253637961613364) (lf 61026184060943) (lf 61026184060943)) (node (lf 129757137633420) (lf 138004682096696) (lf 129757137633420) (lf 129757137633420)) (node (lf 1112522164304265398) (lf 16509747256) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46732801187861) (lf 8264961079325340647440) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 140747891343368) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 6124994647185017716744) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227941) (lf 1153051257985663012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 10478164998020038606868) (lf 8264916049926136627228) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1130494776001740822) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 91268994875406) (lf 1990819) (lf 1990819))) (node (node (lf 10268778629) (lf 963859941058854942) (lf 10268778629) (lf 10268778629)) (node (lf 15637733541) (lf 7895990184446622285868) (lf 15637733541) (lf 15637733541)) (node (lf 57729259987013) (lf 1107975678689460260) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 792716001547780118) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 15033720928) (lf 11745353871) (lf 11745353871)) (node (lf 8781442908838841073806) (lf 116560447045686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223433) (lf 140750642962500) (lf 6510223433) (lf 6510223433)) (node (lf 17248813248) (lf 127557308317776) (lf 17248813248) (lf 17248813248))) (node (node (lf 117110136348821) (lf 6641530511643681980440) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 891797947766325260) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054011318296) (lf 1153011673687425032) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3457327) (lf 8781587024572645507120) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 734172510832263184) (lf 10000343173) (lf 10000343173)) (node (lf 122606218043535) (lf 7896071240443822080028) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568176) (lf 140754333909014) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 8560027918612425900046) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559941) (lf 810743601377476654) (lf 15944059559941) (lf 15944059559941)) (node (lf 90068884478223274941366282) (lf 109962706092076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 1071947981182058534) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657385143260479568) (lf 127554355527716) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10035389090457605734408) (lf 6641530507245635469328) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 1130531063778312272) (lf 16309215443) (lf 16309215443)) (node (lf 3227913) (lf 747687701855387684) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 7084324427007554584600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 16845488142) (lf 35737953558581) (lf 35737953558581)) (node (lf 794717) (lf 8560181037701221892104) (lf 794717) (lf 794717)) (node (lf 3506497) (lf 1153035866970128452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 734172511369134104) (lf 4764852231) (lf 4764852231)) (node (lf 29140078338053) (lf 7822194193255813709854) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 16846028880) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 114359142055956) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 12080930868) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 7896071250339426730030) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 1062946279485440048) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13724904574675183108148) (lf 11811618864) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3422724115) (lf 7084324422609508073488) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 85221278416904) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 140754334613612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3277077) (lf 140748494667812) (lf 3277077) (lf 3277077))) (node (node (lf 6715326495144419672198) (lf 7084369463003828371480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 1130534357884059662) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 90169349013516) (lf 15101321375) (lf 15101321375)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 84122707067016) (lf 7379409283991684235292) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074909) (lf 1130517865612050452) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 9076536751577721241612) (lf 1892581) (lf 1892581))) (node (node (lf 79791760533807327459983364) (lf 954852741669879836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846928735012479320070) (lf 7896107270340352737310) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736542807803314182) (lf 137999715598372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925227) (lf 6125057705276382412822) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 954873077803057219) (lf 87420906365063) (lf 87420906365063)) (node (lf 91276186993368266130636814) (lf 7896107282434980642868) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040845521) (lf 1130512371275055172) (lf 16040845521) (lf 16040845521)) (node (lf 17248985321) (lf 127556503011396) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108257235091) (lf 8265006115321614434320) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 1130484879725854732) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108003719927611542) (lf 1153003977105915912) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162407) (lf 1153029267886997542) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 846763051944411276) (lf 7379481341585722294300) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 882790749182656534) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 108861181181966) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 10603749406) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879620745) (lf 7379508371979579588652) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 792724804284579878) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 1153029266813255702) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854093) (lf 5829855753602429288464) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 7822320312737077985344) (lf 1450033) (lf 1450033)) (node (lf 1513262256791027728) (lf 1044943975603830854) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 3219847) (lf 17181573200) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957885309074) (lf 7895909108658213191704) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 1130531059214909452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 7231916385199915925512) (lf 1827037) (lf 1827037)) (node (lf 3178809) (lf 1153056756349190192) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074117765) (lf 783715955024183312) (lf 11074117765) (lf 11074117765)) (node (lf 999903581552459918) (lf 7896107269240841109532) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187618913452080) (lf 16845684774) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 1153029266276384782) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 900815593925050414) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452171) (lf 8265105209906579554348) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 1130538757541249062) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986913395) (lf 135250937036836) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697059465) (lf 85771570872336) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751783057) (lf 123159664394326) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 1098992668690514000) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 8707610890496253411364) (lf 3178765) (lf 3178765))) (node (node (lf 87421443301511) (lf 94568200896536) (lf 87421443301511) (lf 87421443301511)) (node (lf 1405154423445291032) (lf 1130494775464869902) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761885) (lf 1153035862943596552) (lf 761885) (lf 761885)) (node (lf 3195205) (lf 1153051260267364422) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 810737553325326360) (lf 9597689991) (lf 9597689991)) (node (lf 10773348923200854310916) (lf 7084333437505344225310) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 16846258284) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 17181081620) (lf 16577798375) (lf 16577798375))) (node (node (lf 11611021453) (lf 954863187500105782) (lf 11611021453) (lf 11611021453)) (node (lf 130304812884133) (lf 109962840309806) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027366541) (lf 1130537658700693552) (lf 14027366541) (lf 14027366541)) (node (lf 16443547829) (lf 129754184122416) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 6641611572038928285712) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 891797947497889800) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 140754334629998) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3391773) (lf 9076680879959936892964) (lf 3391773) (lf 3391773))) (node (node (lf 7896026205551489900678) (lf 7379562404179991855128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 140747891392526) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 253979) (lf 86871887822876) (lf 253979) (lf 253979)) (node (lf 499741) (lf 1130534358286712852) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 1153030365653811212) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277828) (lf 13087506460) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12282355879) (lf 116558836432926) (lf 12282355879) (lf 12282355879)) (node (lf 13490512007) (lf 1130512369127571492) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 8560027923010472411158) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671497359) (lf 963886879429279828) (lf 10671497359) (lf 10671497359)) (node (lf 131403519221927) (lf 116560312827956) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907023) (lf 1130531062973005892) (lf 14966907023) (lf 14966907023)) (node (lf 17181868264) (lf 17181474884) (lf 17181868264) (lf 17181868264))) (node (node (lf 86321931657349) (lf 109960827043856) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319574676) (lf 738675560435449868) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510272585) (lf 107761266884616) (lf 6510272585) (lf 6510272585)) (node (lf 3309863) (lf 1153055656166457382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 95667980976156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1044920335768289302) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 130851414065166) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 819749701120606252) (lf 1138699) (lf 1138699)) (node (lf 96768164659336) (lf 8264961094718503436332) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436416069) (lf 1130511269750145062) (lf 5436416069) (lf 5436416069)) (node (lf 7449976881) (lf 1153052356557783062) (lf 7449976881) (lf 7449976881))) (node (node (lf 44533509398543) (lf 7084234350616960499728) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622097) (lf 8265096213702441074752) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027399313) (lf 1130534361642156102) (lf 14027399313) (lf 14027399313)) (node (lf 3293443) (lf 134156257230956) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 6715326495137909162008) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1130537656284774412) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 1153018270757289992) (lf 1827027) (lf 1827027)) (node (lf 3391803) (lf 1071971067906097208) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 878307490117713936) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 1153027620231151792) (lf 1269816) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 82473304375316) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605188) (lf 11678277678) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 26941055082509) (lf 8264952088618760306734) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 882802294390292528) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662547) (lf 107763280150566) (lf 16443662547) (lf 16443662547))) (node (node (lf 792713258540826760) (lf 6715326490739862650896) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 698139315229851656) (lf 12953460881) (lf 12953460881)) (node (lf 64327135043605) (lf 140754334384208) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162383) (lf 1153018272636338212) (lf 3162383) (lf 3162383))) (node (node (lf 118209782161559) (lf 7822203197156533583896) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 882790748645785614) (lf 499755) (lf 499755)) (node (lf 1810645) (lf 78074720927756) (lf 1810645) (lf 1810645)) (node (lf 3342661) (lf 1153049061915164752) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 954852741401444376) (lf 10134610055) (lf 10134610055)) (node (lf 11611185285) (lf 7084360459103108497438) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 16846323828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 8560027921910960783380) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 900825489529700416) (lf 11611119757) (lf 11611119757)) (node (lf 8707655931444491223180) (lf 8265105211006091182126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611397) (lf 107762541953080) (lf 15906611397) (lf 15906611397)) (node (lf 1684411689229664342) (lf 17181311024) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 1220629) (lf 7822203192758487072784) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 1044920334828765192) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839052823) (lf 76974940848136) (lf 5839052823) (lf 5839052823)) (node (lf 3522845) (lf 9002902910864219226148) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301653) (lf 105563317338136) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 738675560972320788) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 129751768203276) (lf 123709958095056) (lf 123709958095056)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 31337759285257) (lf 116558433779736) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 85222083723284) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 738667308461096972) (lf 827427) (lf 827427))) (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 98966650126366) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 2097307) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 96767089967126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 963875884313002048) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189349415) (lf 100067638165556) (lf 26941189349415) (lf 26941189349415)) (node (lf 120960239304844) (lf 138002668585016) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577781975) (lf 15838576696) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 7822230214356251344912) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 1098963530357309448) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 81372987424776) (lf 135804116164759) (lf 135804116164759)) (node (lf 3522847) (lf 1153049058962374692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3211639) (lf 1597575) (lf 1597575)) (node (lf 1269907) (lf 7379472334386467536924) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 738675561106538518) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 6051207674188580175886) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 864780749256523806) (lf 13490004103) (lf 13490004103)) (node (lf 8486322024707295297670) (lf 7084333445201925619756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1130534359360454692) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 1153011674626949142) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911367) (lf 14362001443) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 105565330604086) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783577230) (lf 1130537660042870852) (lf 130856783577230) (lf 130856783577230)) (node (lf 208914457788476) (lf 134153707094086) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 117110136316053) (lf 5829873772398985314328) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 137998104985612) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704851481) (lf 130851011411976) (lf 5704851481) (lf 5704851481)) (node (lf 3457325) (lf 1153030368069730352) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 734170311808974864) (lf 4630683653) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 100066027552796) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864796144030826654) (lf 1130537656955863062) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906709733) (lf 738668407972724750) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 1008900880973791267) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8265006130714777223212) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1044926383417786406) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726385) (lf 107763145932836) (lf 7315726385) (lf 7315726385))) (node (node (lf 10035244958226898321416) (lf 83572547584016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288702993) (lf 7896161336625625464904) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 140750777180230) (lf 14430150867) (lf 14430150867)) (node (lf 3547567) (lf 135256305746036) (lf 3547567) (lf 3547567))) (node (node (lf 47830836371475) (lf 86871619387416) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107986125593821334) (lf 698140415144149006) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126021967398977690) (lf 8707745983091911983112) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3375425) (lf 8707755023276515573828) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 963849490866397200) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 6715389548831227346974) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 13288824902) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 96766955749396) (lf 7986864231) (lf 7986864231))) (node (node (lf 10537246859) (lf 900827139937992756) (lf 10537246859) (lf 10537246859)) (node (lf 90673421238059478307651620) (lf 100067235512366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936859236700815496) (lf 1130517867491098672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7852679253) (lf 134151559610406) (lf 7852679253) (lf 7852679253))) (node (node (lf 936845489248239752) (lf 6420241635954756255760) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7717953587) (lf 747682759421771784) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 1130538761970434152) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457297) (lf 1071946878650089508) (lf 3457297) (lf 3457297))) (node (node (lf 118208171532423) (lf 7822230218754297856024) (lf 118208171532423) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 1130531059349127182) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 82472767504396) (lf 6510338079) (lf 6510338079)) (node (lf 3293511) (lf 8781713156148537688168) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 548871) (lf 548871)) (node (lf 84122774184073) (lf 6346391615862070296604) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 891797948303196180) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 8707601870102859120652) (lf 942147) (lf 942147))) (node (node (lf 40133315338247) (lf 819744752848519196) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368103) (lf 7822284265248361283614) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 792723704772952100) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 130851950936086) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365067) (lf 12885450816) (lf 87420906365067) (lf 87420906365067)) (node (lf 25841409253391) (lf 8265006135112823734324) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966988999) (lf 138005084799032) (lf 14966988999) (lf 14966988999)) (node (lf 17249001717) (lf 2097208) (lf 17249001717) (lf 17249001717))) (node (node (lf 83418980840614172431630340) (lf 100065222246416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 140754333794312) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 6493929528659879837704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260709) (lf 792724797640802342) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 10478164998020038606860) (lf 94568469331996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 792718756635082774) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 96766553096206) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 963857187447791646) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637129) (lf 8264925065921484406828) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 1130538757407031332) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 9076590800270807924758) (lf 7449960495) (lf 7449960495))) (node (node (lf 6420178585566483398790) (lf 15033172035) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 8265105215404137693238) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750363153) (lf 140754334285892) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283269) (lf 7084252369413516525592) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 1130512367516958732) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 7305658325498614562824) (lf 778333) (lf 778333)) (node (lf 3277107) (lf 1153035865627951152) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074084997) (lf 878287698908119056) (lf 11074084997) (lf 11074084997)) (node (lf 855771350710796430) (lf 8265006121918684200988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 11007123492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 8781388847497343172622) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740152582149) (lf 819750800632234030) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745468587) (lf 7896161321232462676012) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 1130534359494672422) (lf 7047028745) (lf 7047028745)) (node (lf 1657385143260282928) (lf 129753378816036) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 79724190736521) (lf 7084252365015470014480) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526737) (lf 8265105231896812109908) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 1130533262801600592) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 7231871364596804927524) (lf 3260681) (lf 3260681))) (node (node (lf 87421443301523) (lf 7379472332187444281368) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 738675560569667598) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 8707754990291166740488) (lf 6510321693) (lf 6510321693)) (node (lf 3522881) (lf 1153055658179723332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 734173610880778264) (lf 2617434119) (lf 2617434119)) (node (lf 55528894341157) (lf 7895981169550786134046) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 15570526312) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 127553281785876) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940485) (lf 12080144436) (lf 9731940485) (lf 9731940485)) (node (lf 130304007577765) (lf 8265006131814288850990) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486246156182241290) (lf 1130533260654116912) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16443662549) (lf 107763951239216) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422740499) (lf 7379472327789397770256) (lf 3422740499) (lf 3422740499)) (node (lf 16308936883) (lf 137997836550152) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 1099009161364930670) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162391) (lf 7305793448880598712356) (lf 3162391) (lf 3162391))) (node (node (lf 7895918115861830975622) (lf 7896026202248525037592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 1098963530759962638) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 91268860657676) (lf 1827031) (lf 1827031)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 10268885128) (lf 7822131141761518780444) (lf 10268885128) (lf 10268885128)) (node (lf 499765) (lf 1044920335634071572) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 1153011673955860492) (lf 1925349) (lf 1925349))) (node (node (lf 9740205138888510980100) (lf 1008895937198424092) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109418018) (lf 109961766567966) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 882795697320525860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 738672806019235862) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 13423108168) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122169894) (lf 109963242962996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966988943) (lf 936856485035114564) (lf 14966988943) (lf 14966988943)) (node (lf 17181884660) (lf 130855037943876) (lf 17181884660) (lf 17181884660))) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 698140415009931276) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553853078) (lf 90169080578056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211559) (lf 1153030367398641702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 7822203199355556839452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 1130511268676403222) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 114358739402766) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490069641) (lf 783720904101576748) (lf 13490069641) (lf 13490069641)) (node (lf 15637815461) (lf 7822230229749414133804) (lf 15637815461) (lf 15637815461)) (node (lf 7047028807) (lf 1130500274633703462) (lf 7047028807) (lf 7047028807)) (node (lf 131407344877742) (lf 1153030366324899862) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361898509) (lf 6420151563962208682000) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622125) (lf 7896107289032050409536) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712329) (lf 1130531063107223622) (lf 1712329) (lf 1712329)) (node (lf 3227907) (lf 129757942218856) (lf 3227907) (lf 3227907))) (node (node (lf 7822230218758660702340) (lf 8264843990133075312664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 1062934733606715404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 7674638242969750470664) (lf 1810643) (lf 1810643)) (node (lf 3211577) (lf 140750642249784) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221601413) (lf 878297594512916496) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 109961632350236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744817) (lf 11812429872) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 1153035863346249742) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887580933094851559428) (lf 900815587818102830) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 117659287601196) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 140748629696550) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852679219) (lf 17181212708) (lf 7852679219) (lf 7852679219))) (node (node (lf 114910844559503) (lf 6346391609265000529936) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953460909) (lf 698134917183275016) (lf 12953460909) (lf 12953460909)) (node (lf 7852433477) (lf 1130537660848177232) (lf 7852433477) (lf 7852433477)) (node (lf 3195149) (lf 9002758795676143108132) (lf 3195149) (lf 3195149))) (node (node (lf 100615985504407) (lf 6715398552731947221016) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405158271937331224) (lf 792718756098211854) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101305045) (lf 1153051256106614792) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 1153055658313941062) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 819744752580083736) (lf 10134560903) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 7895990176750040891422) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565910847266882) (lf 15973179502) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257863) (lf 6125057704176870785044) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 963870386754863158) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 7896161322331974303790) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611409) (lf 1130538758212337712) (lf 15906611409) (lf 15906611409)) (node (lf 16443416757) (lf 130853695766576) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161191059) (lf 6715398548333900709904) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1130512367248523272) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130538762775740532) (lf 1761367) (lf 1761367)) (node (lf 3440925) (lf 1153029267752779812) (lf 3440925) (lf 3440925))) (node (node (lf 7896026205551422750854) (lf 7822284261949826400280) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 140754333843470) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 108861046964236) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3195253) (lf 1597573) (lf 1597573)) (node (lf 221203) (lf 6420241642551826022428) (lf 221203) (lf 221203)) (node (lf 12953559221) (lf 1130537656821645332) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1153035863212032012) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 774708756708950046) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419399) (lf 8265105202209998159902) (lf 11745419399) (lf 11745419399)) (node (lf 118210990497927) (lf 1044925283906158628) (lf 118210990497927) (lf 118210990497927)) (node (lf 1126030764565946538) (lf 8707601875600417259542) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11745239183) (lf 1008922875703066708) (lf 11745239183) (lf 11745239183)) (node (lf 131404458762415) (lf 8265105214304626065460) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040648847) (lf 1130533261996294212) (lf 16040648847) (lf 16040648847)) (node (lf 2056435) (lf 114362497499206) (lf 2056435) (lf 2056435))) (node (node (lf 99516339658901) (lf 8265096187314162008080) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098977826827436180) (lf 747682759690207244) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510272537) (lf 108860778528776) (lf 6510272537) (lf 6510272537)) (node (lf 3326247) (lf 1107982273275691056) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 7379508363183486566428) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1130531059885998102) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 134149948997646) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 127555161342116) (lf 100067101294636) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729796874309) (lf 891803996086911014) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944145) (lf 1153055655092715542) (lf 7449944145) (lf 7449944145))) (node (node (lf 26939175837705) (lf 7379382255796850196496) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477615) (lf 116561118134336) (lf 4362477615) (lf 4362477615)) (node (lf 15101206673) (lf 1098987171132375110) (lf 15101206673) (lf 15101206673)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 7084261376612771282968) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 1107970729880502284) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 936823494652919816) (lf 2056415) (lf 2056415)) (node (lf 3473723) (lf 140751447654456) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 900809545336029200) (lf 1105927) (lf 1105927)) (node (lf 352291) (lf 8265105201110486532124) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 2056248) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 6051207677487115059220) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 11677491246) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926672416805) (lf 98967723868206) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 1130511270421233712) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880275) (lf 108862791794726) (lf 16577880275) (lf 16577880275))) (node (node (lf 936828446616682632) (lf 7084261372214724771856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446912544912) (lf 1130485978969063432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726246480931749908) (lf 1130533264412213352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211535) (lf 882795691481956388) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 7895990173451506008088) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 1130511268139532302) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 1152999579327774732) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 8781713142954398154832) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 963853888912646168) (lf 11208351879) (lf 11208351879)) (node (lf 15369347237) (lf 7379508364282998194206) (lf 15369347237) (lf 15369347237)) (node (lf 11953940565910645915652) (lf 16509747227) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1153011674492731412) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 900827140743299136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 117659421818926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832672909) (lf 138001863180344) (lf 14832672909) (lf 14832672909)) (node (lf 1684411689229664310) (lf 13153894456) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 15944596496403) (lf 7895990169053459496976) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987412501) (lf 1130531058946473992) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667543) (lf 9076428662987640897544) (lf 7986667543) (lf 7986667543)) (node (lf 3359007) (lf 9076689887159191650340) (lf 3359007) (lf 3359007))) (node (node (lf 1677910037) (lf 7822320290746845429784) (lf 1677910037) (lf 1677910037)) (node (lf 2056371) (lf 1130493676355878932) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 134149814779916) (lf 140752589668572) (lf 140752589668572)) (lf 3408225))))) (node (node (node (node (node (lf 548869) (lf 3195235) (lf 548869) (lf 548869)) (node (lf 1677893641) (lf 8265105198911463276568) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 137998641856532) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 7231862344203410636812) (lf 942183) (lf 942183))) (node (node (lf 7305658333200028598407) (lf 774708756574732316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 8264961087021922041886) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 2097403) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 10066788374) (lf 1908841) (lf 1908841))) (node (node (lf 81604190059559036492267526) (lf 1008911880586788928) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 7379562419573154644020) (lf 26941189316623) (lf 26941189316623)) (node (lf 129756332327052) (lf 138004279394360) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577781943) (lf 15972810808) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 8264952072126085890064) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 1130537656016338952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068487) (lf 6493920521460625080328) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178789) (lf 9003074047650059616292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 1269899) (lf 7822194192156302082076) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 1130493676490096662) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 1153003977508569102) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 900809546275553310) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879637157) (lf 7379481350381815316524) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 1098968479434702884) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 6494001593950499291158) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480967) (lf 14362632278) (lf 10671480967) (lf 10671480967)) (node (lf 7010555477762724118670) (lf 109963377180726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783495310) (lf 1107993270875504708) (lf 130856783495310) (lf 130856783495310)) (node (lf 1711431637323710524) (lf 135253218738246) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99516339626117) (lf 6346382606463792283672) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 882790748511567884) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510157849) (lf 135249057988616) (lf 6510157849) (lf 6510157849)) (node (lf 3359023) (lf 8560226095687728234544) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 684626312694005776) (lf 4630814725) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 7379562406379015110684) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 1130538756467507222) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 7231862345302922264590) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 1008900885470511148) (lf 15944059559947) (lf 15944059559947)) (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 1130531060959739942) (lf 7047094345) (lf 7047094345)) (node (lf 7315529777) (lf 108862657576996) (lf 7315529777) (lf 7315529777))) (node (node (lf 10035389090457605750796) (lf 5829873768000938803216) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 116561655005256) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 140754334302278) (lf 16309199059) (lf 16309199059)) (node (lf 3178761) (lf 17181868148) (lf 3178761) (lf 3178761))) (node (node (lf 47830836371463) (lf 6420241640352802766872) (lf 47830836371463) (lf 47830836371463)) (node (lf 1107989974220062870) (lf 1130485979371716622) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 1153029265873731592) (lf 1810525) (lf 1810525)) (node (lf 3408193) (lf 1153030369411907652) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 1008895936393117712) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 7084324430306089467934) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 16845946950) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 9932570644) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988683) (lf 954862087988478004) (lf 11610988683) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 7379562416274619760686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 1044931880975925296) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679221) (lf 135251071254566) (lf 7852679221) (lf 7852679221))) (node (node (lf 1204243) (lf 6641602564839673528336) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 1130494775062216712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 1130534364192292972) (lf 134704470204565) (lf 134704470204565)) (node (lf 3490067) (lf 1098968476816965668) (lf 3490067) (lf 3490067))) (node (node (lf 118209782210711) (lf 8264952076524132401176) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 1062934733740933134) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 6051207673089068548108) (lf 6376054815) (lf 6376054815)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3260777) (lf 155659) (lf 155659)) (node (lf 84122707067016) (lf 6420178592157042720796) (lf 84122707067016) (lf 84122707067016)) (node (lf 532541) (lf 1130512368053829652) (lf 532541) (lf 532541)) (node (lf 548899) (lf 8781388846397831544844) (lf 548899) (lf 548899))) (node (node (lf 40133852274697) (lf 864780749122306076) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724199943) (lf 7896071241543333707806) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504451858498) (lf 1130500274499485732) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1908965) (lf 135249997512726) (lf 1908965) (lf 1908965))) (node (node (lf 96216999387275) (lf 954873077803057187) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810471) (lf 105565196386356) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040730823) (lf 138005219033144) (lf 16040730823) (lf 16040730823)) (node (lf 16577896681) (lf 108864805060676) (lf 16577896681) (lf 16577896681))) (node (node (lf 86321931657363) (lf 7379562399781945344016) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 698136016963354636) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 7305586267904576503816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3309861) (lf 9076590809066900946982) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 103914386137229) (lf 6641611578635998052380) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 1130500273559961622) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 9529917454) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 1008895937332641822) (lf 13490004101) (lf 13490004101)) (node (lf 15637815463) (lf 95669054717996) (lf 15637815463) (lf 15637815463)) (node (lf 5436416071) (lf 140748495478820) (lf 5436416071) (lf 5436416071)) (node (lf 7449927727) (lf 1153018271696814102) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 117659958689846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 936857584546742342) (lf 5436416017) (lf 5436416017)) (node (lf 3187075) (lf 130855843250256) (lf 3187075) (lf 3187075))) (node (node (lf 6641530511650192507012) (lf 7379400274593406222360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 936833944040112140) (lf 30239992635415) (lf 30239992635415)) (node (lf 761883) (lf 1153012773199069192) (lf 761883) (lf 761883)) (node (lf 3424565) (lf 1153051258790969392) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 774708755769425936) (lf 13221568645) (lf 13221568645)) (node (lf 999886538786652302) (lf 105563585773596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702576) (lf 16845668388) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 1153011674090078222) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 864786796906020910) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 8265096202707324796972) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 1098969578946330662) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657385142991847472) (lf 130852890460196) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114908697059469) (lf 7379400270195359711248) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460911) (lf 117661971955796) (lf 12953460911) (lf 12953460911)) (node (lf 16309182611) (lf 1071971070926241872) (lf 16309182611) (lf 16309182611)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449))) (node (node (lf 100615582834835) (lf 7822194189957278826520) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 1130493675953225742) (lf 35737953558553) (lf 35737953558553)) (node (lf 761941) (lf 1153030365385375752) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 774708756306296856) (lf 4764917767) (lf 4764917767)) (node (lf 10773132750418740527108) (lf 8264916051025648255006) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630403) (lf 16846225512) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 134150351650836) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 864791194952532022) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 105564793733166) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832771269) (lf 1071953478740197424) (lf 14832771269) (lf 14832771269)) (node (lf 16443662517) (lf 108863462883376) (lf 16443662517) (lf 16443662517))) (node (node (lf 82814444134824463330082835) (lf 7822194185559232315408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 882790748243132424) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 1130537662861443182) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 8560172045895129923620) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551489900690) (lf 8264961083723387158552) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056381) (lf 1130537656418992142) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 96766418878476) (lf 14967038111) (lf 14967038111)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 10268868744) (lf 7895918118056491204636) (lf 10268868744) (lf 10268868744)) (node (lf 4094009373) (lf 1130533258775068692) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 1153012773467504652) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143286557491204) (lf 10940022812) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 7896161313535881281566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 1130511269615927332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 7231862349700968775702) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 13422362691) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943850287122169870) (lf 7896161325630509187124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 1130517868833275972) (lf 16040730767) (lf 16040730767)) (node (lf 16510779624) (lf 134153572876356) (lf 16510779624) (lf 16510779624))) (node (node (lf 117108525670547) (lf 7822320286348798918672) (lf 117108525670547) (lf 117108525670547)) (node (lf 846776247694688404) (lf 10403020812) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510272597) (lf 96766150443016) (lf 6510272597) (lf 6510272597)) (node (lf 3227943) (lf 1153035864956862502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873428) (lf 7895990175650529263644) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 1130512368188047382) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 127552879132686) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490135177) (lf 878297596391964716) (lf 13490135177) (lf 13490135177)) (node (lf 15637717129) (lf 7896017206044386557996) (lf 15637717129) (lf 15637717129)) (node (lf 4899528713) (lf 137999849816102) (lf 4899528713) (lf 4899528713)) (node (lf 7449976937) (lf 1153035863883120662) (lf 7449976937) (lf 7449976937))) (node (node (lf 26939175854089) (lf 6641512492847125954576) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365777) (lf 109964048269376) (lf 26941189365777) (lf 26941189365777)) (node (lf 1843409) (lf 1130533262130511942) (lf 1843409) (lf 1843409)) (node (lf 3260675) (lf 135255500439656) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957683957892) (lf 85772107743256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 1130533258238197772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 8560081958509419560968) (lf 2056413) (lf 2056413)) (node (lf 3277113) (lf 1044949469739221048) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074183301) (lf 819744752043212816) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 7896161312436369653788) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 16845766704) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369543845) (lf 1153051256509267982) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652990688889487364) (lf 963865988708352046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 140754334040102) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986896947) (lf 96768163708966) (lf 7986896947) (lf 7986896947))) (node (node (lf 114908697043081) (lf 6420178585559972954128) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686289) (lf 698136016694919176) (lf 11879686289) (lf 11879686289)) (node (lf 5704818709) (lf 1130538760359821392) (lf 5704818709) (lf 5704818709)) (node (lf 3244301) (lf 9076545771971115532324) (lf 3244301) (lf 3244301))) (node (node (lf 118208171548823) (lf 7084333434206809341976) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405158271937314840) (lf 85221681070094) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843421) (lf 1153052355618258952) (lf 1843421) (lf 1843421)) (node (lf 3260741) (lf 8707908152260916215888) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 864780748853870616) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 8264925058224903012382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868501719538221060) (lf 16846274670) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257831) (lf 738671706507608084) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 12215148598) (lf 10537246853) (lf 10537246853)) (node (lf 6936768500368374268044) (lf 8265096203806836424750) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832771213) (lf 140749300785200) (lf 14832771213) (lf 14832771213)) (node (lf 1103514964915290292) (lf 134152230699056) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161207443) (lf 7084333429808762830864) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 936833943771676680) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151175) (lf 140753864188020) (lf 5839151175) (lf 5839151175)) (node (lf 3473693) (lf 8560181053094384680996) (lf 3473693) (lf 3473693))) (node (node (lf 1253401) (lf 7896071238244798824472) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 10403086356) (lf 2056383) (lf 2056383)) (node (lf 141302345474257) (lf 114358605185036) (lf 141302345474257) (lf 141302345474257)) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3228021) (lf 1138823) (lf 1138823)) (node (lf 221195) (lf 6641602571436743295004) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 1130538756333289492) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1153051256375050252) (lf 1892547) (lf 1892547))) (node (node (lf 9731907719) (lf 783715955963707422) (lf 9731907719) (lf 9731907719)) (node (lf 12282290311) (lf 117658348077086) (lf 12282290311) (lf 12282290311)) (node (lf 15503909063) (lf 1062939682415673380) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 8781388851895389683734) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 14228414548) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 117659824472116) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783577286) (lf 1071964473856475204) (lf 130856783577286) (lf 130856783577286)) (node (lf 2056427) (lf 127556637229126) (lf 2056427) (lf 2056427))) (node (node (lf 117108525703317) (lf 116557896908816) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 1130494775330652172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839069209) (lf 114358336749576) (lf 5839069209) (lf 5839069209)) (node (lf 3309867) (lf 140749299974192) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 8264952078723155656732) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 1130533258909286422) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 135249460641806) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 900814494413422636) (lf 9597722763) (lf 9597722763)) (node (lf 127554490237064) (lf 7379562415175108132908) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535120437257) (lf 1130512369261789222) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944113) (lf 91270471270436) (lf 7449944113) (lf 7449944113))) (node (node (lf 44531361882121) (lf 7822104113566684741648) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719377) (lf 8265105220901695832128) (lf 3288719377) (lf 3288719377)) (node (lf 15101206729) (lf 1130537660177088582) (lf 15101206729) (lf 15101206729)) (node (lf 3416479) (lf 17181802604) (lf 3416479) (lf 3416479))) (node (node (lf 47830836387863) (lf 7379409281792660979736) (lf 47830836387863) (lf 47830836387863)) (node (lf 855784546461073558) (lf 1130538755796418572) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826971) (lf 140746615619592) (lf 1826971) (lf 1826971)) (node (lf 3506491) (lf 1062977062656868408) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 900799095143686160) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 117658213859356) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 13153894427) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 6493929535256949604372) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 819754099167117364) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416781) (lf 7379517380278345973806) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 891809493645049904) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 114360350015526) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674638247921714299016) (lf 7379409277394614468624) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 10402988040) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 1071984265065775208) (lf 134704470319301) (lf 134704470319301)) (node (lf 3244303) (lf 891802890870915108) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 8264925054926368129048) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 891797947900542990) (lf 516139) (lf 516139)) (node (lf 1810589) (lf 81373255860236) (lf 1810589) (lf 1810589)) (node (lf 3211591) (lf 1153051260938453072) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (node (lf 12148056197) (lf 7822230222052832739358) (lf 12148056197) (lf 12148056197)) (node (lf 14295834821) (lf 16510050422) (lf 14295834821) (lf 14295834821)) (node (lf 16577781959) (lf 792714902036152340) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 954868679756480547) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 123156980039726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906414733) (lf 108862053597240) (lf 15906414733) (lf 15906414733)) (node (lf 13798700558169410289718) (lf 13288128568) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29139004465171) (lf 95667175669776) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 1130533257969762312) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1152998479547695112) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408159) (lf 1153030367264423972) (lf 3408159) (lf 3408159))) (node (node (lf 31337759301641) (lf 7896107267041817853976) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 1130494775867523092) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 135249326424076) (lf 843877) (lf 843877)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p30435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eae05f812c9f5317b42e24fa79f523eac35b8fa6a11f0f948478832a053088c81485c4a193098c152c6810549431e2d9851ea18b0d5423047c187ca1f3c3e042538886094a861c55913c908e61108238a18310ec35a45eb8bd617ea85fc5470dc12076418881ca17b09941678030a13b019484e50bb87560a6285cc7470e5f1cbc3ee8492a16f008c31650b58cde124e2338492a1670c7435a50b188ce01c424a50af8f1a20864098820a15b0da420250ab84c619f431650a98532429e8028746a14b01cc7414d7d8282050c6be50a3812a1e263c490a190621d2284fd0051015427623384932137025484cc7dd105e1d1a84bc2cd064d4256686837f18391fb641687eca127013c24550918c5a1c7436e85c4a11f21043dc508d881e1c8223cc46508f1422e233848ea11320bc3ee50878b721412842c00901ad41ee12c8272a0f301d405c506b882a1c8236dc71d0db5415e2328635097a11e2829c7570f15413e2f485fa8db71b6c2e2500b86fe18dc02182749dbb18d426086889d170f4c3c9882f0f653a0e16680c1025938de71b8141026638d271bcddb027637da718c1710361203e220900a8e73176c23f85048e67086c21a81bd04851cc6217907a8bef103c2e585e308c717d422787ff10021f2a128c22304a106e610c8559045506ce0d980190371118623183e708c10c663a4808d80261ccc398408b869640da005c06100c6019402f812f011a022c09e8e830bee38cc7448eef1dba0c6439c865b00151ede31b827280170abc78f800b00020a9c76387b71dfd1ce602e82af1e3e098c0058001054a3bfc15383bd1d8e3c9c31b865f0e7117de09f806100be17dc74585111c4517de09f806500be17dc4078e3520ae3cba407c5f700be14442878e3a8bef3a0c09e813f01160234097806300be002c00085f71de238d476f8319055e3cac153865d1e023b243dbc6370e731a24406880f0e661ce43c487b704e60f5416b844706b917de031805f20a617dc83c82af0a2238da2fbce8301160234031805f209e41e432e868708de01743419051077a14445e58bc91c5e38fc71884a30a1a15d42c185f70b89413e8298e8301160234031805f20f20c645e48bcb0d061974343846f00ba38bc71884a30a1a15d42c585830b8a38fc2fbd06b07aa111c38c85f70e5538c6267904f1c61158e1e1859106d215140db455f8abe158c2e2506b8f661edc39787391046203c37f86010d110036006800120d5420e2ed8508a1031bd438b507f88de135433a84a2a0fb0da41e0507b881e113a833d06f0f693c8e417880a9ddb204c3db4e83827a0184031805f00ba0e8c7918eed1c463a0c742831920a13c8e1d1813d027e0234031806500be017400580011e3a38cc7778edd0632098c152865b0cfa19dc1538f231e3e3b1c31b904f0d12419c40687330f1209cc17084f11e413bb609f806300be3bb476f90798a2238aa776c3a3027a04fc02f805d20a23bb477883191c693bb602e83a320a21a0c237813d00c6017c83c8eed099e128c2f685830a222f2c5e484ef0b8941e61d1805d20a2023402f905306360c641578e3b209e38da829c13d027e019402f9052a0ef11b4130805b006141d62a285c4a0e7176c2e25071a0e21a225f4cbeb17d21712838d06f10191f663fc87d8a0df20c43c4506d8aae27f23c8c057072a06d239ec73d0f21030e11380c2a0d718d4344903f08f51fbe40987eea0d309ec018505f8a22143c19647458f0a17d43a288028efb417c3be4eed9c623bb418c8edaa0cf3c3c8288edaa0cb098c152506382e207aa830c427046d417e42087faa0bb06a40cb8030a0b7064c0d18030846f177411b50598bb615aa82bc5170a3a3c72824d0490be9415620f835508b1414e7788e2d0a223bba129c5f1044604ac12950478442411a828c2630d060a923eac7d50eaf209c3ab504f8cba41023b5c8130ed5413641887d2a0971dcc3fe47a3906e1e8a824cffb0ff9411e2ef8421047141163ec87f90f1d410e34884ea8ef3177c3bc5041801a000431a84790d1240fe3e98831101940f634b86a8a0770d3c22c50398f5e20b441c4835859a0ca240bc45310792056062869f20611cfe41a86a30e7e205436847418e82205a810c417204140de20f8458a06b03dc11c503384ca099c2025031859a0bf2817d017089940b63e38773906e1dca225d017089540ae13c842305ed40a60bb825090c311c42e2485d90c22174018428581f20a1417f5027868e113a812c17b0dc615b2811c6a305cd40862e986a30e49407e1b4901d859a108c202501b8432174c115501986860d1c4b650179ff61f1a80ac425033a1142809c27905fd404611c8235084a06d2807c5d30e4540360d28216a017088c0ea8250a013194c24550078f0e401641787928f9b1d143e648058e5e201430847ab90321eaa3d3c8410f4d400e0b88030a003088c1294fff8a8a15b27fec6cd0e4a20547fdc83710693fe610d83470862113c1228ff78f8a3fd6420877c8f0720043c14ff3818a0bf27f8c45907d20f027f7c41d08b13fb621182f88ef3088407d842704711d0e217840d04320cd422780cf0f9608b4229c7430ef1051e10c80cf045a051c3b988370ec508de110819f046d1146110823687b3114c1ec84509fd708642e6840d04553fa610d85e50862090a7f3c0b7042d) (ReplayFast.packedGroup 6 0x408a898c5bb0a41447621f83c0a20b1af4767484180ea3b248828841106244462578ec690830af441b8840a20b0ae487ec4c71d9543ee06e8030a1f3042c87c8296a1db42d43378307206b1f9c3ce829680271dac009502383da07c422085f12001404638984609083131c2578f76906f1a0c25148318cea128a417c66109261f8c84487ef101616ac87485530c5e44fa0dcc5cd0371122e236848a905b01ec87d482b80c643b2414c4b921f9209e1109010828f105c0a348198cc645c2409c66722392026031914a900301c488847ff8832408a3fcc4b522ad1fde02f91588feb0eac41547f380c6447a302c06d0c091fc623691048fd701c4899457f88ce15fa3f4c07122891ede12c87b684570864115423f843608fa122c21b04891f3e2ef903484e30964138427784b209da137c25904dd09d612c8274845b0864116447588ca11d223bc46508ed11f6232847c848f086c12342438436090a120c21b04810a4e12d8292892b119c24a429784b60a5a14ac25b0529125e23384968f0b1f3c3c2477b8f9e1dea3d6c8010f5905be400816e8f8720043ff47518f861d4239dc7f90e751f963fc87e48eb31fe43ac476590321d923d7c82d0f5d1e7e41b879e8e6f20dc39b47bb90821eea3d8c8410f610d9e40983668f7f204c41444ed904e13b23dec8270fd51d5641887548e5b20bc3964611901218422d8c7f70b611eee3f885b08f5b1fd42d8479f8fe616c2276c7e909d90f963df83e48ecf1ef41f247378f760f921b3c7ad06cd0b2e3cf82ca82df1d9c0b740138e6e004a39ac73500251cb639680128e771cec00947d384421f4a2f5c06b226117662ec85eaa24301c489043c788de0f1a897c4b7225d439613090e4a17f1c7485f42738c7a09ca85ac0712169022e21d808a82f308940bc46e18e3a1b82119c221046508d611082348477088411d428b84c20a2a34ec71f0d39128e23784a28aa311c42a8424f8446093a12ac22304a90936111824ca01f106c807514f8cfe453a828c08520a144361fc83f30781123e3308467221a123a881c1cd00611b66260910286031b6438542998cc6096c8b7829885f70bec1f58300a2fb02f4085517b8cbe45bc87f4f238b6614823c9c6610f263c8c874501f887e407a3eec37503691e763e1879c8f27096c23387930fba0a6424a83a30aea07c28bcc0f122ef177c284475f904e1d7c0845175888e0f5a8b9c6612199440e0228edd207e440a8b8c09b22df427c344516d8c6a1984867510388ca18d4881516b84c60afa8b4d02d0891456e233915aa1c31594870447b88ca11ea8b3c25b053144ee12d86632275447612d9131062244728b2c6612171458e0988094854b020413183bd054945863308492a2bf00dc1038096a2bb048c018515b8af61252884c25b22114566331911ea2af18cc8745155a142025a8a9d0a70121454628d85c4a29f11bc041858b094507ee03681faa29b176c2b6448b80b2122c2b285c49057018c415514b87563a2c04d475b905e1d6a3dcc8410f720f928a4c68f0c59447e12d911ea22315ec88851478ea21f0c3f3849188ce1242888c4670cde44448a2c3a92241450e34880b8a23301c488c9120905719b404d86d30dfe20ac3ce45738e120f122b7c56f0b6a15ca89cc0712271446688c879ca283107c17b513f88da122a888d111092944f608590f70fc11f4e2ee823483971f4c418807103951db6417876c8c0b18142ff913b87520a6289cd1172222026a89bc0652237446c04b409b84b6026a89ac61f0c4200c2899c467076215fc8909111a2221f92898c667092544be0329116a25b17fc84e482b8f8620aa403c831100e1842411c82f1045072e3ef90b4800b00140e550bb84b6018c04dc66d2175026604c8001013544ae232803b08f544a6337909ca24f1dcc3bf512585aa1012850d0a10fa5448e01d9092a243096c3378298a153096c0ff83a92152026288fc307052d44763f29111052d446e3a891198f861f9c85a511788ce19ac2bc8494a22b2044344476f9d161dba889d04d0fbd44463fc879a8e5f1cbc3e846238c461ad2887c6310d114436344910ba112202a884c309052d424e232863f0aaa11ea2cac46f09a6424a2c9c5930b761652883c5450b21441636c86530c59440e2ab847aa01311b4804510180c2072c0028096a1ff0ec43b7457f8cd615fc24a50fda1d2019440880970e9f1fe43a743c78cfe01e425143c5878a0fc41e3500b84b2402a3b7c25b0edd43ee0f881ef0032046c05c50f98f2e43de413875ea1eb006400a81eaa1e700540f650ed84b60a5c85380968edf198c036829883f7096c0b481fb07520a640e587990743204c3b741ad84fe06b41cec3a107d20e72412c5ed0932163229fc53f21d91bee30886fb100e20c441241f38416081c73341ef83e600840f750f19e8e3b541c28e729cb743c473382031cb543c610481fd1d0d43be0b881aea1db17542fd50eb90761e9640c87a4a1d3198434450e7858e0c5a872c6570515438e1708ab4a1c315842e250df8cfa437634b86b49ffb14c42e58ffca1b702fc07e50d9824200c286bc6ab0a3d3ff63518ffca1ab10fc1df4fbb8c5600c27dcc17103d9185630986150d693ede7db8fbb0d6e3ee2869c64f207943463318071219f1a24866c72f101509ce12c803f05c209ca865c1710369)) (q (ReplayFast.packedGroup 6 0x198c42147dd808e11ec13a85530fb93816031915e9c0719bc0388309206911de02284769bcf0c9433e90648ebf1d7c8454de180de456a612c43908b527fe3cf87fc93db01ac2f5830b22790b5616a862c928316ec29248478cba1b62409c5bf0a41059e0b3881305623b2a409cec90d92059c1568ec08fc31bd42b447d58c7602f402082df01ae1f5423c47d78ad206d23cec5df222111de2ab84768ebf1fbc3f145ab87d608e223ac06d22750bbe3dd877082e718d48bd41678f3a1a4415e879d094a059c0b98f511ec220047bb8f511ec20ea405b84a509a63dbc10182ef0bfe19b47c18f850e1a3e042aa85ab0fae11d22d5ceed0fde0f542d584470e5f17cc39542ef9ec23d441d48e4b00ce459c3ca904d1f0a1d7c177872f1f051d7e0dd83c50e5f1c347c0863f0603155423a417382ce1e7425281731c863914036866322760ea43cd87e50532129431a8e4709a6456c724417382ce1e7476481731d7d0bbe10183ad0e5d05ce17783011eba18d46498c910cc6019c05b80b5015e1294344829922f6203440583a31ed2413480290891c4a0a5c85a8e0506223d7c7b287e10cfe14640b943018cc6019c05b84a522760ea4802880b0376080c76e8301078a3dcc397c57d13d90c0634486330c6a1cbc7b842ef816e02d425284d305de3d7c3f590b51ed2422440587f91ece1c347b542ef8cc6019c0dd913b07521e6c3f290b5232e080c4098e09026a3dfc49c870d0789059e0b38e288463422485a41678f3a3b240b38e931d2a08c42528e99216a4224405911923123a6c3fc8ea10e1a3a92118ce9b1d26198c0348c25184e02dc05a80af094a134c7518e970cfe408c36c8edd07463974406904d2346389428c8de702e705cc17782310b890bbe36e870a846308c42ed81b082e7009c0ba81730b8a08c407e85db05de06cc180839882cf1e7405b84a50ebe059c4a088471e9e3d34035916c908f469403489ff108e459a4ffc79b200a1f9440590b51eda210e31a868882cf1d7c0b3879d016e129442189419eee3d4488c88478746452a421cec9108613fc3618f62908712944218f4f00d6198424990891016443c27f8f5290874694421481389fe204a421c4a509fe204c1d5884310161a2488786331f123e1c3868f8a90873b2484490b50d863de2409c0690532459c318879b1ef21f9485a475f8f3a029405b84a509a61d7a3f0cf610cc639da3afcecb1d7e198c0348ec520461b641d181f102e23982397c70d1ee9059e3ce80a5016e129476489ff1026210c0b387e10ebe3d3c3978f4c8ebf096c87b875f08ca3db23f0ce091c06381c85a86352112202c874475f817a01a48d290f71eda010474f4167894a02dc40980a5016a02bc0b382090ebe38247018de102e239ec88c475f826a02f44238f4f1cea01ac33084931f721f8411e875e908f43dc76348439ebe3d2c87b8e0490273ddc7a890f71c15059e0b38e091c0601ac89c8661216a204c88c8e132112383c1d18679101607c43fc910f005a384470686970fe1059e09a88471282210c73c8069234a43dc0b3817103e20e8c14c91670c661e647bd8eed0ace1f741e94e799e9e01ac2bc866109263d5c8448f5910161c343fc8f5482cf02f403491a521ee39e401e90fd07460eac0f88f7d02ce1cec40886890c663dfc3868f7aa1fb00f48d28069017a04d48b38795011a059c0f6823d230143de03480bd026a42d488c87e1074643dc0f7823d021127fe3ce80a5016e02d476484d313fd408e31a82989d3f38943e890050e5a459c0b38e7b874607c24ffc9ff226639841048ec293ff460c8118843108e059c0b881771d8a27fc73a8de11cf601a405e8041230927fe762855720b224fa3cec79d056227fc3ce4e9d833205e2726c6330d1138960209056908318fc23d479d8f3a43f48c98840905f1b24764479d8f3a392c41790fd1d9238947218e4d23411e7688290fd105e3b243ce919f1d8d1e7674c8e9b1d263a540358813216a44643378e9f0fce462433c879d052e0c0c36190dd1d39393603c91571c9946668cc810aa34b198c3378f76a1f30c1c87c51a39d361af474f51a19c92200472249ff9d920ab44ff519f9d86200475f511188421142726c6bd1c9939de7ae8e770db23d8287ecec922223b2403c883121f946762ef8234a30b461482b519b8bfe11e28ccd0f70e691cbe330806b00821cbc82b510580f2455c8824ea39d363a5474b8ea31d2618d40348818a20b441476451979d323ddc7af8f4f1ef6019c1d48633053146562b39008a32701e441851919932326c2e2518f8ace1c5a8c6c5f1049d462e74a83b11ed146261d483ab1d45461e39d879aa30b1cb43e851839c5204d46f5482f80ea20bc00c80ab20454606034810921ee1e5c8b391210cc63dda8bfcff5048545660349158a2e3198c14b51578cf6128a8a5c1ef0be214828a2c5f10a4920be4178ec290830ae41589144905f01d4420882f05720ac441891459c523b1c75f8ec121db01ac8765035a06a42d24ffcecb0d923b02417c84100ea3b248a2882f1c523b2c8118ec700d619840b884931cc24224104880b13fe1fe42bc8ed11da61c3476a482fa28a07dc10680b11c523b2c7638e6100d6198436c84931d8a4224417880b0ff23b547688531133215e43868ed2a28b01d4251867b220b4414765513382e2) (ReplayFast.packedGroup 6 0x493628786c51a65491e2628478a48b132c28e8d32a4871e3c3a7800a97af490c5f388b70c7a3d443c7874f0f161d5c09e82df0066035c00480bd232a024425b820b19fe14745eb5243844a16e411392452486022415d50a188f2428404a5245a48a2f9c09e82df116e00cc1559251179a02f4923924ca4a3145c3638ec8a49b00cc10591a4a48f1d243aa80d6994f32bc3898ca6a48b0aac6484d4f8a22353a91dc205192133ae03187bc993f089c111924697cf1aec63a48b78b72089c1129243116d2ed664f923b176922de6758be707da0ffc17e822507ea16e411385090a1611b40188263065233bc88488b7193e494c5da4c9f85b60b7c64f5109a2120c2c1838ccaa21316fc2dc85c317a20c245f44cef844e088c8844ceb97ce0fb41ff82fd044a0fd42dc8227044633ac5d08cef191a0b84284850b08da00c41318329196622dc1888bd5221314e40964be787da0ffc17e82250b72089c5f38ceb1742491464682e10a12142c236803104c632cc884827319be1e1c3378071200a0a5c111889d0a2e14e45ea8103109d491611285b9044e490a5f3c2250b72089c5f39243a0ee142a5f3c3f507da0ffc17e9245249a0c9c5f382250b72089c92992512485494e5ce8b8f17360c1c16e88b6a4a30fd41f683ff05fa4914926832717ce493c16f88b7067e14e4427524f8b721422926c5b90a2e1422925c6c7175d49268538094a48310c42264be787da0ffc17e8225044e49040188bb504c2327c16d85b90a1214e428b884f02662f9a884c5b9221149062dc9240a48f054c0965245844a16e41138263248700c4920c46d0a1548fe330909ca47b2ee435f8ba0916f089411388b7116a00c291dc2dd173548e604b91a500ca2e3c2888baaa46f17bc38481e70b2148d638f85c4a46709941318326a463177405f85c507de08e2917c5cd207148b60ef81e5006148ae1ca9210a4530b4c1965227888217bc0f38250a44b178c5a0522388820754126424f8bde075c12752218bde075c128521f8882078c126504b8b9a486482585f4a43b03dc11d521b8bda149a90cc417019e08b290bc5e5152148561a88162a427128401851c587d60f9c14e91c4a4231954145432f8bda1284293432b865e0fcc195520f8bda07442c8520d833e1f4a8fbc42523ed482e3518720a4130a6c1e2520783b20852902c0f10469053e1a8814f0659480e21d8328a4031e9c189503b887640ea8ffc4a10a4147f629b85faa3f70d841d951f988760d4c22c51f7833a08ca8ddc17b237547ae21d91ea8c47187431151f5858e444a8f9c7b90f420b928f8c421236547be14d8328a3db03c4823445f869e117a8f5c3531fdd47a6163833905cd479e1b091e58dd20e228f1c73b0c21478621c8458a3bf047419340eb882a1ba439140df81d6037c01851dd8222030a8edc35704f20aea8ecc0b1042d475e058900ca3ab0da41cd51d38a0a4746327913ea39f06dc10b51cda02e1c928e5c0f302c947260d2856c871310541c48722a38f15240bc51c5822a0c9a8e1c0a10429470620d85d30d3e1c928dfc279073146f62a2858ea3771b8c1cd51b9834a0e6a8dbc0a1058546d60419062a36710e422e5039830608aa1c4d039071146c61fc82f8a35f15142b451ad88b20fcc17c4ea9835611426d6c35b08c1363e14d83269b173aa46c7807100de362a6c7cea91b5a01b46c74ea980c2018c0328ea8a133018c25b866f012e426424a51ab8c863d428d4c20d1f71464e26c9192a34f3d941c08f56a34b017c09b8090a34708147a78789013146860238f65208a424a245c6490915400e03d9002a33f050c04c51978cde0a5a8cacf51027a428a8c2c5ff052d460e3a780989bcf01f46f35181884e06da3b3c63700721d243a3906f200a1edc13a917108220b1c3b3517b807204f48518f84a2c7082c005c097001602623b3c66300c645c48b3836108660c5c3d58766a2bf00ec1059155a2aa424a420c55b1081456e097909ca29700ec414513d8cc61a2289dc6631db944ce05e8293222b041c0e1808ca2271ee43d082e6a213143c2844e61806e130c73051058f7220cc39050fd898a210a87bc37f04dd3de632b8f78a19f19041c2809120cf1e2413a47dd8c861f727c5c5ef20013e263a68eed07a53e1e3a780909f0b18dc7a84f8388723fba7c0c03521393df601d80969ef700d402f91629ef3016c89f4f77a07e11e27b9c74f222907e60fc80968a2b14542e24f718c8639827b7c05923293db63208f508f7b19a4884474b8f7a1d2a7b4c2db01ad3d961c08f649ecf20fc3934f658c8209d27b1c64308f13d863338035027e42727afc36907853d7613a8f57a0ce0f4a7aac669052d1d4e396875301ad3d4e249911308f13a8e0348ea29ea300fc16d907a9e9f01147a6c37f04e93d2e03683a922cd3a8e05e813321f13a8603886630c6a12ac8674e79808e12ac73c82749c27384c4064e9f86d210fc1e14e9b8b66164274cc0f30a0d3a5e0e881789d2b10ec7f74e7ba23e427c76e4e79a0de20348744e778a8a3ea273ac0470c8639841bf87db0e7a09d2730c55708f539761bf900b20ce0f5a725c999127a06fc4af4e49883e11641f982fc9c8f1d5c39a4e458cc6390e805863720e138962f685249c2741bc13a4e118be20942707c3a9204538360ce8e0b884a38262ef84509c0f))) (q (q (ReplayFast.packedGroup 6 0x120c2438a25159232646068185031602643c4826e993300d4032896e982b31542ad800910a22d9406983ff07da16fc2dc85c319320bdc8c886451ec2305264cc03518aa156c928800910a22d94112822720ee326468882ab197a33fc03180950e921d1c826900508f2026c31f8d409933156c01a8c5524a2019484d80650ab6089c1129077006a3154928800910a22d9404a8749209a0aac85a8493233632e25bdcc5505b60b5c2ad80d3001221445b2864516f63d845c08c15a07a328a5c0c2250b72089c92c4b7b85b608942dc822724b232625b2cbb116f635246999251044a16e41138b6524b232725b2c065096600d44b7d12d232921462ad800918aa2e046a488510d82357a428c55b0b7214140048b811762089c112846f16ca098c018855b18aa0ffc1f6907705ee327412c82db00b230545bd9251176200cc11084870a3a057c5f1896f1292214402f80bd0c7606047234b8196ca034c1ff83ed0c8a2e0434b82ab05ee1aa2677c4c3099234525c0c55b0b722e042824cab841633ea5c8c70907852e06113822508de2d9413180310ab631541ff83ed0b7e0fec83b84d100b20bdc2928b8124a232ac1cb8cef229e084c5c88d3d05b63b243608ca299df0fb41fd8397106e16fc2e1859119de41441d181db172234f416d923917f632443a6923b1dda276419a83d49a7b08845128ab3139a060c1058c0497230fb41fd839717362e445d182051a4f0dfc4f14cef823a266a655cc550ab62d941f683ff044e089483b82f71702494465584c9175d32ae2df84d10a4a20dc113822508de098c018805920ee00cc1f683fb09923b2460882db040e32ac1cb8d0306fe259c4e4811d03b64142655c2070b7e170c61c859100c2433c3878d5297032ddc3608b8097db025485387bc970b018c8a987bc96cb156c2dc8b650a092dbe8d590451ec52d96113822520ee0aea2adc00918da2d941ff925507da156c17b8b6f16d52dce5ce8ccb197a27b45e84b6f84c20894113846f20d12d961f683ff0ab60bdc92a83f505560ca467747d9806a00ec5d3455b81a63154278855b22f6495406984f10ab614d462a83ff07ea2d94194832d055649945b78c850e221f625b2cb6516df0fb41fa845896d716fc2934b6599de31540ad897792ee0cf419c896a92ef25941a18976954f2a9c1a18ae696b734f46b685eb17d92d5e333909c96ab2e8c67f8cfb19220194321919495b32ef469391ab19551f6628892670fb2406455f8345131d1f660978c7f24be3192349c06921f1156e62a925501a619145aa86a90d26089c11286270c4a00c42ad871317151b9682980d68ab72dbc5c083ff07ea156c3728b57065a0c2c56c46e58a222dcc33382ab170a18fc020846516c209647a887870f1e20143ec86e508f92b665c283ed07f60aac5b08b6b07320b6c1c08aa28ab72dbc5c2863f17020ffc1f683f50b720fec2e18b6506520c246778b5700d22b6402b8b5b0ae20e6c2ad8b6a95b32d945b08f51200e1ef22adc55b07062b6292ac0d30d2e49545f39262a4cf12dc2618d10a4cb00e401a8b9aa4c70024636522b80ae48aa92ac00924aa31b292fc065213644ba92ac67101a61a5c1f683ff05ee0aac1ff83f50d6a145c193400981a6002492f925509e22e562879263098a12e45ca526396e612ac5b75261a4c213142658d14a4c32ddc25e8b6ea4bf315492ec6bf18e9496e3648baea4ab16e4113822524aa496683b8504a4ab1a1c1615251828604f45d7517b827a2e5a8b1c6bf18a93e162df851e93db02f409989ec80133154112822722c600245aa8b6f20ee2d847c286bf20de2e044068227044a41dc5b0863721d24942004c00918c12e562878d108013315406982250442089c83b8009173618dc01c9255101a2044837874f04ea45ec1ba81f70402081c5ca8b9124af01648775255844e089483b8b9b0c6e1afc87486c917722eac2878bae80130024113822520ee1b242788ec8a47300d4005820b192145ee91c9254801304f401a82db1f0a45ec3c580090eae035a92ac0990016050c5d75163a2c63152929c0650929458e62d8635044a08848b186890db22034408904d20de1d3c9298b5516b601048d5847b21262d842a98b8500ae493e1ca81b6a2c71974330924f0e92458c929925196e61b24928524fa09a493a929c03b04160264005814324722eba8b1cb81177200ec8b1524f8cc2197431a86c9249e2e045b992518a1e2dda927c03b08f1351634b90aa9a8335046a2870d1a79493613082630579492e29d8164a48718d431b8cdb00b632327ddc65f0d1118a611282270c523eea89ac0651cc3082c04b4be78c8a1aa25ebc3810756237a5dac225044e44d245bc78901211f56921827281a731540698c708c7702f409980d681a722dc0698b5f0b72013c285417d98ca12ac63640d397ce034c0be8bab0a1e492a0bec0d317ce22dc0be8b8f096e00cc09b8065012a1d24826906f0c762e6c31e87d48c770894113907700ae2e9c5c8863b1cc105f6019817d0d8a2ec428b8baf0966019404a909d0e9217fc337906f173a0aac3eacbb520f62e6a0bec1430a2e2eba069cbe7116e2f5c927924d01a61b1428b8be281a70194233813d05be00cc05e86c50faa346402d8059193a305412c82730f0e1e2c3c7872d0eae1d3c069817d01211f5609e84ad0fa9) (ReplayFast.packedGroup 6 0x302401983ff07ea33bc288905f19f62f6c828837f234a0e8c7c44087811231c4043873d09fe34f45c084c524c22e543fb4b818e7a021c63884ff1a3212fc27c8d488f6f098402980308e7b31b40438c710f6e1cf401d8b8e8fef1afc68f473d97621edc39e8b810a1e33040318bed0a1e14745f0813724921fda5c0cbb10f6e1cf40438b8119c62eae27c8c7097032f7c8848bab00be2e04600c13701292e063a3900522e22e025efc0ff17571afc5d54bb18f6e1cf45ef8c55180204dc5d84c018a3a143c6718be3826e2f825efc0870e7a11bc42e80510f6e2f7c6008c110d7e143c60c4bdf810e1edc6388be30e9241345ef4bed8a1e338a5f1c20701312ec68b18bab8b7e16e42e18d4f17d11ede3648c548e7b021c6388bab0f6e1cf4424c03b09fe318239ecc710442089c42486c9176204bc27c80fd17be0b5c17a87db0e7a3b225d8c6c9247e2ec25efc9ed171d2ec663884f91a5d2126638801501da212482689ed0d922e3a424c8490fbe45846324849844e088c032806300be32f45ef832502591ede6388cdf00ca1edc42480950e92413427c84ff19c6415c66d47b780ca31c4424812f18e208841138bb109f203f427f8ce305ae0bd466d9057191a1f6c39ec73d0f6d2ec602a8cdb248619847a94bab810e2e8663885bf09f2147a5c7c4f909fe3452424c03b09fe336a043c009010e01f44248b8f170232ca5c7c009010e01f44248c71187235b45c78ba1006a48f25d0c6630012017402080950e8e40148b88ba10612427466f4ba18cc6010484e8d38971f002402e804119ce2ec46628d5f006a2fb2424c0870a2e0024043807d187201044248b8f1a662ec4662803522512e3e61c8087109201045c78661213a00d492d8ba0971f30e466f86c91a5d21264248d49097234ba043cc39001201740208c71010e34cc66f8bdf175602f46a98f7b0e8e40143ad9159197a042c181830b21be34e2043c00900ba010404384b90cc23e0433084b9171e42e467f49ed8c6a11e2043c00900ba01046388ce717622f8c01a8d41012a1d1c80280871876020466287f38cde1fca043cc7119ce2f8c5d880091a8227b46af8041187202240dd80870cfa391c18190dc9c8f31c46a0805d006a02543a3875b22f90a7614e83269adb35b425c8d419a8212cc6a44d6d9a66354e26584c51a5e13c46884d41897212b42788d188bd72f342f58ca29a7b339c2628cda97ab19a43de829706222f5261cc009010a0224160410797c230e45d78cc119fe00d405e8307020d33fe7bd8b96993f1a5c33d86b4993341243924c4d99820c1c5f04b738a6a14825b7cb73196527962ac838313c92a9e0ed821092df05340a8800891fb186c35448e58ace493a083c1070e8d230618381ff075246948538292916f401c83d4879895a124a0e5c1cb1ec52176112822704c60214018485b8c86011c396d0a320f5070e0ff8098820f096c3ad9005052e0a4c083860903861cb2424c4b3248918a62e9841b0e4905f67fb844c8027004c0c640d3896e2002057c2010af64262020c00918aa2e5c099813d179201cc5af4009815e00244b7804109c231545cb8c990266145c5e440af8012010405a80af18aa0ffc11283ed044e034c018826105ee22dc42740d392de002402084d701a613c405b80b509c2129462a8849172e31846368c650c6a2dbc1f683f50552314422c8c5b00e2216c1e782988083034c004896f09e20ffc1f683f500820bdc13e827b04f21a9413082b7176a18a4316846f02fa116460a8225044e217447288fd18b602c41e8887882fb034c004896f09e20fb41ff804105ee09ec5da827d04c218a4352862d08de0adc62a83f508b230541a388fc8083034c004896f09e2315411283f5044e01041308651009a0aa415b828b006211bc0be8fef182a23f41a088c082fb11bc2788225044e05f460a885c82fb0ffc1fa815317920c9c7f78c1518a20c1c553404181a625bc2788c6118aa00244b780d309e22e5c5b783ff07ea010462682db23561e2c3ab863b02f92dbe6268c610653011c5b7417d9792327c28b851106520ac40be4c99a4ba31b260ac17d18c13036018846f0a412e460ed8b90916f22dc5cb4b81998a1afc6654b7797c60c1c6624b6599120c1c5e6496f87fe0fb45c082f701a625bc5b0c6190c4e1aa24b7c0090b721414112822708da013c01848b785b63132428c3ff07ea089c111812d0a3a0ca22adc48d1f0909be45b90f68013156c1378b7710a234bc0328b6118aa49445d7800916ca16fc28f8c0d22523304155896f1d9130362ad885104de34bc5bb8c5500122d9406983ff044a0fb411384ad1592345483b82f6973744a465c4b61844a089c93290770fb109be2ad82250b72089c1378b9b24b22d825d3c11d02bd2e6e428855b0b7e147c1f683ff04d20bdc62a80d30012156c4288b651593191481e426f81a63154004855b10a22d9432283ff044a0fb4113826f096612fc688907705ee2b2481e8d38959316fc86b426f98aa156c928800910a22d941378bab00ca08941138ac9173641dc3ec8ba716f702543a4904d225a11e2564c0d30c8a31541ff83ed04d20bdc360903d177109be2ad85b90a0a2dec60a846d07da0ffc13482f718aa156c9288225044e09bc0188165109d09be1f683ff04d20bdc62a80350ab64944428822100b2)) (q (ReplayFast.packedGroup 6 0x214418188490fb2216a23cc29d00122d6c6388ad9020e129427f873d044e088407e82d709f20ffc11283f5064e11e426a8b6510a6215401844d5820e12946388b5b053a002427c8ad909fe089c11080fd05ae1cf446a87d909b2234468c447989aa1f6423c429d814a041e63883ff0b7e0fd42e18b6b0012010403c807700e601d4193858f020e0a744bc8ce719be30b42f5857b133125e65b5800900820fd403b83ff00e60c9c14e810700f216fc2e180750b1e31c41118b770bd625e40508e4a92f330a41838bc48bd7305427884c70bd50a7603c85bf0b8601d42c7897912fa02842cf8934820f2dac004807918e20a7403c810696d72d6c63885bf0b8613e456c84ff16de2ed403c807700e601d42c7816711aa30543388b6a91ab089c11080fd05ae31c456c873d0fb223525b7cc7116b613fc56c84f916de20bc237885d057920be6388227044203f416b8ad9182a1cf44178c9d1a321f6632187d896df2d6c6388227044203f435284f916de2dec14e8f8496f731c45ad84f915b213fc113822101fa1a945b782b1044a0fb42df83f50b720fec2e182230172321438987110ad20e642c683c1036e07d41084b6f85620ffc2df83f500f2214419386b50a492d6e00a804900112b66110822705ea03f246acd11197243b45ed482f8442089c07e82d711a218d43ec882e91a31b2468a485b9a221fdc65c48498b7e16e42e1919119121fde0388bb08fb3011c5fd473d991a336c0238c048bd73134671455b8a5631a226acd1502762f6a23ccec902762f320e5c0470c8641ea083c5bf00e6149a043cc71020e072c04384790ab616fc26a807d0a4d156e14e84d5801213fc27c87f688f331c404381cb011211e414e8ac91702002223cc1cb1f0a31c408381cb09e2499a0e5c73d010e31c41ff85bf07ea11bc42e81cb001201fc19388490a4a11bc39e885d18e2041c2788479098632e223cc08718aa041c237873d10ba072c020800900fe31c41fa83ff064e2124278855b0986347c6558b84839711bc39e885d0112089411381cb00fe00c413082ba839731c4237873d10ba021c33a83ff07ea0c9c86e85bf17561492083cc550e7a31c404383ff044a0fd411381070ab6072c237885d09aa1444193850f2212234c018805d010613e41fa83ff064e442446888d507f6010404a87490e8e40143ad847917aa2e745e88c2915b20efc56f44798b7e16e42e18bb919962fa48998c40820f041c0e5c1cb18c9041e0838c550e7a31c4237885d09fe216c23c8851025e2d6c630846f10ba089c112803104c21f6401d80950e8e40143de851d0bd52d6e0318c5088f311bc39e885d08f2018c02f8bd088f30fd4237873d10ba0ffc1938c5516de089c112885b0062041c0438c7109fe11e45ed8cb9060e1a44469447984c231c427f846f0e7a217462a803b012a1d243a3904d200a1f647b1847916ca461242dc107010e31c427f846f0e7a217462a83ff07ea0174041807f16de0c9c424910916b600ec04a87490e8e4134802847910b617fc389829719a92d6e6198cb91a3e33ec33490a890b700ec23c85ff0c7e0a5c66748498cea43722f5cca30bd6347a3eccc89197217ae01c8b94820f1cf462a81cb001201042f5805d004a34bc42e808300fe041a2f5c009004a010462a873d18e2021c04483ff07ea1f642f5867510ba01fc193815f12f2437488445eb8012072c62a808718e20a742f547d9a10e00240e58c55010e31c426885eb0ce22fda2f5c6c11a71072e62a808718e2123403281cb006a156c2f5800900822ebc5d1820b01321d1c8449117177a19cc3608bf7177117ae63888490395156e27884f90fb1072e63885eb09f2156c2f5848d18aa31c404386450b7e1a5c35484f909fe0b5c17a80f316b614845bd885b028633040e58b8e90b7019442d8b9a96f7089c111832500fa04b25b7c14317c52d6e0328ec9192a050c5bd4b55804a42da56cc0bd222917ae004848d010e31c414e855b18e2021c2468009053a019402080950e8e401462a84f117422dbc03280950e8e422415585eb0e9241bc2468b551eca2d6c387925f15b12dbe2468b6f2212465a5d0c065008202543a39005001201f463a87bd18a10a761ff83f50d2e19c435a8ba10a2e0a725d0c5bf17421ad2602cc710442089c07e82d705ea32343218bfb88f2411483d4bf78b7e43745d0c1290a412e0617a82ba8e7b315400a80090e7a2e846388087002a2e040044bb18cde40d23fbc7f7095a12fc69747f79a2212cc68a473d81121cf414687f6972b2e5404a4b818c8a1a5c07c86a88e7b021c00a800900a6014402a83ff07da16fc1fa85b907f6170c39e8c511702135483f905f20a21c241cb85910ad6076c5fb8bb1192a33ec6558d2697ef0054004805117ed2ec6103906c97031cf400a800900a6014402a8bb102862e025d8c087002a0024029873d00aa00cc5d8820701321d24826906f17f633ec7b88c9097f70054004805500a600cc5fd8c951082329a5fdcbe11eca348c3898d2a97db190c8d14be18c863d3a5efcbdf126e06144a54bdf8316061c4984bb1802a002439e8051180a0054004805300a22fec02a8c090066082c04c8b958e9241347b14b819a2a30447648e751a051fde00a800900a60aea39ec4c3002a00240288055181232e410380150012014c02a8c9500a2) (ReplayFast.packedGroup 6 0x3d0a86fc41b21bd46ee2978763029146c61438b6aa35710f422c4cfb888e33ea8d4c5590e45468e3958f0c99f71de467d519b81f60bda8cbc70903ce0f0a69ec5dd1a7945de07d917699f70d1c67d516386d2436480f871d22c5404e85786ea99f7404c3958cfaa30b0d24775517d8f8e1cc28bdca0b1956023c5a55171881e1c8a8b6c331054e0cb28b1c369203e10fc38f82a2a2bb075c10851538bda20da89ac6f5034a0e7265cc42319720e5a899c1cd20e944b624c84e4a247033c6f750f984fe0e5a356c26907310b2616486ad062d435e0d083969cf3040c73c50a980e601ec1074a5d9c1a435c1b490f9068e42a4207829b17722dec0dd81db224610c422787c50f8e3fd43b982430bce2972891ca6f1982286286bd0f9068e103c56b9123085a113c3e3877321ad448e6608a42a23f126429151158b6a142a84dc7730682442252ed09b14b944263e3844ea207099c73d50f9868e1cac67d90a8a1ef075c12a4ad9818a2b62872c81716c942a6097872b068e42a46a450df9ff61dcc80d900f02f63d4e3718f52a153108c854834720272bfc39887c71ff61dcc211840f14c2174c5e28b650e4a0fe4062869f202543762e39014a1b71c7c1688404a1b3108c14386f3073139e610d8ff50f4e39e43dc50d795ae332c53050cf83a6440a85ccaad198228e285bc6a3058e0b92854c19d214703ec119509b99962b4a83ac12721b141b67fb8242a0d7174c3925057886e0912829cffb0e4904a6094915ca03b08941b5901c824b174c20d90230455047e092811e9f7b3e5c75b83a91f7940e60d3921ca06b040c21b8d22a047205c8075019832a069c0185007a05a113a7c4cff7089d3e167fb82449f0302dc0dd82129ef710bc2188a769ee31a5c17c468d854a0852240c6f30d1a12027b1c0c516c93d86348871689030a1c35384809ea709e41ce4a079e863ce435b8f3e9387281c0e489c29e9f0fe41f58398823f047c0184b2d93de2cb40df8a869d530db43704e7b86d600c26a0c5db1a8139e618983af047d39860ca803085ab40cc16a84049c970cec1a08aac9c8f014c86d4d8f885e363a71bd02d07b1381671b8def1de204d47164d8f885a2b8a6b6c13f1bdd0e7e65c839e9abf101481982d10c59354e0be87329a9f177c79984f904711b7636e862c9a930d7477d4d4188fe140a69ec1ab047534e619d873097a317745e84d3385a21a72697c6e3198934ae216902e9a4f1f342264d238bce091268fc431048934660628d158a6a1ce2688c5350a11340e21380fb05f933fe08181bd047d33ee1a48efa995732ac5904cef99822982673c1bb04212fde2128bf699c707242f3824299bf108c0d580fb0475336e0d58cc4999f15cc5a94ccb8ba6486232cc36905360f02240c4810cb1331623f856e99572d0c39583471955330681085d3102e4862151c62d0e0e0a8c1e04cbd8d463cfa65cc3f905fd32ae6558cb38d221c6a655cb43081e1bd46558b51107e1f34398844f15fe10c42168aa1166232cc0f381d516a616645054cb386d22ee2655c6e30dea32ac39147078e061c1c3164cab8b9e2d42653c42508a1328e13c82c2993b12642c94c958086433a648c6631cf5323625588509183018c4604c89844248c263ac0631cc131b625b91348fab00fc3ea4c698c8639e2626c4c120453106255916c979b1bd45e647b790ba1eda61dc6331f75136632084d890f3019443c4c398a9a483a619c4132071002e01a800a985b108c8df4c29899a381260cc04321ed0876034911e82df08740b7436784be0d9a165c25d059513b623484ec976b17a45da4ba38bd22e8a5b2c41b16c92d6e2eb8b5a982b011c7b14c118cf24372606c071232d30261a891c481d7173c0754c058986448a420c04510812fee03a91a897ef1774754457f80de15fa5f4c44b20d51f3e11087ce97c7108411b42558be20952468c65111a12176237885c906f021441b4bdb80b643925eac43d24412f462288239017e41725e6c36903560e6a5e2c41b0ba61dcc7fd822b2376403a5dec5cf030a106c1154bb9853643525dac5370a492ec6205834108910956221812b04a92ebe07791f6975703c49064ba38bae14dc2fc4ba1884a08da009c0bd007a004a5cec5e7037e090a0a3c345028d2e6e07f8244972b17c45c7c11b20012e1621f8d8e97031bd48e44b7b83aa11041df4b7787f20fa413c82f896d7108c5b54b6f884609e45b5d1b1237d2d962e9822c96b714dc2844ad9845a1dec41f8724933301f4864496f92de14924bec05921c247424bcc5df047125be7d5807f0a3d23561d2831291a3014c17a828a90b71714277852490ab13ec2e24851807618d441486610c6a43a401d880d10164134844847b0b32494a424c0390c6e20a23eed04d20de1f72417d1930bda19242ca85db20e91ede32484d1010a44fc418873d8bb639da2f5c07502e208340f845bf844a089c3db44d9870a09d226ac47f09d50a761d48298820f01ec0fa4087810e2d7c083829d08f301cc4b7429d98e2041c14e809f001213e427f8c690976318214ec10716b631c411285bf044e027c00484f9016a303462a8bc907ea098c91988d3060e3142083cb5b18e20894113829d001213e427f810704c600c423782b1105d041e5ad822704420a7400480fd05ae31c427f8ad9020e129411184791f56)))) (q (q (q (ReplayFast.packedGroup 6 0xdec17252a38d4610647fd927f0b5e1c9294cd03d0d2e4a92889d269222549fe16384190f461cdc1bb90b6a4b70f4471b8c3288b709ec22d521385362dea8d1cec3203749fc80d4ccf830606bc73246ad8052008c09643e387c60d7c3568312953b1a7c17d445b81f20bda020ca9d0082116c530825315422d0c22e8b21199e2cc41e591a2999f2d0c218834908ba2c84166829b170a03fc8d192830efe091411f85e70376333a8a1c371078138762d9852499ff153c37044d589aa05040a18d7e8f07450c15d44d59c3a04f46e943898dd2173c0c3838888b701040458a9c870f0f341c3412b86920b340958b8485131a4426a4041851201045308aff1542117459084470e564ab469c8c87190a2d443e28ff5242501061448a9d1686298457f8aa102060d5420f925b08ba2c84209928d166233fc2e88b6520362d44062817b0bb601043c19035048a08fc5a985e103763ffc386910680830d545b280c50082117459084130ba22d442ed85d3203605ec20f8aff1542116c1f983f705fa1a7c909877f1ff61c9c3718e770ada1c5494c871aa427176c81a8e7716a533fe22e8b2106c2040c20982190ee21dec7fa87b9107e33fc81a8245047e0b145058b530bc206ec2e9841f082624ac49792ad201e1c945a886e30d3e15142ed8fff05fa163c0c981a301ce484a946c41f06aa4782144c28915fd3dae80d900f02f64a32144d2a9254611745308b3116422d0c1e5872b081a10cc19d84490f8e1dcc80d8ffb0512403c37183850e360ad47b552b3830e2962956c5d1102e03aa144c33b05124ab469c52b187a2496461952ab84f602ac16152a9a5524aaa693d2831a4d4abe3848718a55b4a0c3e352aba54649841a3833f15d94aa6951845d06661cac5308aff16422d0c20a85d30e621f1c3b98ffb2506406c619900f02f6282c1c281d5255145f6941917ca5533dac1598212a54f09ec07c82faa54b184c35a52a3953a4a861aa843d206d4a7e1b783c2a30f119c8c3529d885a2cc294dc4b70cde20aa94cc68b0a8e1c2a94bc5e716a54a565a183d114154a4e15c821688bf10ec22f52918cea18b2219c43315fd461e038918718194a3e34882c0a5134a245c250539a723fe43e385ad20a54a363718ffea51710d43d88ff5076608fc14680ff064d4a261fc8bb8a507106c9415287856a1c6a942c2a1064d42fe37690be8f07106c2e982190efe1e0c7fd8725201e1a7c1be82fd058a0f92941c7731ff6406c1c1900ea503191c37b527f870a403a2e8c4130ba2062c11551e58ba6062c8f2527d8f8e49ee216844c902b106c2e987731ff6205293cc04b035d338e21a8ce2902b2d9440a8724a4eb19cc385517b88ba2c8286bc6f10c593d9e2e9841b1ece2d9285cc05300a20e5a83cc1391b2d32ae20582e485cf102c1734ad98056007407e4a5d84fe435a22ed27908ba49d41b48ad906ea04bc3958bb91686297454e8cab22f642e483c8da8a4eb49e493a872b1e1a2cc45a183cf141549e622e9277883a40ea93ace0d15b249d493b845d069e3fba93bc45d15b210ec93aca5d158a33045264cef8a6a17bc24c812b0a412a766778ad6838307040de8a9ca4e711fc82c42898e563e7a0d3c1a705120e72938c2d3018549be8758720a4db1944354526b86d21bcc37782a2a24b1c7c89246b38d621acc31652018a8a47a62ed847f0ad1478e0f181dd0061465e2ed8ffea073177c2129038a1f315342e250b9884a069c87c4e618816113a356c28d077d1176356845d0e5610f485c85f12002048491c8425125624bc2ef8ca78f9e39846534e7984c2099c1cc4e4b8882465a0d5c6f50bba06aa356c45d2172109456c872b15ae2bfc19b925b0832392c1b48439179a2a845a886a30b9e1c94419883b1fea1e9490090b70dc61ab2725d0b9058e496c19b842508322a8473c86a30f4220cc8f48725018a173c69e8b5091ab0e5c32a839a88bb117456c812f06ba235477d4cfb88820f0246ace4b23c62bb20d5c1ab1ffd117685c842519f62a849358ad92172109456b8aff11aa1172900c41902060b1c19b8245047e16b40dd86a324761c9c14692011065235667d925b087233fc08182c7066e086c0fb812f08322cc40de88d51c5e3a1c03d8fab20c608ca935ca0b1c1a42e2934c0c5208d499e15e82c300ee419267fccff1661478e19d833715890a46328903c851f0a4414791e2a4bb01ec0f550b995b2497485c5265a02e113a931c35d24c31cac77d525f8bb6140a219c433166139e673c8b3086330c6404b525d95b22b5c19f8a61058e033c66587770f4a1ffa811d023199523563bf87810e6e1eac46a4f678ef63d9a92dc43715414966816844ca4ab0b341a482f8a4931744924525183a64632927c5d1081a49260c2822aa41f09a49075245803a00bc0d84cfb887a117233ec67d0d692b6667d8ad91685490e83a918ca47f106c80d4ad986aa2b643bc8a609d53152c38086ef1d5148f677483ab1e1948ee1b483bea473094403d9000a467108c0d380f504652dde76b8e2d06223bd256cc2790846106c56c8c2d072e1b8c0bd900f102e406a56cc5d308360fe45bb902b0d3e2b62741ce831f560bf2918c499243b17b428f4cdf8bba337a907c17b072d472600b812c87170e2c20251c582f6084a899c5f104a244cc8004e2380fa020471151bf8d6a) (ReplayFast.packedGroup 6 0xbec0078e211c36385470c8e1f1c2e0e04320866f05ba09c43c39005181a08746ee815308c20cf419f896a801f1a3c25280db009e44fc27984f1056e0ae417d87110e1e4cc46c1800f1f363e447ac8f99070200fc16d82730f161e343ab8eed0c7639440398153017207dc89a83d7068e259a007c0db056e0ae402784a526621c440078efb03ee3b54794803f05b619bc10187971d22390403a81530171003e06d82b70e22003c01f8ed4801f1a3c25280db009e44fc15c87110e1e4cc410f8f470aa63bec1c08f650f1a3bb4410876b0f161d5c3c390051e520f5c0388c0d0676003a10fc2b70e223b5206dc0db1efd003e00782970bfe181c375400f87a60e9c1d28305001d036e38884b71e51003e1eb840f066a035c06d821f001e174c3dc818d0ee208aa7bfc7111b511e5e10e863b0eae1e5a745ce8b2241360e27982b105560abc7bf933f09e2360c1058da89b07360c01c8f650f161e3c3ab874f096e00e47d28e1b027a0b6c84280909b0736ec6bf8dd504e60b6c01f878b234e1d5c1d1863b1b06379c35d8dd6a67f376425b8fd4a67b4cf425b84c91fa14cf66e984af1b9d4cee10582091b113dfe6d584b71efd4cbe9978fd109763f1a99cd3391b8e12ec6e953398992130c7e553378072469a99ac4a9096e371a997c48d095e4cba36ec5db229a3ffc2dd85c10a8e1b7434e83f907e60efc385533380720252998c7111e1942c633790b0a65f3f2c2548fd09f6b3ed47e68f751d663e4c10183a907020f4a996c6eb0c0e3d2a857d0af04e909de0238276a00f401c7f552c388424b0a995c5db0ad136fe6df820b09863ed26dfcdc71b7e12a41018dcf229e364a994cf7f09523dd25f4c40906861a8c5f445d58baa3ffa1cfc42304f20e7a893d23f224e090a5cecc33224e2e72993c3431cc146e61b491b8a64b103c1a186a3239a3982991c413045549c63e683d899b71bd466d4c6d807231b286bc43521ad2f362128bcc89b3010c26c522f882648ba67fc12324e10dce1b98cfea6430ffc043869f07da0bf28d8c0391d911e4e03887929933172c64c49f59156167443649f393ea2ccc2d189f293eb169c2d089f48c8f191c8d8531f9402166c504531da0fa453c91d531b885e10b457253199ede0e5a98bc41704590f0e1f383c29d2f064474b53158bca178c54f53138ee62ef2988c43117393fce5e28b6507f23fca987c10320ad4c362de8524a61717b42c752fb8106128a3bec77d0be94b9e341862ca56717943b887731fea1ff4122813b0be9360695992e71b0204f46ed52ed93a6169c56552d3a5f64b4a716ce2d25da36040a18e34a6132cdc2d08b3ca60f0fc41f38398a5ff098497f53058af2123a981c20b234d34f62128d3c9d3b152474e52d3a5a624f2980c40d04594bfe13282f8a5fb453c38b52fb8b4e168449f52f98d3e021a74bc54d1d2d0cde19b8a230676287219bc341066e28c213fc27f00b20e726fbca5b0b4626da4fbc9f713ea167459c49f78b46165c4fb4d6d9bee35b297bc42522060e6c1cc826120314bd62ef8502a2d709848b552e984c24ba2979d2f310a60cd442752f386820cec45a52f181da00c274ec36b1d393a5e1b58e96a5df10c422752ed9c5a04dc09d8d9ea5d7005c00a812c9abf108c6af52e984c60aea973c137026635ea83cce2f1e0204d46f8477d8efa090a716ce2d20f23bc2972c06d05394b660d0819120e925564aa92d89bef4b946fb813d1b3d4b960a081431af535b67788d6d1b2d4b8e0c881a102514b860eb858ea5bf01ec03e923aa5bb10941108e7ba06639ec2024ee386160c1c77152dba02e0f6296cca6714e60cdc4ae5265881e49948b8497981e225e24aad2d914c60cec4aa52d9866a0d044ab52d78bca10c496ac5f50efa09126d8cdb1040e39fa969c5a3132d4b4608d824ea59f008400a81b6a59b046c911430d886e086c18650d78bce072412346ed8dda435a965c0f30a72420a90ac0b124294b262188aa0a58f10dc5ce506b836639925c7d05b042d2a7620d87731ff62d9483580c515390ece2f8843d171d0c367fa87b10f7208fc18683b2a58b205c8104b2d8536477a0e0c1c1165941168228be0a587177411c402b8d5a00ac31651c980e6472405c52c1853644345c252bf8102419295ec039253549761d48e90820f218408349c390c249720e0c1c113854aee07a819b04654ae62529118a56737bc6cb81311c592186013802102591b7643086dd0b8900ae5aa802b02594a5628e851709c54a2e1458057042d4a1e10c821b1431484e1d48f90a20b177c0cd92b8a1471bd48dc4e7d884e428a390c1bd2515117e0c192b2886717bc88342d988220b641c083772209010621980411e1a111c1a39261088e117459092950e42109c1a48aff1a721f1c7fd80eb08be2d42390c44708ba2c841e58b31252a0d1c204812f06ba2b5c35185df0e4220ec41f87a50f9a113c1ef84310ffe2a84062921307d208e2390c0eb0e422d4437183830702067c9438e7ca57303dc11a52b795b60f2c57152b5a4a21bda954c40f0e494946380854b0b1947c683a92510061424633f9090a2f710d45985113858e104439b4727882a1c9a219c4331685117e0cf90a288674314020842108be01048f8843316622bfc8bd836115ae0d1420c86a3058e320c88951f1a3e20102952c7a30e6e)) (q (ReplayFast.packedGroup 6 0x209428e85eb1a421b6460d4107856e0aa418183fd07ee0f04237804d0e3e1c7413087170caa18b4237849f105a02c489981068dbb40141fb83fd196a33643318475185e1b74406904d0dbe0f0467a83ab01364484670876b19ba134c593476b8002013436c800d2126300c2a98cf3072a083486546df99b21b74406904d21121c7c20185bd0b6e098485a8ce108de19fc84886730ca2195466e8ced060233ca36ec2610db91a4e15982a9056e0984405869319d232d466c86dd8dba33d43318e4d19e61c7c89d8cdd221e1fc4676867909e233c435e8ce48dbb198c344910f0c6a33b466e867309e2339489c86bd19c219ec678469390160acc15482b70b7231ba339c71f0e3a098423686570c590c0631c83008c0b0c1c28e8be48b731c7c38e82610b7211bc30286570c5a19ec36286bf0d9218fe6b384f11aa11816237871f0e3a0984302862d0cb619ec421863b8d7e3482302c6510caa170c33186c51991170e3628e4d1ad116e620083f70b8616e43028303064e18ec3648517198518ee3fb913b1a2518163028d01196e1b24682851721da2f62303c6610cc632fa302c71f0c0a19e435a46058c0a181c89d8d288c0f0eac89e86352232344a302ccbf0a1a32ea2dcc71f0e3a098423686570c5a19e42dc86c5199213c42fcc6c9198516e62dc86c50d9217e489c8d3709e234c22fccf3d09e2355a2dccd0f1f7618c436485b88b87170c2eac6bf1a75170e35f86c51ace143469084f10d9235422dccd0909e234122c3cd351a3612b45be458185ba41ea286c635095643a2277c421046513562aa863f0dd5122e2bc866b0dfd0f6e217833d089e0f6c18b43d78a62040c10f430588621794231427f88321a8c64c421f8bca172c96a40db8bca3262007c7c7000b1dcc7fd81b9201d000e388800500060ac47744003800612943888dbf0e221c3c9988003000a4cd499c800f098636a2007cfcd1f26371c7e382ab055e14447ba8fa31ca600e48d287891ec9001638880031e361c4425284a9000a453c79440058e22130c002800f056e36a2002c7110e1e4cc400180050952130c1468fd51fc63af46ec8511075201b410182b9232639647d8850f0e120c1c195829313aa1e640588eed12ea0d1c1ea400f8e224cc400184a90aaa003c9948eb50702087a007c7110e1e4cc400180050aaa18fc261800f008e0e047b2821f0f0e1e3475b8d93200a208428882b90dd6389c75786070439003e388870f2662000c002828d19623a946578ec91b560ea428882b92326393c7ad850f0e120c1c195873d15c10016252852926724cbc15b82b12326453c2ba800f09763f347ba8fb51d661ecc1d4806d04061db400291a6801f12ec7c94003a6621c3c388800f01b6000c24584a5095e132426a830509de453c1eb820304fd13be15b82ab1b5d135699e82b11f2909fe13f82b119aa20ba13fc4c9094a36bc6d588370f6e0e0413f80590b02362410985d52185122e2528fe31f2e0ac415582af267a374c8d88ec91f5a453c3db820b1eca0f5c02a878f00c213547c34003801e1c440018f32843f080c1f640038e22000c2578f288007036c007870f0e220c1410f80031ab232bc26482b71715000e388870f001e036c182821f094a453c1eb93310ce6080c27784c91d923de415a85531f5a0fb41c18e810ac21434251807f0916146472a8fe1026e230433480030d2513be06d882f0e221c3c0078305043e12948a783d72662374c6d58f79056a154c6dd83ed070636242b084ee8a1b161c87044ef905e122c28c86c11bad0fb61d483d30f6613bc8028604860b3f8c6bb84c9105e376210fd3310e22003c06d84a5229e0f5c1d4868f0702190410f83ed105e0c1489f855309de080c1e944ef8f6a1ecc40e900526590f5e75b8c49099220bc6c9421f8ce61c3c34784a501b60a34134933107ae0ea410f43d784fe0e749838399263a44fc2b083fb0dbe176c2e285870e15087e9988381094a453c06d800f0d1e1c4410f9193060a44fc5d183d709de14342c090e107f60fd41df4581a676084c29589e68a1b14ac2f88a83163a06fc10a89e689df374c101933687af2c042cd8b02843f4cc41c080db001e1294347870f0e221c242c08587043e20bc182913f21c24532182c03300b24cec8d3421f8b7235642fc852b1605036e007846d094a4cc4347870f0ce61c441f7871d0e3e35e46ad862d099212bc13082631cf22e346a38cb119ae464c8a783810e12312c1d488de801f11b434786730e2213cc0078511043e036c1fb83ef0e3a100438f8bf50a1e18b46b9826104c613c417f8cb119ae0cc46b582e1062222d206dc21f001e1444252914f09e64cc4387871101b635dc6248bf304060c143db8cd507ae2e2c15c807900110f5e1d480351182469c67b82b5195d0c1662482031aee16e42e1827f00b2013c1098c210ada279206dc4a5001e0c143db80da860b003c252850d0a2219cc00a850f0946160442d421f801e1444252914f09e64cc43878711178638845e08de91bba20bc10180671afe087c70b82ab055e1edc70a8e1900b204dc64a8de2843f13cc3889331094a003c8a78de904062f043878e2117860a341d480db0066016c8d38e1481b714348a7868f0e1e19cc89f84f109de43847ff907f0046143c36e400f89e64cc438787111b06036c15b82b909e2) (ReplayFast.packedGroup 6 0x2f923f5c2b5198e42ec3cd874f03fe1be4339868517b60dd44044685856a331c03182eb176600d40488131027e2f946a585110a2e1a12019c5d50fd600ca40ec6b719911fae35b876d18e515fe6618cbb09e23322019c3a10baa05cc32f876d006633246158ccd0c621b0c03081ff103a1a24405881121121d3c2bf87d70fd5207626284b90fd7181465f40338eda197c031809b200a202c0198c43187e443c36184c50972181461b476d8e3e1db2019c06301364014405879b0e9e197c0ff880906ea133440c80970016443c317803305160bb41758bb68c0b19ec339860482e70ad40268b7d16ce2d740b9878b170619ec5ba84b50fd51e2e38f86b716fe1db6176926c82e743fc802880b009a1c7c38e82610ce62dc40b9850d097a2dd45bc846f0c5a19445bf86b70a1e2e0a1d0c5d5056a01341d0876d16fa2d9c5ae8b890cc611d433f90050ce6202c76e8b708edb11bc38f84030b7a16dc130876d198e30ac669806103fe19fc84886730caa32ec668881d0fad1db6031876d0cb619fc6b28c4708ea07fc3cd90050e9e202c266878a8faf13147be476d80c611bc38f871d04c219cc316862f0caa1db4410866300c60a743448c35188a1f5c40648218eda30f468d8d6303fe00ec8aa481d8e921f5e8268c048edb13342618d1a8743175415a83fd07ee0efc026876d0ce607ec6c5881d07422df45b38e0f16e10e8640e83a10fad207638e8c3d188e30dc61a86070e1615d424a910b0a190e861d481ff07421fa423a8d3487431c743cc879b07421d3c88080970aea00ec3858d288faf331c6158cbf197607fc31a914a8edb01346c585d5056a196c3b68cc716ce30ac65f8cd3097219e466687d70e8e42246f047d783fe12e40058097173e00ec65d87b38d7a13cc661476d8cb601346c585d5056a1db433c8d651712311c6a184b908ea07fc3cd90050e9e202c3c5c00b012e39345df80371aea0bac9158c1e8edb196c0268d8b0baa0ad41fe83f7077e1a143b683a916ba30f461b84b922e61e2a3b6c5bd0b82163c32d9167200a202c15a876d0cb6013469a87b31c9a351c3868d3e8f6713345ba476d8cb6459c802880b056a01343b6878b96ba30f425c8e4d18961c34622476d8af62cba2eac04d05821a2c130804d0582192c38f871d0ce61754316463b996e30c468087eb1a1d175623781fb043b1a4448c41fb820e2dc425b8d12820f12a42618b74809b1c7c20185bd0b6e098415482b3020e087402681fb0baa11bc33f90910ce6194431d476b80d2324231dc4c119ba1b1468e45d587fa0fdc1df871d0b7a17042c7870b0cf212d42ea8ce083f7013410e810705520adc31d8607094a0c0425a8f791a0232fc61b8d430afa07ec8c78c0e8dbb13042638d168d27131c635463b843a0acc31d8c6b0d92315a31dc21d0566143c62b86bf18ed18162878d16809b013408384a50c0a453c237821d05660adc38f871d04c21c5c32a862d0cf6130431d8cdc809b100415986050ce619ec08384a5009a195c2ca914f043a0adc1f784c70dba13c427982fd0d251b7667286bf1aa11a4e840828a8c0b041c2dc821c8bf31c142c645b9896a319a180c4b50982344a149c4f109e60bf210ec2b718dd041e15b81070526087469a4293820e0adc34982a90462331a10ec107056e1a4c8028d070552331c1598ce9060230f438e85b917ca0c1c034821d0526026c32d83a30f6635922dcc2b705520acc0838ce908de1a4c8028d07198e1c7c20185bd0b6e098428e8d610cd20c2414a85b9075642446b245b99ac233a432886bb1ab90c0603687e907521ef469a82930c0a3582083c6932112401415982a907ee0ff436e85b9101a413408383bf0bf2198c8ac830100da3d2c3de8bd91a16378428e8d0086031c742de85c118622f1c3b58c47060230dc2c780710e161ef433c8c4286031c7c20185bd0b6e0984237867f212219cc3288655186a30fc1808c448ed70eac89c8295186e0c2428e8c428bf30aa4629410785520acc34986dd0b72203482681070cb6198c3b58606820f0aa415986930dba401438e81070bf245648b383a30eda1e2c3dac67f0f67162c385478ba11240143de916707461c743c5870b0cf242d469d478b8aea1254633476d8d2640143de876d17b2342c28e82311a011db634990050f7a422404d8bf11ae2147485a8d428bf3041c1548693211217e42498cbe8bf30aa415986930dba16e4406904d0ed619ec2fc476b855211bc026871f0e3a16dc2e082610ce618b465d8655050233444208bff041a05c43eb4107856e0aa415986930dba16e4406904d200a1c7c38e84030b7a16dc1308001020e1dac237867f0b16453c84886730e1619541d1876d1976424c668476da2b20a54184876d17ba424c5f7476da52a31da3b5c2a90615135e19f893a820f0aa4083830b98ce01c4629410785520acc34986dd020e135c18545f98d7e333226bc5110bf2144426b86df8d92341226bc3ab0d92355a185c10705520acc34986dd200a314c8ac8bf107562f62083c3fd07ee0aa41e082b30d261b748028401020e0c9c26b830b22b20c245f5867b0ce641045ee430b97a60c2c666867b0ce6410465d44d7852a2b7c5e984d7016a330c09d8974820f0aa43499005020e0a5462941078552314c15482b30d261b7418483fd07ee0f042e0810709a6))) (q (q (ReplayFast.packedGroup 6 0x5ce342866d0c0e00cc153878b0ca20a0c1408d091a3a33b46b485c302862034408904d0e9e07ec42081c30132154c60b8173187d1e2e342849300660a9c13086950edb1b2467046958e3e1c7423792e68d0b124c01982ab0e3e1c741308d351aba11bc34186510c5919b601982ab054e19b42498033054e1c7c20185bd0b6e098434286c90cbe338467a8ced08de19448484685892600cc15382ab0e3a33a469a8d5d0d8211bc3288d451ac119b636386c319d1181e2498033054e0aac026871f0e3a09845be8b6916ea11bc341862d0ca21b145bf4493809a124c01982ab16fa0a9c5b4866d0d0a202c84486610c0e2dc482091608d0b14343038b708cdb00cc155804d092612d45be4493892618fe01982ab18dd161e8a38096892700cc153871f0e3a198425c849308da195c8558587221e19b434286bf0c7d1a1667684f119c919b636486bd19e1124e25c849310a233f2249c0651882082c3368d2500660a9c66e84b90cc2019424987e70ea2025c00586c5006e2ea468e8c0b072a234233fc71d0d020ef4385466d8972198403286948c63131c5bc46078d921b145bc84f116fd07ee31a84c5225507e682689ec820f13c479e4033820e00cc637417383ee432a083c68b04c2192c04d810702e6013438f871d0ce618b40fc8d13007607ec30387111a8d181e65f8d430aff42ec10ec79b0e9e31d20fcc1f9095a08720fcc1f91a521c4469641f9997642ec3cd87e5225d041e0198173009a09845be864b0d1619cc5b8809b020e2e243888b8c820f2dd45b383ab020e446204dc71f0e3a11bc948403382e600cc0268687058215fc0fc8b6716e23a845ba809b00d22d643c5851d1705026e0268ea116ea198c38e913b1016401404d916717120e8c3da41f98afe013434382c103f2019462084b90cc218c42c3c4b900ca45ca0fcc57f009a1a1c1608173006609840fc8cbb1a26018c2c390bb200a202c33684cb1a2e143c69086b70c0d19b63318631a21e181e3b68d1c8b0f344c38e8d290b0e162c33f914f0c5e1c2c25283a3053107e60268687058218d426281f9209a2034344913d0cba181c3b68ccd1992143c3618cc283f305cc31884c50c6a07e43a78811227a19b233cc20b0fad07e601d81730c6207e4336cc0519a118c62628635007618c432f865b9eee1a22318c655098a18d438f871d080616f42db82610cda11bc31690910cb61a244068811209a1d3c89586310aa60e5437b466d898a18d401d8cbf227a20443a781f88c63334c60f8063040a1f5a2c3c71f080616f42db8d291a2611bc848457f82e6013434382c10afe161c33686790d0a18c4319876d1ad11a1601a820b105119b63368567103119e633c86310c662eec27f8d688cf305cc0268687058215fc2c3866d0cf212e486846798ce61a1401a8b9f05d648ac66887f9101642248978cd30cf21ecc666468584161fac41482ed0c6648ac668466d8cda2ffc01b876d0fd519b610584b900ca19cc336911b097200dc6099139183e19e435e8c1a8cdb082c34284f30cd9206625c8065091a19cc32d86570d0e013438e8f790dee13a41ba8279072a13cc27885410cda1fac105809710561d341818eed100f45d41ae47eb9992082c31888288d2b43347264685897244da336c035006e2e4a31dc6b71ad1161e2bf804d0d0e0b040b98b67009a19cc25a9139171219e42c3460580b623922bfc673009a1a1c160857f16ea19ec2c3c78b170515fe0268687058205cc339876d0afe32fc69b80630c621adc69d86790b0e350a2bfc6730cae11b438f84030b7a16dc13090910cf615fc2eacd710d6e3cf22bfc6730cf615fc6b38ccd0c62018c2c3c4cd103115fe23986b70d7a15fc6a690bb09e61e6c5db874f006a07e62668c7482e701340b98cfd0ce607e468086750cf60b042c38d0683f305cc67e867303f21a2c68341f982e633f4339804d16da32dc031868709720b0432d876d1a1245cc8874173996e05cc68081f91a0e01345b68063188107e60268b6d02e634042568cb7056a33640fc86710ba907e666c8cb703f217567018d0a83f31c7c35a83030fed05ce38f871d04c211bc0b98d070c964a420b9ccb704c200cc0268b6d00c605cc687846f0d0e0b040fc867b0b0f342c35b876d1a1107e631a866d009a2db4232806304b61c7c38e82610c5a194432a8d091a1a43f4369880d1016201c8028695052e342c18186b482e711bc38f871d080616f42db914f0b1619fc84884a50e1618bc34783a30532341a019c04d0baa0ad40198b6d196e341c61880630cc605cc68781f90b0e33f442188110e9e08043eb45878ce619e468582b51a0e1af41d0cd050d6e13c468441f9898a12e467e8d010cfe19ca0b9c04d00662db465b80631862175415a8d0721fe1e6c802874f101605cc2668c3b1a1a48ac603803703f105ce2ea82b50066341c17681730d8634220b9c5d5056a00cc6838cb7186243fc3ca904d009a2db417682eb1a122e940b9858709720e8468045878df218ec1d0c6050d6e342a0b9c0350c62491a019c5d5056a013438f871d04c20e8437c81730066331c61e8063217607fc3ca879b0e9e1fac68d84650076025c0488587097e11bc6a5880906ea2084416827d0d0a18b2416c66d04b648441458d630c5e19443698d5d100e1a542878d609043014c5d981310a22) (ReplayFast.packedGroup 6 0x310c61a84f10d6e30fa31dc66304060ea47a587991dda0f4c5f8838109e218ec6b747f5898e35322dcc09b0b72319c62e8c531002308a04dcc6f17de0ae404d457f97d63172198cd3f0702340204dcc6f190e2fbc04d82af06621c4c5c3433196ce00cc5b18b6d0e3e1c741f783f707fa1b8c1c0839906621c445c44331803a1be41d583c111be2f6204dcc6f17de321c15780330afe026c5aa87f51951026e0198c8b192610041fb83fd0992130c25b8ec9192e326c288850f0c921c4404d8bcf066232941e08cad06220eac46647f58066322c0318c930b7a16dc2e0915f192e19243fa919122721c4465647f58066322c64983f707fa1c4404d83c1195a0eac478457f98de2fbc64382af00721fd45aa87110afe20246878c0519a5202601c8bf50e2215fc01983fd07de0e6462e820b11c60e04404457f9a1a33442bf8d7491c733441c091a111c632ec324809a97eb317401c8bf51a7e32fc602cf650f1231d25fac03900ca31b43a4874720de42247b291170e2235d25aacc6f0e26321a3fac7f5096e319a3facc6f17de321c15787110d1e1c7433a871f16aa20c42ba871318ba314c63d87f519012fce105929a97e333f41c08d2497df321c1fb83ef08b216f42db91fd0e552fae1c08c7a97cb00cc5f28c9319520e0c5fe4be5a12a0e041c28c0697bb295458a92ad168d2f66345914897a700cc656837f183d056603a80b902b20d6c2fd872a978f018c9994bc38d7e1b146b384c109e234825e0c65f0db12efe0198c4e86f70dec88987c6976f00cc31b8633195118c626686309767131c6614ba989661cb23fcd10b0ff105d60ba902907ce11425d2c431081a17341168773256644225cfc3d116f125f6284897d0a092e761a3853108c52e4e00e82fd05f202fc8344b8d803a10fc1668369203e40741139321217200c496f928497170fe41f5839696ef007407092f093ef007407490fa81bb03740d7459993ee16622dfc01d0ca23512004c01d0b7e002256cc01921e5166659d8b3f0b3227e248ccad10b46274a196c2cd069a0cb2402c40907a21132312c5ef100911c607f8624803b00743bc8470906b10ec1a58834905b3b9c7a083111c7d18967718b768c2f03bc17b448b837a1df2237c417249100762458919003911b66fa8ec705c23c8200ec6250c2e11b4416801d08de431a497c42123c1246629a89188c3f100430f489b883a3092442c28b0585201608c8804909b10c49934843885e113a416c6a90a0520a63b98f628c3f00cc17c4295a27a427c14a447d882e0b7c116447188fa226a017c03308020fbc1a582f8804b108481d401d803a210c312861708da20b200ec6250c3e1ad4245882904a61fac237846d0a6a1394238811d01662dcc79185ed003a00bc01281ed1cb62212238c471125e2b64799847d0a62213256cc08b0e5511c6312861708da2b643548506803b00bc00e846d08e249143f081ae96fb108422c4b79a6223fdc9204b69868e2d625aec5cd081a0c125acc5cb081e0c1258ec43717392c060788d3c95bf14e40b249ed8bbe03c411d49e5883a47524eac5df2409248e2568da08897105422580ea91cb405c07548918bde4b8243cc0b3042d216e816822a90a314c42fa4843891624622abcf1b0aae39ca416c535105a4bd2420c7fd1ff603aa416c7790d5120a623e8890904310f47c5481f88b20fcc17b44d58876425a245c81f096a1354236848b1e25207e23684d508de3c3a26ac4a909a9206e1ab8b6e8efb179421a877c903320047854805888640023f5c5d70a6e413a335c5e90b8911f6236866b08de3c3c23e848b096a3c4a335c47d095211f426ac46f0916130478f448b88de122c3358f290e26000c7928f271dfe1b4c2618d9d056e3b1c1c084d48cd712a4245c46f08da3c6c787871300063c5c78c8efd0da619ac25b8d9b05623b6c03883ab22ce1e643df848a8f6b1ed491f473784ba097c39b43d7886e0f5a365c33d0e6115563a086ca89c70da45e2447d89c624642aa89230a6a11f2271c9190a6a138a3ebc45302f648fa271c4e308da3c42271c9190a5211b4237869109c51ed640b86288f671b8c0bd81248f1703143b6d0e50c5115562aa8557024911f623684710bb615a492f85050dc61a7c0628f66808b0114321904508f913563208047215e1352048c13101211d5e02f813909960252030c0610ead1cb603280390e591d5e01c81ff012d1a1620c86a30b961c92339c6731d1215f479346738af615e474745818c7a1602336c66d1e5612d478e466d898e12bc78f463f80b63de407e8bf717b511ee023847a8c0f378461845eb883640bc31445c38d6e34ea249d093207e3b72141c06b22c107ee1d185750bd5070e40590890cc221e20b9c065006e081404b404d8e3e0c6c33e40119036207c40287570022035a019c04d00660aac0b981c30d0619cc0fd84c109862df20fdcb71099a346a0b9c1c304c200cc34a865102e60a9c15581fb19d233b467286b70a1e33c20fdc26100661a54328817305560a0c0fd863e8507352c3628d4c83f71b1435f850f1acd05ce2498033054e0aac13081730caa1a543b68d3482e7181c01982a705560134130817303861a0c34a86730c5e07ec3618ce91a3630f40a1803b00c242820fdc52909d64bf20e1c49318cd05ce249803304c205cc32b869518cd)) (q (ReplayFast.packedGroup 6 0x18c85047dd85be035a30ec0bf00a2007230dd00107ce08e2151c61b06d2187430982a28f1b0d0471b92188edf017c6004767a2b2429c8d2475f8d2e19ec180455f8db6157c37b41399e6238fc09c8da6802748fc0098b648e0f120c07b85048bb314dc2ec46ed96ca18a4062869f16b51bae259919e803b007480146df803a329a36ec01d25ed1b6600e8d5e8d6700748814693803a4b62340c01d25c519fe00e8b8e8cb7007473d464f803a4b7231dc01d203118c600e86ec8c5f00748f1462d803a47c2303c01d219d175600e92428b87007493545b9803a1aca2cac01d226504a600e81288aff007483a42d5803a0b522bdc01d22c515e600e8bd08a7b00746a242a3803a0a8a249c01d0e0d123e00e922c88f7007482d43fd803a417206fc01d01bd0cc600e90bc860300743164031803a00c214ec66300c618dc01c829d22ce0c0404b83cd1c2644f2180c6371ee50a76331863722dd05660318767178d004600886ea823f01e426984a30e7a165206ec1392139026e04d8d9d0952366a04dc4c3096e3c3a026c34f0e550006180815904c6000434a865300660ff41f78399053a2c5413186950ca615fc5df4001803a0c0414e815904c6026c34380330e3e1c742de85b70b8200048c88661009a03741ba83310d0218b43f8862f17ca43a402c880b211237849298495184e2d8c02e806b054a0ef40b8820d179e047c83143318b8200cc2de85b723220134649871d0e2e194c7b786f717fa154c104875f0b5103760ac80010b8200cc2de85b72322013404d8301053a1a1c1f783fd01ba1be42c68b1326321c5a06ec01d02b200042e080330b7a16dc8c8804d01360a74131871f0e3a32b4340862d0c5e123a026c0330aea15e42bd8cad0cfe309a000c301053a00cc1f783fd00023dbc1cb8b15003a026c31b8159053a1c7438f826306020004329862d1ede1a0402693051a020dfc607404d97a6343a000c01d0136056418082630d0e1c7c38e80010c9e18b434087168003026c31b8159053a1a1c0268d091a6e35a433090e907022034405906f21121c5c13a8de1000230fc24a85750cfd013601983fd07de0e6404d863702b20c0414e804d06622f9433090e900b22034405881120de42243a782731bc2317400e8263070231b45dd8c45170e02040b8820d0062037405c404d80660ff41f78399013618dc0ac829d0d4609c4559906f0c3e203402690e90b850c0614e81590136321c1808bbf18c611ec68086610c6e323487486d916da20344058c0707a64224303447b8c6e468423d85b9191a34fc29e84928b7318dc5ba90e9101a14f68268c1488f711ec6334493901a3eec3868d4288f739d48d086370e3a198463490e906ea2034405904d211211ec6f085530926307437b82ad0c9a14f2249cc2307a705c4106804b0fb90c0614e8159013600cc1808c9707a6323c35f86c9194a143c76443d58276042a1e9c03304c61a541568b63007600cc0268ca50cba1adc2498ca10c9a32a2180c15904c61a5414e809b06020f4c0268c63008e468431783d50c9a35bc32e865a87ab31dc35b8c7287a733f4023804d1a16197435b84931a121934686430182b2026c38f830119b20f4c35f867d1a150f4e66c840107ee417c36f430181361a1c01982c30136056413186950c5e20dc341829d190e0c041e980470b7209d4837880d1dba19742ea86f307a917566798d6f0d92143c6aa45b981360a740ac82630d2a0c041e988370d06321c1ba8c7b07ab39d4326801d0e3e16f42e0870d0dda16441ea853d0096432a29ecc170d8a300a1eac5c10b7a16441068bf887a7349466e86c507a90c068d08c62853b056404d829d0dba0c0428784cd09822dc41568bc319b90a76643809b02b212d4263829d1a6213c469b85c3009a1b14670429d898e133413186870d2a193c1e9853d053a18c415686c519c90a7604288370d0600cc1fe83ef08020fdc287829d170514f66b3850f0fe90f4e13186950c9e021441b8683099a00cc1fe83ef0d0e10041fb86b716fe1fd414ec04f055a417c14e83d324cd0f56329864d1a390f4e5c880b882b3026c343803302b20afa1d0c3cb24f5056604d86870066056415e429d88b214f439541598136321c2de85b707422efc31b829d02b21c341e98cd3196e2ffc32f900b041241bc72e880d088e1a24395853717650f4e62e85b70b7a0a740ac8bbf17f2198c31b900b04120dfc36c878d20de3bb440683d3227a0eac26384b50e1a350c6ab8d2909e2143c2ea429d98a62efc62e8c230c6e080c1d4806d08ea313414e87950f32131c8378eed20160f54223872b18c63dbc29b8c128743026c64380330b7a16dc2e08bb70742324c64585b917ca056461383a900da313414e8c97098e12d476491910a1e13c465286b7194116e60198c93191616e4613820307521dba2dcc03319520ff41f783990d0e16f42db85c102b215b45fe8559162212d438b914f23210e8604d8687190e16f42db83a102b22f9438b914f0b710566025820d02b116e604d8c87074200cc1fe83ef07322c5401983fd07de0e6420085bd0b6e170418084c7096a013c6988d3f02b213c41068d370ada303c2798559175a0bfc87143a1813616e462e83a1176e314c9728c2287431a4c294850f098218ec68583a119f918ee31d8ccd197613c440e463b8c76) (ReplayFast.packedGroup 6 0x11fc8d7430b84c6099c38483c0845f04bc130844b001a095c14c81010dc6006c01480fd0bbe02dc1ba8263004600b41338535061608bc0da823d08fe15a40f685030b7643541e28c1112dd08be00d802901fa177c1108375005a1fac185822f036a11fc2b485c1206611041e3430b8052006c07e85df0442098c011802d0c56099c5f285fd07ce0efc0f685f10b8a33142a842579bd60e046f84101853204bc131801b0046099c05c8b7b0202076c1bd812f0046098c1338299003602e45bd830b01fe0034080820d03b6095c21f83c104c21b8c044844b07261c448784393a49a0ccc1a781450eca232448587c910990c2e1338263001a0a64097801b004602e45bd810103b6095c0dd826504c610fc193834f0532099c011812f003602e45bd88b11192242c4938431109a179c836425784c204bc356830b04ae040c1bdc8a71156166c3f588ae84af234c46b859b0fd62362080c26304ce0a64097801b004602e45bd800d0c42095c13083bf21aa10e4356830b06f6040c08088b5119e15cc1a084a311ae0e4c1c0826b1db23a1c77f81c5230d0e4e130839286f70984006812f04c6099c86a83bf087210ac44e88a5113e25541bd838107270d74760437b9d8631641bd8bb0861738bc1c08e2885330034225812f04c2098c15d82bf04ce0e8c348829906ba0c0c21f8bb90782453c185891507263bfc25b8d98872709841c98d9d1d8e082c99b4393813612dc25784f31b3d0c2e13182611bd637b46f88d7b1bea082c95e429984c6006c133826100520e8c21c83c1077e1c448a791b3084203f46f58ded1be235ec6fa838104163a2a006c12f04c609840068439087e0c2c23683a30896247c0068439088210fc09786ad07ce188430c82630036008c315802901720a641e282110ae61c3c7b784a30726193c07e819d0ded193e6f68df11bea37946fc8df30982200214cc46d025e006c01180b903ee0e8c225800d088210fc1f3862104ce098410681db072e128c14c85fd1be2377c6fa8deb06fe3a2a2fec01b0052382407e4299825e1ab413182611db23afc71582991cc511b6097800d087210fc348835d24990f1e4fa88ae8727098c00d8023005202e411b820d01fa37946f68ddb1be601b44138c4d1bde0ae46fc430b86ba0aea14cc37f1141003648f844b025e098c00d826504ce00a41d183c1077e003407e8b99172e10146f882611bd6006c387916b1bf2052c6ef8393041a43ba0a5c37f201608247ab400d84c6099c1df83c1089604bc30c801b04ca008c315802907460884384870f0e1a49348b583330532193c20286f70bba0c2c11a800d08da052a006c26304c2129423f83c7001a3b6475f8e631cea3b6a1e3cf031d963c4c73a8e6c829702241318267077e06ec1e0812f0036008c05c83c716f62454336852909e6052c2b587610b763fd42fe890b16f322c47f4892a801b198c2a984a508fe003477e8ec51c8639a2185c55304c6006c011822f041a159c6f68df9017237cc33184a5001b0034626429984c6006c01182610b6e0fbc6278c5318de114431b8663041a02e4252829920820c2c2698c62923f112c097801b04ca008c1338261005237f463c8f0918f63b4407e846d0dba247c77b8b79080a08bc737837f11720d044704b7984c63b94220843f0d5a209c71e491f8052006c011812f089637f407e86dd18f611b4784835d04c23b4463d8c790c4e18641328267087e1014354822f1e7639bc1bf86a3117122864508103119522563e285ad22fd209e9798307119d145645c886f0306221a236c221176d112e225812f0a2a08f435688c9019e11b4062801b004638bc83c8131020636644448535177e02e228ac8b1044617c440788c9019e031444b86270c32177c8ce882704720fbc87086a90a15112e46480cf08da03141298515089622c228ac261069e2d845e8444b9216102c1a08431112e08842ef823907de1094475844b123e483439e888116f2249a236c8c904c6099c1d1851517760f041df8b6104c20314097801b0046225405c914f08da1a8c13182611d9a3b846d191210f361d3c6364895912a2f0a5e8cbcf1d9a0b6c7794bcf85c20b7c7604bc38d4614d47964895819e0314294850708fe209c29887eb1129209e00d802d0bbe209a5ddc0c5025e098c00d802304c210e4220843f0d5a0d7415d924d1c0a138405c45158a2a033c44b451597760314906822104c6099c0fb80cd005a18ac13083a3234e313c2ef8bbf047236541f38131027e0efc7148ec903b6154428a4bbf84c6099c2ef919d047208341f383be977703148fb86190c56483437b862704c23b4417086a91e752ede21c842120652ece055827b05752eb603d80831e452e3e38492c096e717b424c8b7282fb05f41214b8988620cec7c4930e970f14e42844b83823646325bfc1bb047d2dd62a681df0b211c9e952872696e3103c8e6844e96db1034067909b262d2d9e24c930a8b7f0b3419390310b7e0bda5b1c7731ff63daa5adc17b0ee648fa2b6c56d24ae15a25aac11d24292c4e7fa8fe8916f10242e992b090471dcc7fd923f204a1c8a179c03900c622dc8b342e985d20bcc20246ff9eca1b4c3c388230dfd0eb61d683a91f1d238e75683ab1d4d2076020886685e30bc435440a3815a028c0184809a26220923fac70903b6164a3f8c03b097e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac1f393311e72281c35e86b71a9e17ac44b44438aea162c7948071181a1e6c3f28495000612d479c438984c61be41c4843f11ed0ec61318ee90c42008c016862b11b6110c21f81f50e163a447a483b10afa23d2238c8711e8609844388ecf04c60f9c1328881087a10ec22a832705ee21cc16b92ff0d5a13fc27c8e3b1e2a3cbc23887d90a5e214a438c87b10e222063f5872a90f7189c31090c090e7099413080f305ed21c631386212166098476a83e704ca21c416b82f725fe13fc27c8f1b1e6612ec3ec487184c23b5477d86270c321aa41938f3f05ba21be02288bc8dcb00fc372907a90db223c470801b005a333c43b486b881a10c42f28b5d089e04d47c2482788760d2c4134845881a401a404c40917391f2e1a3833f119d1f0e24c88088ec310bc46d43858836172c803838524c9079e45e81e7120a16742cd887711f602dc97441e784c22a743e3841b0452113428a924d11d60f2c0f3859b02ce23d20f3c1670d2223c20b3c89711d6006c016816703ee0f440c181af1ccd059e1318167052a22020b3c1e7112e173447587eb081a0f1c98a88811162059c226844f25060ccc3bf87fd048a17d42a8813b10d1059e4589315078e173420682610f8a1f1c3e58ff50ee63fec3e18b79048a3fac80d85f5037603fc0bd852902cd079e42781e71102167449346f7912e1d84475802d003606dc95686f71089213e131826716f521162e6887b04ae10c421688a911e616740f3891a8def4ab413182670dee4a0c1e5877f11e60a545bd891b1152166c7f48f8112211bde956840d04c6099c37b924124f622a45bd88f28def103413086f70f8d1d863f5889711d24ab448e46ffa0420d0c96d46658ba61034227866524c91b7621793248a2b108c28a46d388624c92336c3471089199637187c716b60e7228ac26704c213661cc87b3072d0f2635185ea877f0f2c2078d2b0e450e2691e8f4885331a7c9544045864e1864131801b0046099c1308029008a07dc2a8924d25d21a44427829906ea44d489f83890dba4c1c1ce820d077e0f141d687112662000c7ad8fb123423e8a1e2c01b005203f44468857224622ea1c4c26304c21c4c3878f911eb63e7c7d98fa30756190c0238f5c85330c9c0228551249a213c1c481eb05310e263888efa85330c9c0228551249a213c9748263053208341e283ad0cda215a14cc327008a1544427826109b107ae3898efa808b0f241c4801b005a098443581af03d63b5477d8e730a2a0a6416d82dd0aa6380479f84ff1e36011478641eb871221ac926866503d513667608ef71df2399432086d30ab20e1480984d883d70c9c0d8802d003606bc01182610e263bac443811903d6399c72d8ec31e120e144394665864e00b400d81af0c4e188413182610746493438987110c9e0f1444386b50ec2399477a85751dd63b0477b8ef90086199437f486b87120c9c313861904c6040492683e70d5221ac7758efb1de61c4483e86a3113d21ae08083e7064e098c13291df110d0e261c4842512f20f221c4c3c910d6172c43888bf10de235c954883f0f9a4c9c218842f071221b246bc26101e2234e5e788d290eb10b421788750232233245fc3d10c4e186435488bf2499234e6f582dd1bdd22fe13086911e0a3bac76182dd0b4e22fa438c8b916c21a8c1a18ef287130464438437b86f60f741c448cb86c20e22457cf391df61b2479948ab8bca1cca453c5cb22e122862069259249d21d6218842d1145201622587c68233098c132844302311e0e2e5926485330a64402887a85330a643c188e6909f21d41a38343109d21d642c8345117906c60d88874913f22f443783cf117521d646f88ef07a221d2443c887116a0d0c467488786720cf445e432784ce098419383e7110e0e64808924c875b227c1d688e31d550eb61d883ad1f19227e7ce83ad1d59224e20c86a30a563262445c5e5261d221e193843d1162232443588eb04360c9c21d84390856106447b88db06c21a14163908e90d71fac4954327864e0fbc22c432791921a8c435411982320c9a435c08720664ba4210841d0c4e098c00d826504c200a4926846110d61c4c5f380fd029a3bcc7828ecd1dc23cec1938e3907020c1c465486b8c4e2f9c1308dfb1e0a11847668bd10e2622e41c08f3a904f0994133841f25fe4be4202480590e6062c43547838306224a3b0c263004600b413381ed19f607c2386ced51e1a0c2e1bf830a8def1dcc7fd928323451bb61e5846c8cdb098c130800d1df63bac76b8ec10e261c4477b8bd71df1193e1318267223917f6351889c8b771a8c443455181624ba2236ca9d24f9112e3b98ffb0dd9059e0b382128793098c00d802304c21e0c92643c7886222c21c9c36123c9079e13182670882079c38483c886f708bc075430b8702049214cc185030e222a14ac1db0ae5095e20992b0845f20fc3e68804836306c41e683cb10ed06c643983cf11c1040600d802d04ce09841cc83970dea06c2006c12f0c4e1864131801b0046099c13080290746112c00686e3053208bc1df810107321b741ce841d01fa08346f58ded0172190425286a91bf6232416e8def05720d746fc83030cc60a52080c10111d508be080800d0dc6098498388ea82030a6400686e3089604bc00d802d04c200a41ba8101016e095c07e85df045e0c2c1f385fd036a) (ReplayFast.packedGroup 6 0x15d48588f2709a23dbc28e851b1ce23d041bf866904ea3d2c31e8e8f1e7a160c42a4047808e37fc27f81518d863cf2023c0ff007e31f40238da7099604fc35e8158808f198c31b803f1df201cc0a881531e4e12c402380b71e1620047218e8f1ce205c43c94047809e02e478586631002390c0234153809e00fc77c815100e6198c31b84d301723c2c2638e4325ca011e738820d1d1d00fe63f8c81007e3c9c0a98da7008e3c6441785c31e6d13863648f3086e73cdc28781cb8d7e3d02023c04703963cc2023c0471c7e00fc79386c10a3a3d020e5c0471c7e00fc2888f26808f054c6d384e11bfe01240348307008e00fc79380790b023cc43648f370bd618040e587870eb60f5405d86c71e7a3d2401186450e261d7c1b980308c030b5c16e8ac91e7917ae79886c11e8116062708dff00d200fc793850f1e821ef43ca906f0b0213e479e44e18c8606c616d8133017a1b920a9c1531e32130c0a98f190c8600e4031803f1e4e06c46ff84e11c7e144479881430fe1138609b84e08b8700fc79383d38d7e1b241e98f40852f13fc79e41538072018c0a985c31c7e0c1c3b787490e8e41bc8028581052e3cf42ff84ff1ea237fa2e1c03f1e4e144428e8f310b863d020a9c4c902a63cc228bce8f11823c2a270c03f1e4e190c27085811e7a13e43f88f3089c3018c3c3878f200a1d3c3de876f1e8212fc1e9c50f1e61054e01f8f270a2238fc2798dff02a609c62878f4082a719a4751403f82a600fc2548f18807f054c01f84af1e6100fe3378071066609a427884f31e7a37fc4698273007e1e5c3c38e3f200a1ef40fdc5171e81054e1e9866f00e20ccc13486011b4e09c4798815309c207ec78c84f109e63cf417d8dff11a609cc4b68787200a0cfc14b41fb8c02369c24685eb03f63c2a300c0390c2e3cc43008dff027a44a230bc039028644a2300c4f31e3208c43e88c1487a70ccc134828d057909c613886c91e6d09c61e98dff04621e1c3e88c151e32137c27f8f3d0c7a160416e8f0b008609c473883811ede3d121e9c6c91e6e3d2438982311e8a1e1c7b641538cde055c0a98dff1c7e0b6c01f879683f707ec73a8e7083f719bc03883d30f2a1f7c8b381fb216117ae79388191d1d170e0a18bc7214e33aa2c5ce7107a620322a3c54720e507c600c801503e1162620c834325b61c922bec431264e225499244d586ae472a24ac6e3106645c223cc40f0efe3fd47fd87c50ff64aa422786c70be911c620687c50f8e3fd43b98fe903fa08aa174c03305d111b62ef8706888710245cf42f1887e0bc2114c33904510f8e2f78b74850712c414142778c8609da1eec3ef0c3d0ec61318694875f1a9469943ab88224a9216cc2e105b10a3e12d828e87530f741f14385867249fa1b3c33925450c3e21f85c28613109436f42f186a22cb2114c419216d06c601f919482db191432341678a721cf44098227044a12845bb8031090e421a0aac5391c4900be1fa873c805b15145b3402382da008c016841f0666099413082f701f60ccc1328261083e0bdc06292ff0d3e1db44448873067e212a016c02302da09941308333005a4bfc17d8fed084e00bc0aa87cb10b105561998154805f23ac199802f067603cc3f5889704c2219c184830e805f1fac44b8261005d00b6011816d005a059c19e87cb10a5059e1998873084623ac19e833310e6108c130826504921fac44b802f91b20c240b388cc805b1a7c0b6802f0d3e008c0b6826504c20ccc17b84270846223c47085d30c5220f42298c3310ee0ccc3e5855110b1008e011802d12150556130810181e60bea017c0c501f61db4447402d860605b4131826504c20ccc41a8827083e1354017800105ee129427f851d04c6098401687f719161f6465d402d99361f64689402382da0d9c080802304ca098419985d3005a1a7c314883d08a62d9406282f7084623ac619866c805b099411484470fd6006c016826105f63fb406281af11d62d943bd883f201e1b8c39590f0820309941308333112e109c8cd402384ca09841998249112e0ccc130840d00460bc4206826104ca046423681551145008e199826104ca092408c844704c6006c011802d04ce493497480b5000204040d881af170a193c86a86f7029a11e438781ed0ade151417d858910a90406211810086cf05b41b383330aa10d9e3bc83118fd6225c13083330a2a23ac184834710ce0c3e0b388568613103437642f1a4822a743e34249884e185a0b6c333064e21ba0aac43f165904b6217844706060cf40b6812d172a09946438c8504ce101477d82611daa111c31086190c560d7436c84270fd623ac44b8385103904b66428c870c4e1884132826702da10148df82631dd2189c30c802300520c241888efb1c8204b40aa8f330d720bc479f416d9216098c774847107120c44720830f0612320c215840f0e621f143e38ff50f723fec0b68e91047e0924458416d881e11c41318ee90cd2098476a806d075e05b48b387950f3241bc3df83a91e9212541bb83670c021b54905827087531b5c37e43899e1a0ea47a482631dd20eac1c4843f11b50e261d48f49071223321d4c47104c63ba433486210c560ea41d1870b0762110c92e43b1892a242a1d4c90b07620ea438488cc875311c41318ee90cd20c0c21f83891e92110c7488495075223da24ac4710d56)) (q (ReplayFast.packedGroup 6 0x3b9a048c00b1b4e07ec01b8171041a02447a2863300ea129403287931e4d02462b3879080cb002c6d38c7f190220bc26981ca801731fc64080931e6e019476980911d1e002c793808304dd002e01b80931e6e01947698f0b18fe01640488e8f05563b9c031825b02e2082c130817b18fa320423384b7015e38fc03d861d003a37fc05d803500160c645f990990e921d1c2ba85770eaa401489083a3074e0e940fa816f049643847bc84db1e6204fc06a80d7082e0b1c1f240af80ca3b4c0498f3705563b9c25b8f0b04160b743f9813723061e6a048c0931e6e01947698f0b01223c9c06982ab1dcd024601b80931e6e0194769808903760854785820b0c92016463f8c8109a209bc3db8f6f227e00847738f450aa60fb41ba8bdb0ef206ba032c03701263cdc324805918fe32040328f2709a244fc2b28561015e3a3c1009151012102be33a873d25f5024601c80af01223cc2057c03700b2024c79b8c8100ca3c9c3db8ee700c613447b78f450072132404b874920de3d947854065896e01942468039015e3a3c33982010b0d02be0578ee704c600dc0498f37096e019401c808900b205c40408f0b0062082c636813d01761d243a38f450eaa41bc3ad8f6f09b63cc40a88e3f027203740a9810b0bfe3be419c907a82a3098c157861d1df237fc6be8f68815f00dc0498f37096e00e4324805918fe3204057866f1d1e054479884f309b613c46ff913f1e7a438431e827305c21f543c382f30e5a07dc80283a3025e04c46068e3f0606092c4e141518072024c79b866f01ba056471f413d8c8200e4636838120cd024e09e80931dcd04f60fd84a5006e3c2c09e829d1df23b4c130823102a237fc175922b1e8a18cc9728e8f0c3a13cc25280890272082c04c42318cc607ec25280370e8e1d3c802881108ea39347478f4502e248ac3bc860482a300d42528c74827b1a1c04483330582024e1188ef902a23c9c33081fb094a024c6ff8035027a4272118c1511e4e3c2c1058849054e3b4a0a8c1fb099e3cc402181511e15081e3648ef882a307ec2678f3118fe082c3648ef9054e0c6c769905100720e8c8d38f4502a2194c29e84fb0a321b6a0fdc687039700dc7b7871682970ab477340438d7a3d0201bcf0b03f63c9c0218f370396369c26680371df239c41038ed3053a390c0a58ee70cba0e8c7a0831b20a1081e0218f370396369c26680371df239c41538ee70cc630a43a78811221e3cf417684f11e621af48698f4083f739c40e58da700863cdc26680651e1645940b941cb83963b4c0fd80371df2010c79b8e71055a3b9c7228f0a83f7010c79b84b5098e3c9c79884f10a1e3cf435b8f40839700dc1598ef8836342d47734037806e38fc0218f37020f1b2479886bf03f500de01b8ed300863cdc08380931bfd041e31b81b0812713fc3628f3c806f010c79b8e71012600f401b8dff1b4e0aa477391590f361f940838f27050613cc79840938126369c15480931b4e010c79b8ee722b21e543cd87550fca041c79382831e6213c42798f3d1bfe04cc05e87dc820f010c79b865718fe320408f867b0395024e0218f371ce208c404981071e4e133c2704107812612948d287472112017c8b04093a34a1d1c84487671dce31fc6408f7900aa3c9c36282831e7a13c479840558e7a20da021ce7118fe32040218e3f01263be40838f27105e369c01b80551dce00fc769826f0106145a02acc8118fe20bc6d38037010a1edc13780551da637fc16d8f0b041630643c491a4820f024c77c80431c7e39c40838f3109e637fc01e82071dce13cc6ff80bd026613c479e87dd0eb21e3c15582731da5081e2798dff0cde13c479e82df0f2d041e0498ef9020e0ac4773803f056e3b4a083ce7101263be40218e3f0276369c01b84b322523b9c785817301ba1d242ff906f05563c2c7a68ed281bb12cc06e409381260ae46d34093808638fc738808900be00dc10382b51e16085c769837f01223cc409c84c90126054c3a48f2720de134413a893d0c7a0a5c0ae40919c7e017c2798dff01221d248378273020d054e02f80930e8e422485a82af1dcd010e738804300f601cc03f807d1d1e369c7938ee7006e02ba021cc8118fe010c769826f02a63c9a16ec2b51df109be26888310e7a3de20a9c0431da60adc6d382ab1dce39c410380370995010e73881531dce0abc77c82dd1e6213cc2888dff1e4e0b6c02182b11b4e04f40328f0b041609ba16ece7102a63b9c16e82af1df2137c2c080890286132410382171279137e73882dd055e3be402184a509be13446d38f270286081c3758b570e923d0483783251fce3c2c49a833918310b7615782dc8b030ac46d342dd825e14a477c8c810562369c0b2805509fe1edc79e8f270c7a0b745d44153807e3be415c8da70b023c9c26888310a223cc478584c902a5160601f8ef90572369c0218231099712dc89b4231840a3c2a0acc66f007e3be415c8da702b212cc8ad4159807e3be40238f370572369c26480471e6e00fc77c82b91b4e3c2c105803900c6025c3a4874720de3d947a282311ce23dbc26881588463011c79b803f1df23c2c15c8da70072018c10580970e9a3bb43a4906f06fe306413a82d70bfe20ac181880682b308c47934153807e3be415c8da70072018c10580970e9241bc7b28f450e8e42248028c7f1902) (ReplayFast.packedGroup 6 0x8842a28825000239da0fec46908d61e7a0fdc41b193107e6983923a83d7054c2d580c283cf0d245c2416d8d1609e47f6816d16d60b4437780448397179454d41758be2177c069817507ee0fbc128801d08a105d611081750b89070e2aa883a830f17a429b851e82cf059c0c389af031627f20c3c183030e29420b3ca3d13c6061458840038006059a0d8c0030c39028e00180a282e7000c151416f80062e320acc0031725054e00189f682a3000c5bb401d800600720a5c0030611050e0018692827b000c3404139800619fa09bc0030c7504b600186308253000c3174119800618b2083c0030c0d03f600185d481bf000c18740dd800616e206bc0030b290356001812881a7000c2bf40af800615ea04bc0030af1025600184928127000c2474091800611ea037c00307f9019600180de808b000c1804031800600c2011c233046a0f9c00dc5b304a100360fe82091d55000e006801b00050036001800d1215006e00d87790089003600d8779064d000e00d8003064e019420f80c525fe1a7c3b688968007225c001800d081a006c1308023089e1f1c54e801b0089008e00d802305ae0112001c88f0006006c313861904c201bc447801b05ae008c28a886c80df22f435486a317a21db2001c7eb003609840018551112e01bc48388a510b217342f28cc10a6222f42fa8a9d0ff9000e006801b04c609842a8884f057a225c348806f120e216447788fb1982000c0f3802303ae0eb2037c01b04c6098415e855104ce01141888ec11dd607ac77b8c2d070223aa006c06f00360034048842d10ea0f141a388568123006c193890a801b006c193800d0036242c1e38761023221a2037c06f1216006c215903680df10ac00d82d70046315c00d889705ae188430c862b04ce09840118a9d1d8231543e386d907b20c2c4754065803609941309141064d017e21289788037017c00d853906ae0d4430c86270d523cfc79986210d7246fa031c0f10bbe17c408d861a80bf017c44040618a7245e202fc35b003501362078ffc808f17945c4402b8a6209fa00dc01b110200ac00d8047121609846438c850c4218643158267112e04b41c486d90e1a23aa023c77900571fac023801b06ba186431386a910d20ccc026840f1e7e1a8c015404d997a22f2023c01b06ba1fac026402b918e172c298830500c100a62988f328037006c20f8421083a115c30c86270d52098479f86a30b761c3445c401b8c4e188430c8047069e00ac81986b500020d5435485bd0b6e098c00d82610052344429a80fd0a3e4bd426984d1057d00ae3138619005631c41aa86a88057088c015805e80c3094c44e402b869e08f402388690c4e188430c862b005601840818bc9179640ca030c06111b214c42f2827f06aa22d2030c6270c421ad45da405f86aa17f2023c62b0c32189c21e8621087600ac22a886906aa1aa44588047197a22d2023c1031cae1a8c46440438b962dc201fc5450bda127c2fc403b87760ee4202403780ce02f48cc400b8076002c78c803709823cda01dc03f1b4e00dc79b800b1e3200ec0218c8d1e4d00ee0058f19007e369c01d80371e6e07e43a44043808e3cc40058f19007e369c01d80371e6e1d5c71f851d0085011e785800b1e3200fc6d380371e6e011c40881c31e4e1d3c2888e3f00be19e2023c00b1e3200dc79b863521d21a2479380371e6e1974138403f806e3cdc0238f270cc200fc773800b1e320aa47698f0b00c21434721858a80c33a3c03780371e6e002c6208f18808f011c77c80371e6e13840238ef9006e0dca023c14b007f00fc76982b31df2011c793806121da38fa030c0371e6e00fc76982b3020e3be2023c03f1da60acc77c803707a63cda01fc0371e6e0244406800b1c0e3c6201bc0471b4e00dc01f8ee6808f3c2c01b8ee700163c6401d8061043a00dc773800b1e3200ec02387db0ea231d2023c0651da600dc773800b1e3200ec04b8e3f008e3a3c46082dc808f00dc773806300163c6401d80970112011c79380930a1e04e404a87470eb63cc471f80651da6020c05784771ce102be13080371dce015c0b88031056a02ec77c830707a9025e0238f2700ca3b4c01b8ee70a3a3d0467582dc808f01947698261006e3b9c031800b1e3200ec3f48c0d22423a3c18183a3015e1f9c3a88047012e025473881f7025e015c0b880d30afe270a069c0651da638fc09b82dc815f00dc0d8406580c201943a48091a09a0242049cee71e8220b47aa40918016305478c4065806e3b9c0058f1900c200ec63a40618016130c78c403780163c641588da70986002c78c82b11b4e00ec78582ab1da600dc3a4906f1eca3d143898f48806f00dc738800b1e320ac46d3803b1e160abc77c82ab1da6098c3b780611c7e3a3c30e83291bfd00de0058f190562369c01d8f0b055e3be41558ed3040a2f843c7874f234a38fc0238f270a223cc401b84bf17d9011e2568172806f3cc46d38143055e3be2005c00b1b4e00dc79b804705623b9a023c0371e6e002c6d3803f85720adc77c803f1da500de01b8ed30016369c0fd84dd1e6201947938091101642241418e3f008e3b9c1568206812300dc769863703f6129403290e91e4d00de0fd800b1b4e00dc0488f450ace48ac1ca8779016e06ca048c1fb094a0194793866101223a3c3fc8de08123002c6d380910552))) (q (q (ReplayFast.packedGroup 6 0x10b4597447788622a7a173c253006f127423680cd006e2bf423a89a1092a297c56a8d390f8e1e8c19d82c7264a1a8c3ff82e70b9e11dc23d4037893a26840668037155633042ec8a36893b0334236849d13421de451b844b0f8e09d224ec46d1342033424a8037019a11b429b89a1093a1a7c8bb8a5e893b11dc54f4037934211b40668037092b201469c4037819a176452f4007800e00da009c00700250a3e003828e8927001c39a448f800e1842246c0070e750236003808c88fb001c37d447b818a2a5c69e8a8088ef103c081905288eb10c42178a7488db2d0416f80cc88d725042a480d48617174c61940cd819a0c2c224c2b513410b9e7fd92a905ce42321d5c40f085e11243e393250d460b1c5f482e78b5e0eaa066c0cd141109d669c8afc819b2684298846d08d62684026c3410b964c94133804d0d0a1a8c1ef83d110761e943a082e719561b44066863704ea19742d3907088d711b42318ad508ea2c7c1e8837b0b4e2d3c2358b4888eb337c233446d9342118c185877915864894015446b81f63452231c463141111a63fe8803250649c21e3c42f04ad0c2e5a983c714120c2c3bc84628617268421e8ad508d2108401585e10f9e0c2a234ccc114bd119e2d18b4e88c7118c52f4465a1be1ff2231c5a30b4e2d3c0088b48880b330456a43c793420f1c20282b488af0f3c6a944558bca00aa202c5cb13424c5454f83fd078e2d021fec43107df103c5ce4047881e011a0a0cba510d604cc0a092d6878f2d4c1f783c7011617944d0802b15a90f1e4d083ef0b964c541e38531083e1de41a585f5142e20543fe43ef93420f861f08a9e87db40c417b85bf06e20ba21f2c5e507ae00ac55543e187ae2bf21e3c02b14d9006e919901523ee06742da80e3020e006c1f8817902310e56211827906d2136216fc72917450ace072810683fb0cf42178462820b019c082877303f90aa621882378b964c92118c3350e6107f6003841b0ba648fc1168169007a1d4a0dcc0310662030a0cfc5d30ee220cc23e862882770d2c74a4007833e04ec486840d000e0b7c0dc8921078e220c11b90f703ae237419e842f200e05ec0c588ed1d2e16841098917015a0aa20dcc19f0276243420682df0b9a07f446e833d085e113c3e38773045a03140dc83e11252118c2cd85290e72245a0dcc19f0276243420681b883fb094c00341b98bb62d8a003c007116504ee09d800711662f5449483e1033e0b7c2e6821908d611a415987ad02f608dc2cd883d122e34bc807413b85be067c11888830b3a169c49489170a8a48043d99272802314d4139400785be17940cf85cd043211ac2348011083616c43d681fd0ef620f43fe822d201e1c942fa80c50372001c48082310a520b7c0cf90210a6214ac4618863072a244a008c19f0836067c10c846908d60b7c2e685e50f5a20f48e0819f05be17342f2846908d608642d8877b045a03140fe87fd0bea14a48414007833e0864234846b05be17342f287ad107a403c0fe87fd0b621dec116822b0f9a1e14307860d000e1824301860b086204ec226801125dd08c611882de846f08dc16f43838dea4802008c38308fa00421f0c2df0bc624a21eac6f513c90f4e382870100890f1e2d182de878b031434f8b86874f17c408d85390a490ace0cf821908d611a415943a5867a2dc2156c5db05590e56059835902c90e2624c8535243903f60c780fc86ff177c2a082210bda2dcc23685c50222045c2a6803084a310f42f7825110410dce21380ef0475067e0cf82de845f08bc95443298a6a3502193c54516e649cc0d88738833f067c44c4319894203de07280f700610816250930a833f067c10282319106168c49042058b96220c2d3859d046222cc494821b0bca07f43bf8733040a23e2133c6a30b1108c648b8231125104ee2f285cb081e10c42fa844f027609120cfc5cb08ca11ac0cf89211c1a168447689170dd203ac41c87ed0aba05ec7f342379252165c490419f97c624340cf85cb046e17942188ce704cd08de11b83e7063248844594319846e0f9c18c85e3115a441406b4319833e172c18c8327175611fc432859b10bd0c9e11b840708d611a42988b9d0bea0f844ff431988ca11ac2348c5f0ade1eec24a43118a821ce2089c9d501e2177c882818f02250c3e210843d0f9e17c4185c17520010c2634f8042809302fc10790a9009200c2118c5ef17ee15142ee822104623ffc228856b0de20fbc2af42318bde15140cb81a9060e32240498031093a08c2183c5ef0a8a1774110900107ee17120bac12102e909460d882508553034c5b941eb8e7a000c113822518c2045c154411384720f9c089824d03a607ac0834113822604340184301887a035a179cbe305690bbe17684410bba09340ee815303d60b72176c113243d0b86839854901a50b7e3f5892c85bb01bc3e942b58e560102157c113055d0ace91f85d305dd0abe086806f13a90ab673b8545044e089415681d9094246f2156c0910062121c2b542a9890e00c2102c70904090a8e3e68d38853b063c08c4297879e2282141c3691c9509ce6a0869f0f161ce2138c2610e49099e10d846b08d216c43c2824284cb02d4144426380f200c2130c69f1a81092e059815c846b02dc10a42318bde46f210ec36911aa02547af420d96a229849568b20840f0cf45ae42058bba) (ReplayFast.packedGroup 6 0xf8e50783498a622da215cc8030f9a1de412982b885470a8c40142b99a7228ea107c5cb041e14c43bc85f50bca286a107c53100521de410785f314b6168c1418a45136e0e245b9853503ae1cac6f38fbc841f1de452a85a114b5079619d884283bf17342e48a488303296c54d807f868e01fa0b3c4330e0a11f209fd2830ff904d65998a470ba22c1a098c131133d01ae54d85a3138900a601485450aa61de42ba872f0266129424c882516ce1c2409a8f2900d61f8c3f785a903ee43d409f90ef1ce501ae24890b5211601ac77486671c82379c7a1413f8fc61fbc2d482091e1904d62a288250e122d9c24c84a5007e154c2ba889103be07941298f2920ca3ba485a87e30fde16a47868209041639cc93c8da882670004091cc850e7900a609184990e5e1de479481670fea129401481f70aea0e245b98de71dd242d43f187ef0b5204c64a992ad1311048e0148779015a16844cf40ad929e265c956898280e301c405684ab124502b678f84c51b3901c67878f130972366a014c07102ce17b43bc8495005249442c784d10a9a04fc07c820f222900a603884950e5e059c2f68779093200040568123027e30e4286870109a204c427b802882633cfc70081311c82144443085071ef20d2417d4131826a04cc0988f331df636a428782b91e861adc79c413f836e0842091c77902ce1cbc03880ad0932000425084950bda43dc05d83e30a1a1c2438090c9024613dc27e824f0a3a0ebc022868f17ba14b475b8f971f7a3f2c7ed806d1899048e24a84a101760f8c38084d10932048c2838511049d048e804913f01b31a3c38d40bb81a606e2056c49501f202b438084d10176083c7008e411e36141c09981310a1e3bec6d48f430572012c79c88471ce502ee26880f90a22147428383af09120112056c0f90bda134c2c8850b0a96122426880450a12143c1d740718ef2059c39781d1015a06dc73980f501ce380401e81d90372048c05d81db027e3ca416b85750a2e2664774825b00e219bc24b87df0eaa023406c817f03022c6a28bc5ed24a21c549408718815b059c397813f0a2e14d424180ad09c9145e3bc81670e5e04fc7948517096e2f7228bc0ab1b5104fe0ec81d1027e06e42888028827f03e470080ab1b5204c409f8e410a223cca286c22521f1142e26985910a16152c268420f809e016410744db8a62136a1c9c3cb0725059e3bc85f3036614340b385f30e5614d4014450d8a1a1cac73941678ef206cc2f9872b1ce6059c2d085a7140914564a38959255a25820dcc1b901ce00c2286cbdf12a224fc0c1898489c316842d389c107ae276a26fc2d105f913762f292d489b73c447358bc11e5513664a285a3133d134e2da8e9a89a31a9c3528044871700cc1c544cb8e561c6a246c48d13e20f2c4f4449d81a615348a8930a892b127c3828592891f169c2d18b46891b0f3c1e88b04890b1cf468a800088fb151409683d3090a4caa23dc54b0dc111d60ed8e9e87cb1c240ed9208874310241d040f583b20f92071c0e301e911ae07585312091119e42085f4889715142ed8b80889312842c9440580f2164a1f2c1d100610f860e8818f04210ed601880a3240d0df61e688ca81fb075c07e915c859717943a2888a851f168c566427588ce2822136c3af008903d607a803084d709ac13683e0843f0dbc018412b887e47ba00dc7eb1342006c095834515a904ae10f801b134204ac19f808b15f504ae10f89a10596087c00d89a10256107c19991aa845b103c9419240843f006c4d083471681061e209822c80ff21ac5d240378d3e445200dc7eb0036111c0c3401b93420ad40c3840f1342172c00d931508ee2e7200dc2530892061c4d0840f003611d422787c71ff60a3c2078475089e1f1c3b9877900fe2d944358a9e8037498c0c389a10b9600dc00d82750f8a1f1c3e485f10f621dcc7fd8741101e229c954931b0ef2297c5b2923f018e032c597821f15f90b9e21392ba8037061c01b85f10036203c52f827926361992147c68507ca29b210fc6390a621a844928b1f06fa0f2c0bf86e7043e0a3c1da421f88fa1abc32f86ce82f343ac3ff411981ee411a083c0e30b6a04640838178830f061c10f8b5313420b2c12980250a62172c98a85f50ffa1dcc1738ccb15a90f86246848e85cf00ac51442cb8b9610ec20f834b23562df498a8a5f056720543fe8850843f2cfc2e58187134214c41298a8f0bca00ac2fa8ac30ffa1dcc3bc8a4b16ca031c06585cb0bca17d43fe8ac30606087c58592832309087e2e585e50bea1ff47fd900f0dc61dcc91f817b03f61a8420d88031586086c4818423178a47541af8b23086a1df410f87c100ce05a424682ca843b1dcc7f941758be244142ef8175231a0acc30d41d58846088c1b481d50882488c86d81430439061e5a08187025626820c3c037087a268406b910514be061c8d5841f0809061e1aa840482570f845a9407f946e0f5c50b4037934211b409582e715aa0d0423b8e610f8e1dcc6658a5f019a11b401b812b05ce2b544d085e9068211dc73087c90e821f1c7fd86a3264a42342e786e3169e01fc35586cd0a5e14fc5a4407f8a6e061c5da807f024601bc8a6856f090e11aa095c9a1019a11b401b847b025611dc3bc840f068e113c3e3844b14bd11ee23680cd1342103c3bc8a5f08f6112c3e3902688f7)) (q (ReplayFast.packedGroup 6 0x6a0f3c2cd03cd0bae21f865882e710fc0b9400b825e002a15ec41b16c505f6218817c801f106c007416f884605ba149c42f086229e210ec183224d07ce29d911e8283050438287c2815b0cfc1a28aa4805f40041f980c2805300a4045802e80e73fec8e0821c80e31c7c73b402f85d600a41aa841f23c201c40f9802906aa00bc05b8293251d01c6014928d00161de42e581f300e201cc00080ff00520d5420f845907e60fd4215843d1f561cf481580ad0a2a0ae629584dc80e307cc3bc800100520d54005841f08b20fcc1fa843d08b61cf415c807d20a204cc7418ca323a201c405642b980520d5415c41f396e607ca149d05106aa107c099845909d2139c1f9829283e700a41aa841f23c20af4828800100520d5420f84590ef20fd490d82f904f207ca17cc00b0e7a04c215ec00100520d54005841f0bda11643bc83f307ea1cf415e827902610af615e82f705f213e4107852485730aec16082790e22002c9698c39239d07ce0f9867c8283126440984990bda447c0a0913107190ab607a8b6684fb0cc417b420f8d2e19c435a41f385a23dc205cc733164d01e688a932a809f151402780790171013e027804b0ad501e603a8079237905662f682ac82831264791400b80160baa07cc07d00e60b02005c0290116002a073c1f31b0a08246cc40a59b62082c1048d868017002c3bc802906aa1a4405280b705822dcc03e80e7093200fc3fa9064814b00a41aa800b083e03e48f0802f80520504052841f06aa00bc1aa8691088a0af413e841f0bda126464e8b67092a49441e9854d05a213440ac4141883e0d540178691058201f48f0844481f32dcc0054005800a1dfa049c2031b1900be22c91e1087a270a013c20f1f4d002e014808b00520d540008779083e00bc013807301262f540558861214a3a0c7d585ed055a0bfc81582f70d4a47440db82b707a6050428884db0015024e1aa841f23564722013c02f012602ac05081b9004e1c4461c4027812600bc05580a103720744013802906aa107c07c91e10422111404882bd1ef200042f6850d09ee14c47958f111dbe3bc43b58e34841f05b47eb86bf1fb905b635d86c51fb103e60178093015602840dc854d044a00a41aa80011c0a392427a8fa8812700bc0148355083e024c38987110d160adc10780f902d9083e17d82f709a20fe423d4093805e00a41aa8779012603e405c802100f201dc03a8821057a09e40d78e5b0bda148429485cb0809024e1aa80931c0a392435286a709e217b424a83d30a15024e1aa841f00ea02e413d881e805f00a41aa80010ef200bc0498bd510c24bac2f682ad01ce1c4c388807b08fa473a073cbd525d621841aa8ca3239d024e1aa841f041e1c4c388868f0d160ae402284d105a20ebc95382fd0a3a039c03d80930b250ae62a586e107e21162107c355083e0b0403e845923c210f44e18444805f00a41aa841f005e083c38882b901f2039c07a8593187212840dc42b98d161a3c388871305720ebc61c8045065e152c3708371037204cc5d9420f86aa4aac24080e7013703d410a402f80520d540008779005e1c4c3888e2d0bda120407c84f709f213cc2868b6f03721284107809b17b900be01483550002107c244802f08b11226014835519461de495084e117b912061aa8d8088fb09e47a7902a888b41448648592880b271416589e087c7276c2d089d8871b48d435a407b9f5601ec224431d8b6a134c8da858c8637218497581b485ff0bf432882f685d70bac230802885d70d5401442b98c461ad426884de83d30a840f48572850f48c400041418e2e19540a0416d817201d42024141a56a1c5a099d0510e2219dc95f859281b313342608dc0805304cc01480d9132904f63b98b3d149e2ef44fd40d98a621cbc1f1930900530ae406c872f00523aa46438c850282172c2f6873d027a1cbc6438c850e7a05b406c80291d520b340a0842305f20bf414380e701ba0c6a0b6c2b901b21cbc0148ea9190e32140a085cb0bda1cf40b6813d8d4e134406e849f0a4e147c26c80ff027a14a427892d70aae25820b6c72f190e321439e80d900523aa40a0816d050e0bac06e8cff063505b601480d9059a0a143978c87190a1cf40a0842305ae3b5417f80e702da0c6e26c82cd050a3a5c01880d5065d05b62f68c87190a0dd42ba831f063a0c6c32d8ee900ba128479485210cde125c27987df02da3c6a142c42305090ae612980d884ef143406a416da0de09da06cc0290be60ae43958c85190e11f439580d9088a4abc14a81db0562085206cc2791d52108c0b6870501b2134416890db05fe039c07c80f523861aca0b6c7150e321bcc34584d10db205b41c6929288fb075c127814304210ae60a085f30e563214643873d09b10a8e216842f12e90a6687a8e3081b31cac1e986f301b1083e2a2858d0106441a091cc87024505060a081338be61cac01486f5240204ca0a0c2990ef20ae40a0820e830310b454441418be61cac0c082a30b9a0504219c5a115290a6615c820f0b9a0504206829903ca29e214cc20f0b9a00a43e387731ff64c047f580c502f609e414c8cb88573094c15c43e38a6a3cca15cc20f00520a0c98d834704f21992151c303094a0e245b98499064a3ca43fb8ee8841f083c014877905720a8c75483e308660e2424080dc8867295450d852d16d1) (ReplayFast.packedGroup 6 0x1a458d8597163d01a62f8811b0a721484292867b081a088c1358068807b17bc20680bd02a604bc11e8223023614e42908b730a4a127c00086ab007a2ae407984dd0c2a141c08f835702bd02f60a9816b02a602f4094805f147504a605e8153062e04a20eec8170d0904a617d82970882046c2f8853909ba148426d84f50a4a19ec5d681dd25f61ad40a8869b0a0e47742418128852f4c6c14b42fb8dea176c22382230be6046c2f885390a420bec26d85250cf61c2c395871486ef0ddc2ce85a315e9066674e819902ee45321bbc9db0b2e277218bc0bd02a6489c111811b16e64c6c000873d052f2784572829715f10c561398b4885070a0c99289a68507168c9928a2684b71504139424b8b9a10bc223824b073e49944228559264a273a125c5cd085e168c2ce9325159907561ab82ce817b054c05e81d381e6046c29c835702c107362e585970b3626c413889ae817b054c05e816b823617c49688b83039a074c29c852102a214941259156817b054c02f8153017a0ddc51640bd881e01a62f8811b085e04bc11e82230a721494355803d067a075201ec5cd085e0cd41638231108a1f143e387a702d61dcc8739301017a00f403441d58b9a113c42287c70ee64c0406289d30b3a0614568848515a901a618a831704b601a20b5c21902d61ee20a9c15303aa0a0c17c85e3088625cc2e5840f03fa166c2cb85290ef2260c4c282731295110e56e83470a6210bc2fb428382a60754141896706ee25ca141c15303aa0a0c5518cc108850a0e21785cb264a2ae20eac4b505f200a421181d5050510b621684b98b9a10345ce42838bc6111c2f9872b26360f642e5840f173a0a0a25ac447092302b41ae85f324c1110e0ba8a2e87b31bd485191b90e361c541b69274854709cc4cd42838b2e267a0a9c283128a111c141815313c210bc29882a3079317dc17c42a3885e0a8a1bbc49104610a8e11b89d285070ddc1e4897305060eac4b242838b9617cc99282a30506167406643c98b9610bc992859d05f225c21bbc3770757167417c437786ee01345574377868e14c40268447044610bc2fb801b05f20d742f9872b123233e439e43658dea465a1b1d0ef00a2012c0ad41f1882210dc0f8431385820aec347928a859348ac38b411386b6044c5a1426ba5960bec268406d886e0b1c351821b082a174c810876d01920ddc419883b0efe1ea43dc87a5047e439c18982c906ca0d8c114806d0d5e09aa1c2c5db2106434c2824379839e4a7a1bbc4151ff61c9a082c4310e621f143e38ff5048a0414121411382262c821b3c43105b3174c992415d8a72477425c815c82270d5c16c837706a20f4419983790226277c1b389d086f30de4556917d14550de61e8837906cf10bc39883670f8d0de626292b686ef0b641a8833300c60f643e3877306ee28ac2e9923f24b605ec8ec89d086ef0eac37f8a3885b30ccc1ab835106f107c616386a303e20ddc16c84e086f33dec204844f0f8e3fec0758379070a0f241e8836715ee2eac4ef43c988123dec22787c71ff603ac1c283ab15fd0e16078822114de2b3c5d589d1090a110c569437988123dec22787c7250e0de49418a2b070a28e21bccf7b15ae0f241d58a3885cb177c26f429f8bbe0dfa0f8d1f306f249bc172407d80fa148a06cc1f101b20a7a0f8c4bb098e13246e141af9ba212d46e4410983e243ba00ac015035d023629d814080d301a404681088a2f02c40b245158166492a287c10f2451142e5ed82c289ef14340a844f5823609320aac11d0bda0552273c52902b9138619c91f485df14e40b282ef02a1137e1bf89ec82ab05542e2854b01b9137608d85f10a72149464f852089b7110408d85f1049a14e429281e303ba14840a88c9f170d135e2438504878b32ac1e282e2898b4b34505437f8bda03c4110853906fe25f2260c351251112e608b8030892f076c10a4495803a0852125c53b049511f60dd91c484bf097412f87b8873f0cf419c89ca871f07bc75742ef822e0e3a176c41b10450b3e13c902b08fa1ecc5c5429f9f92130c6e8427b84f6143441b415382a6275c1a3893482a70cf426b410d82d2004a074c6e3073d025e07f832c80df0bb4177810d012e0b7403783e901d2054c09491c6815b02b44bb41378686298a077c0ef06ae09e48158b8b059e04dc04f829f23b50fe61fc83eb073510161408094811b02343ae41e986b624ba0d3c4210809067e3e2819f1cc105be057840302dd05ce384843f044210940b983691d523a7c0f49125008a078406f88d5034e00c41cc82d305f912463e384899ff61a12240c531209511ee2b6910687db10fc85642ff884e0b3407782fe83530b3412441978352065c08ac10f022a00c2196c43f0442109c16680ef069a0fb4196421f821e045410f4331909a2882104c40d04120cc4920877104062c4a104cfeb081a0cc4104924088e3213450f41f3823a07ca05ac0b502c9116e5cd8140888b107c202c35923c10f8e2d38af287a70d6c8f040b98bca169c05c43af938a169c54a427b810a01948ee82f704f600c21c7c09f02c50e361ad8fee87170f8c2d385a315e10dee2478a010b422812026c53100990a760cd829c86e346248c543318b9a11c2197c3d106f502b61a380ac82db1b1c0b642fd871e0e2a17dc71d0a8d09be019826e830310c40c042f98052)))) (q (q (q (ReplayFast.packedGroup 6 0xa9c5af8b970942314401a820b21323192125c5cb05961362086c03d021a092a03bce9706b601da143c73f0d090436143844b021a0d72143ce0d00520822141c1b10429092e01e823b938a0ebc2d18383153508264b18a1b198229c20bcc5a3153504f6163833902f21a12082cbaf05f103de52b85a31365001620d800481eb177c03080f123a501de05882ee8017002c00d80ad007a03d421b8b41067a01dc07b8a5f081a2114227817b0f8a3fd46738fe881ef172c19e84370bca04bc07b82d7027a082443e8104827b26cc2d180430886295a07bc437067a103c22787c51fea3fa42f282450f8e1dcc07b8553027a082443e80cc827b4c9451440f784960a0a03bc33d086e01da07aca8f085e0cf42e580f5142e2114992878302f63d4c53640f5951e0cf4217801b00ef11bc021400b815a00f409e833d00ee17941bf800b089603d42e582cb073e0cf421785a1081e113c0078a5481eb3a5c00085ed044210942ef819d01ea171411d858501ee0284109400b80ee17941bf833d0be6111417282f900160a1c224839f873e14ac5ac44498d96003c2d185a1135d111614b84338e563212172c42f067a01dc2f2837f0866000417285cb081e0b2c182852b073f0e7c52844338b92168c2d0932513990b962f982e50e56111203bc45b1d2e112c03b81a106bb10cc54d40778be61cac2f6844b1d2e0cf4014835d089233e467b8f9f084a177c0ce80f50b8a08ec384858501ee084c757807724262a22224c5cb067a10bc01486cb0f8e3fec1d88845264a1e0c2ac8a6a81eb3a5c21285df2072067411d80e501ee03d4224445b867a17cc3958445050e07ac54d86cb0f8e27149898a1a888b00a46a443b18d0a283209ec03d015a2a441d881eb027a3a5c98481a18a7206820f5c6f5070615142ed8569000211cc0f5413d886e179414389f316e603fc122813d0efd0a1e754842513da0184172828709a21704000870510490b9621282e4884720cc41e8ff508a6090c23e923e876300f40568a910b962654165c53105950e7e19e890f07170d9c082437f886e2dcc1c480ff0d5609143c08ff50f561f141ed41a1893202cc5b984e5022e04440d043778bda14e48ff42878a72177c1bf806125320a1a0eac33d0672299a056c07315b90276079902a80e702b401e809d0b96075420e8a790bca383451d8377088a0d640798ae500e610d43bf87fd048a17d407f852902c10dde2f285cb05f225fc29885f50ff60ddc7fa8ce315c9075653c85e507160754557889320422bcc41e87d710f10e2e7068a3a84f714c4232409d815a00f41c58aef0526120c04e839f08b6108c2f9872b04f60f6457c427b88460ec41b481db21b20d5c13d43b188962b8204ec0ad007a0e2c577829309060e7c22d809d08962be21cfc45b0bca103c21185cb005217cc39583d9073d09ee38492af052a1fd45c884d30d22454c1d883f304f5116e22d8baf1476116c207800f0b42113c1998af301621a446514483807a29e204ec4310bca172c23c8fe9048a338c0dd80ff15ea3a740d286f5035a0274109445b8b2e0be21cfcb9d12f50e2e1c58aef05522aba1c5c03d0b9629cc531829326490a2605882888343120c018410d816621e45b981a102221252066c067021a08aa04ec09d037102b656e80ad007a278453c85a30b4e033451d8af900222bca1bbc7fd083a138c51d423786b201ca066c5e50be647b42ce85a3019a0be40d5897b00562aa20eac5e5073d02b6056803d1372275c2188377135201fc49a81d5046d0dde056803d137217944eb84310b96103c5ce805f126902b601e80ad14f216742d385a306ee082451b8a33070628d21bbcaeb15ce0e0c57441d581e60752056c03d015a2c042e58a790bca0e2c1bb85a30a822ba4218847908b511be34f8060815b17cc3bc80ad24c511960e4877c88871a7c965439f92fe00ac557426b84420a5a11bc237138d01a61a18a1c807b00f41d9839e807b09ac01e806925422c3a135c06904d626220a3c5cd028d09ae135839f17aa01a400d85e302ea2904298904b15710e7e034803d161d0e160158a1e84d701a413583ab13d109ae034803d161e0c3c11185f304d6168c2ce80cd052e2c6a193c5a7162909ae49b89c9198226aa0a3c531028d09462e5853103f617d434f87fd1052445201bcb650c52031401b406980d205ac034826b00d200f44ca853104a217346608ac70052489423285f484a30944135c301034202ac10b42519c1a293a034c03d00d209441d9805f149d094601e806904a227ec1288a4f050a06ac2d18b3c84a309ac12843178b2e26c2128c41d0be626dc5fb815304a10bee3bc89d284d70a1420e823904d637da142c59d0035094606682398bbe4444128823884d7088c14b406985f600f4034808d876627ea034c2fb007a088c1d9811b0be214e426e80690a42185433d86b50d360c5c1358e99050a2cf489f8597011a2d0218bc53900d20c5c34286a3107a1db422980c5177a0e1459e431787662b1a17dc2fb0be60c5c0a980cc862f006c2ce859b140214d405e42fb84460a5c014891905f633044a242fb9982267c342881708dd0a5e39e8001005b14d4193802c82a71674094c597140902f62ce859b04e6280201ec03d017a2b72034c11b228900f60a9816b007a02f40a98063148100f605e8153007a) (ReplayFast.packedGroup 6 0x2f8c10440c986ea003c0058597006a00f454d40af806a0dd4007803d14e100d6014803521ba02bc06e8375005200d40ce800f001601cc2f9810f13aa0322087c4250aea1cac1ec40c98b2e267c81a8ff50f8a08c406440af806a0dd4007800b00522e8405740dd86ea00a401a819d001e01cc27780c5027a037201ac5cb00690336244877e806b03741ba800f00e610dc00580350b36165c0668419021e0cd41828b710a52296c1308a54821f29240878a46819b0dd4007800b0b2e01cc21b85e3005207dc20d80cd0d09043e37a872f196500d61ba800f0016165c20e80dd005201cc01a9135214609a41af82c7086e086c20c87b90f4208a201ac41d006a296a085cfe712d903761ba800f001601cc01480af23ae0b2c4b840af8aea02ba068c02b128d0336419883d1fea114c1218ff50436091412f80cc801f17cc014800f226a1bd4068900d056e132a068c029226a0a040d286f507f206b420e843b21460db41b580dd01aa45b2064c5971679003e0078e0d005102be568859715a9019e03f85cd086217941a19327108a1f143e38ff50ee63fa4122931700ce05a406880c9031a042c3ad8768801f043c057810f145a043c0bc8029035625c45688431083617942e5800f0b42065422787fd0bea1b1c314842301662b2a0d5c10f035605e40878970835747ac563419588361dcc7fd91a90455043e0bc85cb04a600a40d58195142a251c2cb91eb142e28440878181264906560d582531536094c0bc81ab0b2e16844b191eb038a065454a41c5951e003c23b9326832b00a40598ea903e614ec24c8195225906ae0d581790b96254c8f586d3149d06ae0bc81c503560d9c59e41ab8bca165c2d081ab023a0d9c13f8529168207262f6852109322cda0e2c17923d6267c0d5c0290bca165c2d089a11d2e043c81086a303d61db421a80c5084633fc051899a82f305e42e581ab145a179429885f50ffa1dcc7fd923f201e156456841ab88aa05e20cac4e90c9203720bec5e5090105e60978253041104a690b802a821f1c2423a40af84a629c204ec1c902f9013e17687fc8053013c1ba801300520d34166809c8053013c1ba80130be604ec0148433015d00a61ba8013009e04ec17c85e301be00a43bc85cb0252043c0bc89eb04f624ea0bcc5cb0bc60fbc2f1893902e711e46714129937a24cc4dd842d1349037e2ce83750026013c16682f9069a027205cc15304e901de50d8963243229c2027c0b9009e2fdc03b805f025101de05c8077009e2fdc705817302f2065481c842504420dd400981ab087e0da489280df038a0e6416980310542101483e41ab8b3a168c59441798be6092c2cc417386ea004c02780b917ee05cc02f817880ef013c05c807723da17944e9802b128904a62f2812904fe274a03bc04f00ee013c8f680b906ea004c0d5817302f3172c0bc8abd03d71794015898c82f306f43be81298a62136205cc029138a00a402780b917ee08dc0148375002605cc5388685107e1f3411385a3151902e601489c5009e02e403bc59d00ed02e601481ab02f1013e02785cb017200a44e28129135a1b4c4d3412993a60d9c4fd40b98052013c05c93151412274c4db86a304fe224c3b685291402031439c81288173013c4e98375002600a44e285e5083a224c500843b03d5013e027859d08c5013e02785a315a21bd490092ec809f08ec1ba8013051e179416b86f524020d94027817b021a1dc47fa80b885af1a144198ff51156168c59541eb83d61162147c70905d508ee014823b262a29c413f88930a52168c2ce8a97142e09cc549423b805208ea13bc1fd135d092e21885e508ae102c2ce828e846f168c2ce8a96844f0604993410f886210d44f540c385a6043c07080c283fb04745b941eb96e60c7c1c441cd8bda09da0e2c36907da00cc1cc410d882e1734115404382c613e40ad402986ea094c009c03d015a002c01480430bc604348f685cb02a6154c4e284370026178c2fa8529038d04364e2810d039a1dc42cb8a0507aa2f340bd85cb247e0b2c498410d938a178c0868ff50b961fec2cb85f50b36281429481c5038f02f44db41c59a7a337c66d80c5027a2732009c7fb0ffa3fd43b982431a4621fc4db81c7038a004a0e6cff5206a2512086cce3111624e2023c5db022e04440a884d70061010e2ce800a8053002c056803d0b3a27ec02180470051041634882c2808f086c21785e3067a165c2e5840f0d9611e45ac87c71a46090c29487731ff61cdc06681cc8053178c4d285cb0052103436581fd0f8e166c2948ffb04e226fa021c9fb17ee00a4217833d0b2e011c021846f127d00a62cb89c0801700f40058029153e04340f5810505f20d642f280f30a2a392434f8a5f03f614ac5a441eb85f201dc52f8a0904ea169c29c8314821b00f4056800b00522a7c56a80770b96107401a8a5e80ef47b400d4035882e0b1c21b821b204220cc41d883d0f721e94229835f0452483c1154029801600a403b8034809f28b44498a54806b02b408680291c1a112c01a85cb0596267a01ac5cb086e179416589530b42001412280ff16e6266a014c00b021a00a405681eb06f610dc8f685e5083a2dcc07f82450efe3fec3428919046e37da014c00b015a00a420e85ed049615142ed8297005a089c1fd83f5044a1bd43f08c5b07321164027863f20ee)) (q (ReplayFast.packedGroup 6 0x224c41e8453021a05ec43c8bdc80af001400580a71b5a0d6c0588313000e47640e881b700a2015c0ad82c3023a04ca053c49703b61c2414a87f508722a9c05980a706f2454c2b140cda3da0012051c87901664b3c10a817103e9001e0588214800b001c0028ac6800f001c00b80050251001e00280071329001600b800501460d2453840a3800a001c4b8406d9fea2e6c5b940058552001201ac0b70a1613aa002c06d006a0014110801701460a5c064c1cb0055028e01a8017262a00aa036c035000e005c2e485f30e56019c2988341264a0a1c0c08687255d019e2cb801a806b001c0028221002e002c4ac803512c20a5c00d85e30b960d0c3429325112620ec1ef895f0f4a34643ff40358b961ba407583bf107e256c3e685970462006c1f28956800f00144bc83eb13aa063c88280f1175614e48ee815d014603d2002c0cd006a001c07f8017000a019c2f2806d019225ac298810a8193051c13f88930a520322036c067002e001c01a80cd000a173407f811d019e048c15c8b3680cf005c0038035019a001407f8a67028e019c4ae4005801605a40028ab1255a2b02002c0ff028e001408e8981255a2642002c005255a23fc574833900d900162f28b09015a001482b40478a72011a091c43715dd042e13f8ac6819f14e40888117008e024423f854920b1033601a8017142217945118123002e00d450885e51446001c07f811d146210dc0668244806b050401a80cf0bca001c07f8431048a3fd43e2877f0ee63fac0bd807f026e002c4b383a112d22a9c09c810a8283033c01a85e5000e03fc21882451fea067a067c017019e29c209cc59b0035033e00b8137006a002c0678962826f00d40038137023a10c420685e501fe09147fa87c5089e1e043d5877f0b9a4b5c11680ad0d820f6a09bc035000e005c08e813714e204742e6801700160a4c73087c70ee64c040628a8502f2176c1848b86806b001c07f800b006a06342f28431048a3fd43e284710812113c1a18ff9129100d609c85e5000e03fc21882451fea1f1400584710812113c08e80348273005c5068007023a04e2064c273131d001e0648ac70282032400381510bca12042f2800b130209fc294852b131e4ab4139899082a305040648017000e33044ae4141802e032450885e51446001c091c02b12990326064812300fe005c0058a71019f01fc20685cd019e48641a08b6d0f1a1ddc1ef87a505c62a141c090228247048c064800712e2002c4c484310b9a21341a187c716ba21143b9852b03164c0409ac99b1a32267a091c007002e258a064c00b019206340918a1f068e14c420485cb0609048e2e5840b086217945ce40c9802e001c2e589470da62522003c0c9000e04d42f9872b02462d0412d859b166d03260038a4e80cf485c13f852b04b62a2a003c007032a04d403380c902a205ac2a0814115a905ae0a88001159614ac1038003155505462cd8acb021f02cc23f854109ca345424d80e102a215240b540c9832a0d9c033c2a91459001e1818195026a07dc2f9810f000e1cac0918ad50a7207dc003859b0191001e20685cd0bb610c42f28553025e019c1a1884d108a1f143e3818902fe3fd43b987a31fd20914980800704ba09641e2410f832a179409a800b0552172c50f810f0bea14a42958289144904e650781390461065609a80170be606340ce81950a721cac1398123152a166c23b419d802e29c20cac5cd2649063600b8a1a827304e43e3410f881210c43fd88031fea1f347f483a1021e113a0b5d2730936024209ac18d02d6077c09a8a4915824b145608017151a17940ce8b3900162c24209932302f606520cecb7311262cca0cac017151a2ba429c84370bca002c2cd8b330166410c348821317b613a415f81bb20a20ef41218f610efe1b8c7fd8722826b16842cb8195001604d43bd883f033a2dcc8108abe833b1a145614135826a17445b98b0a832b291c5b98a4a831b05ac59e816b001616842cb818d0a7206545b992ad161506560e48b34831b165c2d08a4703fa292a04ec3cb013905ae0b58195033a06349568ad0833b002c1b38ab50b2e168455b8b73156506560c68a270b2e16845148b7314490636154816a821f06ec087416b802e06340ca813702f205aa0cac017031a05ac54d80170ba2165c2d087730f8e0654204844f06660e849938a6d171e29920cac47716e62a520b5ca150b2e16840b5418d801629fc2cb85a115022dcc53e4179852621140c58a9a826f075409b416b94262dcc50b416994f64ab454641399ff60ec2087c03509820cc2064c273159502ae2fa859b0a520a8a034c02b1459005e034816b0be2094c248843d060248e400b80ab027102be2948162809302c41ad868d0625008e00c819b0092008a034c17500d202bc2e6816917aa094c064810f167905a6057806901922d3c56885e30901043e568874315f10326034816b133d02be52d806980d2094c956803c80d301a40398bd5149d01ce2cb8a5e80d3094c01e80690812111c0b58953066e23942274069885e28ea01ac33d00d1003e08e815a8017172c01a8375001e002c01e8073015e03242cb810f06ea003c005859b019201cc0578035007a00a40d286f50dba3314545410f8dba2a32064c03506ea003c005803d005203248eb80dd8b2e2a6a064c375001e00d401e80290192) (ReplayFast.packedGroup 6 0x17d43fe87731ff648fc391817b0dc633140364081811a000a038c297141101ae02e8003007a00b44db92ad140a176c2e5842f019e01ac50480710bea14a405e406b800600f420a83750a8a0af43e39237091a113202ec003000a4a84059800505f2178c001803d082a172c016805d085e2e74059800505f2178c2e583750262254c06780aa80bb00b4001803d0166001417c8597167a176c5278219121226542f184150b9614c42fa8c990ffa1a843b982ed16ca48fc2a182510a92032c063817f0f3e121c05d84ed00ba124a016c003044600b406b806b0102043415783071411020621785cb128a0cec5b8869f052e0ca400d806d8b362802035c30f13f500b6001803d01a628142cb80eb141220fc04087cd13f608c417d4003800600b405989c50b462a6c023859d153d000e001802d016627842d18af900d628ec00883e280d7000c01680b313c2168c57c85a700d62bca009c0471365000e01680b3002602b406e859d086e02cc036800300220c9a001c5390836172c2f2922f0ee21dec7fa883f0b4e091413880ff0002000c5a4406d8bca168c21b80b9163648bc1bd806d0ee1037605989e9255a14e450280bd04e62824500855b052d02b621b802d0166004c056859d01ba297c2d1804714b503762e5822123da018434f80e9045e037414b8b4081d3172c1d28b0e81bb172c2d1822f167902b62e58437016626dc8f6806113f61a7c1d24047852e08942018047000501ae0788310805b037417c800500d602b454f802d075d03762f1806b020e14c405680dd150a002c01481a519be172c50d81fb0bea1a7c3fe87731ff62d9480780c501d1037605680dd0b3a271206ec0ad0bc601ac083853101ae286c2e685f50ffa1dcc7fd932302f6403c3718cc50b362a52035c0dd05f20014056806a81bb02b406e410792c602b609681070bca04cc57c80ad05f22bf4557848104d628ea056c12d020e04cc57c80ad026b16744f040ad815a14c42e585e50bea10543fe8ffb0e461b8c3b980d7147648fc0bd8cc50b362bca099c531015a17942e48466825b0f5c0834129805a2952083c97f0bca041c17c800512e2251409e88930b4604d2083c5970b3a267c4a2800520c2254c2cd80fd8022266a071c5cb0a620d1c23485f4803f007c00240d7a0c20012069c779000900be1b981970659007e069818f053a00bc00f80e281a70b9c06b83f1084e08cc0838450805f17c40cd818f053a034c01740718bc62822011c24f01fa075c011403f8446176c038803f0a8a059c096856c824701d40f6410f87d20f0a086c0630a72165c05981c71409042e2a08264815f02bc0d040df815a4ab457c40b3800a0d5c05940d18dc632ca059c0b30009033e20987fd1a4e200a057c019015d0336058853909a902ce07985390a2d02be2a682ac814f0d5c12440a38b9e479a003c5f1000d0206210823880ef045c1bb40698bca4a5a033c34d05fd015e1a681a880a302b456d404f83ee037a009c37500250126111849c802f16cc18e400784460b82002c017000a01440038011159500d629485f50ffa1dcc7fd8034806f17d4128804e802f014400b84a50002056409c4017802e00140288007021e14e400081590bca17340058acb0a56166c2fa8f01027e2ada00bc017000e0014028825b000229a42cd815914d90016002805117c6001c5164035806e0bb2003c051000e0044024845500a2001401a8be312a500d60028007001600d2003c04900ae05f400380671335015e00380490bca00140288be300ae019e02485e51125015e015894e800f001402485e500a2005c005835b0162019c203800723b206ec0bd80570b9a08ac3b887731fea1ff412085f501fe02ba02bc051000a02c4005835b06260a3400b806707d6101c1f3804917c629541ad8be31482001c0dd80b10bca086c342859b1066297c7fa87b10a8a125c522843506c2091c3dc83b701fe0b1c37c815b02c628ec0a7905f0a261632024c05100ae0044024800500a22f8c00b80b280af0124002805117c6005c54a81dd112616b403b4049800a002c024803586b61a4401a4049816200141ad8dad00a22f8c00b800b00ae001c8ec8067010205ec1f483e70122012416187110d1e1a2c85f804500d2419434280a7107a4c542298893021a284a034c6b10a1d01268ec80b100ae01a4061804880d30aac1644067a3f236b41ad80b107a60c4c00391d90102068c0c981f520ca04cc309888480a3014456880cd00a2019c03480cf014503360668068814700142e4800b019a259c16580a2806b14ec01a40cf8bca1724235897080d3014403492ad145901a60058ab880cf0674028c051002e019c064405180ce01444cf406780a2033c034800500ce0f84882904701ca0ed2051c025015901a602880d10216028c95680d10216179403440a38bca002c24080a28217002c028813081a3014400b800b150a4ab4059c0b301a1033e02880170b42033c22a8a9481eb0c6482340cf8b42266a059c5e50411028e1c2894a80e70a0c10b405786b60c4a028c00523da015c07a80cf0822005c0058073255a172c2f280510146224c5a240a38b362f72039c07314b5014605985e5014621e410a817b0376073c0db805104561dc43b98ff50ffa09042fa80ff09cd03d600b8a9b0b2e2a7a067c01700162a1452085e50d0a))) (q (q (ReplayFast.packedGroup 6 0x2ab209ac00314ed04ce00189de8263000c299412d80062d32094c00315c5046e0018a42821b000c581410780062cc207fc003133903f60018a9881f3000c50140f780062cea075c00315ed03a60018ad281c7000c5a940df8006286206ec003150d036e0018a8281af000c4fc40d38006261a068c00313cd033e0018b188197000c58640c9800627ba063c0031415031600189b4817b000c55d40bb800629ba05cc003158902de0018ace8167000c52640ad800628fa055c00314b1028e0018942813b000c51c409780062bb2046c0031695020638e871f008901f62069169249d01c6097841f06aa4a8482a90c501160fc41f9807d04f24c1c52e839700e2064438991b7037101f6001808b25420d543bc807d011202dc03f833f1dd62a845308b211696040c94191ba80ff000c57f407d8ef24a8482a808b08560d540018aff00060cfc7758aa114c22c8408192830efe2dfc10a4071a0563eac38980f880df01547bc406d816214e40b1406b81e62b7a033c0031685018e0018aa0809f000c530404d843607c2020c003164203ac5a8403da0a201f483240378006261c4c9898b0796000c4c3898b01462672008c7eb002100d60018ad680230044012802c805f000c020402d80060ad4002402b80060ad44c940118fd60042014c00308b900460088003003e1174002401f80062c82008c1750fd6000c550800315fe000c00282f30006001408185e7082a1de4005801301d620cc7fa90d7166210e449783330021004e0018b508023000c21b821b106620fc7fa87a7048e06ec1d487c1058e2b5a005c003056900164d180038006094c0088005001600a4001813b0be602cc00f85e30e563214643901f0026258c54881810971004e002800b0052000c09d85f301661cac6428c87203e00442e5801f0bc6004c0c0807f02e62632009c0050052007c059800b000604ec4ca827b164900462e580050052007c2f180b30006002c09d802b12a6286c1fe8a4e800b0014059801113d2168c58d859d008e2c7a002c005002200ac4c48a4113d233041d58ab8800b007c2f18013000600141a5841f0b960044015898905662902009c02b0022000c4c48a41161e01fc1298a848023004c008802d0b3a169c017825b008e2d22017c02d002200bc00181fd091d00be05980b8805b004c008802d04b6011c059931e805b004c956801101662812009c0110026169c2d1859d005600b4085804714a500b6059802b000601340274013802200ac059802d021626bc2cd8012805b02cc0158003136200bc0274011805a00d49568063006e0be400d803d00223304976403d80060dec677803c806f17342f1859d0b36054c05e8a010bb614a423f803680c700b401a802b026225142d380fc806b00ac6fb89b70b3a169c094801a805b00b42e6801f0bc60014001806700c6019c016801f0b36178c035803501c62cda01ac5db0b9a007c2f1803480d7019c016801f0b2e178c0718b3c80cf00b42e6801f0b36178c01581311336176c01ac47f006a09ca031c34b083e0aca016c01f0b36000c002802b14aa022c01584150b96007c2f185f30e5600b42fa87fd1ff60344391404f81ee167418b404d83fa2942017c5a104ed00b62988952805700ac0168063000500ae016802f0056013c001859d0b46169c58b81fd162100b6016802f0056013c0268a8508aa1de455c404d805e00ac0278988805f000c017804d00c703c4061897918120b72026c02f04420a5c026801a805f00ac01783d100c61de42e5826715a1018e2d1802a80bb0004250850d023100be0178025000500f60648ad0805f00ac2d181f704422cf40178b2500ba03c401e852b1a2a2cda01ec5cb0056000c01e8b410c4a122c548403d8bc609fc01e402f8056168c59e81f7044200bc02ec04d052e11b2026c59d005500f63bc8ac6805f00ac2d18b3d0bbe000c078806f005e485c563889306222cda015c0d300562714016c253000500ae069802913d200b42f285cb005627ec2188808805700b406985e5007a00ac4e9403d81a600a44f48415005a000c166834b1a061a7c29880da805b00b405991ed000627ec01e8a090c4a271421885cb009a4c944e9404d8006177c110805700ce00cc0aa403d805a02cc01489e923da27ec20480030bc604344e2809d086227c42e58479264a347c04b89d2805b034c4a2401f800a02cc17c4003800600b4111801f147600f409a8afd052e037a01ec02d0006007c51d85cd0be200f4111800501660be44bf85e30b2e14c457c85f50ffa1dcc0c380c51a2a0004839825101c6121c1808aee803f088c00f89e10b3a168c57e829715f100b6026805d025e000c01685a30446018c17c801b052e296c6608ad080c71674016404d80060c3c01680030b460174026812f044601b2026c12f167a10bc19d804d0a620f24568405d80ba000c01685a300c6111c0fb822307660a5c2ce846c80c70ecc4cf405d80c6000c01e802d00ba000c01e802d0b96168c0358003007a17c408d83a709ba14e40238521065219ec97d824d0856167452f8257168101ae59e83c714b5018e035802d0006088c031806d852e0a12035c003005a168c031899e80bb172c4a983c7132900b6001803d044600b402e89b7255a281403885e300ba00b44db806b01022514001803d255a281420a85cb0a62) (ReplayFast.packedGroup 6 0x13e427985350a221a8c04c4025a08e03943ce84210f9e0074097830f040a00947d5402f88421f3c82385df05be0224097830f0b8215340e6811900f612840468711005d026e82380e508421f3c044809a819f0224105805e812b05ac08180628063411c3ce87cf01ca05c4865803103b20042049c09301a500de09a8007025100b616880952219001e01680cf06aa00b40678037031e0014187804f00a203a402587b50d3e110400340cf805a0c3c0278035031e33040024037806e00b60c7802c806f063c01b830f02a500ee01d80cf0259012e025804e81ef13f427b40d586aa46b2069c0f71f95034629c8004818b4c1c1c640038fd6000a049c0c5012603046e340c59b9e03547e340a59b523c6c0528f28813302046e680991b89020604080cb1f89016e02d8fcb01a2371a02dc05b0102374a05fc14d0189027604e80bf1e26024c78f40bf81a602fc78740fb9136013c77d839502e502ce1ca801e8097060c0484027811a009c05940078be2088c1ee92a720e6001c2a4804b0499037e0c780df01f603f40a98a9b030a04943da86e30d3e1a8c40d80ba81fb063c0fb804702a103ee0de810681bf046c0de80de81f3022c094409d9e3a3c4404e8f2a81ef374c0528fd081d7063c00240e98fd6031a05cc4ef258606d2008c011003502de05b80d100b636ca05bcdb501023e82055cdbb01a23eb203ecf071b4a07fc746405f9b320804743400380060d6c033400380be000c2e78357085e4c9401a405f80be063c1a8813480bf0d5c00185cf00be10c49928351026d017e0b580668007044c1ab835b031e000c07b805f0155000e1ad8067031e0d44001833306ae0d6c0898bf700fa02dc16c804e816f063c097813d017202ec516838b0bce011c07440ab816e02ac1b380fc81b3038c031807f258e031a032c35700c90206261808081af14bc04040d5897e0202069c4bd010103462648080819f167c04040cb896e0202060c4b3010102fe2588080816b12bc04040a5895a020204ec4ab0101026625480808127129c040408f861e018a042c41302b900861ab8100802b008400a406f95b243ba02dc4bb0101011604e818080771694040402f805e0012015c08f0101009e01380cb0066016c42e806f099e195c341811f054e00ac0b18004805700cc02d885d00de17a42eb84cf0bf5009e013865700b600cc42e80cb064a00ec190869d0d06011406a811d0a9e00ac0024027804e00ee27f803300b62174153806f016a00cc02d885d054e01bc06580850a36133c2fd8004804f00cc32b805b05562174153806f019600ec26784a50d06047c01340858bae13f407540278a3a061c0ac8027019e024c042403ba0a2034c065803300b6217403784cf094a195c341811f054e0aac06880d90076147406b84fb02b2009c06780a5010b04c43a580988077016c42e905101a20ee415280cb006601bc26782a7010a0aac01880c1007602fc5ed83910e2d02fe05f82e90a12175c075c0b50009036602d8657006605c400e80c100760bf48c0828a81af05dc8a840d38066016c42e847f00dd032e019805b10ba01bc26786570d06047c15380cb1ad9034619183bb20a1033e6da8db70d7a36e2065c12f00b6217434180850cae00cc06580bf006213f40678e4722a2153c28e826c819f032c27e8085017e03ec0a58bda8197016c42e82a70066195c341811f00de133c71640c58362039a032c06504f9024e1058092813b082c04e40b381b213ac04040ad8a92098c89840a39de63cb43648f34813b080c6c84097805e36b400240918052007a046c4e902fe02063f5808c80fb044c0b5835717ee025c09b809d031e0d9c09a40718bb6054a028c0cd00e20012025c1e30371012604082d4807f10ec1a9845907d60bc2015c5d70cd500360068e5f040639fa011c023061e002c0254023a44e00fc015804b0092008c111825300fa0a5c02880f901560554660833f016e0d54051407da55a03141be811a80a304cc0b380ea807f012400f402b809601240118253244e00ac05680d100a204340658091085e0f3c03e803f019d00ae0119227009200ac06280d701920e4c01f80f88057489c12980b3005604fc45b40b3844602cc19782970155028e14b906a8123014419d80ca8097063c01180a30092034c111922702720a5c1be80fe8093063c01bc0290009008e3f58023009e43dc03f824f03ae08440908143024e0244968817b244e2f5401b824f03ae0854108804b24420fdc02485c702f6064c206819083272f54015419190b60792015c02b031f063c1d98066831f0644217818f05b2074c01a418f809e017c0c7419184a601fa0c7c1130766094c0e981730e5613747d7818d8d4600d205ac5410169062e0e1862883130d5c81b41879f6e061c7e186c31f81061e7db81870d7a3efa0c3c6b91f6d060675882011b7905fe0bf84c9098e12bc6e5417f835e133425b8fce82fb05ec3da417382e602e419e813682f30f3400f417582660ce409d417386720d0c04b416d829a01ca0b5c34f05be01fa0b4c61311f9059e094837d00a105761b08183070d05660b680270d821b247f2400380063dea0aac00308bd044e001811282a7000c1064151800607020a7c0032591051e001917a8283000c94e413f8006363a09ec003118904ee00189d08273000c4c541378006)) (q (ReplayFast.packedGroup 6 0x8405d40198032008e00b800080330024155800b000a000c23087130189005e00580050006005c7c1801700120a6c005800500061cac07d801d01de05ca00bc00905360e8c00b801902e60024155800b000a000c76082b11df63bac6cb871300724c0c77b40198ef2005c00482ab009e1cac386801e802f005c04b87110e26002c00281e9009e0024158800d00064784073810f02f60d8c87781b30f6a02fc02c869f00f1005e00680e8801f002c002800302de0002006c009001a0ac40058005000605b400d8164801b002c002800300d900260058005001202a415b809f001a1a3c0078001083e019400191ed08c2022c0c480d50e260fcc983820f05ee054c0ab814d09fe152470e8568801f002c002802d014e013c946872b0e1a02ca006c00b000a00346d6800900160014007800d01521a4400180170ae6008c8c981731f4a14e405a8fac802f00240058005001e00340548003002e07843848025022a4b0200bc00f001a00240058005016200445fd8123044a0dbc00b843f0049005e008800900160014007800d0d161a3c15b83c100521c3c017802500922754214400f8002025c006c00b000a00348f6872a801b1c4400580050006003439584391fe10036004800b000a02c40748009056e1c44389800b000a02c4007804f001a041c06f8017006a1a8c16d876c802f0dc4749400d8016001400183ad017a0324351817d0019003e008807503de418c1ce919702a5002600c80170016001400182bb001200cc17a800e8067002c0028003052249b434c812b0001006600b800b000a000c15d80090e561a4400c82f500490066005872b000a000c0b2815b0a2213c405240178016001400182bb0012005c148926d0d32480c005800523da013c00180430522118434f86870e261a4400c818b0a52059427f8073016e05d405f807c8033002c0028003008647b4008853905de059427f88d100e602dc20e8f8306d606640ba86c107360a6402240178016001400182bb00120bd456f40098016001400182bb00160014001806b0d22002c00280190022000c29c816502c6014c0708073023a045c17786b30012118420e8f830e221c4c1cd81991ef2140c05b8017007605d2004c00b000a000c0048173006609bc05b40338016001400181731dde032c6cb40198c96002c00280030516006417740318006058a017c39d17f607e2015c01100c6007c034821c80531c0c8a1402380062ee410f9288800f0004063800700fe1cac19e801c800f004403180070016001408e82f103ce0ffc01a93250afa173c0df8013052e038a000c72b0002002c00280030a7200a40798023009e059445782b70e1a0b3c00f402380160014079853900c239f4011829f080200cc05340238022002c002800302a207bc0118eb70d821b2475d8eb9041e015c15b8ba68053019c00e8343006900960b9801c804700440058005000605441c7401d801600140018efa8003002c00280b100460074005872b000200140668003020a0b0c41b86770d1e14e404980350d46009481e84ff174e00f2012cdd51fbe03047e94023803a002c002800305750076005800500060074160800b0e56001429c869100160014066800316aa05cc055401d80360aac013401b80160342000c72b001600140668539000205cc00d8b73022202ba000c00b000a01dc29c85ed000604740fe80010162057c07b805a8037000c05880aa8023002c0754007829e001c0a0400b803603a40058023003a002c097804f002208541f080a102310076005809106ea04bc00e804f0016008e0288cc1006900762108be30061006e0058029004607dc00e804f0096024400d8025068a0cfc01780350056107c08487b506161a7c3ba87af006e0214134925500fd00de06e8255025100be00d8025068a0cfc1d18007006e022c05d402b803a012c048805d1ccd0096011801d00360094031802903ee012c7328007087a04247084025803a013c66083550069006e014801d0122012c027812f0046006c0fb823d037e0094015816b0ba62c72012c02508720ccc1a28459083e00d2015ce8500de3992012c01d025e008c00d8091009e06fc2f3814704390076014802303ee0c3c00e802b02a207bc7428345067e00d4743817901f1008e0118063004a1c240fb802f0096013c2f6802902a601c409285450dc611ea017c00b005700744974025801600a400f810706c20f340de814704360df420a8013004a0c343dc807f02d60b1421d8720804b1dc4185826b009d007616f802500522f8c0b5808f086e0c3c04a8333003a00ac11f81bb046a035c0a4802f0ec500ae5f18040804b0c3c04a8333003a00943c0876524d20512012c08f02d600a41878355012a0c0c0978333206a006c0128e2f006a013400f401d825e0c3c04482df003a0044074802b00be01ec0b580e7019e05c456c80290172023c0f783a30206020202fc12f003a00440748089037607fc02f40819f7206c471180831c564ae4719407b925e0c3c16f812f003a0044014801f03de05440748e8700bb0f3408340418efe00be7fd8040804b0c3c110879d052e0c6a00ec2df0bda177c3bc809b003a2dcc015813b004a01742904025a08e177c2f684f909e60004351850d01ea020200ec09b208e039421087cf0f3a1de416f8089003a033c09d8025005e) (q (ReplayFast.packedGroup 4 0x2c00291ed02a6002c00280470001001e00d8066800300340fb8001088e001a000c067000200340fb80110016001401f80090ee23fd406c4009801200040058005034e013c001800d0616007a000c01d001a07dc008800102a2051c001800d0016001401591ed009d000e004800b000a000c079902b07e63fbc00780090016001400180010e5603bc07d400fa4ee003c004c18d0016001429c8013023a000c0b0800b000a14e40018013002a002474a8000801300240058005000600fc39588ae802b002c00280f10a72000c0438013023a054c00a832b261a148c0858054802b002c00280f102a6011c076801709fe14040b485390026030c08e800d03ee002481e80190c9a02b48f48571002a128c04e40178016001429c80168033002c002811d0061005e004800b000a000c0514013802605cc00c4013802e013c01a800d03ee0044005800520421a8c41987b51fea061406c8047002500760088062803700340fb800680331cac00e4017801647b4002400d81d200240058005000602c416082c30036009a004c00d01d2008c005800523da006400f804f06161dec41f804f0306009400b800b000a037c00482ab051a0c2c3da90210ee21a7c3d88021017a0f3421a91fa804b013c00c800905560044005800501b6060c3da869f0d46) (ReplayFast.packedGroup 0 0x3f580070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30435 : (runProg 6 (evenMask 217) (s30435,get4 s30435 0) p30435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h44 h56 h62 h63 h64 h80 h84 h92 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u44 Z574 44),(R (R Z5020 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1497 93),Z6186,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z4118 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z924 84),Z5241,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u102 Z1750 102),(R (R Z6344 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2616 113),(R Z7271 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,Z4527,Z302,Z302⟩,⟨Z1147,Z5592,Z1147,Z1147⟩,⟨(R u102 Z1970 102),(R Z6500 u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 Z3028 124),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z466,Z4827,Z466,Z466⟩,⟨Z1322,Z6014,Z1322,Z1322⟩,⟨Z2229,(R (R Z6733 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3464,Z7554,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5090,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R Z6230 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),(R Z7035 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4202,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z979,(R (R Z5306 u63 63) u127 127),Z979,Z979⟩,⟨(R u103 Z1809 103),Z6384,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7317,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4671 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1186,(R (R Z5646 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6556,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4893 u63 63) u127 127),Z499,Z499⟩,⟨(R Z1359 u92 92),Z6054,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2253 44),(R (R Z6787 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3527,Z7644,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z746 u16 16),(R (R Z5126 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),Z6278,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4332,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z5457,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u44 Z1832 44),Z6418,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2850 56),(R (R Z7399 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z369,Z4745,Z369,Z369⟩,⟨Z1215,(R (R Z5742 u63 63) u127 127),Z1215,Z1215⟩,⟨(R u102 Z2069 102),Z6594,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3335,(R (R Z7484 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z522,Z4930,Z522,Z522⟩,⟨(R Z1408 u92 92),(R Z6098 u64 64),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),Z6840,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3596,(R Z7719 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4012,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5186 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z6310 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2578 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4426,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1114,Z5525,Z1114,Z1114⟩,⟨Z1863,Z6460,Z1863,Z1863⟩,⟨Z2942,(R (R Z7418 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z403 u80 80),Z4777,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1255 29),Z5974,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,Z6660,Z2171,Z2171⟩,⟨Z3392,(R Z7516 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z554,(R (R Z4978 u63 63) u127 127),Z554,Z554⟩,⟨(R u29 Z1475 29),Z6138,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,Z6903,Z2382,Z2382⟩,⟨Z3645,(R Z7814 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u44 Z581 44),(R (R Z5046 u63 63) u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1501 29),Z6194,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),Z6950,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z141,Z4134,Z141,Z141⟩,⟨Z929,(R (R Z5257 u63 63) u127 127),Z929,Z929⟩,⟨(R u102 Z1757 102),Z6350,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7298 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4549 u63 63) u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1155,Z5601,Z1155,Z1155⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z6516 u92 92),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u124 Z3035 124),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z476,(R (R Z4837 u63 63) u127 127),Z476,Z476⟩,⟨Z1330,Z6024,Z1330,Z1330⟩,⟨Z2234,(R Z6763 u64 64),Z2234,Z2234⟩,⟨Z3489,Z7559,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z671,Z5096,Z671,Z671⟩,⟨(R Z1552 u126 126),Z6242,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2518 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4226,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1018 84),Z5424,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1820 44),Z6392,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7323,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4691 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1196,Z5687,Z1196,Z1196⟩,⟨Z2030,Z6564,Z2030,Z2030⟩,⟨(R u124 Z3309 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z503,Z4907,Z503,Z503⟩,⟨Z1368,Z6064,Z1368,Z1368⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3538,Z7662,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z767,Z5141,Z767,Z767⟩,⟨(R Z1627 u16 16),(R Z6290 u64 64),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z7086,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,(R (R Z4366 u63 63) u127 127),Z255,Z255⟩,⟨(R u29 Z1057 29),Z5466,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1836 44),Z6432,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2859 56),(R (R Z7403 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4753,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1228 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2116 109),Z6606,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3352,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z531,Z4953,Z531,Z531⟩,⟨Z1412,(R (R Z6110 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6848,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3617,Z7742,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4046 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,Z5212,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6318 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z284,Z4450,Z284,Z284⟩,⟨Z1128,Z5535,Z1128,Z1128⟩,⟨(R Z1869 u108 108),Z6472,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 Z2965 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4801,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z5984,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),Z6680,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3412,(R Z7520 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z558,(R (R Z4990 u63 63) u127 127),Z558,Z558⟩,⟨(R u93 Z1485 93),Z6154,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6931 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5062,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1505 29),Z6202,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),Z6956,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4152,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z954,(R (R Z5267 u63 63) u127 127),Z954,Z954⟩,⟨(R Z1787 u39 39),(R Z6358 u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4562,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1167,Z5610,Z1167,Z1167⟩,⟨(R u103 Z2010 103),Z6534,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3083 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z488,Z4852,Z488,Z488⟩,⟨Z1351,Z6034,Z1351,Z1351⟩,⟨(R Z2238 u108 108),Z6771,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3496,(R Z7577 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z715,Z5104,Z715,Z715⟩,⟨(R u29 Z1556 29),(R Z6252 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4250 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1025 84),Z5432,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1824,(R Z6400 u64 64),Z1824,Z1824⟩,⟨(R u103 Z2829 103),(R Z7345 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,Z4733,Z354,Z354⟩,⟨Z1200,(R (R Z5701 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u56 Z2050 56),Z6572,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3319,(R (R Z7466 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z507,Z4914,Z507,Z507⟩,⟨Z1380,Z6078,Z1380,Z1380⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6818 u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3572,(R Z7686 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z773 u80 80),Z5150,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6298 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7106 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z264,Z4381,Z264,Z264⟩,⟨(R u93 Z1077 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z6440,Z1847,Z1847⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7408 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z385,Z4761,Z385,Z385⟩,⟨(R u84 Z1233 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2133,Z6616,Z2133,Z2133⟩,⟨Z3359,Z7495,Z3359,Z3359⟩⟩,⟨⟨Z542,Z4961,Z542,Z542⟩,⟨Z1425,Z6118,Z1425,Z1425⟩,⟨(R u45 Z2336 45),Z6857,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3632,(R Z7775 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4066,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z905 u20 20),(R (R Z5221 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4474,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1136,Z5544,Z1136,Z1136⟩,⟨(R u102 Z1962 102),Z6480,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2986 124),(R (R Z7426 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4812 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5992,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z6696,Z2187,Z2187⟩,⟨Z3451,Z7528,Z3451,Z3451⟩⟩,⟨⟨Z562,(R (R Z5001 u63 63) u127 127),Z562,Z562⟩,⟨(R u93 Z1489 93),Z6164,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5068,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6218,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),(R Z6981 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4187 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z960 u20 20),Z5293,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1796 103),Z6366,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2714 113),Z7311,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,(R (R Z4588 u63 63) u127 127),Z334,Z334⟩,⟨Z1180,Z5633,Z1180,Z1180⟩,⟨(R u103 Z2020 103),Z6546,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z495,Z4862,Z495,Z495⟩,⟨(R Z1355 u92 92),(R (R Z6044 u16 16) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2246 44),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3503,(R Z7626 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z5110,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),Z6262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,Z4318,Z189,Z189⟩,⟨(R u84 Z1034 84),(R (R Z5442 u63 63) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1828,Z6410,Z1828,Z1828⟩,⟨(R u56 Z2843 56),(R Z7387 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z360,Z4739,Z360,Z360⟩,⟨(R u56 Z1205 56),Z5732,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6586,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z3324,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z511,Z4923,Z511,Z511⟩,⟨Z1400,Z6086,Z1400,Z1400⟩,⟨(R u109 Z2317 109),Z6825,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3589,(R Z7707 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5173,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z6305 u16 16) u80 80) u92 92),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2574,(R Z7171 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z272 u38 38),Z4402,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1101,Z5514,Z1101,Z1101⟩,⟨Z1854,(R Z6452 u92 92),Z1854,Z1854⟩,⟨(R u113 Z2921 113),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z398,Z4771,Z398,Z398⟩,⟨Z1241,Z5960,Z1241,Z1241⟩,⟨(R u44 Z2152 44),(R Z6626 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3378,(R Z7500 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z547,Z4969,Z547,Z547⟩,⟨(R u29 Z1468 29),(R Z6128 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R Z6882 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3639,Z7804,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z920 84),(R (R Z5234 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1735 u38 38),(R (R Z6338 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2612 113),Z7206,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4511 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1143,(R (R Z5571 u63 63) u127 127),Z1143,Z1143⟩,⟨(R u102 Z1966 102),(R Z6492 u64 64),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2999,(R (R Z7432 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z455,Z4816,Z455,Z455⟩,⟨Z1311,Z6000,Z1311,Z1311⟩,⟨(R u44 Z2197 44),(R Z6708 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3456,Z7534,Z3456,Z3456⟩⟩,⟨⟨Z567,Z5007,Z567,Z567⟩,⟨(R u93 Z1493 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u108 108),(R (R Z6940 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u44 Z575 44),Z5037,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1498 93),Z6188,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2493 49),Z6946,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z4119 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z925 84),Z5242,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u102 Z1751 102),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2617 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z4529,Z308,Z308⟩,⟨Z1148,Z5593,Z1148,Z1148⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z6502 u92 92),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u124 Z3029 124),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z471,Z4828,Z471,Z471⟩,⟨Z1323,Z6016,Z1323,Z1323⟩,⟨Z2230,(R Z6747 u64 64),Z2230,Z2230⟩,⟨Z3465,Z7555,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5091,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z4206,Z176,Z176⟩,⟨Z980,Z5418,Z980,Z980⟩,⟨Z1815,Z6386,Z1815,Z1815⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7318,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4672 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1191,Z5657,Z1191,Z1191⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6558,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7457 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4897 u63 63) u127 127),Z500,Z500⟩,⟨Z1360,(R Z6058 u92 92),Z1360,Z1360⟩,⟨(R u44 Z2255 44),(R (R Z6788 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3528,(R Z7651 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z747 u16 16),Z5133,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),Z6280,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z7082,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z244 u101 101),Z4343,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5458,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u44 Z1833 44),Z6420,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2852 56),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z372,Z4746,Z372,Z372⟩,⟨(R u56 Z1216 56),(R (R Z5746 u63 63) u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2083,Z6596,Z2083,Z2083⟩,⟨Z3337,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z524,Z4932,Z524,Z524⟩,⟨(R Z1409 u92 92),(R Z6100 u64 64),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3613,(R Z7723 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5208,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z6312 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2579 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z4430,Z281,Z281⟩,⟨Z1116,Z5527,Z1116,Z1116⟩,⟨(R Z1865 u108 108),Z6462,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2946,(R (R Z7419 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4783 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1260 29),Z5976,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2179,Z6664,Z2179,Z2179⟩,⟨Z3393,(R Z7517 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z555,Z4981,Z555,Z555⟩,⟨(R u29 Z1477 29),Z6146,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z6916 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3647,(R Z7816 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3793,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u44 Z585 44),(R (R Z5050 u63 63) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1502 29),Z6196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2500 49),Z6953,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z146,Z4138,Z146,Z146⟩,⟨Z934,Z5258,Z934,Z934⟩,⟨Z1762,Z6352,Z1762,Z1762⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7299 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4550 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1158,Z5602,Z1158,Z1158⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z6520 u92 92),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z3051 u127 127),(R (R (R Z7442 u16 16) u80 80) u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z478,Z4844,Z478,Z478⟩,⟨Z1341,(R Z6026 u64 64),Z1341,Z1341⟩,⟨Z2235,Z6766,Z2235,Z2235⟩,⟨Z3491,(R Z7560 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z694 u16 16),Z5097,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,Z6244,Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4230,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1019 84),Z5425,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1821,Z6394,Z1821,Z1821⟩,⟨Z2787,(R Z7332 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4706 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1197,(R (R Z5692 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u56 Z2047 56),(R Z6566 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7462 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z504,Z4908,Z504,Z504⟩,⟨Z1369,Z6066,Z1369,Z1369⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6805 u64 64),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3540,Z7663,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z768,Z5142,Z768,Z768⟩,⟨(R Z1628 u64 64),(R Z6292 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),Z7089,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z258,Z4370,Z258,Z258⟩,⟨Z1065,(R (R Z5472 u63 63) u127 127),Z1065,Z1065⟩,⟨Z1837,Z6434,Z1837,Z1837⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7405 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4755,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1229,(R (R Z5782 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z6608,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3353,(R Z7490 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z536,Z4955,Z536,Z536⟩,⟨Z1414,(R (R Z6112 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6850,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3618,(R Z7747 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4050,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z900,Z5215,Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6320 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,(R (R Z4466 u63 63) u127 127),Z285,Z285⟩,⟨Z1133,Z5536,Z1133,Z1133⟩,⟨(R Z1870 u108 108),Z6474,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2970 u60 60),(R (R (R Z7423 u16 16) u80 80) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4802,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1286 93),(R Z5986 u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),(R Z6688 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3417,(R (R Z7521 u64 64) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z559,Z4991,Z559,Z559⟩,⟨(R u93 Z1486 93),Z6156,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z5063,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1506 29),Z6204,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),Z6957,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z163,Z4162,Z163,Z163⟩,⟨(R Z957 u20 20),Z5271,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1788 u39 39),(R Z6360 u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2681,Z7307,Z2681,Z2681⟩⟩,⟨⟨Z331,Z4563,Z331,Z331⟩,⟨Z1169,Z5611,Z1169,Z1169⟩,⟨(R u103 Z2011 103),Z6536,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z3089 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z489,Z4854,Z489,Z489⟩,⟨Z1352,Z6036,Z1352,Z1352⟩,⟨(R Z2239 u108 108),(R Z6778 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3498,(R Z7596 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R Z718 u80 80),Z5105,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z6254,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,(R (R Z4251 u63 63) u127 127),Z185,Z185⟩,⟨(R u84 Z1027 84),Z5433,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1825,Z6402,Z1825,Z1825⟩,⟨(R u103 Z2832 103),(R Z7361 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z356,Z4734,Z356,Z356⟩,⟨Z1201,Z5710,Z1201,Z1201⟩,⟨(R (R Z2052 u38 38) u39 39),Z6578,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z3320,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z508,Z4915,Z508,Z508⟩,⟨Z1381,Z6080,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z6819,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3581,(R Z7687 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3994,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z774 u80 80),Z5151,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6300 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7136 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z4382,Z268,Z268⟩,⟨(R u93 Z1082 93),Z5494,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6444,Z1848,Z1848⟩,⟨(R u49 Z2895 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z386,(R (R Z4767 u63 63) u127 127),Z386,Z386⟩,⟨Z1235,(R (R Z5856 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,⟨Z3372,Z7496,Z3372,Z3372⟩⟩,⟨⟨Z543,(R (R Z4965 u63 63) u127 127),Z543,Z543⟩,⟨(R (R Z1437 u20 20) u60 60),Z6120,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6862 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3633,(R Z7790 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z906 u20 20),Z5224,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R (R Z6332 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4486,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1139,(R (R Z5550 u63 63) u127 127),Z1139,Z1139⟩,⟨(R u102 Z1963 102),Z6484,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2987 124),(R (R Z7429 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),Z5994,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2188 u108 108),(R Z6700 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3452,Z7529,Z3452,Z3452⟩⟩,⟨⟨Z563,Z5002,Z563,Z563⟩,⟨(R u93 Z1490 93),(R Z6166 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z6936 u16 16) u80 80),Z2435,Z2435⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5072 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6220,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),(R Z7008 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4188 u63 63) u127 127),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z967 84),(R (R Z5297 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1798 103),Z6368,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2720 113),Z7314,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4650,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1181,(R (R Z5637 u63 63) u127 127),Z1181,Z1181⟩,⟨(R u103 Z2021 103),Z6548,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z496,(R (R Z4867 u63 63) u127 127),Z496,Z496⟩,⟨(R Z1356 u92 92),Z6046,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2247 44),(R (R Z6783 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3505,(R Z7631 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,(R (R Z5114 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1581 93),Z6270,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z4322,Z194,Z194⟩,⟨(R (R u84 Z1036 84) u92 92),Z5449,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u44 Z1829 44),Z6412,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2844 56),(R Z7394 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z363,Z4740,Z363,Z363⟩,⟨Z1209,Z5733,Z1209,Z1209⟩,⟨(R u103 Z2063 103),Z6588,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3325,(R (R Z7480 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z512,Z4925,Z512,Z512⟩,⟨Z1403,Z6092,Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R Z6828 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3591,(R Z7708 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5177 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u92 92),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2575,(R (R Z7173 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4418 u63 63) u127 127),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1107,Z5516,Z1107,Z1107⟩,⟨Z1856,Z6454,Z1856,Z1856⟩,⟨(R u113 Z2927 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4772,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),Z5962,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2156,(R Z6628 u64 64),Z2156,Z2156⟩,⟨Z3382,(R Z7511 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z548,Z4972,Z548,Z548⟩,⟨(R u29 Z1470 29),Z6130,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6886 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3641,(R Z7807 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4094,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z921 84),Z5236,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1736,(R (R Z6340 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z7209,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4514,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1144,Z5572,Z1144,Z1144⟩,⟨(R u102 Z1967 102),(R Z6494 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z459,Z4819,Z459,Z459⟩,⟨Z1316,Z6006,Z1316,Z1316⟩,⟨(R u44 Z2198 44),(R (R Z6716 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3458,Z7536,Z3458,Z3458⟩⟩,⟨⟨Z568,(R (R Z5011 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1494 93),Z6178,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6941 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z579,(R (R Z5041 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1499 93),(R Z6190 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),(R Z6948 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4120 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,(R (R Z5246 u63 63) u127 127),Z926,Z926⟩,⟨(R u102 Z1755 102),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2626,(R (R Z7295 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z314,Z4530,Z314,Z314⟩,⟨Z1149,(R (R Z5597 u63 63) u127 127),Z1149,Z1149⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z6504 u92 92),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u124 Z3033 124),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z472,Z4831,Z472,Z472⟩,⟨Z1327,Z6018,Z1327,Z1327⟩,⟨Z2231,(R (R Z6749 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3467,(R Z7556 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3852,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5092,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z6238,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z7054,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4210,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z988,Z5420,Z988,Z988⟩,⟨Z1818,Z6388,Z1818,Z1818⟩,⟨(R u102 Z2770 102),(R Z7319 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z343,(R (R Z4689 u63 63) u127 127),Z343,Z343⟩,⟨Z1193,(R (R Z5662 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6560,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z501,Z4904,Z501,Z501⟩,⟨Z1362,(R Z6060 u92 92),Z1362,Z1362⟩,⟨(R u44 Z2257 44),(R (R Z6789 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3531,(R Z7659 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),(R (R Z5137 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1604 u127 127),Z6284,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2549 113),(R Z7084 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z4349,Z247,Z247⟩,⟨Z1042,Z5459,Z1042,Z1042⟩,⟨Z1834,Z6426,Z1834,Z1834⟩,⟨(R u56 Z2853 56),(R (R Z7401 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4750 u63 63) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u56 Z1217 56),Z5768,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2110 109),(R Z6598 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3339,(R (R Z7486 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z525,(R (R Z4936 u63 63) u127 127),Z525,Z525⟩,⟨(R Z1410 u92 92),Z6106,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6843,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3614,Z7736,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5210,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4432,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1117,(R (R Z5531 u63 63) u127 127),Z1117,Z1117⟩,⟨(R Z1866 u108 108),Z6464,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2952 62),(R (R Z7420 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z405 u80 80),Z4799,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1261 29),Z5978,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,Z6668,Z2180,Z2180⟩,⟨Z3395,(R Z7518 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z556,Z4984,Z556,Z556⟩,⟨(R (R u29 Z1483 29) u61 61),Z6148,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3649,Z7833,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z593,Z5058,Z593,Z593⟩,⟨(R u29 Z1503 29),Z6198,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),Z6954,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z148,Z4142,Z148,Z148⟩,⟨Z936,Z5261,Z936,Z936⟩,⟨Z1765,Z6354,Z1765,Z1765⟩,⟨(R u124 Z2668 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z328,(R (R Z4551 u63 63) u127 127),Z328,Z328⟩,⟨Z1160,Z5603,Z1160,Z1160⟩,⟨(R u103 Z2008 103),(R Z6524 u92 92),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3079 124),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z483,(R (R Z4848 u63 63) u127 127),Z483,Z483⟩,⟨Z1343,(R Z6028 u64 64),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6767,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3493,(R Z7567 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z695 u16 16),(R (R Z5101 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),Z6246,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z4231,Z182,Z182⟩,⟨(R u84 Z1021 84),Z5426,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1822,Z6396,Z1822,Z1822⟩,⟨(R u56 Z2791 56),Z7341,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z347,(R (R Z4707 u63 63) u127 127),Z347,Z347⟩,⟨Z1198,Z5693,Z1198,Z1198⟩,⟨Z2048,(R Z6568 u64 64),Z2048,Z2048⟩,⟨Z3317,(R (R Z7463 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z505,Z4910,Z505,Z505⟩,⟨Z1370,Z6068,Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z6809,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3559,(R Z7666 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),Z5143,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z7091,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z259,Z4374,Z259,Z259⟩,⟨(R u93 Z1070 93),Z5488,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1838 44),Z6436,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z380,Z4757,Z380,Z380⟩,⟨Z1230,Z5838,Z1230,Z1230⟩,⟨(R u109 Z2122 109),Z6612,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3355,Z7491,Z3355,Z3355⟩⟩,⟨⟨Z539,Z4956,Z539,Z539⟩,⟨Z1416,Z6114,Z1416,Z1416⟩,⟨(R u45 Z2333 45),Z6851,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3619,(R Z7767 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z901,Z5216,Z901,Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4467 u63 63) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1134,Z5537,Z1134,Z1134⟩,⟨(R (R Z1894 u38 38) u39 39),Z6476,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u124 Z2975 124),(R (R Z7424 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4803,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),(R Z5988 u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),Z6690,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3422,Z7522,Z3422,Z3422⟩⟩,⟨⟨Z560,Z4996,Z560,Z560⟩,⟨(R u93 Z1487 93),Z6158,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5066,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6210,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2507 113),(R Z6958 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4170,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z958 u20 20),(R (R Z5276 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z6362,Z1789,Z1789⟩,⟨(R u49 Z2682 49),(R Z7309 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,(R (R Z4586 u63 63) u127 127),Z332,Z332⟩,⟨Z1170,(R (R Z5616 u63 63) u127 127),Z1170,Z1170⟩,⟨(R u103 Z2012 103),Z6538,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7449 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z491,(R (R Z4858 u63 63) u127 127),Z491,Z491⟩,⟨Z1353,Z6038,Z1353,Z1353⟩,⟨(R Z2240 u108 108),(R (R Z6779 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3500,(R Z7604 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z5108,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z6256,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z186 84),Z4314,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1028 84),Z5436,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u44 Z1826 44),Z6404,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7369 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z357,Z4737,Z357,Z357⟩,⟨Z1203,Z5711,Z1203,Z1203⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6580,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z3321,(R (R Z7474 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z509,Z4916,Z509,Z509⟩,⟨Z1382,Z6082,Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z6821,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3582,(R (R Z7696 u64 64) u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3996,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z776,(R (R Z5156 u63 63) u127 127),Z776,Z776⟩,⟨Z1641,(R (R Z6302 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u113 Z2557 113),(R Z7151 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4383,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1083 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R Z6446 u64 64),Z1850,Z1850⟩,⟨(R u49 Z2902 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z389,Z4769,Z389,Z389⟩,⟨(R u84 Z1238 84),Z5954,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u44 Z2150 44),Z6620,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3373,Z7498,Z3373,Z3373⟩⟩,⟨⟨Z544,Z4967,Z544,Z544⟩,⟨(R (R Z1438 u20 20) u60 60),Z6122,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2356 109),(R Z6877 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3635,(R Z7795 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z907 u20 20),Z5229,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1733 u38 38),(R (R Z6334 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2604 113),Z7202,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z4490,Z290,Z290⟩,⟨Z1140,Z5566,Z1140,Z1140⟩,⟨(R u102 Z1964 102),Z6488,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u124 Z2988 124),(R (R Z7430 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z5996,Z1307,Z1307⟩,⟨Z2189,Z6704,Z2189,Z2189⟩,⟨Z3454,(R Z7530 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z564,Z5005,Z564,Z564⟩,⟨(R u93 Z1491 93),(R Z6168 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6937 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5088,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z6224,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),(R Z7015 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z4194,Z172,Z172⟩,⟨(R u84 Z968 84),Z5298,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1800,Z6378,Z1800,Z1800⟩,⟨(R Z2731 u101 101),Z7315,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z336 103),Z4654,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1183,Z5638,Z1183,Z1183⟩,⟨(R u103 Z2022 103),Z6552,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z497,Z4884,Z497,Z497⟩,⟨(R Z1357 u92 92),Z6050,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2249 44),(R (R Z6784 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3506,(R Z7641 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,Z5117,Z724,Z724⟩,⟨(R u93 Z1582 93),Z6272,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z5453 u63 63) u127 127),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1830,Z6414,Z1830,Z1830⟩,⟨(R u56 Z2846 56),(R Z7396 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z365,Z4741,Z365,Z365⟩,⟨(R u56 Z1210 56),(R (R Z5737 u63 63) u127 127),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u103 Z2065 103),Z6590,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3328,(R (R Z7481 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z518,Z4926,Z518,Z518⟩,⟨Z1406,Z6094,Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R Z6831 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3594,(R (R Z7711 u64 64) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z5178,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R (R Z6308 u16 16) u80 80) u92 92),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2576 49),Z7174,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z275,(R (R Z4419 u63 63) u127 127),Z275,Z275⟩,⟨Z1108,(R (R Z5520 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1857,Z6456,Z1857,Z1857⟩,⟨(R u113 Z2933 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4773,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1251 u120 120),Z5968,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2161,Z6656,Z2161,Z2161⟩,⟨Z3384,(R Z7512 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z550,Z4973,Z550,Z550⟩,⟨(R u29 Z1473 29),Z6132,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),(R Z6900 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3642,Z7808,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z922 84),Z5237,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1737 u38 38),(R (R Z6341 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2614 113),(R Z7214 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,Z4516,Z294,Z294⟩,⟨Z1145,(R (R Z5576 u63 63) u127 127),Z1145,Z1145⟩,⟨(R u102 Z1968 102),(R Z6496 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R (R Z7434 u16 16) u80 80) u92 92),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z460,Z4820,Z460,Z460⟩,⟨Z1317,Z6008,Z1317,Z1317⟩,⟨(R u44 Z2199 44),Z6729,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3460,Z7537,Z3460,Z3460⟩⟩,⟨⟨(R u44 Z569 44),Z5014,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1495 93),Z6180,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6943 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3767,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u44 Z580 44),Z5042,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1500,(R Z6192 u92 92),Z1500,Z1500⟩,⟨(R u49 Z2496 49),Z6949,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z139,Z4130,Z139,Z139⟩,⟨Z927,Z5253,Z927,Z927⟩,⟨(R u102 Z1756 102),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2628,(R (R (R Z7296 u16 16) u80 80) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z321,Z4534,Z321,Z321⟩,⟨Z1154,Z5598,Z1154,Z1154⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z6512 u92 92),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u124 Z3034 124),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z475,Z4833,Z475,Z475⟩,⟨Z1328,Z6020,Z1328,Z1328⟩,⟨Z2232,Z6752,Z2232,Z2232⟩,⟨Z3488,Z7558,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5095,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z6240,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),(R Z7067 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,Z4214,Z178,Z178⟩,⟨(R u84 Z1016 84),Z5421,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1819,Z6390,Z1819,Z1819⟩,⟨(R u102 Z2779 102),Z7320,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4690 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1195,(R (R Z5671 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6562,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7459 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z502,Z4906,Z502,Z502⟩,⟨Z1365,Z6062,Z1365,Z1365⟩,⟨(R u44 Z2260 44),(R (R Z6791 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3536,Z7661,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z750,Z5138,Z750,Z750⟩,⟨Z1606,Z6288,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z7085,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z4350,Z249,Z249⟩,⟨(R u29 Z1044 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1835 44),Z6428,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2856 56),(R (R Z7402 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4751,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),(R (R Z5773 u63 63) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2115 109),(R Z6600 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3351,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z530,Z4952,Z530,Z530⟩,⟨(R Z1411 u92 92),Z6108,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2329,(R Z6847 u64 64),Z2329,Z2329⟩,⟨Z3615,(R Z7740 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5211,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4442,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1119,Z5532,Z1119,Z1119⟩,⟨(R Z1868 u108 108),Z6470,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2953 62),(R (R Z7421 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z406,Z4800,Z406,Z406⟩,⟨Z1278,Z5980,Z1278,Z1278⟩,⟨Z2182,Z6676,Z2182,Z2182⟩,⟨Z3408,(R Z7519 u92 92),Z3408,Z3408⟩⟩,⟨⟨Z557,Z4986,Z557,Z557⟩,⟨(R u93 Z1484 93),Z6150,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6918,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z5059,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6200,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2504 49),Z6955,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z159,Z4146,Z159,Z159⟩,⟨Z953,Z5262,Z953,Z953⟩,⟨(R Z1786 u39 39),Z6356,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z329,Z4561,Z329,Z329⟩,⟨Z1161,(R (R Z5607 u63 63) u127 127),Z1161,Z1161⟩,⟨(R u103 Z2009 103),(R Z6528 u92 92),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z3080 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z486,Z4849,Z486,Z486⟩,⟨Z1350,Z6030,Z1350,Z1350⟩,⟨(R Z2237 u108 108),Z6770,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3495,Z7576,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z714,Z5102,Z714,Z714⟩,⟨(R u29 Z1555 29),Z6248,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R (R (R Z7071 u16 16) u80 80) u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z183 84),Z4234,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1022 84),(R (R Z5430 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u44 Z1823 44),(R Z6398 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2794 56),(R Z7342 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z353,(R (R Z4708 u63 63) u127 127),Z353,Z353⟩,⟨Z1199,(R (R Z5697 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u56 Z2049 56),Z6570,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3318,(R (R Z7464 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z506,Z4911,Z506,Z506⟩,⟨Z1374,Z6070,Z1374,Z1374⟩,⟨(R u45 Z2301 45),(R Z6817 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3566,(R Z7681 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z772 u80 80),(R (R Z5147 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6296 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7094 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z4378,Z261,Z261⟩,⟨(R u93 Z1076 93),Z5489,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z6438,Z1845,Z1845⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z383,Z4758,Z383,Z383⟩,⟨(R u84 Z1232 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2128 109),Z6614,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3357,Z7492,Z3357,Z3357⟩⟩,⟨⟨Z541,Z4959,Z541,Z541⟩,⟨Z1419,Z6116,Z1419,Z1419⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6855 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3620,Z7770,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z904 u20 20),Z5217,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6328 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,Z4470,Z287,Z287⟩,⟨Z1135,(R (R Z5541 u63 63) u127 127),Z1135,Z1135⟩,⟨(R u102 Z1961 102),Z6478,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z2976 124),(R (R Z7425 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z429,Z4806,Z429,Z429⟩,⟨(R u93 Z1292 93),Z5990,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),Z6692,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3427,Z7525,Z3427,Z3427⟩⟩,⟨⟨Z561,Z4997,Z561,Z561⟩,⟨(R u93 Z1488 93),Z6160,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5067,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),Z6216,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),(R Z6970 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4186 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z959 u20 20),Z5292,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1791 u39 39),Z6364,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2708 113),Z7310,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4587 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1172,Z5632,Z1172,Z1172⟩,⟨(R u103 Z2013 103),Z6540,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7450 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z492,Z4861,Z492,Z492⟩,⟨(R Z1354 u92 92),(R (R Z6042 u16 16) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2243 44),(R (R Z6781 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3501,(R Z7611 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z5109,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z6260,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4316,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1031 84),Z5437,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1827 44),(R Z6408 u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2841 56),(R Z7376 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z359,Z4738,Z359,Z359⟩,⟨Z1204,(R (R Z5716 u63 63) u127 127),Z1204,Z1204⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6584,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z3323,(R (R Z7477 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z510,(R (R Z4920 u63 63) u127 127),Z510,Z510⟩,⟨Z1386,Z6084,Z1386,Z1386⟩,⟨(R u109 Z2316 109),Z6823,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3585,(R Z7706 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z830,Z5172,Z830,Z830⟩,⟨Z1647,(R (R Z6304 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u113 Z2558 113),(R Z7166 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4398,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1095,(R (R Z5502 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1851,(R Z6448 u64 64),Z1851,Z1851⟩,⟨(R u49 Z2908 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z392,Z4770,Z392,Z392⟩,⟨(R u84 Z1239 84),Z5958,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u44 Z2151 44),Z6624,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩,⟨⟨Z545,Z4968,Z545,Z545⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6126 u92 92),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6880 u64 64),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3637,Z7803,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z908,Z5230,Z908,Z908⟩,⟨(R Z1734 u38 38),(R (R Z6336 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2605 113),(R Z7204 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4510 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1142,Z5567,Z1142,Z1142⟩,⟨(R u102 Z1965 102),(R Z6490 u64 64),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2997 u126 126),(R (R Z7431 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4815,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1309,Z5998,Z1309,Z1309⟩,⟨(R u44 Z2191 44),(R Z6706 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3455,Z7533,Z3455,Z3455⟩⟩,⟨⟨Z565,Z5006,Z565,Z565⟩,⟨(R u93 Z1492 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2475,(R (R Z6938 u16 16) u80 80),Z2475,Z2475⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z5089,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),Z6228,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),(R Z7030 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4198,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z970 84),(R (R Z5302 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1808 103),Z6382,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,Z7316,Z2734,Z2734⟩⟩,⟨⟨Z340,(R (R Z4670 u63 63) u127 127),Z340,Z340⟩,⟨Z1184,(R (R Z5642 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6554,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z498,(R (R Z4888 u63 63) u127 127),Z498,Z498⟩,⟨Z1358,Z6052,Z1358,Z1358⟩,⟨(R u44 Z2251 44),(R (R Z6785 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3524,(R (R Z7642 u64 64) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z745 u16 16),Z5122,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),Z6276,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4330,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5454,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1831,Z6416,Z1831,Z1831⟩,⟨(R u56 Z2847 56),(R (R Z7398 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z366,Z4744,Z366,Z366⟩,⟨(R u56 Z1211 56),Z5738,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u102 Z2067 102),Z6592,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3331,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨(R Z1407 u92 92),Z6096,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2321 109),(R (R Z6838 u64 64) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3595,(R Z7718 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4011,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5182 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1656 u80 80),(R (R Z6309 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),Z7176,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,Z4422,Z276,Z276⟩,⟨Z1111,Z5522,Z1111,Z1111⟩,⟨Z1860,Z6458,Z1860,Z1860⟩,⟨(R u113 Z2934 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z402,Z4774,Z402,Z402⟩,⟨Z1254,(R (R Z5970 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2170,Z6658,Z2170,Z2170⟩,⟨Z3385,(R Z7513 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z551,Z4974,Z551,Z551⟩,⟨(R u29 Z1474 29),Z6134,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6902 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3644,(R Z7811 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4117 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z923 84),Z5240,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u102 Z1749 102),(R (R Z6342 u16 16) u80 80),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2615 113),(R Z7227 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z4525,Z300,Z300⟩,⟨Z1146,(R (R Z5580 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u102 Z1969 102),(R Z6498 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3023 u60 60),(R (R (R Z7435 u16 16) u80 80) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z465,(R (R Z4825 u63 63) u127 127),Z465,Z465⟩,⟨Z1321,Z6012,Z1321,Z1321⟩,⟨Z2209,(R Z6730 u64 64),Z2209,Z2209⟩,⟨Z3462,(R Z7538 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z573,Z5015,Z573,Z573⟩,⟨(R u93 Z1496 93),Z6184,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30435 ok30435)

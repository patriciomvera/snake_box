import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38110 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 127556503011396) (lf 77978150488493595035746308)) (node (lf 119309428007061) (lf 123158389325888) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548459) (lf 8264898036627138740254) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 9298167936022699835476) (lf 8389369941) (lf 8389369941))) (node (node (lf 79790579942186610048679940) (lf 3424565) (lf 9076843010646034153510) (lf 79790579942186610048679940)) (node (lf 100616656707719) (lf 6420223621556246741008) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 6715398561528040243240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 134149546344456) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387271) (lf 3195245) (lf 7969885260326791331908) (lf 96216999387271)) (node (lf 1062952877763625100) (lf 6198817661073102192664) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192783) (lf 116559775957036) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484331) (lf 118756785979406) (lf 16980484331) (lf 16980484331))) (node (node (lf 117108525670533) (lf 954852741669879836) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 9297870667660967264284) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 1008906378532094006) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 101165136543766) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 3490065) (lf 127557845188696) (lf 1089541)) (node (lf 990895282651824268) (lf 1008923975214694486) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685058221) (lf 8264925058224903012382) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 78074452492296) (lf 6510338079) (lf 6510338079))) (node (node (lf 5033287691) (lf 3547567) (lf 135253084520516) (lf 5033287691)) (node (lf 57727112241161) (lf 7895990169053459496976) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 1080956277062369320) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 7969885227341442498568) (lf 7986864231) (lf 7986864231))) (node (node (lf 10035389073414974177288) (lf 3424633) (lf 7969930297422576746566) (lf 10035389073414974177288)) (node (lf 1071961176664227982) (lf 7895981166252251250712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7718215763) (lf 1008901980485582894) (lf 7718215763) (lf 7718215763)) (node (lf 62129856897103) (lf 7674674275065304383502) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 30238650327047) (lf 819747502097350696) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418983) (lf 94568469331996) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 5235081280) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 7305739397988488773654) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 108862657576996) (lf 13221601413)) (node (lf 417827) (lf 6346364587667236257808) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 100066161770526) (lf 12819226783) (lf 12819226783)) (node (lf 123710025179345) (lf 101164197019656) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 86321394720907) (lf 3359055) (lf 130856380121176) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 100065222246416) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772246155) (lf 138549740404776) (lf 15772246155) (lf 15772246155)) (node (lf 9076870068535266164902) (lf 9003056017858387312648) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 954852740864573456) (lf 8560262142076933308496) (lf 10134659219)) (node (lf 1482805) (lf 9297969744653746339864) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 8265105211006091182126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 9076842997451894620174) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 819750800632234030) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 85767141982236) (lf 4362543159) (lf 4362543159)) (node (lf 5973385241) (lf 1080981565829988416) (lf 5973385241) (lf 5973385241)) (node (lf 7986815065) (lf 134151425392676) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 127554489745446) (lf 10134560903)) (node (lf 99517145063557) (lf 702640711539064848) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 7896161313535881281566) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3391835) (lf 8560181064089500958776) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 8265096187314162008080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963874826322060) (lf 94563235004460) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040960235) (lf 118756651761676) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 954852741401444376) (lf 9076897081329353392216) (lf 46732801187861)) (node (lf 103916265447573) (lf 10201186328) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 98961281581108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 7305739396888977145876) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846103) (lf 12080930868) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107875993) (lf 7896161312436369653788) (lf 101717107875993) (lf 101717107875993)) (node (lf 761939) (lf 15033172040) (lf 761939) (lf 761939)) (node (lf 16980549821) (lf 1933420) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 114362497499206) (lf 1335429)) (node (lf 972878684850667668) (lf 1335368) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 104466222563498) (lf 6641602572536254922782) (lf 104466222563498) (lf 104466222563498)) (node (lf 1843421) (lf 9298167937122211463254) (lf 1843421) (lf 1843421))) (node (node (lf 92919001325703) (lf 3506487) (lf 118759604551736) (lf 92919001325703)) (node (lf 127005338427527) (lf 8264898028930557345808) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 95668786282536) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 7674674271766769500168) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 9076689904751377694788) (lf 6420178585566483398790)) (node (lf 11142112669538808283150) (lf 7822131139562495524888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 131952938975276) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177957) (lf 134149948997646) (lf 16175177957) (lf 16175177957))) (node (node (lf 7822122132367603810436) (lf 1134996726765027356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 756690503600504860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 12214403126) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 127553416003606) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 129757942218856) (lf 1409392645)) (node (lf 1288081174635470870) (lf 14362001475) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 16980091053) (lf 810734798640676894) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 7305577260705321746440) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3260741) (lf 129755660517446) (lf 13624254603)) (node (lf 57728185999369) (lf 6715425569931664982032) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 1008898681950765096) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 9076689871766028861448) (lf 7986798631) (lf 7986798631))) (node (node (lf 79724190736521) (lf 3219847) (lf 9002947965552190685254) (lf 79724190736521)) (node (lf 3557187603) (lf 783709902341521432) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 963865983540854830) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 9076626824669780443150) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87421443301523) (lf 819749701120606252) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 589888) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 9076626829067826954262) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 8560118002699601379364) (lf 7231862348606289805445)) (node (lf 1466531) (lf 684626312492679184) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1008893184392560670) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305049) (lf 118756383326216) (lf 15101305049) (lf 15101305049))) (node (node (lf 10537246859) (lf 3244369) (lf 134155988795496) (lf 10537246859)) (node (lf 1044936279962452104) (lf 1008885487811166224) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906463941) (lf 810742495222071340) (lf 15906463941) (lf 15906463941)) (node (lf 7584161833) (lf 81373255860236) (lf 7584161833) (lf 7584161833))) (node (node (lf 945853788350218387) (lf 10939924496) (lf 9076770976141740277840) (lf 945853788350218387)) (node (lf 31339638464533) (lf 8264961083723387158552) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 123156980039726) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662138960) (lf 107762072190996) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6715326495144419672198) (lf 954858789453594670) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542185) (lf 1080949679992602652) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 15033172032) (lf 5973286937) (lf 5973286937)) (node (lf 7852597305) (lf 107763280150566) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 85771570872336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369674949) (lf 8265105202209998159902) (lf 15369674949) (lf 15369674949)) (node (lf 1925315) (lf 7969741112153366380552) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 3408225) (lf 8560226100085774745656) (lf 25840603766799)) (node (lf 11068316684945203691532) (lf 123154966773776) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028331806791) (lf 1080958476085624876) (lf 61028331806791) (lf 61028331806791)) (node (lf 1071986469458493610) (lf 81373390077966) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190675) (lf 1134996726496591896) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 117657945423896) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 1080962874132250676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13651122103080490516530) (lf 8707691946493453205524) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 48932092846089) (lf 954863187500105782) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717040857240) (lf 116558702215196) (lf 101717040857240) (lf 101717040857240)) (node (lf 1558297154291384394) (lf 1080980466318344270) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 2064624) (lf 107764488110136) (lf 2064624) (lf 2064624))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 130855172161606) (lf 1335431)) (node (lf 1279055281468375052) (lf 123156241842254) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575901) (lf 8264916051025648255006) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 9298240000213807661152) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001391241) (lf 3473723) (lf 135252279214136) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 774698305040252944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 9297969753449839362088) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206245908614) (lf 3457393) (lf 8781587035567761784900) (lf 783713206245908614)) (node (lf 11142328850567594819598) (lf 6641584554839210524696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716465226540187664) (lf 819750793988456494) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177901) (lf 107761669537806) (lf 16175177901) (lf 16175177901))) (node (node (lf 7822230220957885309060) (lf 810737553727979550) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 8855193845887406506012) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 116560447045686) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 8560027923010472411158) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 135256305746036) (lf 4630683653)) (node (lf 104464276177038) (lf 15033983072) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592311) (lf 8264952079822667284510) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297))) (node (node (lf 909820592747806859) (lf 3293511) (lf 118761215164496) (lf 909820592747806859)) (node (lf 101716168335497) (lf 7822230214356251344912) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527523827993837576) (lf 11274928168) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863))) (node (node (lf 936828446616682632) (lf 3441021) (lf 9002983994349209714758) (lf 936828446616682632)) (node (lf 92487031301390908245950482) (lf 7895990173451506008088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 1008901980485697582) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 9076689875064563744782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985504407) (lf 954857689941966892) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 810733699665920028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 138546787237952) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259798) (lf 91270471270436) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 8707908128071660404772) (lf 2617319431)) (node (lf 55528894341157) (lf 83572547584016) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 86866653675550) (lf 565315) (lf 565315)) (node (lf 876645) (lf 134149546344456) (lf 876645) (lf 876645))) (node (node (lf 9731940485) (lf 3539285) (lf 135255903092846) (lf 9731940485)) (node (lf 7181033515) (lf 954842291477479440) (lf 7181033515) (lf 7181033515)) (node (lf 15906513093) (lf 8264952087519248678956) (lf 15906513093) (lf 15906513093)) (node (lf 132506789404841) (lf 108861046964236) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004465171) (lf 756694357796782104) (lf 9076843033735778336848) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 954846689523925016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 8264961099116549947444) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194345) (lf 127553281785876) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026205551489900678) (lf 11677491246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639465) (lf 954848888547246108) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509721) (lf 123151745400904) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693418338862694456) (lf 127554489745446) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 7969930279830390702118) (lf 13356032135)) (node (lf 1368103) (lf 6715326490739862650896) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 123155906297886) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 101164197019656) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794827) (lf 3514795) (lf 9076734934150581715000) (lf 43432789794827)) (node (lf 130303739125925) (lf 6346382606463792283672) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 954857684640317484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 7969669057857863204878) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283283) (lf 734173611149213724) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 6198817663272125448220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 116560312827956) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 9076689878363098628116) (lf 16577880275) (lf 16577880275))) (node (node (lf 84122774184073) (lf 12215148598) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 117658213859356) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1135030259721961550) (lf 1827027) (lf 1827027)) (node (lf 16913400032) (lf 127555697705016) (lf 16913400032) (lf 16913400032))))) (node (node (node (node (lf 1597579) (lf 3244303) (lf 127557308317776) (lf 1597579)) (node (lf 103364630315148) (lf 1080980469741125716) (lf 103364630315148) (lf 103364630315148)) (node (lf 8389107765) (lf 6715398556030482104350) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 76974940848136) (lf 16980353181) (lf 16980353181))) (node (node (lf 756688309476966532) (lf 3440961) (lf 127556503011396) (lf 756688309476966532)) (node (lf 22542605918217) (lf 94567664025616) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 100066832859176) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 8707745983091911983112) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3277173) (lf 8707836088069808390212) (lf 44531361898509)) (node (lf 855780147877691534) (lf 92369177608216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 100067235512366) (lf 16174948497) (lf 16174948497)) (node (lf 9298240007368016167084) (lf 127552879132686) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47830836387863) (lf 954852741804097566) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 774704903049543708) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 9298167919530025418806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513849524) (lf 108861718052886) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11074084997) (lf 3440925) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 999903581552427150) (lf 16912449603) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309023) (lf 819741997895434270) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 8707538817509052563464) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 15944059559941) (lf 3424585) (lf 134154378182736) (lf 15944059559941)) (node (lf 128105521160357) (lf 98965710602256) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181295691) (lf 8855401018067335692328) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 8707836055084459556872) (lf 16040911015) (lf 16040911015))) (node (node (lf 114358941221000) (lf 3383707) (lf 9003056051943247773766) (lf 114358941221000)) (node (lf 12282388627) (lf 810731500105793560) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 7896161322331974303790) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877742) (lf 8560262105793049591822) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 1135001675037114412) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 98966515908636) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288981) (lf 1080980466318344256) (lf 6510288981) (lf 6510288981)) (node (lf 135805122822326) (lf 114360215797796) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 107763280150566) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 6420169578360718196752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 1008893184392675358) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 7305649318299359805448) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3490135) (lf 8560172056890246201400) (lf 95118293049477)) (node (lf 15772000427) (lf 1008885487811280912) (lf 15772000427) (lf 15772000427)) (node (lf 14832672909) (lf 819749695416352812) (lf 14832672909) (lf 14832672909)) (node (lf 128108541542568) (lf 101164465455116) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46730922074117) (lf 810731500307120152) (lf 8707908156658962727000) (lf 46730922074117)) (node (lf 93091568025198314593222676) (lf 10201137176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 963869282075672628) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 8707601874500905631764) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301653) (lf 954862087988478004) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 1008892084881047580) (lf 4362543129) (lf 4362543129)) (node (lf 119311374647448) (lf 14227767368) (lf 119311374647448) (lf 119311374647448)) (node (lf 1711436585663037500) (lf 1622086) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 22541666230281) (lf 3162419) (lf 8560262118987189125158) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 7822131135164449013776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 774711499179786280) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 118756383326216) (lf 7852630117) (lf 7852630117))) (node (node (lf 81605370723237347941498886) (lf 3309923) (lf 9003056044246666379320) (lf 81605370723237347941498886)) (node (lf 1062952877763674276) (lf 8264843990133075312664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 7896161321232462676012) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314358828) (lf 101164599672846) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 99516071190661) (lf 819744752848519196) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 711654507326717980) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 131953475846196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566579) (lf 8707836061681529323540) (lf 8389566579) (lf 8389566579))) (node (node (lf 119307280507017) (lf 10939383872) (lf 119307280507017) (lf 119307280507017)) (node (lf 417835) (lf 6420223629252828135454) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 16912449614) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 135252279214136) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 129755526299716) (lf 1106053)) (node (lf 119309428007049) (lf 138549404860480) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564851) (lf 8855193846986918133790) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 123159530176596) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869319544422404) (lf 3522869) (lf 107764488110136) (lf 79791760605869319544422404)) (node (lf 127005875314855) (lf 6641584550441164013584) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 783718698434543656) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 135249057988616) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938927759) (lf 3244397) (lf 8560181070686570725444) (lf 96217938927759)) (node (lf 1433647) (lf 6346391613663047041048) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 117659287601196) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639725) (lf 127552879132686) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 963859940924637212) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258023) (lf 86871887822876) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881991) (lf 1080963973643763766) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 108861718052886) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 3522833) (lf 129756868477016) (lf 872488965)) (node (lf 1302559) (lf 1135024764781297750) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 8855220868584682405918) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 7969633025762309292040) (lf 6376054863) (lf 6376054863))) (node (node (lf 9814001136676590682123) (lf 3178821) (lf 114362497499206) (lf 9814001136676590682123)) (node (lf 31338833158153) (lf 8264925050528321617936) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 1134999473396121640) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225023080250851340) (lf 3449251) (lf 8560226107782356140102) (lf 1225023080250851340)) (node (lf 8781505959233624260750) (lf 8264916047727113371672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 1080959575597252654) (lf 5839151123) (lf 5839151123)) (node (lf 62129856897071) (lf 7969822180245194080270) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47830836371463) (lf 11275624488) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505322663) (lf 6715398554930970476572) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 116553870278720) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896983) (lf 7674674279463350894614) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 118758262374436) (lf 11074183301)) (node (lf 1351843) (lf 6420151563962208682000) (lf 1351843) (lf 1351843)) (node (lf 105015575691422) (lf 86866250956830) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321433) (lf 107761266884616) (lf 15101321433) (lf 15101321433))) (node (node (lf 95117487743115) (lf 3457359) (lf 135254426697816) (lf 95117487743115)) (node (lf 1044928033423917192) (lf 79169669562384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027415749) (lf 783720897457799212) (lf 14027415749) (lf 14027415749)) (node (lf 1908841) (lf 9076842994153359736840) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 1008885487810928656) (lf 8707836094666878156880) (lf 12013707411)) (node (lf 29140480991253) (lf 98966247473176) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 9298122879135705120814) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695761) (lf 82473304375316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532423) (lf 95661806960675) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772715033) (lf 954848888547180572) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 1135024762163740736) (lf 6510288969) (lf 6510288969)) (node (lf 7986815033) (lf 135250937036836) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 134151559610406) (lf 11208302727)) (node (lf 99517413499013) (lf 702640711941718032) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940559313576148996) (lf 8855392005370522796062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3539291) (lf 8781541992974418231352) (lf 1171471)) (node (lf 1417261) (lf 9298113855443775946768) (lf 1417261) (lf 1417261)) (node (lf 1062970472298791052) (lf 954857684640202796) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 954846689523949592) (lf 9076897090125446414440) (lf 83418980840614172431630340)) (node (lf 134702859493557) (lf 7896161310237346398232) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 12080185396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 7674674278363839266836) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 12080144436) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 8265096193911231774748) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 16107044936) (lf 761931) (lf 761931)) (node (lf 16980484285) (lf 1949806) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 118760544075846) (lf 1597573)) (node (lf 972878684850667656) (lf 589891) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 774706001621647390) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 123159664394326) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432581) (lf 3522871) (lf 127555697705016) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 92368640737296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 810740296198815784) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 7969822176946659196936) (lf 15638241445) (lf 15638241445))) (node (node (lf 711647915559436422) (lf 3342703) (lf 7969930296323065118788) (lf 711647915559436422)) (node (lf 11142328850567594852390) (lf 8855148807692109463576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 138550008840236) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 90169483231246) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957885309074) (lf 10940022812) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 756690504540028956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 1080963973643878454) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 130851950936086) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 134155988795496) (lf 2483134469)) (node (lf 1288081174635470862) (lf 1135030262339436640) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16980091037) (lf 810734799177547806) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 8707529810309797806088) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476787339) (lf 3293509) (lf 130855172161606) (lf 11476787339)) (node (lf 10920940896786378440712) (lf 810727102059282448) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333745161) (lf 11274879016) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 7969930263337716285448) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059465) (lf 3375485) (lf 9076734941847163109446) (lf 114908697059465)) (node (lf 7717953587) (lf 783709902878392344) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 1080959575597318190) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 7674728318260832927758) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834835) (lf 94568939257900) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 9297942725255005323292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 116553870327872) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 7969930271034297679894) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1105927) (lf 3522847) (lf 9076626836764408348708) (lf 1105927)) (node (lf 1351717) (lf 684626313029550096) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 1080950779504230430) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305041) (lf 127552476479496) (lf 15101305041) (lf 15101305041))) (node (node (lf 11610988683) (lf 3391829) (lf 135255500439656) (lf 11610988683)) (node (lf 1400875) (lf 1134986279256588304) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 810742495758942252) (lf 13624713357) (lf 13624713357)) (node (lf 62129453998121) (lf 90169349013516) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 9664225296) (lf 8707908152260916215888) (lf 1220629)) (node (lf 64325255864357) (lf 9297978751853001097240) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 131953073193006) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792527921232) (lf 108861583835156) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7895918115861830975622) (lf 1008901984982138926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 1134992876326354972) (lf 35737953542169) (lf 35737953542169)) (node (lf 103971162662587912732344344) (lf 16107044928) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852466233) (lf 108862791794726) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 7674728331454972461094) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 6198817656675055681552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295801989) (lf 117658348077086) (lf 14295801989) (lf 14295801989)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283))) (node (node (lf 43432789811215) (lf 3440993) (lf 8707800052675719594040) (lf 43432789811215)) (node (lf 11068532865973856059428) (lf 131951059927056) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535523106831) (lf 1135001672419377196) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 9002677718788222386190) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 10200834072) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 123155503644696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1135006070466002996) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 9002839851673342902292) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988180) (lf 963870386754863158) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 833265998702641304) (lf 8265105201110486532124) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 14227767374) (lf 1827037) (lf 1827037)) (node (lf 2064608) (lf 108863999754296) (lf 2064608) (lf 2064608))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 134153707094086) (lf 1597575)) (node (lf 1279072875734867988) (lf 138549404860494) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8389140541) (lf 8855211861385427648542) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 131956428636256) (lf 14832803997) (lf 14832803997))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 108864805060676) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 7822194185559232315408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 98967321215016) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3482023) (lf 9002947964452679057476) (lf 783713206178758790)) (node (lf 96218744414351) (lf 6715371531134182948888) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078771728) (lf 7822239238048180518958) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980484325) (lf 108861181181966) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 819744752982736926) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 92369446043676) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 8265105215404137693238) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 91269531746326) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 91270471270436) (lf 4630814725)) (node (lf 122056462221454) (lf 16107462768) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592303) (lf 8855247890182446678046) (lf 4362592303) (lf 4362592303)) (node (lf 53332555800657) (lf 7674521149379438624776) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1155085) (lf 3342663) (lf 127557308317776) (lf 1155085)) (node (lf 128105521160359) (lf 8264952072126085890064) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 8265096200508301541416) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831))) (node (node (lf 936828446616682632) (lf 3473789) (lf 9076770970644182138950) (lf 936828446616682632)) (node (lf 12282405043) (lf 8264925054926368129048) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1080959575597367342) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 7969930266636251168782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171548823) (lf 963864889196724268) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 810733700068573212) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 639040) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805928259766) (lf 1343524) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 9003056033251550101540) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 5829873768000938803216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 1008893184392626206) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3359063) (lf 7305793459875714990136) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 1080943082922901520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027366541) (lf 9297969755648862617644) (lf 14027366541) (lf 14027366541)) (node (lf 132506789388457) (lf 114358605185036) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46731190509587) (lf 774708756306296856) (lf 9003074071839315427408) (lf 46731190509587)) (node (lf 93091568025198314593337380) (lf 1008889885857677336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 100067638165556) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 129752305074196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551422750854) (lf 819754099167117364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 10469572636) (lf 3825639449) (lf 3825639449)) (node (lf 123709622493337) (lf 131948912164936) (lf 123709622493337) (lf 123709622493337)) (node (lf 1693418338057388088) (lf 134151559610406) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 8707800042780114944038) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 711647910256951312) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 9298239963929923944478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750407) (lf 3539297) (lf 8560262128882793775160) (lf 25840603750407)) (node (lf 130304812884133) (lf 6420169582758764707864) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 1008900880974069804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314408036) (lf 9076473702282449567758) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321931657349) (lf 774708756574732316) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 6346391615862070296604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 8707800032884510294036) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 12214362166) (lf 101715094462613) (lf 101715094462613)) (node (lf 499755) (lf 123155772080156) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 15033172046) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 129754720993336) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335443) (lf 3408145) (lf 129756331606096) (lf 1335443)) (node (lf 120956816359564) (lf 1135023665269669972) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094009373) (lf 783713200876404766) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911))) (node (node (lf 756688309946753158) (lf 3473729) (lf 129755526299716) (lf 756688309946753158)) (node (lf 57727112241189) (lf 6641611572038928285712) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 954855485616947240) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 9002893888271801679880) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 3162487) (lf 8781623064364780814404) (lf 44531361898505)) (node (lf 1071961176664260774) (lf 6715389545532692463640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353681) (lf 95662343979054) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 10603487262) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 7822194192156302082076) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 123157516910646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 114359276273686) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 8707610890496253411364) (lf 13221568645)) (node (lf 303139) (lf 5756068777307456864272) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 819741998834958366) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 90169080578056) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957921293) (lf 3457353) (lf 135253889826896) (lf 24740957921293)) (node (lf 128104447385737) (lf 819734301314039824) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328513094792527882) (lf 117659019165736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781959) (lf 8781623031379431981064) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 774708755769425936) (lf 9076843028238220197958) (lf 1204243)) (node (lf 16308953267) (lf 810731501045317656) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 8265096203806836424750) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 8707836058382994440206) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488019) (lf 11543085091) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 819740898383806492) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332377) (lf 1135023662652096576) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986913385) (lf 118758262374436) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 108862791794726) (lf 2617434119)) (node (lf 99517413531813) (lf 6641530507245635469328) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 1080950779504345118) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 7969732104954111623176) (lf 1876163) (lf 1876163))) (node (node (lf 10537246853) (lf 3539287) (lf 9076680890955053170744) (lf 10537246853)) (node (lf 11745452171) (lf 1080943082922950672) (lf 11745452171) (lf 11745452171)) (node (lf 15906414733) (lf 7822239236948668891180) (lf 15906414733) (lf 15906414733)) (node (lf 131957033582760) (lf 107761535320076) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 46732801155093) (lf 819744752580083736) (lf 8781695132953935151192) (lf 46732801155093)) (node (lf 101716973740197) (lf 954846689524039704) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 1008905279020466228) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175145169) (lf 118757188632596) (lf 16175145169) (lf 16175145169))) (node (node (lf 48929945346069) (lf 963869287243235380) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825541145) (lf 1080949679992717340) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687640) (lf 1008923970718318664) (lf 123159866687640) (lf 123159866687640)) (node (lf 1711436585662906428) (lf 1704016) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 8707836071577133973542) (lf 40133852274697)) (node (lf 100617059377319) (lf 8264852992934283558928) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200121538) (lf 774711500119310376) (lf 126458200121538) (lf 126458200121538)) (node (lf 7315693637) (lf 127552476479496) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365067) (lf 3342691) (lf 9076843020541638803512) (lf 87420906365067)) (node (lf 1062944631225090188) (lf 8855139800492854706200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 8265096202707324796972) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 107761669537806) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108257235077) (lf 89620667170844) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772698647) (lf 711654508266242076) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 138550545711156) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852679221) (lf 9076843000750429503508) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428007063) (lf 116559171977280) (lf 119309428007063) (lf 119309428007063)) (node (lf 1414164371881738282) (lf 6715371534432717832222) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510321749) (lf 8855401042256591503444) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 108864805060676) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 1138821) (lf 3416479) (lf 130855037943876) (lf 1138821)) (node (lf 828746454143238280) (lf 1335360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 9297915704756752678942) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 131955623329876) (lf 8389369885) (lf 8389369885))) (node (node (lf 84122371432583) (lf 3359031) (lf 108863999754296) (lf 84122371432583)) (node (lf 100617059360903) (lf 756683906530738192) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 783718699374067752) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 7231952413996934955016) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 3309933) (lf 8707755023276515573828) (lf 96217938911371)) (node (lf 61026049810471) (lf 6641539518842936737816) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 9298167914032467279916) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726061) (lf 129751902421006) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283269) (lf 1008895937198424092) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633258007) (lf 6641584557038233780252) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 1135007169977516086) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 114359276273686) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 130856380121176) (lf 2483101701)) (node (lf 1288063580368977934) (lf 14362001443) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 16980091061) (lf 9297942726354516951070) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 81372987424776) (lf 6376054815) (lf 6376054815))) (node (node (lf 9597722763) (lf 3195205) (lf 118760544075846) (lf 9597722763)) (node (lf 57728185999397) (lf 9297942718657935556624) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333810761) (lf 11274813480) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 8707754990291166740488) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250851336) (lf 3539321) (lf 8707800060372300988486) (lf 1225023080250851336)) (node (lf 1466419) (lf 9297933715856727310360) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1135002771931004974) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 8560117990604973473806) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447049751) (lf 783720904101576748) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 783712101364776988) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 123151745351744) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896951) (lf 7969822184643240591382) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 127554355527716) (lf 13221666949)) (node (lf 1368227) (lf 6641512492847125954576) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 86866653610014) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 108860778528776) (lf 15101321425) (lf 15101321425))) (node (node (lf 9731940491) (lf 3490127) (lf 129757942218856) (lf 9731940491)) (node (lf 8560118005452542083208) (lf 79170072215568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906513099) (lf 8264925065921484406828) (lf 15906513099) (lf 15906513099)) (node (lf 7584161895) (lf 9003074032256896827400) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 8781623070961850581072) (lf 14161191059)) (node (lf 64324987412517) (lf 819738699360550936) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 117659421818926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792662171752) (lf 1212436) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118209782210711) (lf 95668450885678) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 963856087936139292) (lf 3825655849) (lf 3825655849)) (node (lf 53332287234073) (lf 14362001472) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986683961) (lf 1359910) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 135251071254566) (lf 13355786375)) (node (lf 125906229502117) (lf 7822122127965194256400) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9298113863140357341214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204107) (lf 3318163) (lf 9076689898154307928120) (lf 17043571204107)) (node (lf 59926403964965) (lf 116557896908816) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970471896088716) (lf 963864884029161516) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943787) (lf 9076626823570268815372) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371454885892) (lf 1008895936929988632) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 8265096191712208519192) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 963869282075787316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896947) (lf 7969822183543728963604) (lf 7986896947) (lf 7986896947))) (node (node (lf 48929945329673) (lf 100059853537315) (lf 48929945329673) (lf 48929945329673)) (node (lf 833265998702641304) (lf 8855392004271011168284) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778323) (lf 16912449608) (lf 778323) (lf 778323)) (node (lf 1139544861982818492) (lf 1998964) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 127556637229126) (lf 1138823)) (node (lf 972878684850651272) (lf 1597512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 7822194193255813709854) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 131955757547606) (lf 15101304989) (lf 15101304989))) (node (node (lf 92918464454789) (lf 3359035) (lf 129754720993336) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 6641602564839673528336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852103) (lf 7822230227550390878248) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413))) (node (node (lf 783705509597364358) (lf 3408241) (lf 8560226106682844512324) (lf 783705509597364358)) (node (lf 11142328842320922066958) (lf 86871619387416) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192721) (lf 7822230230848925761582) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 8781388847497343172622) (lf 16980517101) (lf 16980517101))) (node (node (lf 7822230218758660702340) (lf 10469531676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 7822176177757792567324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 12214452278) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 134150485868566) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 135255768875116) (lf 4630618117)) (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1135011022027194524) (lf 810734799580200990) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14967038111) (lf 82472499068936) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624270987) (lf 3211591) (lf 134153707094086) (lf 13624270987)) (node (lf 10920940896786378424328) (lf 810727102596153360) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 99135754527527676485877828) (lf 963862685006020648) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697043081) (lf 3391869) (lf 8560262136579375169606) (lf 114908697043081)) (node (lf 3691405331) (lf 783709903281045528) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 11677532206) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 7969876223440722624526) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118207768879251) (lf 94568939323436) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 95667980976156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 123151745400896) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 8707800033984021921814) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 8560262117887677497380) (lf 1006706695)) (node (lf 29140078370853) (lf 684626313432203280) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 1134993975837982750) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101272273) (lf 129751499767816) (lf 15101272273) (lf 15101272273))) (node (node (lf 86321394720901) (lf 3424597) (lf 130857722298476) (lf 86321394720901)) (node (lf 3154485291) (lf 9664200720) (lf 3154485291) (lf 3154485291)) (node (lf 15906463885) (lf 810742496161595436) (lf 15906463885) (lf 15906463885)) (node (lf 7047028777) (lf 1146892) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944596496403) (lf 734172511369134104) (lf 8781695128555888640080) (lf 15944596496403)) (node (lf 64325255864341) (lf 100065759117336) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 138550143057966) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194349) (lf 114359142055956) (lf 16175194349) (lf 16175194349))) (node (node (lf 7896026205551489900690) (lf 11677319203) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543157) (lf 10469507100) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 16912449600) (lf 123709622509781) (lf 123709622509781)) (node (lf 7047159865) (lf 114360350015526) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 7969876236634862157862) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 6420178585559972954128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 8855446048566051340318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819))) (node (node (lf 43433863553039) (lf 3473761) (lf 8781587028970692018232) (lf 43433863553039)) (node (lf 11068532865973856059404) (lf 138548129792016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806735) (lf 11543248940) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930667) (lf 7305586271203111387150) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339626131) (lf 10939990040) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 131951596797976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 12080234548) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 8560181044298291658772) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028832560988168) (lf 1008906383028650038) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717040758936) (lf 8855401011470265925660) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810643) (lf 1135024762163740750) (lf 1810643) (lf 1810643)) (node (lf 16913400032) (lf 114361557975096) (lf 16913400032) (lf 16913400032))))) (node (node (node (node (lf 1204363) (lf 3391755) (lf 135253218738246) (lf 1204363)) (node (lf 1279072875734867980) (lf 1335374) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4094074925) (lf 9297933719155262193694) (lf 4094074925) (lf 4094074925)) (node (lf 2072797) (lf 138553498501216) (lf 2072797) (lf 2072797))) (node (node (lf 684626317392527492) (lf 3375425) (lf 114362363281476) (lf 684626317392527492)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 819747495453573160) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 7969876220142187741192) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3506545) (lf 9076734940747651481668) (lf 1187857)) (node (lf 131403384971407) (lf 756688304577249304) (lf 131403384971407) (lf 131403384971407)) (node (lf 16175079633) (lf 7896026214343152943150) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 114358739402766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17044108140563) (lf 86865713848350) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669491) (lf 6715389547731715719196) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 9298122883533751631926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 8560036930209727168534) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 122058542669974) (lf 16107044931) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592287) (lf 9297969747952281223198) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 7969669054559328321544) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559947) (lf 3375433) (lf 129756331606096) (lf 15944059559947)) (node (lf 128104447402121) (lf 8855247882485865283600) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 9298113868637915480104) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 9076734907762302648328) (lf 16577847527) (lf 16577847527))) (node (node (lf 114358941237388) (lf 3506557) (lf 8707908146763358076998) (lf 114358941237388)) (node (lf 12148170899) (lf 9297942723055982067736) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 1135002771931119662) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268718) (lf 8707800029585975410702) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 100615582834823) (lf 1008900885470511148) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 8264952078723155656732) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401625) (lf 963886874261880896) (lf 5973401625) (lf 5973401625)) (node (lf 135805928128694) (lf 101166076067876) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 9076843009546522525732) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 6198808649475800924176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 10603790366) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 90169080578056) (lf 1892581) (lf 1892581))) (node (node (lf 10537279629) (lf 3408215) (lf 7674728341350577111096) (lf 10537279629)) (node (lf 11745468587) (lf 9664266256) (lf 11745468587) (lf 11745468587)) (node (lf 15906513037) (lf 98967589650476) (lf 15906513037) (lf 15906513037)) (node (lf 131957033582820) (lf 118756651761676) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004497941) (lf 783715955561054232) (lf 9076870055333542608976) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 10201071640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 98961281515572) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194321) (lf 130851816718356) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 98966985769012) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 954848888547295260) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159866687700) (lf 639048) (lf 123159866687700) (lf 123159866687700)) (node (lf 1693417238545760312) (lf 1507384) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1122313) (lf 3506479) (lf 9002947947960004640806) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 711647910793822224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 131951999451166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 108860778528776) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794823) (lf 3162467) (lf 9002983986652628320312) (lf 43432789794823)) (node (lf 130303739076749) (lf 6641530511643681980440) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 1080958476085739564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314407980) (lf 90169483231246) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 99516339658901) (lf 783715955829489692) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 6420178592157042720796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 117659824472116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019665060905138) (lf 9002947938064399990804) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 119307280507029) (lf 10939334720) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 131951865233436) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1135039055815114830) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 130854232637496) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597587) (lf 3440913) (lf 130855843250256) (lf 1597587)) (node (lf 120958896808084) (lf 14228414548) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389107757) (lf 783713201815928862) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 8707493781512778776584) (lf 6510338135) (lf 6510338135))) (node (node (lf 756688309946753156) (lf 3506497) (lf 130855037943876) (lf 756688309946753156)) (node (lf 31338833174537) (lf 6715398548333900709904) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 963862685005905960) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 9076680864566774104072) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3252619) (lf 8707908145663846449220) (lf 44531361882121)) (node (lf 1071952929991475342) (lf 774702704026288152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131956429430928) (lf 95662746632238) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856929871) (lf 134149948997646) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 30238650327059) (lf 10940039198) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 8264916049926136627228) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 131953610063926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 118757322850326) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 9002758795676143108132) (lf 10000375941)) (node (lf 319523) (lf 5829855753602429288464) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 8264961087021922041886) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 91268592222216) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 24740957888517) (lf 3539273) (lf 127557845188696) (lf 24740957888517)) (node (lf 128105521160329) (lf 7822239221555506102288) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925323) (lf 123156577386536) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 9076770936559321677832) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 819744752043212816) (lf 9076870049835984470086) (lf 1543675923)) (node (lf 16308920467) (lf 7896017195049270280216) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 9298113871936450363438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 8781623034677966864398) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532435) (lf 11544059948) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558569) (lf 819740899323330588) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 14227767360) (lf 5973385289) (lf 5973385289)) (node (lf 7986913369) (lf 127554355527716) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 114360350015526) (lf 4765048839)) (node (lf 95119098552453) (lf 6715317483540607893520) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 1134993975838097438) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131))) (node (node (lf 11610988677) (lf 3211609) (lf 7674737348549831868472) (lf 11610988677)) (node (lf 15772016811) (lf 1134986279256702992) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472298791108) (lf 7896026213243641315372) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 131957033566376) (lf 108861046964236) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 29139004465157) (lf 89620398735384) (lf 9003056061838852423768) (lf 29139004465157)) (node (lf 134702591025331) (lf 963853888912998424) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 1135006070465888308) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 134150351650836) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759301641) (lf 1008905283517022260) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974313) (lf 1134992876326469660) (lf 101717107974313) (lf 101717107974313)) (node (lf 123159866671256) (lf 1135024762163740744) (lf 123159866671256) (lf 123159866671256)) (node (lf 1711436585126035516) (lf 1769560) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 40134926016521) (lf 3375413) (lf 8707908129171172032550) (lf 40134926016521)) (node (lf 96218610196615) (lf 86871082516496) (lf 96218610196615) (lf 96218610196615)) (node (lf 117661100425350) (lf 8264916056523206393896) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 3178857) (lf 9076897063737167347768) (lf 96216999387275)) (node (lf 1062952877763674252) (lf 9297861658262689251352) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843434569) (lf 8855392013067104190508) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177963) (lf 108861181181966) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136316053) (lf 89620667236380) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508519) (lf 7822131141761518780444) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 100060793143350) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566549) (lf 9003074038853966594068) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 117653516058659) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 756691603112132638) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 9298122900026426048596) (lf 8389402717) (lf 8389402717)) (node (lf 3260675) (lf 114362363281476) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 134153572876356) (lf 1204357)) (node (lf 972861642219094152) (lf 548928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 92369580261406) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 138552693194836) (lf 15101305045) (lf 15101305045))) (node (node (lf 92918464454791) (lf 3424567) (lf 114361557975096) (lf 92918464454791)) (node (lf 127005875364007) (lf 756683907470262288) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 8264925063722461151272) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 7305739390291907379208) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3342701) (lf 9002902928456405270596) (lf 96217938911367)) (node (lf 61026049777679) (lf 711652309242986520) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 123156845821996) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 130851414065166) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6641530511650192507012) (lf 1080953531236483100) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 6715371533333206204444) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 12214337590) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676543674628493180980) (lf 118757322850326) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 134154915053656) (lf 4630585349)) (node (lf 1288081172555022350) (lf 14362632278) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 81372987424776) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476770955) (lf 3227973) (lf 127556637229126) (lf 11476770955)) (node (lf 57727112224777) (lf 95667175669776) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852041) (lf 963862685005971496) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 9002902895471056437256) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080250834952) (lf 3187075) (lf 8781587036667273412678) (lf 1225023080250834952)) (node (lf 3691421747) (lf 94568200896536) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 11677466670) (lf 16309199059) (lf 16309199059)) (node (lf 61029808201775) (lf 8781478919489890746382) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 84023517546404981246148614) (lf 810742501865848876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 7822203199355556839452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 138546787188800) (lf 5973401685) (lf 5973401685)) (node (lf 7986798679) (lf 8560117995003019984918) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 134151425392676) (lf 13221798021)) (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 954849988058808350) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709890961617) (lf 114358336749576) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95118293049483) (lf 3539279) (lf 130857453863016) (lf 95118293049483)) (node (lf 1044936279962468488) (lf 954842291477413904) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027415693) (lf 95669054717996) (lf 14027415693) (lf 14027415693)) (node (lf 7584161865) (lf 78074720927756) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161207443) (lf 9663963152) (lf 9002983999846767853648) (lf 14161207443)) (node (lf 64324987412501) (lf 819738700300075032) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 9298167915131978907694) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662171728) (lf 101165002326036) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782145159) (lf 95668451000366) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655833) (lf 1008892084880932892) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 1135030259721961536) (lf 6510288921) (lf 6510288921)) (node (lf 7852597337) (lf 101166210285606) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10134610055) (lf 3309867) (lf 7674674288259443916838) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 9297861653864642740240) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565910645915652) (lf 116558836432926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 7674593206973476683784) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204103) (lf 3375457) (lf 7969930289725995352120) (lf 17043571204103)) (node (lf 59926403915789) (lf 117657408552976) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298741900) (lf 1008900880973955116) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15772246187) (lf 8707836057283482812428) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321931657363) (lf 1080953530968047640) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 116558433779736) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 1008905279020580916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7718199347) (lf 8560117993903508357140) (lf 7718199347) (lf 7718199347))) (node (node (lf 48932092846101) (lf 100066497511478) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717040857256) (lf 9298113862040845713436) (lf 101717040857256) (lf 101717040857256)) (node (lf 680011) (lf 963886874261880910) (lf 680011) (lf 680011)) (node (lf 16980517089) (lf 2015350) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 129755660517446) (lf 1204359)) (node (lf 1286173) (lf 117653516173347) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 7895981169550786134046) (lf 4362575917) (lf 4362575917)) (node (lf 1810645) (lf 138552827412566) (lf 1810645) (lf 1810645))) (node (node (lf 92919001325701) (lf 3391803) (lf 130854232637496) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 6715389541134645952528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 8264952085320225423400) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 9076626821371245559816) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908618) (lf 3441009) (lf 8707800059272789360708) (lf 783713206245908618)) (node (lf 11142328850567594852366) (lf 6346436649659320827928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473473078771784) (lf 98967723868206) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091565) (lf 91268994875406) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957683957892) (lf 783715955963707422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 8264898035527627112476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 7896161326730020814902) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 135249997512726) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 134156391448686) (lf 2483200005)) (node (lf 105014031999119) (lf 15033172035) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 7822230222052832739358) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 7231799291609604079624) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13624500363) (lf 3227975) (lf 135253218738246) (lf 13624500363)) (node (lf 92919941079177) (lf 810727102998806544) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 1080956277062484008) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724123619464) (lf 3416479) (lf 8781623065464292442182) (lf 79724123619464)) (node (lf 7717937171) (lf 7822203197156533583896) (lf 7717937171) (lf 7717937171)) (node (lf 16309182611) (lf 963865983540903982) (lf 16309182611) (lf 16309182611)) (node (lf 131957436268774) (lf 7969885230639977381902) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 87421443301511) (lf 94568939372588) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 810733699129049116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 131948912164928) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805189939383) (lf 8707836062781040951318) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 8707836070477622345764) (lf 1543577607)) (node (lf 29140078338053) (lf 7822104113566684741648) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223011896) (lf 10603724830) (lf 175926223011896) (lf 175926223011896)) (node (lf 1013431976714764496) (lf 130851011411976) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 3490133) (lf 134156391448686) (lf 95117487743109)) (node (lf 3020251147) (lf 79170072281104) (lf 3020251147) (lf 3020251147)) (node (lf 14832771269) (lf 7896017206044386557996) (lf 14832771269) (lf 14832771269)) (node (lf 108807456308923179341512744) (lf 101164465455116) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 29138736029715) (lf 734173610880778264) (lf 9003056057440805912656) (lf 29138736029715)) (node (lf 64324987297813) (lf 83568118726680) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 819754092523339828) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107217) (lf 118757188632596) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026202252887867526) (lf 11678277678) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638497305) (lf 85767142047772) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441764505) (lf 117653516173384) (lf 119311441764505) (lf 119311441764505)) (node (lf 1693418338862825528) (lf 118758396592166) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 9076689888258703278118) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 6641539514444890226704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9298167906335885885470) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9002758780282980319240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750411) (lf 3490145) (lf 9002947957855609290808) (lf 25840603750411)) (node (lf 95119232770189) (lf 6198808653873847435288) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 11543314476) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478765) (lf 7674521152677973508110) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670547) (lf 10201096216) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 138548666662936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 8265096207105371308084) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 9002902902068126203924) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560971784) (lf 1135007172595253302) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101716906541208) (lf 9298122869240100470812) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810635) (lf 14362001486) (lf 1810635) (lf 1810635)) (node (lf 1966304) (lf 118759604551736) (lf 1966304) (lf 1966304))))) (node (node (node (node (lf 1335435) (lf 3178765) (lf 118761215164496) (lf 1335435)) (node (lf 10478164998020038557708) (lf 639043) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074909) (lf 94568603549726) (lf 4094074909) (lf 4094074909)) (node (lf 1810589) (lf 138554572243056) (lf 1810589) (lf 1810589))) (node (node (lf 756683911430455428) (lf 3408193) (lf 118760409858116) (lf 756683911430455428)) (node (lf 31338833174565) (lf 9297933711458680799248) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 8264961092519480180776) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3506547) (lf 8560262135479863541828) (lf 9346855575561)) (node (lf 131403384938639) (lf 8264898033328603856920) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 8264961095818015064110) (lf 15101206673) (lf 15101206673)) (node (lf 16980484269) (lf 118756785979406) (lf 16980484269) (lf 16980484269))) (node (node (lf 30238650343447) (lf 89620801503262) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 774704902110019612) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 117659958689846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 101165136543766) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 7969741127546529169444) (lf 10000343173)) (node (lf 122058542669966) (lf 16912769148) (lf 122058542669966) (lf 122058542669966)) (node (lf 4228309039) (lf 98966650126366) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 8559964864919107715080) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740152582155) (lf 3408201) (lf 130855843250256) (lf 24740152582155)) (node (lf 101716168319113) (lf 9297969740255699828752) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 116559507521576) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 8560262102494514708488) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358941237384) (lf 3539325) (lf 8781695123058330501190) (lf 114358941237384)) (node (lf 16308936883) (lf 95667712540696) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 11677581358) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436235950) (lf 8781587005880947834894) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118207768879239) (lf 1135001672419213347) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813353) (lf 9297969746852769595420) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332425) (lf 1008922871206674496) (lf 53332287332425) (lf 53332287332425)) (node (lf 1112522164304265398) (lf 108862657576996) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 101166210285606) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 6346382602065745772560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 954849988058923038) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 6789140484234552836104) (lf 1925349) (lf 1925349))) (node (node (lf 11611021453) (lf 3424599) (lf 7969876246530466807864) (lf 11611021453)) (node (lf 11611234443) (lf 954842291477528592) (lf 11611234443) (lf 11611234443)) (node (lf 15906611397) (lf 819749694476828716) (lf 15906611397) (lf 15906611397)) (node (lf 1080992019110461608) (lf 129751768203276) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46731190542357) (lf 810737553325326360) (lf 9076897076931306881104) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 1008889885857742872) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 954862082686713908) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175177961) (lf 134150351650836) (lf 16175177961) (lf 16175177961))) (node (node (lf 13745439023113) (lf 98966985834548) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543145) (lf 963856087936253980) (lf 4362543145) (lf 4362543145)) (node (lf 1008925627905638552) (lf 1008922871206674504) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2072701) (lf 1605700) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13745036271621) (lf 3522863) (lf 9076734924254977064998) (lf 13745036271621)) (node (lf 88859811120682653817520134) (lf 711647911196475408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 138549069316126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 114358336749576) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 3195235) (lf 9076770962947600744504) (lf 43433863667727)) (node (lf 846771849111306380) (lf 7822122132363240767512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929432590) (lf 11543363628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590572) (lf 1163278) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108525703317) (lf 810737553593761820) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 6715326497336932417564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 123157382692916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 9076734914359372414996) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 5235015715) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 138548935098396) (lf 516139) (lf 516139)) (node (lf 122060556353738) (lf 16107044942) (lf 122060556353738) (lf 122060556353738)) (node (lf 3195139) (lf 134152767569976) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 134154378182736) (lf 7158066364012550996100)) (node (lf 120958896808076) (lf 14227767363) (lf 120958896808076) (lf 120958896808076)) (node (lf 8389107741) (lf 7822203200455068467230) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 78074452492296) (lf 6510338127) (lf 6510338127))) (node (node (lf 1006739467) (lf 3522881) (lf 134153572876356) (lf 1006739467)) (node (lf 57728185999399) (lf 783705504295010320) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 1008898681950699560) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 7674737322161552801800) (lf 7047274535) (lf 7047274535))) (node (node (lf 1224988445433233416) (lf 3375481) (lf 9076843027138708570180) (lf 1224988445433233416)) (node (lf 1071961176664260750) (lf 7822194189957278826520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 954858784151830574) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929839) (lf 7305739393590442262542) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47830836371475) (lf 10603749406) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 9297933718055750565916) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 138550679928886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 135249997512726) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 101166076067876) (lf 11074117765)) (node (lf 352291) (lf 6198790635077291409424) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 8855256897381701435422) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401323098192) (lf 1114120) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9887652990688889487364) (lf 3244363) (lf 129756868477016) (lf 9887652990688889487364)) (node (lf 828755251310133384) (lf 8264961079325340647440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663115) (lf 131952670539816) (lf 1663115) (lf 1663115)) (node (lf 15503777959) (lf 8707908112678497615880) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 89619861864464) (lf 9076897071433748742214) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 8264952076524132401176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 116559910174766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 9076770939857856561166) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145171) (lf 810743601377476654) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 1008923970718318656) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986913337) (lf 129753378816036) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 118758396592166) (lf 9597689991)) (node (lf 125905692598437) (lf 702640711002193936) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 10603839518) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351))) (node (node (lf 11611119757) (lf 3359067) (lf 7969885253729721565240) (lf 11611119757)) (node (lf 15771984011) (lf 9664315408) (lf 15771984011) (lf 15771984011)) (node (lf 990906280788394124) (lf 100067101294636) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7449976939) (lf 114358605185036) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509573) (lf 83567716098072) (lf 9076843038133824847960) (lf 46731190509573)) (node (lf 103916265447589) (lf 1080947480969461784) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 12080119860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 7231952420594004721684) (lf 1990771) (lf 1990771))) (node (node (lf 48929945346057) (lf 1135006073083625524) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 10469621788) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 14362001480) (lf 778333) (lf 778333)) (node (lf 16980549869) (lf 1900648) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 9003056034351061729318) (lf 40134926082057)) (node (lf 127005338443943) (lf 6346436645261274316816) (lf 127005338443943) (lf 127005338443943)) (node (lf 126457193447558) (lf 94569274638376) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852564549) (lf 130851011411976) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 3211625) (lf 7674737355146901635140) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 85772107743256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523123217) (lf 9298113870836938735660) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057873069) (lf 114358739402766) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626117) (lf 89620667285532) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 8264852999531353325596) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 954863182198341686) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 1228822) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307280490633) (lf 123156241842240) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548467) (lf 756691604051656734) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 117661971955796) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 118760409858116) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f348b0529b8d6e1cba48cc90912314a661998408a52f1efc3de90f2a52b01140c45293848a1ae4337529190b2203a947c1470b0214c2946d28d156e1df4558528d8efe1e0c571528b8a8e4a0a944c00f002a042a943c53d250b24c4466c92311994a0e22c9281807611b293fc6ad0dad49f62198446a4f71044224492192621f44403c807124149e620987d888c7114423152779f663f7c14d8fc4a4eb08ec12a527380c20252938c6ad0da949be22886750936118a936c76d0bed49ae16a80ab021149a60a08188a4cf18b411c51a1887e468292ed25d0c71499621c81970451498e21d80f704553d062198f40a4c31e3c3c4866ea4bf18ec92ec44b24b723bc478889ca4b315e40c8c8d71089062e0c580070321027612180390d2a0d9c15b826c81370274001809a8ff320443fbc0010ff21fda241c06f090520c649188308907116c2c986bb0905495e85e908b0f8a432a92ad25521121f0c86152558f9a1f04848404b80a63f64028804b246e3f12929c5570bad15662a585590bed494619d8408a49f183c271524d88b61ac4240524b86660ea28a4c04503193d06209844a9e4b3c9487390e90f8243c2792cf2522821f148a84f258f9a1f0c8a44f239e463d0479f87cd1e513c8e7928f390f863c8a792c7c50f823c9223ec45b08f9492622c8243008e007a923c5250bed491616a82f691572394455484f9252213a23ec58708f9485e358924090af050c20448039006215a420d2171081490e22d847ca483116c23f523f8d6e1afc18d523788b648da91ec25d003d2036425863b101a23ca918d231108148ee27992399012211a91bc6bf08fd0a4e1228292a2fb18348be5235884e113a919c61f0bfe13cc31d88c1918248c649c88e6a45f06040b7801e82f705ac0bd801ea45b0b5418f444f8c26113a915c60f0ac148a622d8482a44f486c31d522588b61afc24152238e2e33ba910c9391181487e45488279212209a481c91d1205487630484de9107203444148a592522292469c93911a5230e41b88e890132024461486b925e21aa90dc92d11d148664699217927224aa46cc8f111b1235e40388d6911323644788888a42b22ac4728854a427185427248dd914a24a446e517f8c2e45fa908c881124620e2906c6192419483e452892911fd1cde28a8737232d4836215821ea4171dfc20c87daa4130b5418d52078d5e1b52902c6550f651b7636e87c70f923fba36ecff10f96408236dc6db0caa1b72901cff7204e1f348155201849a3ed28ffc6610cce1cba8fec6550cae1cba8fdc83d126947d605986eb1035478635a87b29223202448851bb883646ea8dbc92d100b105c8f047378a2a1fa439b85170c9a191430488051b5213e48e28bd322fe10ac10f821d23de21fc05984c7019217dc0a2801f15aa46dc071806700be048c40f8809113611341d983d904162d628dbc2371baa47d467791b718a947e61d88407064547be06d821e90ff091c1248408900b36a430486450c9a145428b87370fd247bc7f287e10fbe375456a8805016602ec677881b85aa0bf2402c41115aa13e46f191f919de47d416a82f9024647ec204824b1036475419288051ac621fc1e68352a3f710446ea8ad5195647d41eb86c9089a225c44d8805101221fc40f812301660bfc12586950dba3fc42048367064a0d4c6b151f988222b5405d91f5024645dc40f86031012376444d8793089a47de1e68d62a3eb038c075823718a947be8f787c71fb947be8f78fdea3e71efc3de8feea3e312fc2fb51ef8eee3f743e587bd1faa3f9c35786db0daa0acc32b86850e5e1f948f6c401063547ae21487170fc947a63648748a3cf1ef43dd9020a3cb017c04b80050215478e033810aa3c318148efc77f0fb5477621891a6a3b7202440f8122a3b3225c41bc92f106d475e8d6844690432274091880b901620828eac42105aa096c8e884d505f1474e1f48fd4a3a3096c21082f6a39f041c11b51cd828e08d28e5c3552393225c8e3c92f10fd471622e845f0bed470e2d3851f0a81470620e860522ed46fe06e826305fd46f60a587770ac546de20791b6a377181437887dca3730ccc8da51b78c4e463a8dac2d5084210228d9c605042546c60a581eaa35f0f343bf84470fb246b64968896a357108c0ba821ca353087c10d84230319469e193838aa34b0f8410551a38c0a1f6a8d0c1b10469467e34386d4a33b1a4c236519b909a216649388588e6f145c28a873715a923d607b88f48e6f36a439b8441232f378c39a8dd51a5a1c947f147378c1231546ea80eb0c4e463c2078411232d1cd639a865f0e6d23d63928f06822303a477b410f821e0034088489f901a227a43bc80d10ed1fd63fa88f50ca546661f08089036a082a439c91310e5465e5e9917f19dd21be49c886ea32b050400f51938a4a158a8c8c7470fba2434496c92f1259463e21a918d8896462e1159189912a461e49c8840909323c4424518581660bf28c1c5e309e9460621082f8a2ff037c8bec427043d45ee21991798822112c05d889d042a20f6405883ca2ef02ec10a9175824645ce41b892f103545c6280916f8c3e18ea8b6c6670cae10ac30c821d089e1f940ba879a889f05dc10e444d889e0fc4226516b8bfe104410951698c4210d411451678e4a1d2231fc4bd09b918f631f85df0c7945961df84310899) (ReplayFast.packedGroup 6 0xff41d840f9903203e29b8c6af0db14d5e21f8230a66b0cd40a453258d5e4c92983c2b500c6025a97cc6af261d4bde19c81489227244c81f481990321fea977c5f30c9d229e44888a6a52f185c10d52818c5608ca938c55d233949360329242a41f01949265203897e02c28fcc43d23f147fe20383b0a3df1ffc43051dd8be6137a8e7d20f239d22be44a84488a2311cc45788910a21473e33a86cea38b1adc9145161a2c222c440a51778ea21b6a49cc0c1003d24be8fe9270924f47fc9b14923887e4afa48ec60d0435245e07c92ef04e9244e822829f2065242635c828e91f7209c00047298dbe1ca247cd1c526ad23c620d91768dbb1b7490148ef84024c1a472c45925f1238e02e933491c31eec94b48df8c2e47ba12cc23b04b1094e11d825284af08ec12b446788a2119a467c3b523b909e611e827884eb08f413a48c98882473a23bc45308ed228624f92f691172284445484b9142212a41fc8a1107d208e4508822918b23c447748bf91e2233a449c8f1118920ce47888329003224c40047ff91ca1ffa45dc913117521964898864903f244c40f48b9924622e2440c923110121e6497887890cf24bc43340a3925e028a43dc93910f5221649c88848ffb24243fe44bb923a12ea448c91d11910cc649383308fe7249c3f94769922e1da2329c8fb0ca5223e47c86528bd3238c2f4487b91be17a243cc8e10bd112ee45f84ba87f722441fd4867911e0fea198c87906611ff643d833085a7219c16940018ffa00023fdc7fb00011fce3f980008fff1ffc000480190020002346c7df0d1a4a029b7c6b708f54db630692a4a5c7173497152e584064b9a40ac05d10294b2e22d92e4a51f090c96542558cfa095222fc45f251d458602e9160a4c7189c931447d80de11f2170c24705c10a3e122828e851b0914146426f848609ba136c24304d909a6121826884d7090c135428b848a0a2a19fc249067d14c622f853084cf090c13351a3883e468a8f5c61523d54dae203840507514d2e2928594a5d706a400f430181f6007a17dc2fb08020c02974c05b047a4d2c97492eaa5ef00c497b536980ca4d9e35b9240875f116c2c283aea37310f48dc48639126218a9b2c4bf09c50e461c88408a6c71ad43d84481807612029b0c0ad02194d7e2fa859ea5a3185c96852dd8d764b729aec53d26b723a4465c92f11954bde228867525ed4d668ec8444a6af49b42fb81470a614d560389224a59305142fb455b8ab64b229a9c23d060e09d2232c45108c909de11e8276a6a31cec3f4534f815217da9a6c06b24514d2e09e81db034d0e8e2c883a2a69315242fb53478c1e158a9a2c6b108ff116c032847e92530afc36c490192522402485c1ff006e0262394c72910c6224c48553438d121554986488d927222341fd53418d624b6a99fc6af0db219643d9533d88420dd299dc0df03114ce61a6853b02c54cde212836ca66b0dec40a533383fe4cc601b8094a65f1dac3d945698aae17722b2c5650bda15a293fc75124fd11b622c846ca65b184c10d532b8bea17cc2ca5329880e0c62993c40106314c9636c86590f614c8e35982b526394a7e11e929ea60b04f40d348b1a60a22c2990c4d9099617da1d1c58b0bed0e861d083a3081123de49488f70ca50a4612282909237249c48d531f8d624c7634486d8a63708f4028929f8d524a7a98cc0b302714c3622c930ca62f1acc36a5315906e210a989c2dd08114c4611e86a9070e09da987c76b0f614c36022846ca6171d4436a4815847a1aac13b40a3902a028a353c4590d1211b223ac4530d4e15b423a53098006004c349855308d922b645288aca60f155c1b4818ca60b239443053038be61372980c6b523c2199c39852ff8cce1ce2940c7190cce1e522cec45b2501166e2cd85f10b3948de0389236a5fb173c97dc5250b314be63b586930cdd4bde29b8464a5eb1a4c2a99282a33b11648ce52f38106204e4728812890307e40308098875f1aec0328480875b0eb420183aea5e31a1c36c52ef90ba206648e88188393001c00181c8a5db000c0e552eb8d3e016c13b447b88b611ea974c85f1057242441552e7857a026a972c06b08fd0dde130818506e70ddc1ff8372a5c7181c314864ea5c306cc3168598a5bf05dc3098562a5bb161423d52db8d121b5296cc1d11aba107466441d1882610342078cd2839b074400781cca5af4b5c96c8fbd05463fc296cc2a705523ed296bce4b1c820a9471d52d5848600fc13352d3886a188492e479f87b60f5c59c47998f3e19643cc52d1802a03248d4486d922621b2967c77f0f0636ea966c2cd061d4b2e34b826e874b0e941ce82c0a59315342fb52c7814a0382962c76b0f2d4b0e3b586930f2d4b061fe92bf8c5608da95ec60b0fd10e561cd839508114aee21e83a6a57305040e552b78caa195c3985147a28e453c8a087cb21d1095611d802b05ce09528a3d2b7228e1f2487352b78f9a1f1c87752b582820632959c18306e14ac6052810c8f73029408447b58f6a19843dc52afa16a42dc39e90b2a39b47342fb52a982de4aa2956c10d05ae029417f48879246221a955c7a916994aa6309821ca54f0e742cb52a58c56193a951c5270ee9495e052810aa4ab495492b52a1848e0b5c00f529f86fa09da94ec0110cdd4586355847388a611ca87ed0fd0f921f1c87b50fda1fa)) (q (ReplayFast.packedGroup 6 0x21b444d473382021cca47dc8fb02c554ce3ac86d6aa2f1acc36b52938086545a370c6e1252554c613182f6aa5f1a143ac86d4a7b34f6412a552d857a1b6a9ecc85510264f623a9c6ad0ea554ae31094e6a60b013c0eb9304aa531acc1475527886a1122a92c199044d548e13d83e1058d1bf637e87090cdd1b0613f86c0910f221c44c5521848e091418c551f8c2602b42fb551d8bfe502aa8dd20d007a525a0e1c1bd0386007aa8cc59b0b3e14942ee551786d6534222ec45908ba1372a8ac78b0f2219baa89c079024d544621f862d038a08d2a87c61d1b89543633086550f35542e2ff94e2aa1310fc0d88230aa0f18b40d98232aa0b18b40d98234aa0710fc0e08230aa031c3427254ff84f64aec163840729fb1d4418d54fb8bfe538c4618638a9f3140c30f94f78bfe538c461863aa9eb03ac281822b29e748c431e54f18c7a048c411c82311e553be03e8126a9db088493884e0a9d71a4c938846d29d3036c11054e7845653969188638a9c7106c05d8214a9c3188462754dfa21a3ab42459122a9bb121424e8e86a9b709ec18e491b85020eb23d5c8a312361eaaa6cc55509bd535e0438136a97b147c2d48540a92f1864a5e5051881e525a81dce5f20a20a8481d54d5812204e2a69c06b0b3d534634a826ea9871864a61432187c20a0415f431d8642101418e54cf82ee4cb2a53c423294d533628f887aa99709ec1d654c9a13e1f2c84b542f879a50baa63c51b0fd1531630691aaa98705d4a5e54c197a652fe06a920ca97b10ac10e54bb81aa086aa5cc6290ba2193aa5bc24d195552d62fe920aa96714b40a454b18a022b3aa57c037012d52b6034828aa9570b3407b830ea44b120c91283a8a90f521c4985489a9121f52a54c415049a0f441ac54a782ea0862a52c69104d521de187887709e950b60a5942c87d709f414283eaa94705143b88530a8a703dca29484990920c3aa50c06d051509a634882689093212443a43f987f20d4aa4fc27b06355276437830ea9371a5434887e490fb0d54446887ca93316e42a05497859a0bb2a4ac24d06a5503e263940ea92710ac227548d90d6471ca46549187ea0d52a47c51f0b4e15e2a46c2ed07f20d52a45c5e50a8152264418924a90f23342a05485850a4aeaa41c70b0dfe19baa40c08b027151fe1e4927ca8fb24dca01547b8a2e182432740c3819e030aa3cd1cf075951de12d836c8187030c00f547584b60afaa39c33306e151c628b80d70e2e5092a37c5f309c551b646684b70a7a118426f546b897e138ca34c4df28cf1a3c23654658f52233aa31d1d70fb5518644188d0a8bf1e14a1f54458efa5112a2ec44728b746b43ee54598bea138aa2bc0d702715156306917d043a00f40638167003d50fe20c943ea8a710e431281a50f5208b41c59451910e211278ec10f1e39510e2139442a89f145c327544d8a520522a25c29920c1512641f88d0a88f227c4925445925a1f6aa21c60d27d1510631380f7045950fe1aa888112621f6aa1ec6c90e9550ee20f860528731bac3ee543782ea0dc2a1ac7df05f150ce12d836ea86314942cb542f8f061f42a16c77706e150ae1398388a853052c10e5427810a044aa12d2ef09c5508e0be8370a84301a400f541f80be044aa0ec935118a18d29fac2b727e9506e388941981ae0bf2a0bc601241548e691c84f4a82b18ac8d053f788824fdaa09c5ad0c79504635d847aa81f49b43cd540d81661bac17e540b82aa084aa04c92d2415501e05982faa80b18043be87daa8071df48d154018306087289ec47122794ffe2d89132a7fb066c1c553fb864e22329fcc161042d4fde08192be90ef21dc46353f5807202629f9c091025d4fc635d847ea7df1a5413453ed9262201c3ea53eb8832482c0aa8935107a084a9f4c0d3043d4f9e41b882ea7cb378c3668cbea7c7010c13353e184f60c629efc60d043d290e0379242947b293452180f714794f7634593db807209aa8cac067232909d63558274852701a414953d98096020a1fdc30f10e60fea9ebc06b26cd473e03491cea7ab00fc13553c98d2e4f223a9c75325b54f4e3b7833ea7a3010c34a836b04d94f3e44b8448a79b0b8420446e58dca0b829e5c6670cae1e6a9e4c04708d94f1e2c1857f0bed4f1626185f688c719d42315271808a49c21b2c36504d94f061a593c0a78701bc90b53c18d02095a9dfc68308c54ef625e86e8a7770ccc1d553b98d624b2a9dbc2950db5205e3f980bf902e02fa9dac1f924e54ece02f812903f202529d8c0310692095a9d7c05b06f609da9d6c69504d94eae199843d07554ea62f58598a74f108440d53a581ae13829d1c17d23254e860d68148a73f06ac950539d80c207dc04c539b8d1609aa9ccc5f10c9d4c2e356930aa72f1a5c1365395880a0bf29c9c69704d54e4601c8266a71f213c1dd8256a71b213c12b538b80ca025a9c4c03b012d4ae60ba88ff8846229630b821c89cf1b3c47f88a508c5138627085ef09cd1a76388875c8a231a74247851085270c5c35c82928603050418092b8a39f0c5c484402da39e00b29c3c43f07554d262978773029115462a89348a70b1b8c9bc53838c7221e4474538186660db29bfc6bd051d4df619d92a2a6f70b743375379814e0b829bbc83722d54dd6200821ea6e7181c2b0526f8c1213720b8c171029100b6016926e9033) (q (ReplayFast.packedGroup 6 0xdba168c2d10e3e0c3aabdc505024517e62fc83df2af517e6b1e96590766562c2fc8d9b17e6341c218957523b2596a2fcc42105aa385438793a705f202cc1b387e517e617e4208821523b2568aac5d659076658f468b958b2cba597aac5d65907c658f42108d1707662fcc2268411112a225c43788371c2a366c6a48cbd0e1e47ac139879306ce380c30182150166562aabdd659066658f45f984112cc646e470a957b1a0e380cab98837112e112c226843507ae31c465e827b2abd598eb1e8bf30666598c70a957b1a92341c701860322f5598eb1e8bf308220ccc2108e152af6352470184330c06112c44b88370426052c8f5836d0f161e4412d8cbd07ae573c0d8955f087e10241d586bd05b2004c147566182f20db2b2fc4452aea10445ce55cf822a573ab2cd6591b35597644b883717e6596e70a8d07084a1c34ab986151c061e4c3f2565987823f52b2bc603042955560719554acab01042b0565383f608d2b28c4352b85593e28586f10d8e1d2ab26c5ed0bea1392b25d4db06360b6c085564984960dcab23c3d70899591612495f4a87324b4a1c546f8bd651baa06c92d106e1084302942d28021f74203940cac8717e48d5564185b21022af9d18710de57cc446480b90160492975c1af25d5579620995e5089558fe02f8096ac7b1f5c3f5563b81be0862b1cd60b236558de210840906da098c950518d8c4a46328edd1db108d58d66629597175158ce0d4944cac63125c874562f89fe11c4279562d821e3bdab15d189045158a612d82c0ac4f08341048061012d589636682acac4710ec1155621925a1f72b0fc33523695876302841f2c32084aafec1072bf953a60bf94e8ac3703a421d95b6ac3347ec8d1561790da20eaae7c10f2b9e3be2b0ac237014a572ab09c79506e158460b6817f003d583e3ca8372844b4624112560d87b20f045a4560ba3b2112ab04d1890895581e21a83d92a72558a959c423256558161eb83d9162d580e21984351841580625f95caa67700f499d55ff880e10041b755fd820a007aafdc169003d57e611a91cd039d57de488889a906720cc44e55f5866a007a424d26308762122af9c30907020892af8c41d0c0a565c8fd87dcabdf55341ba55ed8eee0dd296ec61708464b7446f821d11924b440b6801e9017202c44e55eb8636578c18f55e9897a12fc170537b90fe4dec20455e7886a10c461e539b807e4e6a68bc4331a2d579644b892d2ab5578e0348290abc3476422655df9dee327c6908d81295a57761398fc4abb73b347ed81191ded49ae93587b923a1345e2188d16abb3047476655d7866e1022aeac6590caa1edaae9d59106e95746204887f05b219baae7d5cf1a6203ac61055cf81d203b462c55cd85ae0432ae5c235046e019c08652ad80be4ab2ae4d19b04ad571e71f8fc500c60a2aae2c0ab05c1570e07586270455570613182fa86b70d6c20455bf83060882abfc6132afd56f616c93bcab7710c48eb55b9913e1122adbc625045556d68c395b3886a08aaad8c6272b5f03ac8c755ad884e037c17e55ab913e112aad4c43f0811569e4369050ab4b096caae836cab170bfc165958aab470ecc22655a188464b72acfc1a52b3b1894114559b8bea1372accc4210306037c11055978c0a538aacad1bb0c0a47eca71559387aa1132ac8c40705fd4e1e1999386ab1f02cc08f558d88460872ac5c3092b1303b46f9426588420994ac3c2d505f15616395872d0cdd53b630b94ec922f015c48b54f58c3e53d29ecc02b27b152662fd9498a8e3182ca38402d893600b2968c00525a14a76340929caab31a24985432181120c82a6bc10129ad54963129524aa031854a805437884650daa05c417281550ce21094328663090419847fd84821ff2169c23f05a512ee22a84baa803107caac53bf80664efa13ac05d04e94fa621393e8a5bb184ca0051af88b64b7287ec413235d43d687e87bb0f861f0487a42f58d220bd29c9c04727254f7615d93dca51f011c947558387f20ba2ac0c5ff082e171c31c88c32a3955fe10e821f014a48baa16c41f0c0a20dc4968213285a468aabec60102ae107c109557b884a05f43c98370aaf309ec95d557789ba13842fa80b30ace052c1085575881e1112a75c61729d555ce30194e2a8ab109ca2a5571aade19bc19b91b4aadf09fc3969208aadb0354a67556b8c3a17fc31c55698a025582ab3c3d90899496692c8228aacb108c22748fb813e00a447d55638c4a066411455618b5e18f29f0c43d27c1557e0d8843f074d557620383ff04b60be2a10c31b063e0294a10555b88265012aacc6050429555e2b68ef0aaab13e40915553808a156ca3344d78c2e087a17ac03f05ea09ba1c7c4c909ae17da1c6c38f07ea0e32232c0330d06119278cc061028207c40e74f0f9c423c641508f0e9e173c2c78782991c41376e2e485c70b6a376a979c5850f694a761a7825690ab019c089401380264a720f1d3b103c64bcc42a468d8eae1a329d8c683276128ee51d8a4502ae296a51dc16102b628ea913d2270fb9553601f954caaa306e4104554f83e2024aaa6c69105ea09aaaa5c6af2639552601a8098aa8f25d405d89a4a4eb466c93a5545807a0382aa1c035012d245e18386a509da245aaa0c5d108f554fe0348112aa7b181420f87dcaa77498ca9cd189089154de30287dcaa6b) (ReplayFast.packedGroup 6 0x372420796c32c1a225c44c88671062201c38f877716d6366c70185c103d60e143e856598a5a17da0bfc42302fe5962ae7d60516d637241ec95cead87103c22552b38f264acab60c8452d7f20c40f556bdaa22175ab5cc777029652f2b56d66b27aa0db2b41c92b280959ae1b6869506e1597e03781ceab530cccad4471f90d61c7c4334849859a2122ad1c14b292d562620e94049a8f461c9318df2823f047c5f94ba9806e0622434c6150e1a1f9208fc11f084a2ea46a49061083602ec16688692cbe351a690c6150fc933160bc95a2823f047c5f9483b838a5aaa08fce150c0a047c6a4917b20c1047e00e8cc51b8e348467380bb2b2e5ab441d881f2d06047a434c41b106a21a4108958905d1351e20d836f06e2092c0a58d46acbf0c9419996351119592616682e88e3f0c9438f82e89a8f351c10855898296592299dc041258d33165d4801d1b8e3484673841d2b2e02ec166883b107e21b449b82e904960dcc0be94031b6d2ea65f98ba90f26109400e81151a9233ec05d96052b123724219933b06665ae4b2f8ecf1df2331444b92c7087e21ac01e966aad7337241ec8b6aab1356246a4533b8176583499d56b3a3b2559a67dc01d1a92339c67d85f9082210cc591969f88964764146569ba35a112ab41d69b16a533167678ef90f72000c9634ba9ad721ddc00e8cc5175202ec70a96832d3d2ea600e87771752331407696b2998b339c6828cc5082210cc22596bba35a468ab5cc01d0bf2371c6908ce70c0a3694b5688f109fe36b2b5bc60302ae17042a24c8780f2321aa3ec15728f95ad61ed81ecad67585c6f856a38c5a071411c5635886e366a424c725109158663d4851f0b4e06942bc47f98ff2020ab0bd6192b2d418600e8d069a8f585c17442a5854a41825d4cd4717525864b1a4fd1ad460eaa735c43b18e139965f980bb1a0d394e7328e53054a39aa68bcfd11c823f1c1508ff0803b45fc00e409381da048a00ec01d23d61faa00ec7eb0e2e1084049825b2b0e372400e83dd1a2e0ecc3f587932ce602ccb50cbf3267710442248897106e08543018e02803b1fac04981152c0a1fbc3c9825b084259e4b39836d05f2037499d824705b2007400795150da2025416456578f52577e28f92598c4a49629f3d3e703dd0a36301828ca08b1044b2b40938fd6024c481c70f0fdd21465a99045178d194630c949706d21f92049c7eb23d6024c7f087eb0fae0b8c1a0836906ce3d147d9802f0cfa096442889030ca21cec3f7544b8bba3f72328cfe105c61942822c3690f263d140ab8db6a0673484b5695de9cab3954822944b1cf5395672a82a1054e40ca5a4c7cf0a721f4a58bc60308220a360ab821281270a348dc8115051a2d24b028093162e327c5a996a11b01024e16a80932c5b017c031831896930a342018441087a58145a48b17962e3f525a4c115193e2d4c6c08b49189158162fc8dc8940306d4a42428d851a28047ea85f92c090a367ea828d2bbb581464f83db16a50a367ea828d087e04542fc8d21189203a4b16428d851a17e458b428d993e34846c0828d2bb9395672a829b1cc55ac60ab94bc969301e40cb83c31f022d2472056af8be6031c05856a7ad4e2112b56c0ed1b5946ce20f91b2812710849cf8092aa63122474f4093aa62024ab55c333074d5aa603d85c903d95a9e41881ecabdb107caf656a5846a019c11b563781264e7c01b8218ab8f3f1477b83071fc54ac69588230a73f00d4049526b8f2a0dba500d26b084234845008115193e3f54146833308124e7c1d586bd051e01a4a818ef701d231229cfcfd5051a0ccc036828f0d663f7c15282a91f6638fc131939f16910a36138828d2b8e1acc1548fdea4d7108469089ff140258dc12d82c124d6360419983a928661abc3b586872c8219ba935d26b16a60f1c7ea52ad806a0252935c4211a4258dc12d82c1057e04540448da5255a31249358110a55b348408a95051b7e483c6d687a901da13fc2388efd20124054956952f8d5e54bab1bca01022a327caee8fd51f8a360414e8333074e38fc0308b49035658dab51c6bd00d20a3ab50c07907863902a3ec41f236620fca3e569fa80245cc08f4fb1ad3e0a8c14e8fb0ad3f38f414b8e3a9fa33f4414f829d1c953f467e882a91c795a76a2494bc8e7b408c812873d20412d2621080610126098c5a4569b80f63692b4cc061039d503620f940cac6f1084204963702f24a82b4bc31f06321ae4b4ac06305215a4e01b8372ad230f647ea568f8a721f6a8dac32506e91c2e22091b484cb1c2c132568d832608d2b45c07b0b9207bab44c0df2ce556663099598ab7f184cadf568789fe0492b42c431077e1122af6d1b32346052caf646f582961bd25a4c03706d92c5e58b83d5077e325a58bcb49077a2c5ab41cb6b00f63782b40c4130fb559ae207966aacff0b54212870f0fca0d9c17c567d912a1132b3dc411081e2e7237cc7351fc51bd605982108ca31be432886f4acf31c3caae567782fa0dcab3ac0b32ce55646210959106d959ce12d82faace30f7caa8566f8dd60bb2b36c71105f5599e2829666acd70db4204824b2cd30b2c1745667ab86599607591daacc71b1c3ea45f98bf205d4b1e94971c294146a9a9050acbb0f5c7ea565b81763b322fcc5f90fdd5966130836cab4709841b9558b8dd61f7c175871f8496)))) (q (q (ReplayFast.packedGroup 6 0x5d5e0da828507595a9e0cc96a6aeab113c3cd5753878e07b20f1c413231d009e01381e2aea3019c0e5572f8d2209ba08fc11f192e323c1da8c9e843303640b98218addf5bbcb978d5aae9f3b34ba6ce3f022e3bda67dc00519f55d2e0028003021535be36a82c0967f35bc59f85a91ae55d261f18261011e0afa13fc43904fd4fe620b93f8ae8f093464f53f98c064fe2b9cc61702e65ce2a90c1ab2a4158ee213963a97c705545f157458c5a4bea9f7d3ef04d24b5494793e32d995d0e059920cae8309347d957358de25cd2b9fc40d06a95cf60c988ceae771bc487e573981b6086a668c40d081e3342b00c5f32c0152f60ad94bcae6f0b3420a8866ae6b1dfc3ec57338e2256b297fc66125fd5cc68e38354868b525ca8d818c85d721ac433834505d5502e1e595e128155cbeb7783d9167d0e261938431190e221c1c4572d82aa0f2c7a353fd802e00449fe572b88521022b94c27b07c2557ab02c4172c0946de8db88972e4f0f34226572582c23d5a391c6930f35007620b801d23e9042600b801102111b1639186c50e915c8e3d485a70fa15c8600a800f02195c7e2358048920f218c483571d80ea081ab8dd22b2586158a2b3c60f0bee132c2b357198dd60beab8bc43727f55c56361807505855c4e38f8896adc75c4cb718d5aae270f341dd8d80ae230cec1d4570f864e0d4ab86c27b087a4822b85c52f0ee95c26a8287b4ae0f1104332866b0e5e573ab82c6650cd61cbab81c7850c02056ca1f57018822112a5f1c15b17c55bfe8fa91fb282d5bf68ec91f4adf70f2c9ac940aadf3090c12282c0803b058400e56f784ba037417d56f586720eaa9f5c60527d547be22991eeade710c46cd56f190421132b6ed1872db953a616094e9058d5bbe1e683d316a55bb607595248f031dec3c08652add70584b74c78306a95b9e39284f4adcb147c29f542f8b4e50bab71c3c11aa15a8e21f96a2adc31daca8687b286870d0c17456df84f647e28f7c05d23de09d2b6ec8952ae95b6e07181932d5b5ab49f056bf86360f84b56c4072af158d6b5f8838ac0b46dc44b959f879a1122a90c3392af11b9618a86e4a9d300e4a684fd182a2057440043f7aa1206c47e8955e873f0e7c18c431186721022186c31107ee0c32a2fc6eb09c15146420920aa527092c17d51f5882e180c0b082129ccb18140b0945e990f10c4224471f883e181441b892d0e3d2e3e21c959e946319543cb471fa80247d43ee445d906e084a1c5c047272d09fe0d2862507165144114411f823e35441e48d80823f0edc1de8d5a803b48441aa401985fa0be401f93ac80171fac212871f292e002c1b483a4801700743f584250e3e186408f800b087a0ccc20482db292e05b4989887f2a3609fc00c83a590d21fba00cc43d066609ec1d4957925261fbc3ef83a500321d6c22e471f8fde28c43f5842510d20da43c996050e3d28c63f59605023e002c21e8333084a0454434878b0f2209fcabc827b075221fc51895112c6a4be41d282c704c20252518c43d066628c4ac294e92a4109feb0296ac80171fbc00587eb298658345c7400b803a321c3f796052c1a045400e800b0166047c73284410fd6109443f88690e1a1e2c3c88dc92b0a113444d881f2db60fb41ae827f26f55b6eb02960d1fa95b5e6cd96a18f52382a732c7ef0fd65b5c906801d1cca5a82b6bc7ef2c0a58343f596d7171f525c2128b8f1fa95b6608d8e3eadaf02cc3f796a1ac0a58343f5842510d21e4c6e495e72d415b563649018aaab103c175427f84fe1b4418e95550eb95b4e20782ecada3000c0c440198666007ca8a86b529d1002e00c800b01c159861309660ad9f10943c986110fc95b3630784e50bea159a6e8c50b1ba1375e2118dd6a48f491c01c836cad5b57747ea4dd782ea5ab4a534b6580f639225abcb570b9217046eb4b5796ca16f45ab41c983920252b65d1d92ae95836b65960d1b015b2e6e483bf16d55b2616d80c924055b1e17287d8ad8b1a2c3438372ac974e4c270563583825212492c88b1249573e12382450635548613d964aa9d30a14a42806706393b66846903f05ce3b629fec10b2a414e1634984e4a48f0db4b35826a9967017c92b4c7d84fe0c725cec31325752c8e32f871895f307040dd801e914f17e4036831890a310e4ae146b9807a00fc1b945f9863e0c641cdc6b90521047e00e811f0bf20ccc3f5842510a21864a4b920d06d21f947f2938508120e6c3f78fe70eae1eec7ef48518fd6109408f87ef10a23b34434870d06ce1e4c7f08fb305ce2e72428c11f0bf2045400e83dd0fd60f7c3f7842518fa21a471f879310a22c8c4538af922f6180c659807916c940ce307924699f7000c0864b9d803a33ec5ce4c879cca3b322fcc11f0fd61fbc21285f9292e2e3e1b488688bf3047c3f585f90fde1094434879306d21c7e38f8f449667366c65e82731a91229e6438b328dcb02ac372450f914e143a57ccaf900f22e3a63ed39f006a00340704b23964601e463e45f9823e17e41f19032a0a34144b6150618c2e108ca74471f97e62dac0ab8e028cd31dac902879485c31ea49fe411fab9e047c3f5861908460074a4b920d2a3605b438f8333087e544443f8409270a029c3f282e10f1619a432f801f0f6207041d5471fa0c2047c3f5920d0166525c0a595a12986108c6a49635059a) (q (ReplayFast.packedGroup 6 0x47ee8fd953c9f3b1ddc0a5961c88cf14ec2334397a18615cc7ce4391872e0e425c6c15b02aa2e325c2cc8d170a055c5884081822e0202367c6770d9d5f3ebe897ceb0931e4ca115015883a1bc42fe87dc9f1f5054b844f49b092408480b848f201514e629c8f830ae2405229cc56f0ada3e3a29ac5391e9214d47ab45398a7214dc803513ba1c21f1489d584d9fd61f24809584b81ae4e4ac24d8492032124c8045849894a123480658478c0e193ac22c41f23ae54f2c21c365268d553e1018098a6370184aa7436580860d9214ec29d263547be6ea87251bc508f611e91ee84f308f43b083870ca6218c13c58418f7640b2c1fc06b021960f635882c6b0771aec96558398caa1ec2287c50f277d60de03182b1012d60d60318039055e025a1cfc407073d58d60ab9635051960be28680e9305d60ce21a862124bd212607b8848b06310743789226b05f18842fe9776b05b03ac2819778b0570f0464345918b225042482c0d509c122ae4558904b053017c04a521580664852351c6a30fe9609e1a59112b04b3ee48778f63869e3d8a7e3cfb51f8e0a64720582380c60e9ab7ed6fd088960862fa85ef0abd607e3149430aa875e94aa148ab9156119ac0ec60f0abd5b4600796d0b037035c17d581980664f0490ad21508cd605e4618636b02b171c31e5813832e10e472951938c0e17348c955d38842096cae958118c0a18d490d91a2a8bf02cca2f542386660f7ca11492192425a02c07c4130de2516cb61580d8e8e2444476580b8892496c31e58098bfe29a2c03c3b5088d6016358847a94bb544452e58038e024ef2c00d7c128255ffe389878f0fc95ff6206959ea47303dc91c57fb8c621fbabfcc61d0b5a18e2a43d4170f0a521abfbc417042554a60349528afa35f44251849721255fd644f844cac331894b0c57bb88225eea116c439045954861f09520998b0f8c662563382d658ca94ec02f2539547620b951cae170cf4b8557f3804a3ee2a10d5cf2841560e20a9582a91b1054a46430180ce0c02913c5fd244d53fe21e94fea44b01bc91257e388225f8abf8c43308623462bf7ce9509363adabf6c36f24e20db2bf5c41d0fb55fa620d8214afcf20dcbd757e587fa0eaabddc41b2f7558862099620afc74d6410a52a382d24a8abf0ce7705324172bd9c6892f655f7e7399059053a420abeec6210c3a31aabb9c0e92ee55f6e3108a7cafb310d4ab157d7a85a50042039184a4f710d493d4a9d953a29b2b11c0e92c455f56474863aaf4b003400180e0a06b40d431d4a4b8b8e170c5ac46e9af4a292a16fc2df0dd15f4e74284891d0d5f4684c848b214d436686c848b21c15eaebd48e952f563adabe7ce7b1ce6122473a57cd8caa48a2be5c5f50bde158abe4c41b04255f1e21287e4af8b100c1fe836eaf8718f4be0d25b08995efe0a28188af5b090cbd657bd8c321f92af5c407066657aabddc41f19d556fe21195be82e314a40b857b980f607b23c6ce3f1fbe0a847e24337866e1e32bdbc4a322155dae38796ce94975dac52557b5ac220872bd9c04108d95ec63d9859eaf5f104410a57a9af52445c245912caf5b091c17c57ab89123a82bd4c49709464402bd3d3c909c15e962e285b7149d4a8e29692a2af471acc3ae57a183725aaab09c52f2c255e7e2128650af3b17f42fd8dbaaf374624b6148bf917e2272630c5ad0b723182bccc5ad0b7237fabcbc4252a2a1f92bcad04320be0a6473c57938c2a1372bc8c4232c8a0dc41b782432c215b6630b84dca9cb090ca724ddd8b86377219ac0d1003d05c619a8170990710ec64153a18d224f6a951c33527412a8621a844a953b2a745c78aa08f1b1e3495155d1884257425f3c5fd0bfe17ec5f355fb807a57eaa72c245057d41a68909141092e3aaa826c40307fa0dd261cc3b308912fee61c83d707822fea824c411081e104c5cf50399df23fb408c8ece9cbb397481c90491da50d7e2e3835ea093045c72350398232046c70c503780ca00e404b5035a46208a272eceff1d8e047470f4e579dee5b647ed4e538c4253941144b13886a462a1afc5ad0b722d8a1adc35f06b50aa658983c116290a7e72e829f1cae0a6c1538e52853f3974154829f1ca5395e72b82a12069397672e9037052e0a8c7295037a0d20a647464e5da09240e414e8e5c9cb7413472d829b054e39a272dce5b054240da826d04d1d6e0a6483c578f880e10041ba55d99fb6576471f4db58b5a16e46da567da30e59f2bc6c6610a615e2e19a816902915e2603380692d5557d6211887f2bea1022bc3c065026d58a61f19628af0b46b42264ad18b72170c56857838cc219543ca526b848609249354b098b8e16e458457818b723192b4dc4132d365a02bbfc6cd0fa95df606a84d6a4d719b432e926aaef7556c20991d69dc33b841739042aef3188421a97778c7648c41154b518b8e2d42bbad53904555dce21d952a98732ff41e28c389b47170c2dc8da2a85710dca154b518b722d42a73c621086a539ab09d66b2c253d6e7ce8e7903ae3d6abb8c8c50c795dbe30e925caedb0f04523576b8b762b42405c80b08995da630e8574aecf0f1c55d57659986107469257638c264fa2bb0c00f0006063a116c625034a08b2bafc091026d5d7621a8c70aeb74e4c1349719a5aa1382a9bc41f106e24b4a00953701665c62bacc7830039) (ReplayFast.packedGroup 6 0x9147e282431f660a5400480110532025c71f5953929a02ec4a95951811e097415f53a38f264e8aa58c6b126992b4e56d94b115a52b6e284850709f62b6a925c27b2495653ec2e8e90ab9f0c7cae7957eb29b342c6808ba128fa2c9a8d3c1a507761ea421c91a6acaf169cb2b5695aa7208a2157c2af2d2964e6006800332710dc619983df06e14ffe23893feab5b1c5cad64ff99ff23fbc3e08ff0b29710d4b049622b293110495f59478c4613fcc01c47109ed0b7616e9802accb570c2819664b28b16acca1c5090c7965060cc85af1ca564fe2208103046164f62208458b277462493159398c564bac07f8232b26f208c09259358b5e18e2c99c61d321164c60a587830a8164be2d7956ab25b11c4257525ba4b618e2a2dc41328b6112ac95c5a30a3e18dc916d35b0a811a4616a922d0632206c34882f6b25317041ec9634b24f15cc2595925a326225cc91c14b106e46cac90c1ef10661122c8fd18722d1116631592bf08b208d2b60c4352d8208a2c8ec3d90826626a8dec837125a46cc8de87daab7356e4109591ba30e498a91cd23924c55a7e208969eb2334d6414659178efe0f3449057d38c060584be95275804a0a64028927504ed0bce17882f308113e4e1bf837b20c90df67cf837d1f256456052803d08b1644e11b83fd043d4e869c993a109c16446af094e2b21f182c315842b043a4f7ca8d92bf046a029422c590d82aa0f2caf08210810301ac9214023809a008c040590b88262a82c84c5fb0c7123ee8d988fb28015ed62099405235a61ba9a5c62926955e5e0d581b5066954ce3429532a32b1d6c36d445988b24652bc8c4592f69591622c9790aba31164ae8561188b25e5aafec4592c8957d622c95f4abf71164afd558588b2584257cc45915f14bae22c92eaa5bb116496e557f88b257f29bdc45926f555c622c957ea8431164a10551588b255c2a2ac45928a9520e22c9482a71f1164ac241c388b2070a0bdc45902f51bf622c86fca5431164a8a522f88b248ba061c45901850c0622c8300a4c3116495046a388b24982337c4590cdd007e22c801e8d3f114c35142a38d3e01441518025321209dc9c783c701054e3e33b938f1021642602886770546009442d8861109e204c12b83d30105641ec838f3d09d644bac83c4e909da3cbac26d84d20196416c828e45090e390ac82c4a1092a3feac81d46709c564062aa9148a76700d49d958ffaa221762a43c51f26ff1804a43428ba6fe0eac14558fda7e2165ac7dc79925861582c7ac68531e963e6a3e8dd8b1ef1acc15a9694b1eb1d5c38c58f38c3e5602aa7d737112d1446158954e80b301642758510b1e337bc6a287251c1963be35787b0b1db04b495658eb806e01848e6c1f1012905160a291cd31d30ff410e516f8a0645bac73c435082217fcb05d60b042963961e5989ab1c714942e6855eb1c308842658560b1bf10ac30c927109921f92c6ec50d24bd48f622c82fd05f2029491e5397880e10041b64b8d808e4e4c9d39396866b11640628334927311640668938970b3a1c746848f1d112c465c28b15079a2c425c2c3d307b2322a391cb8d17091b8626d87230fc91a4622c86910dc14bb600392ecb1b71dacb8858d98f7e454aa3bc17528ed4eae1ef93aab1af227cc6ac4113055634e21f81b107be4eeac68c1032a11633e28697c2b16b4074c5a9008b19b461cbec589d8bfa6272c65c7172d9d4dde9bb88e8b193040c220922cb18f10341e58448b18b104c96958c38c5a2832029c6310fe1009e02982a3004d630607195c6b15315cc7ec5035832e40d2489c41b05190a9648998a9052e0a92c5fc5ad29f562f62fe98bba41616b4a0e58118efe6042c5cd41d202962de10181f70b3562d62778efeb1670b9c85a58b1891e12a474858af89da4042bf0d7e11f7162b6300851f02b6521ac55c43f046962a682b829b2115629e08196a29f8f3f1ca8e4a0d82062832c52c0b30269628e21a96c2b14310cc225580db01a18f2c4fc4352e016276209925cb1375f648c49526b13306647c258338bfe1044c195897892e3a4a9f3c28d02ae4f9ac4ac4353127496c22458918c6a623ea0488e8b11b17fc478588b8c0662263c191c2afa747d4adcd4490a814366be990d91d1950fe1e6877f0826482ca1f893707ea56e2c43c77f1fc9621606a95beb10714d47a758818e1e561ac3fd1ad2a4d61f630b80d5044161eea2387d4b0f310ac11054bb8c2e52eac3bc42506e15f4ebe984970946434ac3acfeb1c82125c7f858738efa518a13fc32707761ea413f54638826518a8ebc41923ae505ac38c6110ac15576aae9432b0df104cb424fc7918618f27d8cfb11f8d61b6474892d282d61ae31485949ccb0c9c7324397872e4292c34c6290b2d4106854904105ce3b72c33c0ed1e35619620282f6b0c71104a8258618bd608729d7c6a5275d617e852902109123ffabd4d7a9092a12ac2509102b0bb121c2498e96b0b7127c75158599ffe402c2458e48b0af146c36a50358c4210e481a4a0d888208da32dc64508b7192c2fb445988b22834c2b865b08b6198e2448fde88b7116c7ec465b8cc6196c36a875b1fb5615e506845b08b212147ec445988b23f5aa98c4a32a6147ee8fd91b2b0ab0ccc2109476b0a70f7cbd05851847e0904433582f887660bac27c44104695f4641c88cd0a7d))) (q (ReplayFast.packedGroup 6 0x2502490c42105fd2466300877d0b4e2482429d4c725491e1e1fe876386da05f493547618bfa1c6620983cd30fe482a196c5fd32b60b8690d97f8805f24f41f183dd07660924121814b06ea102c212802f1f66113444b8837125a1c64170832d145627bc2e385ff0862497430f8a12865b1814a00953d05ce26a44da85c70862497430f89ae85c326144c489790bfa10c42e3897f02cb187c92e402f8492090c0a58375084a102c49e83e307ba0ecc1a082951f663f94226802f253a225444b8853110a20dc496882712321c643b0898912f210c4bda898102ca464c19682e113051d867f282431f661a040a586650cda055c4b487632a7a1e1c3b087b31fcd1d8e34080090486005c17382e532be500407087872e061d8c44649698cca19b44d489b123261edc4d9894d8f523f9a38cc24312a625344b494010e3254f249ec93d2df2090c1b989ad26863f547f287cb1fb926b6b7c86650cba1b543ab824306e6006c00b8009002259140c48533052a3ecc7ea8fe51fc23f5c33e9818927b090c1b997c5002e0024008964529ca5be4332865d048a09247648d6f02fa07c40ff80e108da0e9c49e87570eb60f044d6493d8012005c0708979127a596c4d4596192a23b5ccafc7191d995c0e218843313263df44e049bf937e0fd4b81595d864e5c0ab8ac4491132201c12282430b8e6484b8a87d4b2b717f4b4056bbad761122b2bc1a52cad64662089918b2af10442249953912e20dcc82c96d162e2872c60c5b93211621e31085ff08925f8c44a889d0166461c462822b0c76038c27c8132b0f324b4a5a4993886a10c44c94a238c42171c510c5fd0c71276e51089db144617f43bf9680b0b346ccbd6c14b232526064c0977b1311263e2da898eadf70c1c82e4f7d848a091c2208f7ca58b02ec108525b8b76642282bc7d1288e11327cfc9790f52260a4ecc6d5058525de2fe969a92c325dc962896092ef25dc92d89d89f2f1864c3c4f938892511c3e949ad8486422476c9083210e12644d6437d9f3e3e4c1be8f969f270e1c7c990569f3f42447c98f9eadbb1884b1156c18a8e4c82afac77f13c114e629c8396a08f199432e86d69dc73b8c1739046aaf76584aafc77f32b9418e823906305323a027bec1030631139e24d84e69ed31e5cc434f599ed23df41a58f58a84b1c5c21497aca58b255c0b0894ca4b705544c051cdb20a6162784c62b0022005c94082350882043226bc4d713393b2e3049424934f0d244d34ec981225392712c0eb2af5277633280112481271e21a899c937f505c8d698c6934f0d2cb0e497782ae056c4bb498f8c4a0664b6049298b7e4f9a477d6dd2b85135e4a495c314290e5620b96fa854717fc4ee4111822a091400480110492090c1ca81110eee135c47783a7054647341b942a385462782477c2a302221ddc1ca82432f8a27822a7c42b10fd0a8e26b8395022a091400480110492005c04a955f02160e5412482450222135c08a800900220254aaf82a3087a091c18c42a384860454084854f0546263c07589c68a9f3be41a58ef489af135c1ca94e482230e5426b81111fca23bc21f843d07fa153c08a86650cba091412189a712520b124d3c0090022005c04a844f134d153e08a83fd0a9e197400480110cda005c3cd94e5012a05d44d3454f822a042432e80090cda0924121801706da1e5ca4b80e11d963b3c7638ec90692153a477c111022a002400b8fe511de269e0708ecc91df09141ca82490752197400482470022092400b95f5081210ac962454f932203a44df439589ae197433683dd072a1e5c4d38fe4872b269c08a8009002e044426b83dd07c23b340708617048e004400d949708560d1443f8395087e10f41cc8109012a23bc7848e250a9e395c26385f70c8a18ba712c1150012005c71280e09e13199400892410b3523bea4b8009003623bc712c42b0cd6199412288691e121cc4c6089ce934f045400480170222135c1f08ecd01c2185c0088777134e10ac3f2887f09aa10fc21e8109012a395a4ebd25b0899269e26b83dd07c2269c08a8009002e044476680e1041e0ecc14a995313aa277c2268899106238940a5968b13ad38963be81150012004412189d700f61724bdc80951c763894017929d027a214c4138164b2ab17f4bfc59538efe28da4d3c9570efe25a24b9c9a712a605544b953fd8efe3f0226bc11532aa268a151c0e901da265a088c2a3022a135c11181090222273a3a7c6210c4e37ca26bc2a3137a02ec05981150022005c26b810d133a572c95f861b10fe102c4c580b3241a281451b8a15139e28b421985030bfa497a26bc3fd087e135c4b842a3887a04549fe843d137a02ec15180b3022a091400482470022090c4a8831b2e0e1d3c7ea95d913164a5c0fe809492fb2c4c22642a3937a0a8c12189519fc21c661738fb28547655ccad80b332be38fc38c95d9076609141218759057e3f147d98fdf12a201ec1514719817602cc335865d0e324834ca9807b12f9657e08a800900220252cadd95b0176262acadc0b3294e533c906995b32be65864ef87831435657e05994cf294e0ecc12282492abe04540088243002e657ccb08e3b022e042c77a5961848a092430b9297043e07c41fe83a6b2bf0d2ccaec77d13b1656e05994a70cba19b490694cf0f3a3f92cacc1b10f620ec2cabc11532ab) (q (ReplayFast.packedGroup 6 0x3f7c7f086d7057a1f7c4ce813907d202cc01782108deb1bd4103497f92fe26024d5c66b0cca1cbc1228011002e044cae389ce92ff0ecc4bf499d8cca19741228243012227624c2c243048a0a54823927692ff199432e86d52df125d6bbe84d792920426502810909ad091e1da83272e7d0426123854f085e483405981092cca2852084c975048e4834059854f085e04248bf89bd2d86226c40f89aa92eb091c2a784411339046620884350c4260cc22581192315091e08482470fdd135e0848a2c848f090c12388f50212135c08a8009002e03844c2965b136923d62149880848f04544b48109048e04444d889b312fe187c07689c512ea270421888f492ff27e44d7897f13ce10c42ff91789367272c0768a109363091c08a80110486005c386810d1e0a3bd476382e71379091e123824308521c3c17f49ab945a28544e789a18a06024a4a9c0ed311923d62ff841124be45e428189ae89af26f44c594f9142907ce1248243266d04263f38a0511ea153c08484d7088210f44ad842f03e5135e332866b0e62254c4e741f3822a135c226410991ea0454332865d048a090ca4b810903e635bc36b82a5134507ce0f98f089323434484790cf0f7a0804860410991ea53144f088f5085626444d0866b0cca1cc408a8109089e0914ae389c90f063f924d0c8f50a9e10f447a94c50856113c4f08a1d140a23d4a62866d0856264430587e50dd6525c90680b3089e1b842a7842f0f061034a6289d30cda19943d9814b048a090c7fb900720623f047e9844903fa07cc34186a9112e39447c68387291a49d24ccc36907d1264632e866d298a5d524c4c4252b51261e21989ce93030f044d0495787b20f344ab4971887a0ec24b0c411321923d63f397050022005c08a89710216091412388f5064610bc5028961131523d64b88a052e0a004400b81150216271c4b088f492e325c408a9705048e004412180172e0e043496082f7048a3b34ae3954692e304544b4c009002e509407049618822112c26bc895230e135a4a9c303022a004400b810d129f0914ae34945adba03a48ed493d83f60fb247ac98712ea25c447a897e8f3b284c4d5478793c2006c004818f131655ec32e866d0f3a5c9450e43618012006c3c3893d128a17340c4836112c21734abd865d0cda1e547ab4361931628dc49e8787128a17344c983b30cba19b43ca801b00120624124824306ea11b41b0894f2ef610c44cc494f8c0a14544a7984528be5f8a4a7c4350862253ca8889e8928b24f43c3898b128a28dc4a98991130226244b489bc9313090c4f884110862321c4c496ba930326044adc3d90782256a4c0c245048626041fe96ab136228aa4c9c65d0012006c33682430312583a41dc43f1075254e51b893d0f0e262c32e8009003619b44a98a37128a284c4c54945946e24f43c3898b0cba002400d866d12a6262c3c3893d146e264c21889450c5226642928599136310c44e381c513e126661d9893d13161974004801b0cda06243ca89b3329a25a44f849938766104422496bb112e1ddc41b91b30296464ccab49678eee5eb24a9c797030e464c4f74361876610841b083632326259c504895328fa26c24b3c96728fa28624a2c3b31316104433282470cda1ecc4c889450eee0d8c51b96bb2b52271a4a2c3b30f0e262c4a29193029628dcaf091b2928b24f44a2898a932324f43c3898b0cba002400d866d0f2e061c8c989ef146d2516ca9844c927b1e1c4c586650cda3e744c883df127a1ecc2e889dd269524f63c38f9d131626441ef899307661744208865d0cda1e544a28a1b0c0a611422497e30dd6225c0598837125a084c0a589b3136245e44c1893c928b197433687950f0e3e744c5899107be264c1d985d10c5210443018449112e20dc109814b136626644dc860922f2513c4a2499993161e1c7ce899107660f7cbbd8993885e54144c949918766197433687971f8655ec208899114365aec21784352a0a26624c8c4111322277c8fa91bbaeb220dc1fa93ce93231044b5d96ff085e10d4a8289909f871744314919303e62774a184f9d9f3a1e1c7e1898a93a70f341e089d29f8728dc7e1842f086a54144ce4fc38c0a197433687970822112cb4d88972af620dcc2c4f9d946e09143c3876307fa5e84a8289931316090c515c6050822112c4c4969a942710844c04a09af0a46ea4f7d55f12c258724a7c99928fa253a4d9c24904864cf24d6c51f2fa526a61ee924a93131ddc44b992306e5260e28b8eca93030924121897986de3e741b6494188625b2cacb49218c5608d23c3c98b0f0e25023b1c24904861d8a3c3c66d0cca1ec451b8a2712420914124824307660f641e683a912da1e1c4f049218c0a091c1218969137a25e441b892d280254f490580b30dd624844f0497988220914124882f112e549c224899d085e10cca0a83a90762273c4b6819327ee4fac2da81ed1292278403c83dd134525a63028411322225244b488972a4e11244ce843327ee273a4b4c605048620dc49691b3280254f48d1920b02960b9c3bb89e106e611341ef83dd113628244b689a310ca1b3403f82ac928319b433287b1131610441248243146e289c4f889410c0a10c43d498d52fc66114b5d88970eee1dfc41b89e12366052c1ba8421137a0b9c7e14941878227c2429c6070ba6214a49ec9452806) (ReplayFast.packedGroup 6 0x916004945484870024180422f801223920f2c0090d45076e004866e803f002400f418980b64c42088c6090c9e17ccab680d528d2260a084c24d2b0500be2f582348013002414a86650cba091412186d924ed006e0ed81e51c59005e2fe85c30c3e13ecc4840118c621faa004c189002e268c08882450012004412194250a9e10ac9069497003610bc21f844102960a8c017822f20a21f9c16082bf0eee1d4404a8129070500be088870d0035005e08880170fd2006e017854e802f268c08880110312153c90682a30036568400b82492df20fa421e810902521ee2084c189284a04444d1801b2b4204244c382a3002e0924b7c83e90a9e10f438687e7140a525c8288777029619ac3328739070109264d18111054604244c3920d0012004415e809502521d5c3f395a10546525c0a59425048a41443bb85570ea20c741c089d512ba27d44ff83d30b8a422200bc01b2b420a8ca4b814b0212261c2a79425048a00441218017057e0b0c1f4843d0e1a41443bb87e70ea22814089838080370a8c122801b04860d1412482bf05861d5cbcf424980360a8c1a2949708560024008824904860d841b792711e0a02521c1ca0507030e044a789a51396103c1ec971487030914ae3895486c31c34bcf42a388561974336949329861e6c4344189934604440c486512b4228dc4c983dd140a25b44f897b5143906263368a370cba1e5cafa8fe4830f1834a5c4111931628144d1811107020d841c1818712ae10940c4879c830f5094004801b04861e1c0c38f4512e61edc4a897e309ae0a8a3dbc70d0fc61e76017887e8f0f10442258897106e109443f802f0e1a5b3cc824189848a090c1d9895b05821d5c0c444d78822112444b88372fc608442ff815512c90e0e1c087eb06c32814004801b04860d843f3802f1f6621fc3f084251fca061c7a2834f13c10e064d183830f0e0d843ce84d7048a090c04882c3070204e23cec361284a002400b899d01c11e1e1c189a3134e25ec4d182431406107c3c380b3280220fc49b8805234650144f0877713f60f8cb3b47879406090c3c383e30f3a3b24caf95f1127d1e1e501865d0cda3da44ea4383940a0e0c08889a30cca197412282430f0e0b047648d6f0fd6090c084942512d224eccaf89c70eae3b5a3c3c98b145a10441f183b30cba19b42ff8449112e227441b892d118a45acbfc814b0f6e1e5c3c389db0a4a173c9a347b7821225242088449113a23142ff97e30166024409c988709f218ec30f8996870704444d186650cba09143368243070635bc1f08a05144e1edc7f389bd1f3e27b44f584110bfe16b4bb74a27aa0a00bc3f549bd8f52289a1c1c111140a262c332866d29ca1ecc7f387eb284a26f420882450486271c3868fb31f8a3f8422582e5112a225c446883707065fa42ff89ec938f090c3868950934f042449f899d8fce2672088c9a70222281421889f0822304444c3ca05138e261c7be8948934f28142179425146e262c332865d0cda092412195371f66225cae8844d134e278283ec5c724b940ee81d953120fa0a6475f5531854e0a6c7365515849a0d62a72c665048a19b4124843f2a0a6562a63c4232ef952cec9d8f4083e71bc40f951918a021c9407b88772ef14596932918922c907ce28085fd23210626004801b2d9e0f740c481f2a91b140c92f49938cba0024008866d002e1e54b228992a8bf17f48b7544f8c4e078e07581e2a83b1434c1854198bfa5074a0b53d18a12170c31e53cf87ae61ca9d1c831113211329a5c45f0bed19462118650a67b0f34a3153378a4a17342cc531b88825caa96ec25f2b0d4a76365807d096949ae13195fca4970b1c01c82c0a3b704f402a87f281f3015404f80f8a317618411a50cf867252ca1b2c69706c9414621597bc899f133c26190478a8e17da818c3672759073e0038003039d3f4e04e82b730853f0ea8e88c3325d3f0617d8f9d87161382348c5d103fe4d243d84311887a0b5418c828508521a4418880c28d2310a421e82d524a21a427c6c41124b93d5e1e689809e13104444a8897230e20dc8b481db04253b7ec598ede9e0b1c3477ac51912090e26206838892a7140c4a94ec78b9e4e8a641c4392cad28ce20698e494570584c4544678062119a50dc49530b9286624d9530873f100c1cf4a15806e4c6a509c5cd269528462a7990e9413181cc7149f9884a61224f7c6152ffd1c1638295bc85d7105417549e9ad4a57e24f3c2652a29277e307957693bb4ae496e4389876a0e224ecc43320a1274e2119790939f100caf549c9882a5cd24e2c6232c5d27061f196609373171431e49b589f618f23bac33b0ee926ce1e6897c93634f4417d49af879a60024d5c5fd198126162e394f4918f0b54b9948778866177c2f184f510ee231c1f995aa9303624c31c497f886a320a4bad91b11cd1d8e19c81ab25751cc6214871728311cbe06b966c8daf588444b465187c61d8a1c0c6650cba615a117c6190fca19743368650805f261421783fd09ae19ac332802f1efa10fc39886d7140a25fc2088449112e273c7f182451f8a10fc21783052b8e219c1178f7f070227c236bc97513151946328975507d100be1fe84d7005e5df44c5402f940a26144d5843d12fe113444b88370cd619943978a331fc63f54a128411041e135c332865d0fde145c7ed87410e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x281e43d879a93f7023ca908089003d23be1e5843511dd263631681c304711b5e36b98c692974724123445588aa263222bc40d3055115622a84571295278e21589fb29d6278c7cb499f836e48344afc0c901b6007a43dc6870d0a41422f4c44f07fa541222ac455129617a4a498a3888ab252c22a85e98b8e170c4af44559296115422bc5b9143d1156503844f081605dc2fe85a108ae11544cf8621086a17a443d8193112a30e4104499f889e0ff45149505133d28a62d68a28939752ec06a86172e72059c4e54fa58c5a1494309823332264d3c0e14f9fb11e18e27b4c519026524fe28c893e93f70114938946720a127ae2ab89ea93c7136c828494b848628bc4f185fb1296287a4e9c3cd319d25bec4a863c929726344e98a390856281c227896f07b227ec4a549e3942e27c24e9c8d5140e274c7b48a1f2b42278a7b4c5fd079a5e149054a178c3e285a76bc52d037a05b499a494ba97e252a2c1c5830b0e08d251bc1ab036a1a8a4e5c21f07fa28d41189913035e272c3284a3581fe03ec00f4a278882135c11848ad943a10fc3098231046e06ec2f986a3115a274250ec0ff2a050b862fe82e1241527ee4d28503142d27d638b91eb0aba4e924f9c77723d527c622b8455270527ae2ae8ffe93c3227cab349d184924cb24e5c5f31159271e07f8ed68b3b0194be6859c92c709cc1c648d5848628ba45ec15b1f8922de4658542909701d498c481d8c12145432744f1870e4ba2229c4bd03b5090e503884b09e2282c2298a351452207428a85b10486405c805847b249a1ac472484a92041090e3218a0b145216c4121898d09e228d43f38a391f3e181450f85d3138e267c21f8235032622dc3118a16916f115c22988d49097182427882430c5228d44c685150c9e4b8ca5c85a113f520764f88a2889e3285c9a8860b14161b1c12184fd131a13c440e8a1f0b7a27d44f0896f117252e4487851722ce252c4e89863109520763148a0b25c6173428b894b1096289c51b896e89e3282c27e86c70e76115c2298455145216c431189e1116a22e491088d3121e13cc27885770aea459c071871b03261e843d489d113e65b7c8fc86db26aa4032228ca1d0e95090e1218a0b117a3e7c2de8a39297e4834a4b80b30296114495c896f1296142c40e44518b7a11444f18a170f06278445b8542917b22f450f82430e762566a4987e8917b090c505895912de172450b89e12fea22f2121ca0b1f4a3e7c4e5824312b30f641e6896312b1272e5058fa51f3e18341078a35143e272c28a85d3254a212a121c96f14163e947cf85c9146a287c28a95a125c6278c514877f13d6267c31582431296415c7b487a9032662ac4f942438c565df4a5d83fd258206041218234a44f52ec06a94d89f4b3e9451a4fc58f06150a7d2c7e714713e8603d99209f3f16f44e94f7d8a2e4b8a4b1d2b92b42258a7b4d3a32f713b5e07d824929751cde30487370c9d259e49688372366259c8d149e188a2114c36384fd0959271e4b789c714521f9c4f08a389d9318a499b4e2d82f6007c235856082235ce40884d6f8c4a06945c78191832215da425ca17141613fc4254b398082467257cc6090a2a4a924fdc9fb12dd289e0ea85c9144d212e4cf8a17086a212a51bd50703664bf42928a2db076165a3c3c42722fa031c10e80d90f0d289e08a845108a601ec7248fff144e402a425c0eb109522de46588b6903b01ec2288453024e12bc45c881c944f00ec0328094943b1bac3bb9050938f18944e381912fb120ce1ec956710665aa2502c15b3241236646c889c94070efcc8c49ff8f065f4a4fdca1f13eb114422b860302ae5f4458b49f193e627b63da894c92f70f04bbd48d592f623542bb484b88a61154313923b045517a622b84550bd2212c11449eb8c4a5f642da884511ae271a4f3c0eb12f9278620f8a07086a51f41ec8a1f2d7627743bb992493bb104ca9349db8efa5a6a4eac87b2d05274e22884570efa1804943955a93972634ab6894a938f115c22981990aed151631694308a87150c2f08544937f26fc07680e918b526fe69980eb184521de07684330a06187c43b925f22de0fcca4e88e6937b135c11c49a78eee1f524d2c5c72f85208e31e88232a25268eb6787932bdd2676199947306ea0f749ea499785aa0ffc19c82f9103600fc00f4993879a26fa4c5c33330ed261e07582272462504a4bdc45508ae21e24b9c40d02aa25b69ac821092d3107c91347018e02076a4b2c5bb282e4dfc49a85e5118a496a4aec3c1078e0eec59c495b9fd23fc42448fea92af104cadd968092ab182c3f248ad8d464dd4058447582ce1a8a232c05d090e11d4456846492a318ac4a7c65d046925263eb83410efe1e647fb493f81aa10ac38694ed10d124ee31e863b0c4216e463349398362542410280fb01fe05ea0a2c1450bed2396bf388e890ff15c42b68fa08fc7040c18e43119f423ea42b68fa48013002418847b9801264523dbc00932711e7600497968f0f0024c9e44598012116237ec00924791a8e0048938866b002419a466f8012274a336c0092c2119ae00495fa8ccb0024ac2465d80122be2328c00925d5153e00489dc89af0024abf4383801255c21c0c00913cd0d860049482868b00249c741c38012070a0bdc00902f50c0600486fc854700249504249801248ba061c0090185) (q (ReplayFast.packedGroup 6 0xaae6e28ae70686053498c86ff055637bc63597432ccd23f60c9827b07611bfe2208a1087f31fd447e43439c160fe41a194e515cd0fe61a18dc5029a2b9c9d68d0307f20aac37f43f9a5d20fe29d6c14d068637149d68ae699f316e467c53ad885654c468196c3113a23141fc8def089e187cc608dfe86871fbc0a6870d1b8a2b9c214917f275a206c4478342a75b54c48bf8bf1082217fca89488fa3d623d434a84290e1a206c01f82d52afe11049d6972b2ade1dbc1a2870503b50fe65b494eb1bdd0d0e0598bf131ce31aa128c86b081a10cc16683432e6d024e21983cd089a226c488881f112e471c44a886f081a1414076872522ce024c3a38125061e1b2436393d907f1036606c801e849f093c128888e8ff3012c3fc55d7881e56ba9dfc1a7105600023d5c7ab277d573e3c1815b29311dc639292cc828f1dc40a38530ab9b01e41e781ecab7b23cc44f9726ab630fa484347038e2a1c0c0ed55ad887a527aad5c32707765d62ac7c44105aa109c10c918b144e135c32896af046d462e0d4816723155616b8e8126aabf4724b9f49b38d8e1fe24bbc417042905360a68e0e8cf300ec106414d92ee053457386791b8a104c4d994ab0c0a104c3158441282a08dc11a8a0f020a1944b4d844b0eee225c41b91b3029656ac2e9846b0ac926ce6e2814d12ee19e4aaf8bf115ce53146f78c6b136635d2aafc62b088208dc11a81050ca25ce45f854ab9bde56c463549b381d6189c4d9467992ee053457387e91b8a54c4aaf8895112e461c33c892d0c5620742e9955b1bfd52762e99846a8d30ff4b0a520b878249f24bbce0b1b8a104c57385fd12ee5f74155949d24bd25de6e28ae728d205344bb8bf12b0a52aa4bbc977141e06c48d09739144e17c40b392f692ef104c4bb844b113a482c46295a128be1df46f355858bfa2fc46f7916f11d223cc41b892d0e3e227c8d9995b084211341a68d74aa27544c22555678da627eca91520b8bfa225c44e892d118a517c90554699c163714573955f113a2314a3455478866551a10cc427043154debc495cc911f1ffc44754298ffe0b4a694c5c31a51502641b97d69a5f1b241e887d4995b1074950480d8c422034b6e4929878e3ea2419c411125105367078b6910663714573814d0556340c37fc6ff2d850536a048833029a37145738d03195a559c44b88372b2e2fc2656c4410c56153c11a8cad0326226441887e9103a0f642d081eb02964a5c06d899723a5048603d84ff024132b6a9b844c906737140a68cad106519e633c8c6a995b45fc5f88605281634ba419cae71b8a32b4419986f1b2d32b60a68dc5141e45fc3f4957f17e218141ca8d74906720cc44a4a0f8862365a419d1872b0a31aa3c3c149003d1bfe44a8c6b230e19e6ae18dee855710d463542598c1a1e1a0a6cdc5281205346a2825915ce18247a088971136226441b881f1062340cacb8bf10556038c07692c1285256b2155c2ab2b5a373c0a5807b2b1e24720a6cdc5029a4c6212ccdef296631aa0a6cd4515ce10cc8bf87111e82225c44d8837125a207c4328bf10c0a0e54bd791b3234654f405980b50172053433c825901da0aaeadd8dde84b30b8c50786ff1b9e59cc1ec883300f632b436682ad0556096402d87f3109956ee03d9686ab5b373c1ec968aa63363c437c51dba63211b2121c24323b503e612180f891f7090c47d4279848609e23fcc2430ff11e0612187809fa3090c7e847fb84861fea000c2430001200612188008fe7090c3f9488f8486223a47bc24311ed194e12186528feb090c3fa47ff84861ffa3fbc2430fed56ae3be8dfeab0f1b1c3e955859b2e21446f7557f88821c4421082d504ca4e9caeb80dd068a587cae75175a2ea50022a1c4610a8555ee3268ffeaaef118429e5571884600f2175c92d05d649e2aafcf411a89551e2188d14aa6f0f2c6ba5531886635126b2c4d72d9121de39288769a5f46e46ba46ff9a5e35942198394870310841c0825b0dfe561aa89c89d118a45bc6f754eb8a062692a72d4ab17e150ae193942aa813502470554d9ad423f9a0f9c41d03e552ae6f794f91a0552262ed97caa813383c5738b692912171ca04949d8a0637baa04c5fd0c7a527447494091ae9482e9058d64a93b5684a1254898bfa2fc4a3493eb1aea107c47488ed106e24b4432959728021f7468180b30dd659cc17d8cbb0496377c03c83db2c49520e30f8deea8d3517c6f754558bfe2fba08cc11931cd50961af85d71fb94fb62e3952aa7ab17f4c478a229f3f171c2fe8f9ea71f17043be93ed28054cf63bf933ca6eb1794a4c534f8d9252a41e89488a66f0f348eb53358882652411a81a909ad00f630693df043a00f44cbc43f12a2029495f436186c2265a98cc0070a6125e6210825b066625e2988c5c325d75dc449a49a587b22692974d49702ce4834a8d8a2701921942950d40524366302943c43324bd48f62809830902f20dc40b523ba30e48c644a88e71256112451087cb32b548be1e08980942f10d4bcd9262902f090c20f86052366085409e8029102d282e16a95ac91ab1b1c27e916684872354505824293e3635c479424391aa285c12188d50bfe27c2505c5c314153f163bb898a98731464a2b4a39946a08da517c411034a1894b4a4a29886a5f8a50fc725087652aa22ac4352ef5090e1218455145d) (ReplayFast.packedGroup 6 0x2748bf97fb2afe2fa42fd916f11e6227c226842107662974ad4843f2a6e5a8a52ec3c1177d296e30a866c9493140c6b64a478b72260234ac5b917d10e568bf8bde868710c41ca409da2fe18c404e98090d2a2b0c5558a5f158a105c27d861f0c76239c4749187106e24b410a91f52a3a02cc5638a490b9e5be4a5a8acb08520d0c53990172e8657d428e4343a6360d0a34ac09d0d2a2b7c27d8ad493a729d427d8a768d2b45fc04e98090d2a188421a863b11e6227cbfe98090c4218ec479889f2ef2038c21a8223155a296c55785c32ece104407b898114e22a6c1eb82d527c22a0a34ac09d14fa274c8bf809d0d2a18c45238a5d26361fba52ed17f15a218f447488f3106e227c8fa95112ed9291ec048a5d0c3e18ec47488f3106e2b8c44f951d0a4a115c5308a470b9e28b2523d511148d2986b518ac094bb2b7456793111009274e8bf809d0d2a2ab453785c30c7a23cc44f98d52a222aa234ad80914b6294c5308a63081a0f342e1861f130210c452e409da2fe3fe434a863122fe02744e98621160a10a45e685ff0c76239c4749187106e5b745d88417042a02cc3f795f51a4d2ec604e8d5e960b188458285ff0c762c2e474892d2cc12c165d78bcb12762f024e9c09d1ff2313a04ed17f013a10d408c89d30c7a53d447995f91765274e08c84350b862f3c5d895c323125ff204ed17f1ff200442148b830bfe104404e89d30c7a23a44798837113e085405995f5186e567c2198c2693a7170c62a409da2fe3fe43188b83013a147461590170b9e2c147e389d316152c164d28b04985717fc5e88c2b2b7a45ba615c5c318552f462e18c50927752d490d945e813b3fe48bf809d0d2b140c2848da118a204645e7409da2fe5ddc8bf809d023210d45ef982d29ea17ec2e18bd0813b00448bf8ff92ff61c3c2148b830bfe104449d88e911e620dc44f97af016647ac40d810f05fa0becba784050d2a0274c1a879b31b65fc422557858bfa17fc5e5562581d234727fcd6771ff25fec31887eb26371494316870f0c2210a43f285f72636173c0d9888f2c494c6e214870f0c5a4c6c263888f097e0bf420295ca9ff359dc7fc57779b4618f4bb8c8e9106e503e6de8d5f23ea2f327fcd51100223fe4bfd91eb0c2a10a4387862d2ee2503c2029504a81f0be417e8695281d5dc68f596e12a1a223c0d9870f0c5a541c67d92cb233a167c2fa97929ff30044bfd86310bba4c6ca88875b07d225748f596e11ff15dbe3bf8d70a5c314ec84b4a2d836618b451692e0ae3b1a2c36a531baa225c726e9c2d526352b6e2818adb0a1a374abb3d7fd31aa296ab7cc5c315855bde209841117ed5a06bb38ae49f830374b7b8fc095c720dc49696f92d02299c57191f5156d5db65638a6531aa2af2bb3ca6915725bfc576575580760114103561db0ea00ec4ad4a4fac3a032c00f4a3b94762994527815515615d0e54f9263158929c655d8aa914e25cde21a97fcad034a34b405735aeda2922b99c3d92ecd5c9e1f4895d1fdd5c963109776ae3b2574ad84d4fa79641424aed68312ba353ab8ac1c7037e007ab83cc1f2ab63092b82c25b2301353e5a283d31a9d4b3e9678d5d0efa355a64ac3c719295c0e1da8980adf32b1c565941715555b7e30f8adea75317b49d44a798b7229e2b69c33307615876b0e801ead9717f42fd8ae280271ebc3d68012aaa7147426f955309c5574619987af2ba15aee6d980ed1a4d5abec9b863cad0f1df42a054dfa9be2864c4b90fead0758bc5a683b5168559de28485031ba959866af94b51b99595ea0b8b66ac8b34fcaad8d4c937b11044de562f877e0f2c6a9496582b62592b12c62d0a4a5d142a287890bee1aec3d981e52d461304c1f5621a2de36cab0fc469303958769309202ac2348dc9eb9208ac1f00dc7cb560b83724eaaafdc8f32bf3227cbfe54e5836e539206cc0c701b157d6387881aabe316e42e38b66abdf06dc2cb8065040d57ae2e385b916b5578619c972a9207240c82855d7879616ec4c0556f8c5a110411b8235037a135aa89c3b50f0a255a980d301211d53960d6801ea9571c945b0547787726572a1ac06b003d4f662dc8dbaa7a7109ca3b48039006194a9e6d3f125f546ee9cb943506e5283e19d98ee831b003c001818c828700540a193cc92e30d7c70543438a3a405a028c14d06861f9c0284821850e25c2028c0511c190aae1e691bb2ae501466e28ae7055601445f8841129550cfe05d96668127189caeb4051855637145738343029a01445f880931a0602ec2088def29ca1414220833f16d25054ca48a0f01c62084225433fa9ca02ec20883d9321a11346ba889711365b3c435881f12221bacb6981230e8e0b2c071871b063d024e8f587930eee18ac6f78d75067e2da404994151a8a110416a972b046a06a49e9433f879a113444c883102aa5a2c6ef405197e237fc0288d030c0645e45079415144a2da2028c71723d610a45f88dff0c56014422082d52e561dbc5128b69282a652411a8105035219448df833e944b0f644d9d5e1162d01466f78505144a10446ff860331e254c46a2844b27b203b444a8897113602d405c886f106e207c488830d051a084c092874900a20a840a989b2a9cb02ec20895311a8a5b0c4ec88970dd620dcb67821104a235d29eccbf11bfe4eb620886032c154c661ec83cd1679))) (q (ReplayFast.packedGroup 6 0x583eb8e8c14a3ff03f4080801e934f269c828499d84f647fc9f04707885610f4199840905b64c4c30c8287050a19b4151960f0cca1c1c4ce4f09881e342a0f3c41103ce3c24a93883503c2647a0f3d16b08223c240f39526879f2c441e7879e83e71c940f95731ae6223a2bebc5c30c695f4e63b8c67186e51dc620579791865e5abe8c61f19ed18de30f8636a7f70b349fd52eb8a1a4bac80a57cd8c3e32b2be5d67f0c755bee85b96fb1e292cae2e385c316555eb65ef926317055e860ab8d3ea6ef2cdc5b09263161907660ec9376ab4b2aacad24a2f887228ba4b9c3cb12e5268e21289a2a53b142c94e4f098bfe3c2299cc03126712b6e30e97ac84f317d4bd0405b80b609e2569cadb15a54f4e1f193d2af7b168cc99523d8c3e48f245ec5c11179267e0d6899e92a310fc4a857b98b5262b2288c0630a212a0e21a8a82abeb10a4afa57b1813a01424d4c2d527c119d621e89a888cf19fc23344e78cea139abd6c5fb32555a5621a9694af4317bcc7042798d5209e2391c1d50e455e5e2ff8636af2310a438787e4aeef10cc21a8c26984710cc21a8c22aedb10cc553576788623672b8ec5fd2e395d0e2fe841313015c76209907cae23230c92d56f98bfe10444c053ed81ee4fb2185c30b09da0c22459c801116559fe30f8c5eacc3227cb0a5645904e0002b12c5c707b2602ab0ac4332d853e960e182348c27103c93e44c18c2618b47d280cd32250b7e26082deac1f19947cb404384de010c01f8f96abf300d4b074a75a09229d496c55d185820b1c01c809486c30b541b055a5954e29f407b8adea81324b4a04559ba7aa2ae2ac8c6b10b2950eea1d8aa6a2bb43d48ae543b95be498c53e5409a8765022abfd5c7154d55f63d69710aa6f2ae48fa8a689edf21ec36a4f6d9ede3db43e48f60a93322c413a505fa0be166a9ddc6d303b511de35584769ec70d2c7b14361850a0d8420450cf850e433a995c5fd30250d8619d828706c14c6e3c18c6497ff03b45ff531188725c92981c52530e14b860ee8faaa52717ac9815261880e052493049b18e2e26c48f5522f8d5e4caa90dc52b071d4816a7a8d36a37f196490251bb8cb21954bd850cf8f5e0eb282fc52b0f65410e2928ff91f8e02527fcc03b006e15827e3c06100ca50c2763c5c716191dd629587749903096c8dd4c19a46e3062615d23727e20eb20dfc1bf219d3066c1e8bce8eeb1eb43ba4bcf858e5c7415f4bb18bfe2cbe2fd8be8960f410c82f829b21792b8e0748ae295572c1c0748aaa960f317c0768c26960b620c970902695c703ac69a4acf966e03a40768b0695872cbc2db8b2a955703ac69b4a758832105c5e549e18956127c749428d8bfe0a342dd98168dd34a4c1a94265886a099217cc7772e7d0996a9c96dc8197171c5aa409d813a18c40658a752ff5032e4f082d505f2027431897fb04ca1c449d397050dd2460406587eb0c2a47acb3f878b06d60d1438281db0c62368c7ee85dd2546539400f8205051258fc18e49e1813a18c4bfd8a7505f22b3431887eb2ff61c3c17c8da313c2043c52a8ef693c30be45318da90c5a0be404e89e1194a01f4b5d96ae94c7140c6d94a5fa4b6230cabe497592ea45c252cc6111d8d295652a96251889295607580ed18351ba621091be85f31ba417c809d22fe18c4bfd87eb2ed623d4131956f2fb646e45688a5e94a717b4acd46e9aff61ba42d0917f05f2602404e84210c621fac8f5879114b24a8c52a97db1586043c31c833303720f7c47388e9230e20dc52997af22d602cc0a5820506da4bd4c1a82632a020eb452784bd0025296631887eb013a5fecbb585dd0dd1294e5318a5924c6294a52ac5a115552786b399705080a5852374d7fb013a1ba4951917f05f2602431887eb2ed62784bed810f15a218e44748837158606e41ef95511fde082c0a5817907ae45ac527808914a92b0ebed8a5fb012297a4f0d76b15851ba68bf82f93012027431897fb0fd65dac3748acf2fb6043c31c8f0111e6278451e4acf813a0be4bfd86310fd65dac374917f15575444bf88aaa94bf297c31c4ac58b862b52561d5112fe22b44555d80914d22b7c56084110c3e48ba52fc8f3113e297a54dc4212b49297e53498d515810be617c8a9b14bd2aa6292859500de4bea54dc631013a29d6bb587ea94bf0be404e98cb00a50e56c168bde85f3027421083950bfe046453a8a5f05aa5fec38893a705f202cc12d91b915062fecbf14a838862310252fca75072a0464208809d0842297cc508c1f3056591c60c8bf906660f7412d943306da1ddc0a5916b107220dc46688e9293229c62f298c094bf5fec53a83950bfe046444b889d106e232c46297af22de02cc52f870f23d61ddc5388c5694bf0e542ff889d118a45bc52f4a75813a29d453bd57f2ff529d61ca84110bfe29d48b788f3113e23a441b916b02965ebc059809d2ff61c4454191eb0f221e2c225844d14ee10bc1d981c52ba24eea541c4110bfe45bc479889f314223a4496964494ef6284225844d08620eccac8964704b6320253ac09d2ff655fcbfd83950822298452f870f0896225c44e8837119623148f587771bd617fcbd780b314e316e4c60863d0bca13e429e846109c1297e53085ff14bd29862198d3694bf37ac4ed8df894bb1ac42cd4395a2fe0e5452e8be90bf660b45c14a5d872a) (q (ReplayFast.packedGroup 6 0x1f961f38d470fc925b620a80910a32579c6cd8c71145e382c93d85cf0a4a22543a7961f230e08ac0718c7d026602cc4b6814b268e1e240f2834505b90ba61748d4893bf00740a187ef13be06c450e816b109718444254da583ca21a26a3d28f2e31280e35b924093bf0ba43f7801d082a18440a18dc918e23524bae83cd087a1c3428c89df197a09342228895112e461c435874f045608a4071819302d62cfc042828502660c64059966893bf146404883e104f65484a9182bf167e1b4c001826e82d70ce40b5944c85d3372463883cd1a8e184a00ecd77003a52fc5f98d9b2b56380a00ecd7705d252fc0a1801d1b9117562de8da4803b2fcc7018d49079a1e0cb439211003a382c65e832503720f84abc42e9a97e050c3f78a0303624684a88870d0a3251bc05985d505d2277a2eac5d532a1280ea5f8a0297c7596419a4a039cd610546e48bf31c060f34b7e49df9b6e36fc5e349738862280a425c70d0a322cfa3f2d2011979050e0a1960d23a51f8e28c89de82871f8c0a183ef2bba341c65e8b6b1aee64ec5f947e38286010c1f795dd197a341c9008d7682873724a5f814304f61fbc6bb8bf31096040c3f18c7d27c25a8c39584011c165a1c701861103ca1d343f2484b8fde52fcb3d96ef16d635dc5f9975d0a3237842e4815512e6212cc904b3f866a65324efc43f143a08c4adc8134828737243f78b6b1a9251d46bb83cb17c631c4a888e0b0866050c5f981550b6a111459f8f451fba225c38685190aaa155c41b89de97c710cc6a38444967f062c59f8be31e89325e94784e0991f323c1938c96a6034c0484859538f6a366c6f98e0b1bc25a849ff595181224692adcc1bb066952a6301833327020dbc0a587772b7148463c1816123ea4844a545923878a648a59fc5d7167e3f72ca7c5b512e164ee0aa824d32763d1a600c24d180109a6947826909c9600e27e9802a8c328aca309448ab0f16c4ac354d98f6a53646cd594d89c2138c23584bf003d6506143930eb27b20dc1288210ac3f1e3cb0f53bf82a64efabcdd79b045164ee9f18fb4ac8b0f34b22498f87b2263aaaac71314b554d636384fd0e95526e16696152a6a55528e5c3cb2396631a4cec43d13394ca699483b0808710ac30c949b00850c861ef970504b62a6c19082d702d164e65169506b1df64ecc775853b1de351e6a38894abbf0f7c199843d04f619d4abc8de130a61e840c995df1c1564d61f19090b26705ec103543da38e50f2b75c0fb012205a4102543d912e184a49cc09107c224e2174c2cd081a0f34309889710d60ba41268cbca31346249314dd787be375a364c6c9287a13b43a240c385aa030a9acc41126b122263d483c5034a58644448962a893105cb754dbf9b7e229e9fc94491455030ec9f98d10882040c0d481af114e030c9f9592f876a5c3ac92c27b2a4226a41f09924b257021400f4dd78666375ac92c10101fa654400f590f82c2643ac91c6c91691647e44f991b879a55d2c8ac3cd24f905a60b48179003d4be61d692f90589643e3c18246b21b1c8438e8780b20b270400f4a2f878228bac77d527089210cc61056878a3e169c4ff564587ae323a120d64502c508fe11f82411119595628f968693ab147c4ea556f84c6007a464c5250b9a181c31588c932920414ab782492caa2742ad3d5a71265639e219933cb1cb1ea486854cd8c465332a4ac3d129293e963168fa4ae27181c2b149ddae2627728dec41f2379636ec6d8b18b1c75d2cc1458b3912a461cb288b60ab1b62cc23d46a38d660c720b6c4232b1a05b4351821ea6b347d41e49358aa9f10cc1da83272a9e184ac70c33306e9636e03e8b58a3cf3f9c8f390270f8240aabc3cfdd1fbe127c7eb510da21a45042508eac8e2b10a438a52dda4824b2cbc347158e2a4b72c6bc629245162ce04086b6abc30b5421e95e0b15b52ac59b5897af565ea4ca746b78d6e48dc18e587b8d9261eac4ac3d716311e7e58883d10f3d624e5a383c1169d577e2d295deb12304f447d588f87662772922c421248962362079606930f140c4c349d78b8e0f644eb5879884a1e4cc3c525988721ea492c49a78d861d5c4d3588b85b6007ac43c43f1b3946268c48612915b287445680fb0706274412483ff019a1a8c32e944cb10719744de58818c3a64d2c3fc3dd2d5561e61ee9472abdb0cccaf658778866631ab5ac0792d694ace05989d093470ccc0c195bf25660f744d155ed925a20dcaf6562fac5e1132c3ac2db253161c6bbb98c6b0df337cb0a8d18ad7316bc4c05475881e103466a51d1982e5854613466586660f7412d836d2d7250ca069c0d307ba096c8e8939705ae1994043828128e9491612d9244b0c306640f64c998f523262c2ec19b0f5215e2c2cc9ed177d615e4f68d8cb09327b462052b59ada5ee46f548a78206229cc9f4d4faa364ad4a4b46fb929a361a0a1d20d0182525c2158619087e287435182490cde050c37d8d4eb087066c0cc8c40a9071874a41583f88766502b57c8952d85141e283863c83cf01e4b5741d9882217fc310843503ce18e44c081d91ca560d62809624b0671434a7b582bb0f223a2c0cc40f081a2a32b74c3c7082a0c9c0ad96e8b02f1d34336551587a61054a8a580b85460dd2bffc61f1b6531f63968c7cafeb09ec1625299887a4a62bf3c1ef00ea04ca144c2890639) (ReplayFast.packedGroup 6 0x37c3f7474b8e965fea3b2c50113491d2e212958b0bf62b9429ec79310d10db604e94c308660db404e80510c3a4c4c5344463b0124c4c92e840f14ad0db62d68050827f04fcbd8861d002210cc29e94c308c6632c2d693130e9660041d983d707821d9443b833306da2fa243bcd9d10ee2ef23b2cb8b10ee2e423a5c50d0a062f6a231d4c308661d2c30e85ad26265dacc0083b307ae2fa42318b928e97187421985ad2626139a29ec13f0a7a004206fc70f01be58ecb3989b08a7b027431887ef0c625daca1244e78a062f7a231d67906d904fe008813f2986118c5d8843309ce14f4989925d0a83103c5d0453d8c3e50ca273c4330b722fa4208917b2fa252346784463884a18c44fc8a590f265b3c02888690dd62b4c28e9413300242e447683c10f9224443a58d9c870b170c2dc8dd8866300d4963413faff6004457895a1084a1cec4348777027e17ec5b389a502b3140c6f5413f827e5f444eb8b26827f10cc20782cd2c2a225444b8899113a232c4188807118a45bcaf5925d0c7a2d846f585e50a120f642a0853d111a415c3ea813f02b21d9434d84e708c65ad4451838506612bc631895b92bba5704479889f2c2a6284226841107b22bc2aeec5ff0bf62bdca758bd4ab8345bca1955b9884a1e4c1d2558b94a22b7cabbc61f13ad276e4ed8deaaa4745e4a7c8a60a88317fc208917b314222744629440a89b2fdc685950b15d95026a0488e8a88345bc66648c18c6e2304ca34f0988263c22a19cbdf22f633da1b6c25b08420db4a19814b0eee2b6a8d8d63b106246c2989c5ff1f194a3e38896888c6f140c31b52698c3a10c420985fd077e5ae2930c5c532853e7628c80d70e223e74397507f8a32035409a5053887651027a1c327082a225c7a191c72e1d24968d389252e4540f628c80d529a938b63078e2c9f831e740b583349eb7173caa84f43912a225c446892d2d8d3ab628c975a8f0f022c0fe87869cdf4b541344e6183565bd2713c43518231814c074c0181e2015440b4a9b938e13024eac60113a90a86270924f08d2114a14dc29b1cc2414c150903c86df27841b7481987fe20624fac3ff0291074e003800303a50a6e4fa829b054e39ba4fad07f05323b024f0c9f513c244324fac499094a129c74b47079d5a41a42498e9e86df5fbc75543679d724564150907a85af30446008c30803b185400e91eb0e2e035c38381d51c4e1cc417d8407080a0b5c4fa96cf2ce62a6c3f7836706d6577428c946f09c617d493092690cba0dba4fac01d0e620b5c202840701ae1c5c17d8e270c2a47ac3f78519274a51bc2718fc10bea4f244fa855324d2498432e8a4332a5389e00e87ef05b310a438b91eb0e5e506c28c8407080a4e940238e2720620e2c16c93c89c4f10a4a0d82d70a32035c38b881b027204d4043811280373d6c00d8f4303be389a934d72b24c20b5c0e1436f86de366a930c149146a08e254dc0cf2b810dbe0ea87b52d42175c90890f685e70a2c1d342d988521e4cb6782f306dd0a0e387970505b21014bb5870f2ce6096c1ee80cf153657fc93482a3050661fa908c1d5329d15b62b6857303d54196202840707c20e9a1b4c20b06d2081a7a2c2fb05fa098c20282d70ca208d411885f101fe05a49304e6b8f6a4cbc2e786bb0a892cce30887892f211c1e3838dc893bf0f84141936a8e0f277c383801d01ae1c5c3f7872f0a324e945b58b3329aa0e2a6dfd507254628d2335c6510bda17ac11a8233080603fc51a866b02912cce00e80c31b3610a417d82fd2ce6098c20282d716661944a8282310f6a5a84a56906493bf1c1c00e842901ae1c5c40d8c711b3637cc6a494bf07822fcc20898ee8e0f1c1c00e80d70e2e1fbc28c946f23422daa383c7070822007421480d70e2e206c6388d491be663bc1e683d71aee59cc65e49cfac8e0f5cc3d4143ac12498a00ecd07139e1fbc00e870d2d9e380c6e483d902865bccc8c8707a97e2fca0a1c7ef003a109438696cf1c06273c4348777028652fca888bf31c16244c0ab86032d39050e3f7801d1b92103c4e7870d07b25b3c701975d32322fcc0a18706939f341c00e84251b922daca618bf313be273cb798d9b29b2635495195052a0e630c44a840301c628d46a4886f13820b34599830893bf007421287ef0e1a5b3c70194c317e6180c6e4861510d21e2c3c8851918e25d744ef8d9b07826354bf188950166461c2718df30e9e12f450b822b14b6352407183452f460c724efc01d084a1fbc638870d2d9e380ca618bf30c06372443487770a320ccc1ef89df1c164a8c0dc8dbf01660cd4bd79485106e352444b96149b7f3724386861509c637cc25e8a1714b6433c6a449dfaeba31c428c85a70a3e277c1eb8cbd2bbe352450b8df293bf180cbf1927b0166225c27088cb2aed273e1999509036228741ef80fb02d21f924b6c425139e602a3f2c2050122491a383c6190fde0074bae8333084a31c46a483d92c0e10f438393130892382c44a91870e9e08a4115819301c60ec418e87af302d0ba6212958a82870c0c2078c7107b2614a00ecd071aee050c17489df2dc600743f7870d0a3225b43f24d478b9e1494c9c496d8a321c34048975f29aa03ec07f80d102f6212c3289633040e08141ff84032ca621a42a9929285d337240a1801d2926277c3f7851905d22fcc38696e312da)))) (q (q (ReplayFast.packedGroup 6 0x43cad28ef68f4718c42ee82f1821e569478042ef85e20bbc27047698ad62e2a06fcbad154e53ec66340cd819a037c69344f58cc228c225cc8ad138e05bc118969902610cbe0228fa4810717fc30e850d0c7623b448886c50b5a207c4739221118a03b439289a10c6e47a43a4874709ea600c05a80b90096020c3fc86730bce12e4408890111ee1bdc3bc87a3065e1da26dfc7b51fce1ea46a9465390c6194a6ddd4f91ad9033606f80cd1abd2f2e67d982894b711c489049c18582492cb97495380d2540a146c28d179521d63078837125a46cca0091a32a7a052c05987770dd65224271428d97822e5cbe68bc283cf140c07684f4819b037c0f380cd0519098e6f78e0d1a0607cc70740cd87ee361c1318dc51b665ffc0668bcd10ea13ec6d448759b0e1ea42d685ff0c6218d4473887512a636f243ac8d30b5a147cbb484711b51098e6d98437019a2f346df95052a0e100c1fe80e31b522704652827310ea098c67648758bfe0b341848875118a0fca4a9d5b90fd50a360f380df05191af63d48ac0861718742d694fb06150a3631887ef159a254c14697b10bfe5fe447488e7084236ccb5d8dbb1b0e10fc19983df03624e1cb559641285a1af46e6870f14b536ee46992210b5a1ea46d48471138a179cbb44953851a33b44a98db29127231444991830c690a3695c8bcc83cf037c1468dbb03cd3d1627d8bd29b77531c5e641e7851a037c0f346378a0603b4c9b863697c31ea46c641e796aa079c31895b917c236f269ac7251b652f8656697ff1b665aecc6088ed103e2ef6add8da883cf079c5aa4bb78bfa17ecad08dba83cf2f346e68acd0196079c04e97ff177a36ca0f3cdcd176e372c566950f1b665aec28181e7194a4a3c5decced083a2d4495080b32b7e36f25dbc5fd159a1434c0a92eb11d233b4465963b2f6256640a596551b792d4628180ed29e10a3614680df176e00445aa861f0bfe18c4adc8b510c7223a441b88cb1b7a244c67687ef23d61c5c28c8777274a1184b5b43f38c3e13ecbeb428d81be2edc5668b550022254c2ff916f11d2232c2128631051a21a4adc8ced0eee36f4b5897b0851b171c39a85ff22de23a446588e710de254c3188bbd051a0274bd891eb0bae1ddc81287252d623812146c0ed0a06254c30f8d091a021c9414683f307e20c3a5dec5030f265b3c8f586eb1a121c94c064bb781be36ca5d9c5af0b562d6209fc50929ed037e06f813f1a1d1d2e1e0874a9683170cb7c40df827e037c5a08bb313962ee25d9cd6d1766187c21993130b5a35d25d9cd6d1a8e187c21993130b7235c25a0c13f01be2d046b68bb3297e2ee25d9c61f08662d0cb8e8d7a968310442ff8433027e2d0430f907d16852d0609f8d6c82f3146406b94d51f39059606b87112f4e1cba09fc0df02ca531c5d68b4107ee5fc45c881b3027e36fc2d0808b02f234dc102861f07665be25c8c7b51fce34643d48d449683531c5a08bac9717171c2d68b3096832cdc2ff95771a6d05960b280de96772c74b4f8cf095e3023409c41658c6205943f7453d8b5a16e45f0430b9a061ea466f416582ca0fdc0668af1061617f42fd8bf717d2109429e430b819a2f7c1de8ba113b62cec18543f7887e0ccca8483df03620fdc50e96ea86172fc42d68bbf0f6a0f043d4830b326a2e4a59dc0cd17be0ef45d089db0a3236fc09f951101a216845df94d506162e4a578c1650866004438696cf15e25e6459a861d26252cd62198def0c3e4c4a578c5191b7e022c068813895b7170c6ef41658c621fbc0b280110e1e5dac06b872f0a325e9a0b2c011297e1c34b67816515fe276c2198ba117d2103c569c5fb20f9059600896cf086617fc2088ad32be205945b04ad3882217fcb4f907d0c3e37aa4edc61f17bd141e2e2850682e306ec0b84877881e5922131c4211b7e5414067826330c919ae6fc87251c2d0ef606b84210e223d12185c2cd08660ef41398613112a227443788c5061618d2066d1ab294e0334060866a827f36fc0bc813e86db1464a6a964a827f36fc0d9808b040d037e09f8d0f027e2a9c09f836d10ee5ec406f94c30c621fbc3878bad0b5a17fcab588e911e620dc44f97af2c8e02ccb398c8881bf21dc31880df2f6218c43f7976b175a16b4ab588e9106e45acbd08b3690ef276ca618cc710ee2eb21b6c13f15a65ec430e836d175a353420992a12b3234fa569ccc710ee2eb495c89db9a6e53ac59b4919966a53ac69a48778bfe548a1b6c5ad084255ac47488f3113e591cc6a8d4d1912346412d95ec827f04fc55c836d027e21dc5dc842b0c622464a4b844f02961fbc4ed805110d21ddc6b68d711493140c56d49dba41a02cc215844f0c5a541c0d9951101c60294086806b08561c3443496e10b3e166c2fa89e30b425e4c27c94f0923304fc5a18a49134921de208944131425ec444e85ad118a55aa3a5c7a912310db609f8ab9027e0db4479889f1e8235ea1b6c13f06da10cc3a585fd1af51d2e3a597f922de01446b585e913b51d2e43b85fd0e9521de5a094eb1ad51d2e8b78b3b24c235821b6c36d2f624b64c50889d118a1d2c2fe85ff176d1d2e8b78bb322f633321b6c61d086616b4989989d176d04fe09f80110e960db443b49b1acea5eba451c61f0a024a1a43bc74b2986118e21988772dbe118a43bc5ad0b72014452c8ae481bf) (q (ReplayFast.packedGroup 6 0x108458b8b8116e249a43328b7696532c0c52f961508661874b074a5f94be60fc5db978494bf16bc62685fd310223a44768837125a22ec594871114be311cacc8b79234650048d987770166052c62296732d9a310c5fe846109f601fcc964a5f8c3a297c8bf8b78965316bc30e8c0b17a256845bc94fb14e62ca46214bd1883a18749508c4696071094434879317a232248bf8b03307e07645974b0397a210cc5814c89884a21a43c98bd108663224c1f95630bf6461c44a96151a01322621288690f262f442198b03084a21a43c98bd10ad618c42eb870d0b5e5e7c1ec8fee97a3313cc1f85fb1b792eae21d9563230e239c44a983f2f7a17f4bce961519fd299609b8135010a0cd252bca6714ae29925d1c97515bd295e6568a56967703dc6fc4ac78bfe2f7a54fc08b32552a4663a8c1703e6317a510c6390c762f4427d8c549387317c3928c748f731ee410549718b8637521b6c41f0c4254ac729863911862a72177ca91195a2b1a0a9d6f90766054a0e3c2ef06da5fec0ba80cd175601440e38971087618844e18413144248ec93185c31b9d288621d8a2093872a7c21d8ded01ee3774a954971887618843189885257225c44e1952b0c7203dc474892d1bce556c6f649c38bfa17ec6fe41c78c620144adc81c705b22ec46448ba313852c9659281d9173d0bbe5d5836d2ff605d4066863105de1faa231c0f701d22b72177c631084a1c3430a95b9167646ac5d884631a225ec4a0d80d705f614649e482ee9a23306c5d1d263230e2254b0a85b91a01118ebb984630a322e8c644c6210c7223cc44f961529ce307607b8cf688c702742314c1b8b7237aa59dc6312b72306c0e382d9176257c421d862129ce18e407b88f3113e585459d8b9898370274af8843b0c42306c2fd8ae5329653d42078cf098375dccac54bef814a007a5d5c36d02ea18c43f5843b0c6256e46de85fb0b722e9ea9580f71b652e962e18da693ef5e1421d86212a5618e472980f711d22f046d889f7106e5eec54e436daff605d4066836c82cb14640b24ba382ca5ec21b6c36d18d52e2e2fe85ff17012dd609c813500be02621b6c36d00212cae09a941f02712ca628c8c4509f63f6a1b6cc4f0e1a5b3c1b694c31612530c219870d2d9e59fc5c18c67318210442dc88f31302227c1eb83c123a2301c1908c4086db313c219870d2d9e0db45814b098bfe17ec5be4b0397062c34b4f8c6686db1c34b678c4f084a21a43bb81c706da17ec633436d961202741b69497112e22740a588cb118a18e49ba8c66958711849094a9f8bfa5152518c5fd0bf63192406c50d10192886310931324962fba4e1c5b91bcd24664ba8db2916f498c28094f286db10ccb61844d07b22c0a07cc40f329503d620885ff086a18842dc98c101f2539c4c08e5311d203d407883c1106e2a7c10a41758026343a0a9c4212812288207cc5ff086a188447388e9230e20dc8b4822b22d65ebc0af815301f1037e2d6814c80270334613836d0026170c696401381be104c31084352462461c8b4822b254217f400981d50c725d0c47483b3078220dc4969851153a656c3bb8bad084605d4a3995651a250db61b687a38b86346a1b6c9c3019a004c06f88b7184e18843eb85fd03aa18e447388e9230e20dc49687a3174a107c10a91a328061ddc68f891906da1084a118d110872394c54e952a86db54f437580b30026330c17385191a36347427d836d1f7124665188421284624623d1d56502ea1f5cb1d87a2953b0154c488212916f22dc06f4a6d884605d4c3e4919af622e3c04e8ba3153a046468848b78fae014a06fc01301be35345368a59116d037ebfd80cd184e037c6a642418052090206fc0130c62037ca6195b91585037e69384350c42004c31c88f3113e530c59480df0e1e3464190891881bf188431c88e9106e539c07184350026037c5d689192f5e02440598f6892332eb448c8c88965363545d64ac38bfe17ec5d34a9f842600a49df4a6d8b5a34a248cc3d72df122de2dc8d3e8ed30f7c0dc87af075a1afc2cd40138026343a2a1d1711839037e31080de85e35694a954013819a0bc400997fb0a862cdc28c87691232309a3b4c42301aa61f4c42814b15861da421a862107b25c7469e85fb3212539c47580e310625f9a3b4cc25183e5c1c2fe84130efa24c495088cd2915150ebfd8013166e5ddc38696cf038e150c0ec8bac8a87307cb4f8b74838f1094434870d0a320354a764013aff618c460d8b290a32171c3b48d250bfa288cc0988e91a2220dc465892d0a862e94a0194012a7a468c8d98d1f01661bac3bb814b0c1e21d492796cd28de06fc25e8469329a004c0e3937d2a3211e415045439a4a1464211987d310a052c68f87a30efa1c442a193a48ed3306c310842505b21c3443496cf0eee347c3b4990930fa3c14474814b08c222da48cc621086a0764b8e8baa8f47306c3108b8a8ed3306c5948d1f0ed21884b8847699652330c68f891317490bc6bfd80cd002218c43d197b10ed20274bb585d705e11e8e59587a31232460cad087a30c7a23a44798837113e28c48249777089528c654f8cc31a4a565c5d24919946229b448c924b8bfa6312536ca6d0a06307248cc9191549460e318944a9717347c692976525411e8e31895b90f462b0e2e38ac28f4718c4adc87a294632a7c2818d1c8ff3) (ReplayFast.packedGroup 6 0x3e63198b94817b0d0445580df2aca27e407a8013087614cc0e3861d0ad60754a9586391ca603bc47388e911e606948c38837113e03e4b0a8bbb14be5fa405e869481f322ac06f956513f21fdc5ca40df868203d406688ab038e18741b8896d01be4ae45be8b73195a2e0206fc96d068203d40e388ab131a16b406f834101ea004c4b68371038e1874455863911d223cc496889f14da03e4b0a828c81f32e7c5cd955b172d037e4b6834101ea071c30e856b002603e406f82ee81f30a8cbce80f92d950bbe1a088ab01ea004c0e387f307be0ccc4b683710c3a18e4bb988f314ae0bbc44f94372c2a1ddc1968a96931b590c5f347f38c3a1fcc2fd898d0c662af407c8d7e931b18cc66d47f38876187472986392ee61fcc0d288f32cc22aea4b6c0f506e222aca618b2f0682071c009856b0a7a1874066863911ce461cbd64829988e31321b8c34101ea071c2b580cd06e23184ab588f3113e004c4129615189d20961a080f5019a305a1b8c34101ea071c2d6834106e217fc07a81c72ad6004c21d88f3113e58545d34371868203d40e3856b06e2004c21d85ff183a54aa3fbc34101ea071c009843b0bfe394c0d2952b01ee33621b6c5ad06d91fce21d856b06e25dcc72981a5151d1e2e41b866c8ec72eec3198bc48d2b08ac1148055027a058c41287f313ca06944fe466da30e08ac11f8a9c85070f8c199827b2a422804ba4801f01fa0b6c9f040f580220a0c07a417f87c6108c199952130ea28040bf801e81eb03d40084615a9ea37aa1c2ca99305a33da110c95f04410c2ea6188aa854717f42fd8cfe850f0cccabc40f59156530c1858287182e0a1c15180f51bd90dc62d68cf881eb0a1c15185ad060622ac0ea8371023234044dd80f486e30a1c63282a3850e2e841438011084a0a8c20886210bfe18e4479889f2a4e0ecc474883722d65ebc01494e7013e239c8c39169027a052c0c98055115607544f883710ad6322466f4371834e20a44dd87f6854733b4143c3850d2a5fec18583851612004462782870b420c2c62788ab18c24a8c1b88a8322f229e4212870d176e18544348519131a1e2c0808345066a0b743ae84e305461ac49174371915610941ef8d2906e21e2c199966b087a06e4867937a850f0c2c21288ab0e1a2edc434878b068a0b74151896d2fba53ec31c866d11d20ccc1ef8a011a5261d49c08287106e1d8cbf492490166138428c8bd092db10944348bb70f160d1416e82a3115659fca7d90610cdb2a0cb7c8bfb0cda146453e469586162e0a1c2c3850d2a0e145f48385179a103c2fd92d2870b5fec4b68ebd00220e1408c85ff29ce038c4c68ae49d7b3af44b64c89866610f41b893ab32820e9a4b6cdbd00225fec6d185ff1156188421294fb0c722b3447488372fd25f2482f80b302961c345db85190c2a21a407184e10cda138c3bb878b2a5611849c984bd068a10e4644896d1b0e3714830c7af2c15417e4c68acc9d7b16e42ff8ebc9ed314046d94ed7883e20dc496968f04253af620792d29bfb2a0c225436d8c4218e4474841f254261441b64ded8b722e6a6f3c5fd0bfe2e7a5e1c77d1785311e6238cad1815377695c88aa9b9f151c1c74db18a0603acb924d3d834a5a5260dc503183534a61998a0130ea05a268ec6212cfd2b2eb6c929326bd0bbe1778aca861722ac1858d1d0f2364fc0d781a931a2040c220808b01221e4268ec30b1156344ec9f81af0352040c19a812e861722ac18594c300210c2e22088ab06160ccc0d898d307be280495d82872a0a4684a8485f1020a05a41028149144e00e498783729a23119c90f933886171104455950506160142644c5fb2f7a147c9ae4c658b72338a185c7b51fce1ea45df830b15811cc616a8730981b57549b84c05887a0a14b694bfd850e5b4a5e8cb8314fa538c60b4a5f9776297c66b4a6794ce2da2058c2db01fa12fc06280b0976f195432b955497574a24ba844dd8c1e6074c1084dd0a4e0c0222ec45d11d1286ebd598972f52286cc2d42af855e04ca5bbd23f26992dc6248912c96a33af471a85731d412ca62f69458964b01b41484b0384c25a4a533c56b0f6a4aac7f34791b11617e2144c72d051119b6212870d10d218543c8878b068a0b743ae86d10cd9297e20d85ff042528f6493831c936348dcae849aba0be165a4c6c519084a1c3443487910f160d1416e831d0eba1acc15148ab8c621fac31895b92be218c4adc944a8cf719ec36f88ab0de5135e2208ed720c2135cb64898c8ccb2b3c51e4633971e06948c388e728265fe42f0863324b101ce8d7807282a7318c80a8c0c81a705d40e397fb02a619940668b0d13562dbc06982838c6256e2069c61d01a6104c9508b6681a72dbc2b5835f01a617ec5b340d388661874bb986391ca6294447981a5113e2d34b0a9647164e2c640698282935716b4925466596aa054ebfd81c702ea03342d7861d1606297c2198153033260fcab181d90bc217f44238845230e21cc46b889511ce15dcb0a959313561994ad08b250e22096cb8296730e5e0b2c0598a6724c203a45a89165061345841844665b07e2eac9478be682a72c0c52f84330c3a054cad08b8b310223a44798837113e564c59487112e3a30144d88b8082a72c0c52f84330b5e1874518988111d223cc41b88cb113e564c594917f0cca31940a98b7c8ccb))) (q (ReplayFast.packedGroup 6 0x2b345608431158a5be231ac0f50c6a113c1ff9633299e02cc1fe8177292606a4b9c83710192257c32880cd0462038c02f820507661e44b3b96f10c3a62f46e646358c6a1fcc3fb850919dd1fde3fb85ff0c3a18ec479889f0fe6013466a84172ff615ac67698d52c8e6284bfe8cdf18fe331c21781b12e5209ec29f90650ee61ec4396831a8fef2e843f9c6350fe6140c30e98bf17bd1fce31a804d0fe61874a7b89af17991fce30e94f7177118d60d48a99009a03d40d497fb301229a455c86350f230b845764635959a187431a85ad2ff22b041f988e903624684553883702d6289c2f997e908d602cca8046358bfe5fe4479889f08ae2b322dcc3bb0f52561a1f9c433262509a6c618d74835303d402681a90c1e4684a848a1d036224e42f980fb1f8205ac737801f02f6022cb8f41a981ea272c1348d47035237145f88adb166906a607a804d035203344e585b9179a36cc6768d87082e0b341938437111a17fc47383f31b5116e607a8d470f6a520c219804d01ea06a406689cb129a2efc2d683cd2df109a602680f50352351c5c841a98c1e2834c9f81030f2202c42dc85f3035e06a432881f5066a11ac02493f304d116e6506993f016217c40d781a91c59091e3c1915681eb03d444980cd048e381c69f85fd31ce36f207ac0f5241a02cca4b814b1126033412387f31a7e18d40288dbd2a2216e231ac635048e03d46f588931a7e03b4281920d016616b4a784635848e1fcc5724371ae720dc40d48d650ca10dc62208a27046a059c8c585f113e9091e2fd87f301ea013430b824706e25414a888d5f1b465ffc5668ced1b660ff46c38783082a140c10e8327077618d40a5973086e3091c07a87f3009a0144a41979910fa03343fb837115991fde026887d019a17eca4b814b159a1fdc4748a630c691fde4659888848f03d43f986170bf618c43fb950530c654441fe842f019a087410f814b01661fac45f88250c3e5f4469b82471b1920960269475104a306c92f48bf95322a9c1238ac08fef03d43f985fb00a2520cbcc8893019a22fc0a594970fee10cc41248bf917e10cc4618a60917f0134a3a85fb079a622445f844691872a9c3c18a48912703d431892e90fd521f69748acd1abe0dc66e683711b652096026947524b91fde5538d3706e235323f9c9cb01e916e66808d91048f0b3420683b5287a184c12388970eee21acb379050865b47d441b88e90b7229c44ff42abab7a45c207cc783065903d615580f901ea1d8e68094f91bd503d607c80f515c90aae5f480f981ea03e4155804d0d2a20dc47485fb2c422b32155c0f901ea10442fd804d0d2a1d8c41b88e90fe645bc1558cf68fe75b7c56899088ec7013455c8dbb19a91a568fa8ab92ae6335207ccbcd01f21a542dbc433175914fe1f094ca8a7b139c53440f98bf6618c29e8bcd009a2ee4c3194832b7a18e207ac7632342186ca88853f01f203d469f8dbd086616da3b1c0f901ea36f40668d3f1a02553c6c845b7af324c4a29fc0f517d103e607a804d30c61e44081948317d217fc6b88137025e13e4059863b118625da07ac0f50a7e03348fa8837112e5bfc2fd85b70ec603e46e64763aa22033422b986e8b6f03348fa883711d25ef444b96ff082e17eca4186390b4216dc3f9953108921d8c1e481b132a2329a3f9c0f91b851d8e22b8d152c2a337229fc53f17e22f34a82842f01ea1a56066840d13b617ec336c3cd148d14fe07a804d2f7a23a44798837113e2e84a0796151759148e0268bb8895f1ea45df43fb8a1a62e21b8c50328310cb61dd972285df34046f58e0503e6381a146c5a3290d09066e68db31b9607cc6764215864e0eeca3040f9819a105c07c85190e1a08548d09511143a06c42f8946f252602cc19a8461067205240a58db5042e20e44668dbd2dca371210ac0f9019a349c20b8dbd1b0e33b40b08437064e0b3410a8dc52a0a0ff44348777077621f210ac519042a535405988a6842b0c9c65283b728c103e606680f923425424a8885f301c6349cbff8db31b7a372c6e2850102c21c942d1851f0c6a224c4748915106e232c3a393f90a7e1bac0598ac281f3033420b8d2701f2541ca8280e3085e36cc6c38dcb19da0c9c39282cd07f503e669397ff082e36cc6de8d871b9633b46e28437064e140416685a30c6a223447340f58f22344a079ca5918ed03be53e98331705037e0588a6502020cd4a40801e817b58645df404d81be03bc07c834101ea033407980bd171622ac06f817d0a66071c30e801303aa16b4bfc88e911da23cc41b892d1176227cb0a8c4d16f2265420e90152b2e54f4bf58215189629cc375877701661464b668c43188a493c230847109f612dc25792332706013429188fa81f302f441240f3868203d406680bd1156037c4fc81c70ad6612205ec34101ea071c2d680bc81df559445540bd9156037cab280ef0bfe17f405e834101ea004cbc28de72c2a22548c3926317b903be06f88ab2aca0d0407a81c70c3a18e4479889f11d220dc009843b1ca6067c473952b01e603bc07b80bd01be14cc45581d501f210ec1a088ab03aa2e64bdd866d042608544db824081f358544fb40bd868203d40e380f90b5a02f207cc3411156037cab296cf0dd627e43c9842501ea004c21d817d038e15ac2ff876301f20b34b0a840f29362254446824b2369) (q (ReplayFast.packedGroup 6 0x57c45ab4825886a20921fbd8d107ed270e0ea88aa81a70d0406941c78682071a009c341002526ee2108c80930f18744c341118a2e04424dacbad0e4a2f7a4bfcedf1f7125c612686cd1f7921f620b887c92970f44bbf48c39c0e230c9fe49259f66230e6b8824d196d20a6553882915811b2e12686cb1f79228e4e18c2690fb17ec0b0845c90973b8485f47b98f720832420d50d20a120a621c93fa88bb188422e86388fef146409c47f387a204223edc78307762492097c415049a04ba3d1c5fb0b8519b60dc91a486a70d4c1fa96c28b8710d4336438592960e12155c61d05550ed62198c24870b10c4c0342ab8b5a3d5a0f9cd7b076a367a029c1f319da03d40f994e100a6013456682ab1616298c31d863d0bfa2e92155c05303e62b3415593d11b510aae155805303e62b341c288ed103e170c0bb87a28b8707cc6d981f31b7a17ec02682ab00a65fec07a8acd070a538447391872c46349c3ed8d5f082a23a48e3842b10d21ddc6d8885107ea361c2e1949519491f6e476881f00a218cc6c387db02ee05ac7cb8da912be02cc064850929de06d465283e113f653fa3edc05111da207c47488cb085621a43bb8dbd0bf6470c0a587a39f2e02cc6d980eb0a06048a2e1c43d07c209ecabe8a0729d1150e1f097f4870b03d462781f383e60e142a193d119dd150e1c281f301ea239c479889f182e461c21a965103e60134bfe8ccc83e707cc1c298a3112a22748c388c52ca225c41f9d6770c790e160f98053009a0e141dbcadf158a26d456a438591e6227c21a97fd15710d5ec3697bc85472b7c575923d15d907ce02980f514fa07cc02680f5186e31541e685c32f8507ce281850918a1054e24e8ea6825f0edcb874053855603d4026956d297652fc0b3812f29c25e740298c0b199233846758ce3282e24ac49a9187118a498c31d8cc309f2037a029c2ab297e55b4097979d01ea5384bbe8401081652ec0b3814b2e72035402680530a3240f41c280e323fe054c0f98829054636ac68f945124c50a8e3c29417125624c48c3888104560fd44bf824d06ad07cea7092a11aad054ebce8c4d1a4a10ec9ec952a80a70aaca5f8052825f0aacbbe84012976059cb9c94bf01aa55b430b80f5025e10d40a982a30fb6038c8ff972509f204e4042946b0225054ebbe84012976059cb9c80d5086a18841f987da825f0aaca5d814b297e55b407a804d146204bc604943f182904be07a82ab2ada52fc518977d0802102ca5d816702965ce406a804d025e14641c291ff02a650fc61781752c2a511444b415394623174612861f08665e0492e412f81ea0aacab694bf14625df420594bb02ce5ce406a812f02a6317463988a31849054e02681530f4607cc49a8785118a150cb4d412f816247fc09741f3986630b40f981748fb7480c097c01f010a04ba3d1cc6318ae07cc60f4385a40664ac098432d9522309a0a9c04d202a1f6c0a9878518650aae19687f305562102196c04d070a0aac3f997fb0fee0cb442585ff01c621f4412952b0b8636846d387a31ac521f6026838505561fccbfd80f529c21fdc196884b14ea146407181010c1e17fc6e689e510fa18ec0b588e928722cfa425c5ff01c6230c42581011329230e2ff816b10fb27949888d86865b0aac3f9804d1abe0cb46de48258876349a3fbc0f50556313a3f9cbcd05570aac3fb8621070a038c21a822b230e2254b8042ab918603d415587f7070a1fcc07a974b258e596c4e947f38bfe1fcc47497ca8fe717fc41b94e314f90aae3fb8385055618840718435045617fc8c388952ef21fccbfe804d199a13ec66547f3886a18841f9c0e30456461c44a98a2855703d43fb83f305561fdc07a967f0bfe1fcc412889d118a2882412c51901ea209443e816b01bd21f654197fc82d706ac0b5482581ea20923fbc38510fa038c31084350456461c44a804d2ffa2ee2336c6210cd90e163fb8385179a21065668db329f233b21c2c0f50fee21042ff89bb070a305a4ddc84113761fdc02689f1023210d431084110bfe2b147ab49f182322ae24ddc84101ea26eca7c8c5e937703d43fb8a7c90832e8443e88410fee29a2420d8a3112a461cb288bde8f471e8c68d9263108252d23d1c5ff0c4222fc27d87a3302126566938da9117e36ca3fbc7f72ff62654676851901ea53844dd89e59b5213ec6d949bb8bfe18ec4748837136f6294bf449958fee2f32449c893177126361e68d6d142e335248ac1751a5a0f345a04893849a2e4a1f9d67f184e31542e183f28fef5fec48a88930bfe188428c87f7106e23a431c8411112e549c02685c323ed25b62ff97f891275fec5e989150b86148c449863d09f62f7a4a6c4fb14b5245628c80f52cfe21f42ff87f7106e23a451042ab81ea31d443e87f30bfe03d41558c5e918703d460b48bf887603dc27d9724876b0ed469e4893886a57ea3f9c0f50fe5150e2198543184521f607a8b82904b0cb463347f78bfe6294bd747f3809a30da31ad2c9031d17a6b26922a8b2f183c2fb84bf1c5906a62e785250c5a06cc2cb92fd0d7640cc25e81e5303a28b41c7926707fa348207ac1a90c6a0144a8880f50c6a06a4028862d03664bf42e785250b2e183c2f48e6b303a0e8c51693f12642130c72e45e981ea06a431a8ae70b9e1494566804d15720f342f48a2d2d4517a6b6f85e914d2) (ReplayFast.packedGroup 6 0x1de009808330122a9c5348077159a07645284083816e004c6ee870d20a21ddc0418053104a57c407385fb05e1039e5b38d3f1b7a09946b840b78026377438690510eee020c4128621016d03962068ad2816f014c5288ae5159a17ecc0c907c81072094bd8809d2c76052c5cc8ae52f32185203bc43b00a61c3cbd88ae514d25ef42d1887d11e6394c55c889f034a2b041908a8b2c8e2b32009c07718ea004cbd88077182e02dc041832d18ed02de68e80ee810701dc00997b1016e305c02981c70a1a010c08795a50e6a228c76394f11e1a0b9cc0640138c3a004c05b850d00ee020c61b804d115605f4c65959918ee2e2c5c189690c761bac47488ed106e24b445d9401234602cc3bb95d32d9a301c62a84610b564a72041c077184e004c05b850d01062c34072850d0b5e18f4476881f11ce48847e18b830ad618c431781e718bd03965388c76810701dc0098b95170617fc05b861d01ca313a009c0132f62014c0e380b700ee309c6338c37182e2c3428685bb0c7a23ac403883111da244447488cb238e056c20a87832b9e22f4b7483d30d8a5a2c1ac85210f561f42009c0b700ee039c0098c672f7a23cc44f808318ee053e7a08c4e8107266c02682e313860c2c5c1808318bd039e05b80770c3a14346338c372f7a168c28f88e916f2232c5c189a12b9e2c32072d777173d02de53e8077901a05d44248d4b139a02dc40688491a961f8c69f850d139a05d43108b9b0bc217fc5d68b95166e16bc0cc863d11ce23b4475918711a622ec418880707a6261ca9285790aee2e5c5c081eb01ce03943d3847300ee053c4594b9b901a21246a5850d0c4218ec479889f17351f8e4e681750fc602debd88053198e2cdc05b8d368fc705d428686210bf618ec474883723ea2eb48bf817500a61f8c59b480d909210ec4068ba30bfe17ec5fa8e05172a2db42e394f51bed2e8e21d8db11bed203642496dd108e20240748621101a60bc28685e30bfe251405996e717be48346fc4849954e2bac5d197b11532212456f4ba3974629442d788b715bd2e8e0298ba30bf6602491a8ae4973f1034c6e4b9b82ea29b46934a6facf24f4a522ca6f14892b8e21083df30ea28c41999381140255ba231cae308c521f62d1887c973317ecbde851f0b4648b25cad23500a526868bf805283cf184431889a10e4a02cc0f38f97096e554a48dcf471e9e5af41f448839106179446895ce900317ec206925b130223a41fa91c72e7d0ed61f08e6101b206d448d4227886a0ed20ebc2e12f61065619c9882816f1054286981511da207c47491c711ce461c1e985c70c4203aca7a8b951c4a089c1fa81d700ee013c05b819506a20d5440082e7321a6032538c5fd14e12e5e03d96a90d8e649cac3436d8bfa0db2537ca6f156e17f4c1f4aa585c22a925cac50301d604925c0c5af30c12df64558a4496f35e5c8fa48838796227c4419491318d2dce35983ac96af257c10f485190a259446c349ad979a26b46de463780f6171431b4b41af4a4ab259fd4e323ea3402231c46315492cd603081ca84cb10341e58264918316ac460421ba5aa4f8c10d4b2faa1a4bc2585cc6724c637aa4d6c5a313592c261ff97e493ff147c2d689fe94b71ea46c34231a486290c0358230948f1944119494d972e2ebc1268b8890972274462956917bd206e1e584332e8516de38b93a4855f1c5c214881a851b5fec081c28d055e040c2db85af0c3a17f431c88e7230e270c6af89c32fb230da2dbc28d055e270c6af828d055e040c4e18d7b186e581c16c94748a47076461b41038a460abc0668103009a357a291c2af019a040c56d828d0c3a148c2ff89d6855f0b8415744b99f86212a1afd77d07fa52ec06a84b8855f0a3415785b715b652fc1af45b78b6e0aba425cbcd14662e0a2dbc28d1f86146452b85b68fc7187492d85fb0fc516de5ef856b0c62176c2db8bd28fc71e0c9ad94bc8b6f56344a642af8c620abca5f87ea86bf37345198c76855f0a347e18bcd0b6e5ff444e88c514b50a3652b88ab1686295c5aa8a5715860a3452b88ab0ad618c438682d9164e0abc06a8f0520a2010c7cb92530aba0d7c42542af94ae0a3458684350fc5040e08184410a32632416a80d70e5e291c4d4872d055e0c623f1ca7915fd0a3628c828d0fc52b6e081907e8fc7295c2b58adb02061f8c5334adb94ae2cdc57f8b55086629e2568c0d50a3241fc02f8138851b5df420083fd2976052c06a856b14ae2b441468adb240608c40988f19006e197256dc9c716cd2b46a5f8b6e958b2d8400b8b5895870b845b742ab881a0aaa55ec8e9292e232cc984abba5562da254ec1751a7e5bfc6a64a9189f6140469544379a4e10dc6c340cf826e04e407d80ff019e1944c9942ab88660aaa48ccd271232372a547c2e11a9929e620b85ff055529ce0d982068f171e2c44b4a718c3a62ea536d7772ff92986213977c94bf10ccbfe91ad2969296e5ef8f452825295e02997fb14ae024461c4a5780a60ef4bfd4a49881a51fa1dec7110e5e27d40b280d70a32291c92783bd026a04e425f9426948f1c4439789f501ae4e9a4fdc5e313f525362d5894c94630f7c6944a2d8c0a3b5a0f3c61f03cd289e2da985c9443183cca64a078c1e2cfa4fec6012ca927ee313923893ef1034c9749e18b4227824facf9d1d5927c6206991493a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c5e984fb2c49034e00980cd179a5ffcac04083810601dc0ea80130c62034c54d835f297e14643f640d380ee004c0668acd30ee227446283b6810701dc00980cd01a6020ca8e8837112e23a4c3b8dbd2ffe496a041cbb100ee004c0668be9179a10cc4ed808281a701dc00980cd01ca52fc6fc861f01a5039603b8013019a5b7c07240d39b9a034c70340e5959a2b94069c43301c901de069807700262b1406640d38026033403b805314ae075a03bc07701a62d542198b5515fe17fc00980cd2ffa2d8444e861f118a292c31c40d380a6295c06997b10026033415585ff0a7a26ba069c0d314ae014cbd8861d002603345e68dcd159a17fc214871723d61ddc07785ad11ce23a44758db32d7648844698837100e25dc0598da9118211c44a589c50e3632942f387050aea079417e87a113be296a069c013019a295c02997b11b9a27cc4d640778026033403b8419027e2e545aa80d3051a271c2608b6881a717f452880d316c104fe00980cd00ee26845b39417126e227c5aa961522fe2c9a03bc013019a01dc5ca8b6f297e29445b0850316aa1034c5080f5913a2314525863c80ef004c0668077081a26845b08b6f16ce17ec06994bf14a1034e30f8433291901de8bf80f516a9004e03b8c2700ee04fc63b8d1d0026295c0698c37161a313c763881a827f01dc68e801314ae034c61b8b0d027e56045c1413f80ee347409f8c6718be004c52b80d3186e2c340738c4f18ea5ddc2069834827f01dc0098a5701a630dc586925b11e6227cc388c4e80ef01dc0ba801314ae2cdc132801314ae01dc59b813f175a0764693413f80ee004c69b8a57166e05d43108d2730e22274462925b1a7e039c54889b91a5901de009807714ae034c09f85fd14ae034c4ca81c71ada22fc6b141c78876188420c881b07961714bba80f71ba904fe52b8b430ec22d5203bc0770026295c069813f038e2dbc6bd951d106a461c9318df8838f004c2ff843b0c42295c06982d9132a292c4c696f8829f285c5b0413f8bfe10ec3108a5701a604fc9f695811ad904fe5b6897516c101de03b801314ae034c5fb8aff177204fc5e682d907962e848c48bde827f2fd452b8aff0b8e22dc5ef4083881a575a03bc0130876188452b80d300ee020c09f814f01ce35ec20683cb16765dd2073c51901aa039a0a7c51901aa039c5b7413f8a3203546e680e78e1a3c147cb98df249d020e009843b14ae034c041813f01ce35c42fd85bb2a5603dc6b6413f96862d9c20687a2810710ec52b8b551b7a17ec2dd8ba680ef004c52b80d3027e01dc041843b0c421034c3883cb113a5dd446280f71bee141c6ea413f9b9634d46d989190a0227ea073c43b0c421034c3883cb113a5dd446280f724b637aa03bca5700ed020e6bc91911ad901de5b6919116c1004e0098077184d004e03b80130106034c5c18a7d161a30dca8e883711d2498462a408380a65ec430e801300ee2e0c2ff8c4f0b5a5ddc7c64013810601dc0738b0d002631dc2fe8c5f0c6e3152009c07701ce2c340698c371336020c009873b085621a46278ec70eee45fca4b920d2eee4744a3a83cb2c4a305c0a580b3112a22648e5943d06b264847d0905713b254544378807065619f408d87d5259a1a6c36786df07f1039e03b80e7172a319a073c0532f6201dcbde88f3113e053c0298077002631dc627964714da301c5378c36810729f403bc62101ce071c0f3807701065ec45d68cc7027e34b2041c175175a3f0c59b407780ee020c07381c703ce5b748c388e7108620dc30783092f620534a2685250bfa517cbb98bdf0b4246f2184c3090bfa2eccbb9430988760c2a0f3c1c701a6020c0f341c78106014cbd881c70612014cbd880e701065b748c388e708766554185cbf70bfe36c46fc430980a65ec40418309154a05d2184c0e7010610ec02997b103aa2bb453482e106d9039e03b808301ce2e540ba8b3704cb4f546a641c7951e05d2073c08301ce071cbd882652dba461c4738843125a014c21d808305e2288c4c28df885e32dbca5a8b4284cb014c0f3caed2b362942073d17f00a6013404180e72dba461c4738053009a079c5a18a231af5079eb6e918711ce651442288d71062211c43980e900a610ec3108ac30b5e60fc0cc94f50bc217f42bb95cd1a1618cc166830881cf020c3c88a448107020c0738aa7175a046469340e78106039c029843b0c42292c0f3977329ea2b1a0f3c05330122b344eb8a5081cf020c03b80132f625dac21d862101ce5b748c388e701de652c08c840d177103be4b68bcc81cf29a45668a791571020e03b8083172a2a9c59b85c7104a481205bc0330cf5020e041843b241a02ccb3289450a123752041c43b00ee18845ca80d314a22ae41e9917f159a51d4ad2977480ef01dc04180b7153a2eb205bc0b700ee020c5f396dd2ee6210c0738be72ee65b74421883717d2542c680809d2f31039e49685a30b76071cbd8805316de28b4a0b8af4816f01dc0419681154e29a457683411386071c21d836c810701dc04180b702ea353469f835712ca5ec40298b36816f10ecb6e918711ce268405b8e0728be37aa05bc6210bf6496c6d88b60810701dc5728aed1342034c5288965157101de0418077016e014c5d886212be25dcc31c81752b7a349a05bcbb1104a5ec404e97992ee605d45d68a791a4d) (ReplayFast.packedGroup 6 0x2c9c1a18cde81df17fc52883431581034e35e8fe6816f01dc05b85ff0196039c06980512a2203bc08c815881df29440ec8a7c81a718747e18a5129f62c9a065c0132f623f0c5288b5502325fec4478b0c816f01dc029c01300a617fc0ba956b11d220dc4bb80b32bea5fea03bc077002e02dc57f8a69179a139c4d240b7802e29a406588f3016e227c5df84571799032e00b84e70c7902de05b8053002e29a4479889f002e004c1e69647319e2e4c5fa87152e1a2ccc1a240b7802e2f3203bc07701de02dc0ba89ff05c2381a05bc07701de005cb4080b72f62032c069861f107e24dc07a8df912ca1d8a07ad65716dd03be00b8be917ee25941ab817515fd032ebd88175002e17fc31c88e9106e5474bfb91f5147653ec58f4077802e2ec4065840d01ea01dc0ba9683027e034c41b889708ae03bc5a6413f802e2efc21889db130101de20680171762187403b84312e0503d6065840d002e2ec407a81752f620144a88813f01a620dc47486390c425f6c0accb0d182e0f2cc88413fa5a62e0a07ac0cb002e18c407a818b016e2fa457f815b09720f2c48d40b79f8602da07ac0171762187431c88e9106e032c009805308520b5438b80f5230a25da07ac053002e2ec430e863911e6227c00997fb111e5cdc5c140cb81965ec4073c017179a2b3467697ff29f5034ebd88175002e2ec4a8e8b3f14a1032e00b8bb10c3a5dc431c40b793fe2d9a03bc017177e27fc6c8401780ee171c05b80130196039c56d80771386005c0698d7b249630da073d17f0196005c03b89c31af233546bd923d1ad9034e00b80771386357a065d4bf016f01dc00b89c3157235b428189a51abd005e03b80b7002e17f4c15926122de375200bd7fb00ee004c00b8adb016e5b7c7cf40b7aff601dc009801715b602dc0658aed29d637e200bc0e7016e31dc62f801718a902de03b89c300265fec4638043085621a438687d70e7604fc03b97fb03aa24fc21588690eee039c065840d2be2034c05b863d01ea140c6f5815b1106496a07acae52dbe496a05bc0772ff602dc21588690eee004c065840d0796185c47488f3238e227c22480ef07ea5a8cb9f81070296071a069c3cb18ce34740ad8800816f10ac03b97fb10d21ddc4e18013118e010c38687d70e76039c06580f50b5e034c4f78789068a02da07ac05115b631aa069c0d301ea05644d740ef938658ba073c0ef00ee5fec0f380e701960f2c2069527113a231431084350b8e5d0c31e8df909f637920f3c07701960f2c2069527113a23141db85c707e5075e2158da481df01dc0eb97fb0c42032c1e5840d2a4e2274462925b044624fc0778e0683af032c03b862107961034a93889d118a496c00997fb118e340457288ef1bd5071e0df8220827f27bc3c483450b8e02dea4b85570a6627ac7dd9023016e409207ac10301a62b92077d3d518cd032e0098077019603d40778acd127636ca077cadb01dd03d603b80cb1b9603d46c383b9027e2b340e385fd00ee18742d7988103360fec47591b119d904fe7b485fd00ee004c09f8dc5318640d4627413f8c3a60c409740f58196372c07a8acd027e071ebd88ced2ffe507209fcdcb159a17f403b861d0b5e0fec097d17f19d903d603b80cb12ca36f445680efa7aa313a065c0ef14c601dcbfd8dcd07a60754065842b10d21ddc00988c719da10544e1804301de045431e88e911d6471c40389a701ea361c1f48327025e0d54652814b05820b247cb827d255903d603b81d52ff6373406583d3085621a43bb863d11d6201c3e887a10026231c67680ef002610f431e88eb106223a48e3841500ee4834a4b80b30296208c1aa81eb194a0c9447e40ef959a03549068dcc80ef26844558b4300ee03bc5b083cd0a0603d422640ef93422d52066c2d5087a49441a2843d06c2482203bc0cd00ee295c4558b4314ae004c5b78ac316aa2da43b098c3161901de52880770026014cac782d5084e03bc0ba40cda97e03345be842b0026014c0ba82d52b1e03be0098ab914fa4a643198ac0819b52fc03bc077172a294203bc01314a22b9456680530bf61034ac785c314f9004e077813f00ee004c0668bad31e634da077c1c7027e01dc00980cd1a4e351469b83cb03ae03bc6a68a9b0bfa2a9cbe0916e83af01dc69b8d27027e52fca758aa6838f5fec081813f00ee004c0668d271a6e2a9c1e585032f82558209fc13f02ea01dc59b417580a6295cbd8413faff604fc009828d00ee033459b8d2700a62a3c03b8bad0026033455385ff1a6e45bc474883712ee02cc38891c7081a18748f589150eee0f341fa86e8827f01dc09f8b95166d04fe03b8013019a34fc2fd83572f7a147c2d18abd1a9903be03b8013019a35344b28d3e81cb485c3ae408395360d7a03bc0e501de004c066808300ee297c2fe97ff179a547441b89e52fa903be041807703aa004c06680ef027e05d454d851906bd05d652f8acc827f03bc04185fd0fae01dc00980cd027e61dc44e88c5310205d454d917f04c505d615197b1153104fe8bf824081df004c0668077010625942fe87d703aa2b946de917f08661b5c177977d29764b44375810307fa3bd41978dfe8107020c072c077002607540668a4b2cee18f447688f3103e227cc3b8db32d762ef2069c15b1731020e03b8013019a020c0698433081a61dc44b88372a3a)) (q (ReplayFast.packedGroup 6 0x2ae213ec5a7250a27f2134d63d04d105d60088ac902ea2b82134c01100d20944a618e1484a300446bb42478022002a0f3c0112b422b8206cc0111b8e530c6ad40a381b2028a0bac0110e962afa06cc011001629ec6418abe814700446a88c83186101a60ba8247014601a406c94150482052c0bb81e6848f028c06c8175048205dc6de417581460364034817504831834315891d28d208720f3c4190efe0e146c841af8022366a06cd63d00d301a46a680a301b2505403494972926052c693840d1a7e3464081c783070903660088d4900d3028c06c94150c56040c0f38069035e145440e85d306821e642b587b51b3e37e46f28e070f5213fc12341af81b2079c03480a3282a1cd42b587b51b3e19acc724069814650542b587b50c560d04a4b9493241a546c3f3816712be032439a89e3035e291c034806b00be09441be824084a34834a4b816712be546c31580c9148e017c034917f0086524ca0a83e704020b0c9b68f6f09aa2102120c56b0f6a0d041208d892a1a467cbe742419b3a36341e687251321079e06c80a3282a071e2b587b50df5036600880531c2a004405194930fde10341a0856b01b2071c11096e324fa22644038011285e380a0e3d49702964834a49842b081a0d0421f81b12a124ac4034870d10d245b43bb950d26f24c3c20483ad064a0ecc0e340d98022525c0a594930c321fbc20683410ad65e443bb950d070a4c3c6cd80110fde1864bc887772a3648340638651292e059c06c814b081a0d0421f8953076a0ec4b228325038f557c93e4103954e04fc08187e715d9040e566810315d9039e07187708147071c05181e72eee039c20c83cd267a111c2f188952442569462f89c518a9071e53e80a3838e2a9c05180e703ce5ddc12085d3246a09a408794cf016605dc1e6877f08321f5c1a090fd088e2a64ad286eb112a225c12888291dd6145440e92932586098a134d0fd15d61bc454c4241879a475c57240f78b62598a051c01103ce039c20c96030146308453d83cd267a49f42f188952442314c62c80ed1389028e00880e703ce580c31280a3002210641e6994b089234c444a91872ca1028e00880e703ce580c12084191546250c3bf83cd15b203dc91a94cf152a02cc1668613267a43f444a88970bc61bbc8c3886f111a21ac8e380a320a64b3419583292b06068c393824e848300443128419048209a4ca58d3a84d3180438c42418022580c99b8ae083cf313c02981e701ce1f5c1a0824104cb174c3068177103a17c496f98fb0df6098ea67844f02ee05ac4af81b5040e018c40c42419a4e039c56687d706824b3c3cc80e91e39089e00880eb01d234c2110c0112dad079e07381d98fae1fa20bac14b01eb147c2d3937e81cf039c6a680f502e9071e0878aab1ded05d6073815980223522073c0e702b205d420683cd18ee10cca9c961a82eb2bb40acc15901eb1f9c07a415981ce04fc0088c71086610340ac413f80222ba207ac13f01ea039c6128625081a118c8c7413f81ea31dc09f80e7081a03d41138159ac36461c44a959e827f03d457641198c4a652a07ac0e701ea0464bbb842b27be02cc6a58aa7184e599c69b4119802210346108aa30c4a463c0758d3081eb039c08c94970296524c53e8433081a319c63a89f10f06225444d838510de488448880f518bd046620686253296040e575949315ca0f344f887830b4e226440387d50d8e2b5207ac6230e4a03b428287710e8e0c348f4874905a213dc36286730dee0174483827681df430c100909081cf37340088dc90fce2b346278d2701d2372c08787351a6a3c6a05bc3270776514a04ec0111be5014e0088dc8809b00446d64017a47e4b2a009c2d508421c2c93582f68023004400b801314ee013200bc011115605d4009804d0842027400b871f11d2014cab54017813a17f400888ab14ae005c5348b83072a2f3204ec011009a22ac009863114ae05d430e809d01ce17fc07780b70fde632c3da95f52f323f9c059863911ca296a077c0e7002222ac52b8aed18ee04646e640e7802222ac0ba804d002e004c5fb8b83016e18cc5df40b7abc22b8a008c0e701de004c05b8103002209a2077c0ef0022357c0088d790eca35b2077c0b701ce295c0088013051a630c59e40b78022039c52b80b71abe148c5a140e78c62005cbfd801100262ae45dc8d5f023230dc6b694f919aa223c3f540b7802e2ee4008c0b71496004205bc01100a716b40ba4011816e014c008801301ce17fc077951d106e23a431c861b141a3472077c011016e295c0098b0d051a630c5b440e7802e004c5c198c3019761645f840b78c42014c0088a57002e02dc06585ff082e117431c815511d224b417840cb95fe2efc9958bf6816f188452b80b70bfe105c22e863902aa23cc5a6889f08ae2d5205bc0130e62188452b801715fe2efc5d083b9032e1054b4a8bcc80ef175c7a7405380a6105c2ff8011002601dca8e8155106e117447486390c3e520cc538c5e80ef01dc0088053002617fc52b8b69314e2c3468e863911e6227cb9b8b5480ef0a3400840538022295c00b8aff00ee014c5fb40778022005c5e6801700261cc45d0841514ae2bfc1e5807717e22f7cc538b831e8a25ba03bca57002e2bfc1e5810317ea212c226405393b63e7a008c01100ee02dc02985ff0196039cb4180ef3222) (q (ReplayFast.packedGroup 6 0x2c0289497292607fc0f8887b02ce1d5c142905082cf21ec17741098fd6029c08490510eae1fba084d493014e21eca8d846d001601443ef950d0f363dbc295876b0eb604244cf92930b31042605394932a1a3dbc3ad887b0f361dac36c87df2a3611b4a4b816722fe010c906800b00a208040fa82bf12be01c456540d9ae72081c94b80c929c9029e3f59497014e0804a4989e32f0e03ba053c011292e059c8bf8043241a002c02880a72a22541cb71895f00be078a053c0112926278c90680b32a3645fc021842b01b201d43f7873b014e05d404b82fd00ca5d74434895b0211029e008949701b207c40ff81672a3645fc021920d0856002c0288089003e029c7ea96e31856166c1d082c081b3002c02880d9133e082a06cc00b00a245fca4b81672926278ca8d8043241a186406c8175058a43649e380a9003e01c414f82a2858b004496b8ca881b300444f18043241a0b144af923701de0a0406c43099fbe1f047f3410982ea1ddc008817f1f6a3fa422481f3112a225c44d91870212207cb28850f024d0bf61328fb485ef00442ea8db685e34c7c9b8859a85df3dbc9038a5c85b30dbc4f082d9221a127488b42d989525eda16bc0111ab61e0c6db42638022098a142d50d0f361dac23f859a84cb004467397471ab5098e63888511be507ce00882d6821300448e3886b15662a540848a8883c70b2481f8e7121160a9c151417f802233420bac0112c8a356c1e88c9e81df00446f040d9adc64362063c0c7196a1dfc64640c78efa1e0c64840a39cae04fa034c0111aee00be00880c72e6d006600896512c4634c2005c01100325314211806903c6113c0bf802f001605d2017c011014600640348441235600bc0c981e302fe108c22780ef298a0d0406c8d991a0a37c470087a908620f042078623291e079e46c84468147004400c94c500160064a6281e300d2028c0bfc17f1bad078e0088019298a108c03482d52b1e4a6400580a38682028c0f340efa9860066077801900d20dc40f9826503c630dc6bd84350ad60a141318dbe850b57946b841e383e60994077917f25b201a41b88285186e18940f182d93146225444d9187122259446b4964f1ac10b66ad78d6a83c7334c0f18ccc850b03bc00c8ab7156a2a345578aad0de216c436384fd2a6a11c4486890f125a22e4a0287d9095a2ac43bb846102ee174c2b2426580d20dc40778c3703e600643f38265086a483405980ef1af2599c6b6426581de2ae20f9c0ef1abd009e80d9003201e39347f98f531f7e121401341c78c02603a07ac62b266903be07a856b00d21ed40e380ef03e61dfc1e68265246a0dc45418c4104d2305a132c37118821d2c63341f383e6006210cc62b2d1907ce034856b03e6524c2e9844f1b3e31dc1fe84010f5265246fc8b7727fe37920f9c1f31b3e03e470341f38dfe0a12077c1c70ad6006407a87b501de07cc21a8625079a10342b5827f2ef63f9cb4a8d91032615c42b981770ba6081c926900a81df00643f380ee838f071c07ac219003203bc3f380f504c7174c0bb860d04c503d613280190fce1e64177877f079a50543068c6701ea556c0a589311266247410e888110da02cc2138c170fe60b6460342ef886a01a400c87e70f3209941e6860d2ef625241f088c71a02086c461426580321f9ca0a8c77079a00643f3862515da279c6fc421981de00643f382ef04ca1dfc20c8069282a183410c8dbd19da03d4a02814b126224cc48e821d110221b405983ff08021fcc65283e127c2280492b4263903a098c2f8971a85df006407787e71b9909b63b9872d0f6109163da8fe681df0914077801904da1fa20f9c40d0c4a07ca136c0690dfe524c1368285988203e4633426d84fe483405980690dfe2a0c6ce8ac12cce3632122c0ef003201a43f486ff189e524c6c387db1b7903e607c944708ad03be4ac81d901dd0866213821d029603d46de40ef803250540778c7501de0064a0a917f18ee525c90680430296086460b8c0704da319a077c0ef079a10341228aeb2a4e22548c396511bed0916122920d0fd109168bf82451a02381c021821912490916077917f086a0f3420687830b4e111c44c88070faa34bc36387e90086086465540ef81de524c6e640ef9b7a03bc2d38dcd241a525c0b380432a3601a42b5821912be0a14122820103fa5e546524245887a2804bab840706764d8ca10421980d215aca9083e112be02245009757141e150a077c01900d209148be8dbd0f0637342b582ef050a003c21e842705aa494410c962d284247f4077879b20c63292177c43d2e1a249c1da42e18c4a275216cc3e11fed006600c825085a3004470a42a3802232f2146c01118e109b63c185a7269d09a620c8f43088d0066b1e801884bf00446834173879a09341a940ef84da00fc0b98f96819b09ecb5f401980d20dc4008813f003237246388d07079a5d74aba80c7912a461cb288df280330044034842705aa385463887ef12061c3c47a95f504fe006412f80c7019a366a034c06904d253146878269298a01a4146941501de0a8c155817704810aae6b8874b1aa503be151806904d20a34a628d7b0ad609a4a0a80690f6a5314a4b94931ae2354c2d387a9078203ba151c26900d20a8a146c26900d20a34151917f04d253140348c3728ea0462151d4c51abd0a3613494c500d2) (ReplayFast.packedGroup 6 0xfee00885ca87f300446c043f3802236da1e8c0111c050eee0088b7e8773004461e43b7802230c21dac01118910e860088c6c872b00445a943858022371a1bec0111ab50dc60088b6a86df0044679436d80222f1a1b0c01117690d7e008851286af00446f8435580222f621a9c01118b10d0e0088d66865f0044637432d8022384a190c41b25890c36a67817702d6174c0608a37153e081a185d1bf240d0c260be87930ac50bf61f78b110e463d1a177c1050cb90bae0c581bf0bb10aae32e91e2850b18348d5810884ff3e1423e9008842b18ac95f951f08b105e61fe939482e701949144131802214146e841038012014a07ccc010451037e21a86f1059a287c1758870819f10f473080de8013004400480f9019e00746b98beb1c120f34402892b126e221444f927b0c2631a46a098d1327e364c110973c819f03e400480cf27ee2fc408187e71aea35147068ddf061a37ba081d3f7282a35d442983cd2a8e103c08182cd0c262254b8b8d9523ae363a067c0f9001235d40678bf118d60f3493d8897106e47d46ff927b112e20dc20785d30fce37bc28b862712fa5a54071819302625d7c6ef86db249a3d22067c0f9019e35d207cc01101ee00743f540f781ee4fdca0a87b502e605e419680f882f34fdca0a97f1042a09fc17e87e72c0a05e213fcbf506aa0a1210ac62b282a1edc2e9949d0a36490c185417381ee50543da93f70f6e05cc39d9243064105cea0a81731af21f9c1558d7a82e718aca4e851b1af103de0048173042a0f3407b827f05de319c515946111a20fd4c8f42ef8ba6317c28b82ef18a909fe1e6873b05c61894b43897d01c609fc28b8dd92ebe32dcbad86db0d9509fe1e6927b112e20dc312840f2d2a064c4be80e30e760b8c2e98517026202449c8924d1f661b6c7a494b682631bd409840f7879a2e0c21a991b112a22644378885100e469c5df827f17d21e0c07b8bd284ff05ac5ef8a1f175a145c06f421582e600245dc8c37086a189451796c3112a225c8c388372b6608a407181931aa6145c10a8d710c0626da10ac5170e76174cca88d6d19261b6c6b184fd2da905ce004821502e60cbc1a18c75042a0cbc1a1862504fe0c246ce85170ba60f3420782e32d2a064cca8975b197e1b6c4b88de286870d0c3f38c7686875a1c13f87e70a36381c6cf816b1bf2285c06f8d4c865f2fd4142c7e717ed05ce0048215079a103c3bf8285100a24ac4988937110a2204466889f145605cc93d861318ce301c63a8c270ba6024428d8139026e535c052817b040e3f040c9946518810a16004821517ea2e0c1e68435050a2eb419791d717d10cbe5ef851b0ba6037c0b587b5095e2f4cac693fe850b1dfc1e6861304d243f48eb8897177e1bac5f4886b0ba6260c059879d10ee65444494215842a35e43f38d7a842b07545dc8d79186e146c21a86250652324c1eb8342819f383c1e68bf1100a24dc44f927b18d5030e0088bf280130cbc14280090186383c0088e0b17e238341e68805126e227c93d89311102146c63594150c56365ca4e990f1bfd030e0618009019d05e631594150a3652746cf82151c0d033e70b81791a15030e008828500120d4c3028805126224dc466889f14560d5c1af8e130022380c28c80111a0e030c6a48a49197a024449c80cf04421684c8b435f80220f344028937113e49ec638435786a6201449888cd145624dc44f83570fd24fdc315851b293a0f34206927d1a7d0d5e1e68353100a24dc44f927b18ea05e460b435597d21d2c5df432d8c560cb21a9c7e902f22e821a1d77b06550cbe0049350865b145ca4e432b886a1814208927b2d2a1e2c44a4329a9aa5d7c05980e328024c54adb428580121fa40bc8cd4820734e46a18e651a290026008801d058a0a140818d7517720ca461b8625145e354c0048d0f028635b2004c009324a038c64983d712f9050e21a841102850ca66bc8d750f6e505406192430f6a0c866a98d0f0e6a358c6b687a90e4a44f2081c011003a040c2e994708207040c1e68309064237fc5f88c6b02c2180c93d91d92fed0c861908731175a5a1c69f432193e2225444b889b230e232c488832117be23545e9432194562c2a184ce0d1c0a5a1c5fa4103802200743db941501861ed492181030ba60c2c1848def1bbe3514186c8d52bee27c2184c735061a346469683091a6d0c364f8889b11322444403830d1b1223546c6430d8f5216e48f790d0861738346f18d9d1bee0c263d493fe8207103417e80f91bfe2fc46cb8161020503e61848bbf01f22fa2184c30913e2346410a8d3e8613225c44c88cb100e28ac6c885b91bb10bf67068d9d1c0a08545fa428599aa0b146818d09050a004400e85170ba633dc67782ef8b6213f480b42c580221f9c00e42859a063404b438ba083c7078c617877d1869078e3bf931a82eb189c4f341098016014405385d1021218a440e87e882cf05d40f14109814e04240b3949308564834306800b00a218a4a5c84c70bee14ac37085d12f0e1cda0f1d15d21ea43e43e2916282eb1ddc47090f522be1f2c87d41098016014405386290c1a52e490684c70bee14aca49842b021221ec3cd84d512a90426053949308564834306800b00a218a4a5c84c70bee14ac370860d00160144a5c920d098e18a42e8873714360e8c1848fdc814f029c08487eb02cf)))) (q (q (ReplayFast.packedGroup 6 0x5fc2228897106e1daa008c053048e047c08a81090e1a06a41f3845d04421ed4816815902fe4fbc222904b112a097c07782e705ca3b944469543002201f47474159823e223c0d7825102b21b3c151402f85a21dc4196802f048e0794220815d2a0a08820aec6e903ca223c0bf825f08820c0c08a850f052a0e24138805308ba111c44a8897110a20dc0618251035e1a5405d88cf0e0a08441e8813d05960b3c0ae81a9063208f43da8b77215d05fe0bf836d082e0df21c4c05304a20e240d743b98f4208840d9862d2ca6166a0f2c6e903c90b760ac876504bd079608a850f048e118c0d486e300d31b9c061402f8ee2045419682d1048e0424386841903ca0b743bb81152e96091c029840b11ea092c034843b005e0ee2034c069076d10ee4fb91c908ad102e96394d132c2097a16ec24710d2102c029843b04c722548c3826283cb045428781e510d20ff42008319063e1d5472b82b11fa9079663e81150a1e1c343d387910eaa03bc18e82dd246e07943d1479198fa4cbc2318e570eba1adcc5b872b01de07943c847a78da61d6c9858e57056a0c723d1c79105625d3c26997ce8f23256cb0e919c88331dc408a810f1dee089e113841901da0d4a374c1150dd11e2e1fe831e8ee31dc4168478785a21dc4029824704a2091c1e581d523a502be05784088ee3007409f476b81861a541e84551815a15423b2c40d017664f21fcc40717390e561fc83948d6f1adc23f467b8c5251ea335d8432555199e80e90110922393a283c0850a0d197e32f866b0cce19ec75045218a4238323b1c0b129ae0cd4578801e8ec3434439f90ba8e970b2498b82be8e8f48fc92047279f7238ec2488fb68e3f2fa40ad8bb8833706640cd8c3a8e2b1964c1c44f589ea4c3a389d0c50e7e431a387c60b00391c2e27a92f08e0f10f499447058862115c193888d11291c06352935283cf35e40aa81e68df71b449dd46f78f32062c51d928d1ed51bd686a90dd09163a221fcc37d070a0fcca3b83f88de3014c21981588ddf14ac31681c3003e4d242cf46e9a98604221fdc53707f51b9e208815904a20f4421996fc8dc70df41b683f92b560fca36bc7130e011b3ea15888714911b2e1ee98548d8b3e8c74481df21cd1a6e5af94ab165919ee335848f1d6d19ce1ec88328cd7197c33384a5091a3a8a333c4a9094e2dc232fc70720d212ac24a91228bfb17f46e5465d8bda4e62328d467130518f61ec8c948c771084c70437586ea0ccc1f64639a5c611b231bc4912c6118ce43f90e48c634bd48f5462fa3d61fa217ec18b05f917fe2ff94df143262c2311c7b51fce188664c8cba8c3f10d4307461d8c024f3a30ac0591bf5183e20996388bff537c2ff849d090a3a8a2ffce970922440a2fecd351a4d17eea33919d1a4117be00492ce8bcf17bc97745d5a75252e21d0c60923ba51ea141c5d101ef2f2407b8bec84e7259c44b40f7822a03dc20a827281ef01642b587e9089e182ca4985d301ee0c242f8947a80b310545fa8e0500b20a0c5b68157131d0a0e02c96871af2169c28f8c8307420a0c2128411086a36741ef94a90baa342412d8cbf07ae54ec6fb45d5942e37da141c3a100b25a1c6bc8c830c4a10942088d9d1a960f7c19991b9050628c43f28cbf03260f5cb4a43a19c2e180c208832d00b21894a028517071b24ac49a9187107a56ccbd780e3314909ce1d08afa80b338146f18c75065a0164a0a93f7082a15ac07b827303260e342388df6871b169c28f8d9d1a960f043d4857b11b6234c44f888b123e184c1c689630fa634241388cbf0d8658a2139d4150ad61ed431593f70f6e08cc9218df708e236746a583c10f5243941f194ad197e09cc8374059865a31d4702811516da01642bc81930336621c4904415a97e1fa21d0caeb00b2175400e83a1323a10522eac05915d62fd4a2185d5292e052c4c78c748bab31d4784960683cf35e40ad8be480b32bac22787e900b210fc5088bf480b32bac22787e903ce36745fa819b077e07542da8e050f5210ac575951b0ad61ed4ad092a91af20fa451a946521ee3ea479488850c9a597c48f90f121ca01643e941e7865a079c21f8bf52ae228446bc97b91c2d079e28f8d9d2ece2fd4a218d09081e0efc6fb862303ce289a2e5c73b089d171e836911b060e3cb22e2cebb1cd20c1c71145c394b637122d7c5af01dd16ee95e864e8b731cec8cb45af8e764fdc8cb45ad8f5236222d5cdef256a37e22d1c0410271166620896348af31044c944565886a46322abc1290f71150e1ee82868a7b093412845318caa2c8a291c51f2b1248642ba45218332066c61f45138e6a619a286c50d06e1143e029833b079a094219dc247027d06c621e827b03625ca4b56906506760414a4f9567068914361ec8052889f00743f8443b8876113c2244509af064bc2283c1f70f0d13ee06b84fb09c1140eb09978a8a03104ca2e44fba792606a27bc6270451139e23d935530791356a14888c8983035c388851909c10fee24f88a111ba0fea25cd0210ade4032147c4252b5210fc315860b0666199c32f86e30dce1ec4be396cf0bee23e429883ab2da6003c1ee828e895f10f43d78bfc895b145c50344738822581a008c011191d0076008801c88c70044a6c411f8022047a22ec0112de5113e00896e288770044af344198022308220ac0111c21) (q (ReplayFast.packedGroup 6 0x1e6c43d82798bfe010a0dfc33b085621a408e950d0fae1cec008843f06e206fc2f984bf05024c3c1658f9704f2215c0a0833904720ec4189810c859710fc06d894e85031f5c39d9511002109e67cb842b10d25434386801f229257e4270875b008617749208a1a837f1c3421588690c320cec0df862d2cb249b44af93850f3506fe19d842b10d2543402885d724224c3c6a79229072d047621587d70e76004430c811d038206ec5ab411d823a10ac1b8813f037e0e0c02f80431bb6176c5b241d79436010a0dfc7d70e764d5c008411d885621a43eb873b00225a8c0e2862d0a4a40cc08e84bd0ad2075c7cb81bf0f5e534c4af42738afa17942bd4259815a50d2122c4a90922438210ccfeb1fda123c7f842118b92010e0218da8833f55142b341838a8e294a0b8cfdb0e823f8a08ec1c52d461514c1d974481f313ac80840ef886a304444a8897230e03e2021c043023a16e2021c0ef1bc6060c5e987e7023a34b402180ef1bca05c41398f40830703bc6f18515023a34b402187e71bca05c42e68dd526da52cc62a4171823a34b46f28dd90866579208ecdd5023a060c56a809302e1060e07781831bca182c0218171086a047428b94b916b25b0c44b8837033e376448994c0833f03bc7be80428307010c0b88435023a03bc0c18bd31822378c304851529722d64b4f83d91bb209cc93d41838306378c077860d008605c408e85151baa024c56a94c729724b8c6b18b59132637620c1c0ef008618a40b88435023a5cecaf28d631bb240cc21181830b9a09e20b8c0ef00863154220950516b205c46f2819f17a62324a888dd92f6a36220cfc1711bca03bc0218c55088254145ac811d27ee2b54b59959682e304740778c5527ee2b5437f8bd30176010c220950516b203bc021862912c2358c5128dd90f265b3c50484c9206504766778171023a31540cf8d63042208645e94211886a03bc08a828516b20844c63419f833e45fc5e9419f81de010c314819f0ba21cda10cd89f042322548c38218833f2d640cf82111bc90866b288dd4842303bc021862928fa1cdc2e68dd8833f2894c658dd882e3047456a8cef18aa05c43988de482e303bca218bd3086a58146b1842113ba0f048dc8d8881f3189c21a80f92b65047608e8cef17a61104021950516b205c46f28dd3064a067c6b181550796113444b91eb238e0be20cfcbd316b205c46f291b931960d520b8c043082203bc302940b1ac646e46c482e7077e5a14c8c889712ce376208ec0ef04b233ba08bc3dd12f1010e0cf8b5900862f4c6d483d9022e37940b893eb1956358c12283dd1fa9045e0778ddf033e2d640218bd31b5211cc62a83d90b6a08641088d630fce378c2d78ad5281611344b085e30bbe225444c80bb244220c44038cef03de47ac08b811d0eee3754279856d0fa1084610c847318aa10441ec80ef0fce378c2d78ad5144a11346ec88972d9e20dc10880bb244508662398c5508220f64077815502ae358c6ec84252d9e1f9c3758de30b5e2b542268895112e234c41b886b0e2e33bc05d94e305da177c2f082cb144e56a46c441a3ab3a5b6cadb419f833e2b546ef80ef00862f4c122941518aa18946d48411231e03ac6ea419f833e37946d480ef1bbe010c5e98245282a3154208800906660f7c21289f91bb2169c28f86032952068c12d965d1955068e21a841119de628c44a8897230e20dcace82130326052c3f2419f9b5203bc6ef804317a60914a0a8c55086a1f5c302960502e20cac6b18cab076625e467781a322f2378c56a851b0651010e1228da91bbe086465580431bca03bc306819f16b246ac18683e11ac60f344a4419f81de647462a862b087e55c411a96a51ac606ec4c98dd90e6e257c48e81810a920852021cddf01de10ac01e8c550086067c5ac404381de0864655860d1bbe002c8bf91ab061a0f84048920d292e010c6b18dd9146e11d41e6878305024be47fb421981de377c0b8842b007a31540cf8b59297e002a0cfd5a3131d05c66ef8de501de0f5c14a832b18aa0914a0a8171007a1834ab884271ac6086c1f7920119dd05c607783d71bca377c1958c55048a50545ac8bd331f237945e9860507ae377c1958c5501de50545ac93eb1ac605c42198d2d27ee46e456a991119dd05c61eb8de51bbe0cac62a8bd301de50545ac93eb1ac605c42da84130892611444c86eb10620864b5a8ad5033e378c50e851b140d0866077843f04310cae20980ef086a626c312977b16b25a546ec81a51b120c345e9960506550c36186800a86db0fbc9004347886a0f04af988ae85a74f24bf641a39c4e33ba0cfc7d726a100063028625086a104c2b2844b0c1e516cb4d8895112e1bb48c3823f106e08a4a0081a3033e027c0148001102e1ffc3fd811901d60b4c25d886710f21d9c1a387fc86c3461c44a989e86ab36245ac8da917a625cc6ec42e788623622051c1370145091612285ad1bbd0b9673a849d21450b3e28f892b126251b4a6640cd887a0332131c01d0fd508863f781e58e7605feb1e801082bb075477c8f011df63c0c0fe83fb1dd10566306891d043a4ab402f92c0823f59441aa40118f0e00441b8402f805e0df42088360805f103420b836c802300bc19682d10ee20044123811f00a6098c2264011848e0044029811f022a04240ac888f00d1056622e811f022a) (ReplayFast.packedGroup 6 0x1fbc3a788f5003101361da804d01d63c0478182f7096612d434382f1260513361318051040612ee2498fdc896b1c2c259c525268d12c63a8831c848f091c1ddc263027d047e08f83ba848f091c1f340438966010a255c4b1008512a625a80428943128402144a38946010a24fc49f008501f603e8042894f13f402144a58b7a010a24ec50b0085126e24e80428933126c0214497894e010a24ac5b30085124e2d8804289231694021448f892e010a246c4950085122e2498042891312440214487891e010a242c48d008511d6245804288e712240214471890e010a231c48500851176255804288af12a40214447894a010a21dc6cd008506b62e781ac82a748fc0a943a18ba21752147c28f04c1085628b83a08303060410a43cf83aa0f3a184c6110611020eab68082866304a4198405780ae1c0221bc1150211109ebf88436828f163c0a344198fce098220bc6892505102e12997c6849f08ec12743eb83f21a4215cd24d300a0ae21e5c49900850f169e4827883c3078436243b9a10e42343a1908a875716fc02141ad8a4a2aa497d81ad0b2d0e5e1718c971db10cae1958aea87130e245ff8bf8871303a40758c8480f701ec021438396c20e0627f804286bf651c021435b898e40ca1aac75d066e2baa0efcfa721e6077c7464337a55e1c4c95787410e864332038c6bf00e2635a195cadf0e4a2a9a17cc01d0a2e0be2194c08d010e007a192d5c717210c5664d8b8902c2322a0e5c0612d32248c0e543139e92010a186c007001e0262180c6c7008505c60b88fde85f3515c00e94710c6216da176d50d248107a62da83d903d907860f081e925c10b9ea58813685cb473402142d985ce010a165c015001e044a15cc2d900850a0692684e684ff18546dc42758e863f6a0f0ceab03c238ca130c01d0675094e387860b067509169e481f5898640ca077c0ef32150706347928282a74d549a68318824311c402140f5886a6482072c77d2edd034e9b380e4804f1af457340218086063422082ed020e009c06986090a2a03d41f683e90702048401092430f6a1764ad0833700920c0415092ad258e010413c863f0df5012639686d10d81008609080d3004e182428a844101ea0fa43f383ed070218ac1d982ed031a173426b858303821b0c15c86d100924cec0fa8021214641045d0815309fe2c746788ce100f619ca0a9ca4115264e3c54b402181a618ac01386090a2a110407a83ed03821b4436982ed07d21f9c09085cd09ae160c02481f508da00840c6838126760ae41598341052a0c0c0a98fb912fe094c426885904ea41720fad21b0601054e01380d30c12145422080f507da070409085cd05da18ac1f487e709ae160c0249343031a0e0499d82b905664b9414a873b060612440a9835d06c6102437295d903ea09d471e41f590ba22441af81e589d239fa0a9c4412f1e53f2024c3ed0da60ae4159818d25ca0fa41a0844107020a540828107060601240a981e5048a07d4248828083eb3a4c7dc97f320d61a040fa42458cfe12142458fb91cce00cc0fad5c904e907960c692e505ca424a024c3ed052a0fa41ae899906c619a43ca926d0eda10242cf875f0dde1b940c98049099a07947fd827f093a39120f2c1e5090a122c7dc8e671d623abc75a823b0d061aa413a86df0ca507967fe84911c85054e0a981e51d3612448894153a252054c88341e5890a122c75941c188820bb408380d30a2a009c30480f507d2135c1f68381031a070418b831506b60b0c198809500761d3427041c18882034c28a81210b0618ac3ae82350b020e3c7ec86631fad048657c80d281eb18acb2992a481a703d4ac68441004e541406940f5804e110407a83e907723f9cb8483e881eb063419d40d3831a04fc12383e8804f06340e0850f0882070409086090a2a4a947c785d30fce009c3cc8fe70f7e3f92013c5150c1218ac09087e7254a110411a81f9031a541402885d31f1e03d40f2802701a6576402086b90a1209e2013c3410a2a18243158121254a110411a81f503f20634a8280510ba63e3c07a81e505da0a54ba48cc504c20c5c47c82c9097a1d5c37d875f01a60084aec80411fce1c9c0138667047619f436f86a11006095a090c1c105da041408380e3031a1104286860912ba0aa41c087e70cde0b2c090989309fe2bfc5aa83c11696470458d412187b20f1c6be8cd71b0a2eec05d959722e604820f2c1c105da041c0c684412b1a54140f282a883831cec0e0817e84331d5c27041e5a42e26c20e0c1c105da041c0c6844103ca485c91b958d2a0a574404d41e58c12079431581c105da063422092a5046a4ed49d9803b09c21d5c10c41c185da07941228107242e0702122c441048a4f5c118875d0c5a1c3411a847d103a1faa0f2c51503c909165c28637048a4372176c441257e0792154c2a907b60f5c1e28b44855318f415442e78dea5374742849121a50b2eb999734850339d473b84851ce507068438e710922421203fc07f008506fe32f804283635f3c021418da7ee098a08ec3e10361006e3eb873b002210fc1b8842b0c320cec434811d2a1a4f2c0df818d03823e5cb1d828100361b84117876f24a20eac1d883eb26f1006e19d818d0e1a5e4c3ad80430bba274c00d806530bd0a060e08003001e4f2c21f842b0be6132c26389bd04725714035805f24a2))) (q (ReplayFast.packedGroup 6 0x39fc13b84d11cf909de355805d047619f412a86df109a216434f87a504ed135e2668fb304761abca9784d71cc639d473e805d0d5611c433e8e7309a61d4c70d8e7f04aa1b7c42688590d3e09dc3af83790f65135e357848d0942424c3ad92da899b133473b848d2145133624284971ce912e636d84b9009a026c28c84cd26e21abcaa586850d0e4a4c26e881d13a5133625c804d01361b6c28c84cd215e121485d44cd8972013404d86db0422146424987bd099a121423890b9212a5564978803b264602649ce805f0512166cb7d8b30899b013404d8519215a428c9788687079649fc35990932156416c01d8099273a017c144859b1e260c1c59844b98972125c2469195214512e673a8485097100963588025263e11fc26684970942465484a44cd9ce60f2c25cd1951ced00963588fb3052a0af415980251cc612e473983cb00661a0c73b93b91c421d6c36a86570d0a1a1c73e8e81099a4a6c73f44cd84761a9402b86df10b6218c3c0938c89734d0439d84b91cee135c26d8e7d2772388426684ed0d4a015c183872889af12e435892cb1c3639dc7108e5d013e245c266d5591cfd12e69a084d327721d4c3ac8e1b1c4239fc73e82552336015a012c2b3092e1284012905920ba1d6c9a04025852a128424b86b104223ecc11d8025212a4ee43ad8f110daa195c34284cd1db64a6c25c44cd8d621d6c8cf909f0f7a428436a8685213619649dc82b3094a084424984cd09ae274c5b184c70b16196a26bcf11052a0f8c1f091e1213a0c743528057060e1b7c43187811a1913362c8835b300900967d9802504764d0434495590e761d6c3ab90b7216a1a9436f867d27723c5402b885b1202213c47b86f304ae1d7c3eb877906821e5c85c44b980462044407884f10b2095402b90cc896b18a481942f785ee545a259d3550759110e04886da885b113c28e441f800611b220ed2e3202e40841db848720150e46800839120410ffe10181f90a050ede9268081026d0ed62068a0487570c04253916683bb3fd472781dd1f150e2e760914f091244e2116c15703f9064631384910a3e0694090819104590c46188838b21be15cc87b438b8ade18ca1c4c49516a10cbe4219187281a2254c4742f785620acc0df42adabd24de4271427da72649bcaa6921c848701f421d82ac847f0f2c745415f875601fc9f340bf813638fa050c625086a104ca0181fd05c224ac49a815f230e08fc41e959d045650040508243017d08bead387dc83fb09f4a0241f3883e10745d0415da6e65c4c35a822e82571744004411f86022baa026c11f0032080c1b1804d007604ac04b8065023e00640fb820303fa014429c881d0be20ffc197412b823e00640fb820303fa021428d865d05ee182419a94b9249a260c3ab8fdf1fba122c7ec404d8256047c026801903ee080c0fe838903e60b1428d8343249a04b4284815c83e707f41018019023e0e243f381f287134dcc32e8525249a1d6c09641f38256047c026801903ee080c0fe81f307be0e24197851529710e260fe8203009a04ac0f983df003207dc1b7832f80a249343da853883e71e640aec0c118cd047e00c81f7040607f408f86db009a07cc7ef40c18a6a2c12026c04d0db60ed401d804d065e60dc10181f702ba493402680c1065e014429c822323ca0e240ae804d14790e2639a81712b8e352a060c389044603021c4c3b509a200ec1d9983709a60e2c9e4838887170134101815d076a07dc92680510a72134c01d983709a20ecc234838b1fa60e2617d83888717152c1c583df0f690e2e1d9838b0c5e0e221dac3b5009a1b6a1dac15d04064934096415d809a1b6c00c862903ee080c0fe83b30686057401d84d1065e134c9c498371f8e57bc23693c90a5619541c483b50fd10e26cb0927718f631e40ba8a7e82bb088c0608203009a1b6c096923700ca4d9c2b582230766479481b815d0d6e0e22096c3b7025910262048499093e405a204cfff088e3ff21dac70305f50e461e590188713571c93b838915010136026839103ee080c1da924d264a14e2026c391249a00640fb820303fa0ed40268539076e00ec40e85f10f6a0ffe38a83df08da1f9c27a9346876b0e4411183b4877b048480543b7876e122c24f8ffa876f402c2398ffe876b030402843918032080c1b1436f8bda4ea49f8986886c718a440e435d9e023bf42388efa86a72f0c6e643438c521974c7e83a081830064101851728f618a42f880850116182406081f703fa0cbc16283bd05ee2a7c19a80b126ca08549d087570ac604d4055834307be00242168391194a37142498b0686870f9c221835d06c61022197c0190406021404581f703fa0cba10ac65104290cbea3d85f10fd20bc419a82f7af164bdc1f342f1a8f617c4304821513061f7c2b19466848f0c04810421d894a40820f9c43b0602300a096d099214e11c485e40c180320a140fe860d043a0ffc48e8203025a030432e8506825707f410181f70032047e08f92812c7e07f410181f70032047c3158235088233ec940411f8c5608d42019281011604ac51a865d0291013625c8f8880330a8c12383df04c604fc08484cd2a2207dc10181fd076601d421d91e5009a591c44a889b230e207c432811f055a092c00c83b703e60d4c8db8381065e049c38b94068033092c21a965106865814126835706de) (q (ReplayFast.packedGroup 6 0x202c12e98da8173012c0588055161a02d459b810516aa037c5288013087e0dc45088aff01c602ec47896f10c060f341eb828716ce2d0c58c82ab030a61e205acb55009601545868013087e0dc45088aff0822628444d891116c21f9c0768b6c8097037c1c18a508027004c5b68055161a0084064401381be29440588055161a03245b0850516aa041c0828b4d0862038c1b8862b00262bfc8bf86ff0a9e2c9c5b78b432d0609a43c296f125662d9a009c0df14a202c402a8b0d01922d842828b55020e04141818b4d0862038c4b5841101ce2dbc608860522ea112c593945b016602e405a8895112e226c3768837103e46cc092804b00262d0c193815109a9039e5aa8411169a10c407383c10889039e06f8a51016203245b0850501c6226c40f8123016602ec1578b268193032407340ed8602459a073cb6d315a1be2064cb4d166e02c406f8a5100aa2c345aa83710a2a03245b780e715fe45fc120936d16c22f2c59383810782184c44b892d2b122d9c2e6855501022aec3da84f481cf2d345aa83c116aa037c52880c916de104c1b88515169a10c405880e312821114593889711362d843888837103e0e04a008125016601f458c96732b6103263f383708163053c1b88055161a18ac5aa80c9164e45fc57f8411329208dc59b843f24fa225c49680e716da14543f38b6f14ce556c05840e780aa2c341b89949166e037c528873b01ce2d82064c37101f61f9c5b78b5501be2944207837100aa2c34315860932924a0411b92c1166e10fc93e8b4d112e25044968aff2ab6644c46f80c916ce2d840e195a101da2aec3da83e91e5103ee06f8a5100aa2c341b88b6d16c2652459b80e7b15a144a06fc0ff01f60154586818d166e037c59382cd16aa103c1b885170c120ecc0a780e710e221cc435889b0fd2482c1e68b4d16865444147842506660ba415695a8829f0dc402a8b0d0c562d5411b843f07822d3207fc0fb16da0c0407f40e781f62db406f8b2716aa0154586818d166e10cc07340ff80aa2c341b880fb0fd22d5406f8b27081e063459b927d112a21bc07f8899100e226c4888b6d0a2e182495285a10faa1f4c3bb8abb25c62d9c3c18b4308161bacc56874481ff03ec5b680df164e2d5402a8b0d031a2cdc21983710c5610fc11b80e781ce2d8207dc0fb06e2015458687e716de063459b8b5501be2c9c20784330a2e1824952862b01660354068899715fe2d3430283c1045e49f4a3198730dd6225c3bb8b67106e060c10b814b0acd03ee1b88055161a145c09a813901f603fc1b88055161a2d541eb83c116322d34046895081ff015458683710fce2dbc28b813501f6053c5a194c715fe181407f80e30272063459b80df164e0b345aa840f086649f42809873112a1bac5b3886f09c211ac1878fd501321c6c15e875c829f0dc402a8b0d0fce2dbc0c68b3716aa10cc1e6933d23ae18145b3824915fd037e02a8b0d06e2145c30492a516aa0be406b813502722d8407f80fb26a22db4260872f0e224bd401d93f502f2034c7d2809912a255745b48abb0f6a5a0c09090e480ab2d541b88223086a015459380df05f2510c06b8b6f15fe053c5b687112c0a2d0c19793a726ed053e02a8b2701be0be49a840df96aa294406f8aff3166627a06fc14f16de037c5b6822300aa2c9c50586650af5053e5aa8a51082662cc55040df80aa2c9c5aa843506e21c443f38b6f01be2cdc16a88c715fe58145a184212302096cc4a89dc81bf2d541b887e716de104c28a8a51086a0464af28b6901634b8c5b3405596aa162c05880df15fe2d843138b550afa2dbc30283710a2e103c21a896b2d5e187c550838d230e225c114822b106e015409e955b0e3223ea06fcb1905c60dc430494c704365d045a140b18afa2dbc5aa843501622db406f81c716cd037e5b08b550afa2dbc0588b6d1c4e2bfc1b8809314a2145c06a94c7252e2d0c0b780df0ec62cda058c0b1166e053c5aa40b18b062d5411181a316d202c45a681cd15761ed40d28a2f07823ea457f95a107d1068e1b8851525c502c62c18b5503462bfc058858b94a2024c5b040b181620926a5d8ad10491068e2be8b6f16aa10d4b579605230e2d0c1ee81a28b0715f45b78b6716aa160621a95e48afb0dc42be87e716d915f61b8857d16c2145c2538fda850f2d541d983cd07ae0f045a18b19050e2d322becb6116aa024c528457b8e76043c39a98ad1e0d15be4d482d50e2e10a4af086fc8adb0ff4993456989d213ac79345498a9215a42b885731e5d15a6aab8eec8a970d247ba45499e623cfc2b78ef28a8b02940868021021514fe7f58fed0912390229ac49f1c8506c636d81b08a1739142388e428a0f013401a96268a0747cc7fb87c5204d13fe8fe846c8017002c02844fd9d3a118c75444f5a22a44ac23a8eb489e740642518ffc89cf3a9c2318eb289c7575490343c5858e0b249aa83c489bb147c6b744d788c63bea25cc38102424022136c0cd0a7e09b4abc44b3875e12ca232c3e3009909663038525286209642fb42778f52367212ac12d008a19e211dc23b092e0f2c739423b9cee128484a40259f6608ec01284b9052a0af415984cd09ae09dc24684a1215e416c84986a909a61d4c76e90ab09a242a4820867d04aa1b7c93a884d0f4a1fd213bc4cd094a398c73a8e8308ca39cc26987531c36) (ReplayFast.packedGroup 6 0x46bc23a405780ae3ac4876829d094245548d79144889741ac88880571e55016e42d884f04ae112c42d884f04ae135487790671d1243b47908fa309421b7c183805b21ce46bc87844d58696407a138c68b033e3ee401286890d0e0a5426a885b109e09c484a44d5804a067c344829500bb421c84a905d214611c402e88e3102a42c494f8f9b06f242ec2c495d488eb1efc83b444bb04e43521dfc3bf212909c60199087278242e20eec1dd08961b4c32a827108fe1a243428687027e193415a813f125e111419584c088971b4c28b844e84e30774138813f0da6113a138c64d09ca48dc344844a83bb077436981150a3a1a2432a864d04e20ad423f8fcf1f9611c47e442718c9a09c47e78e3d09423f22138c64d246e112a0eec6d303ba1a1434481150a3a182405282710d0e11d402f8445021911d634481150a3a193432a92cb0897112c724957b08ea402a225c50b094212347fd41dd8da6045428e864d0d1219540ee844b1df6387c2508f00889711fc1ae41dd8da61a1c34281150a3a112c0ee82710889077636981150a3a1934012868b0d121a1c32a8671052a4adc52a81dd00ae216c42784d51f6611dc1e6825700665322272c0250da619545e744d588fe30620eec4c108fe4f0c10581dc898342ac84e8471218107760ee8ace814b02b405284e4895b07e497693b488ef420c84284712111112e96089550fd1111649787e912aa0ff48f6442d80ba11da210c42122163a4c24690fe8843108425084752241108674f84711d5500960cf8fdb08421a2c0128fdc88431b4c326842c88130acc497831c87ab0e8ca0843c38caa4b721dfce4708ea40221c8c3e30011067e0cf86891fad0dee72184891ff50d5e24d8e4c833f118c24d83cb0d0a1a2427c86d3033e0d5c575838109c21a2c343865507220dec7d94391893611fc71f437ba15a39d485282bd056a00d49da908520b63e641a5837b1af2362cbe2987e86af1a2427c865525ba0c2e7eb84631fb107668018463201d067e36981d9033d085e39f8390833f129c24e819f027e00741ab419f894e127427c86890d0a1a1c32a82172526294c93784e1097e2b748f5840b10f60384bd2819f155e00d49208ad70f06097210bc2170da61fa427c86890d0a1a1c369865512aa0ff420091fd25ba0c2c1c68091057a129c1c8869b0e7e0f64846438d871a1cfc84e849b1cfd0c2e27c831b2b5a63dc159830b071a09743b0873f0f7e423a1c8d09d08c642aa1c6c38d08c6122474c438da20a126c752431f816a19340964101a97e4d44080430f9fba3f6c2428fd8820337140808e0c83a310041fe9697063e4d8c7304101841e0404635818d058a54c470781d11bfe180499e94c71ae9040683f81011aea5cdc0808d7501c618349f48d03081e225444b9187125a56cc2ef82c523be383a080c60d27d2340c18781011a8a285c6f741d18fce2fc4bb195a103a20e347078d7520fe038c1e695270e3222542ef95b4871b146c0418c6a8707189c932437789da13a477e437586ea0fba197c1a5065e390c24c8e4a865f115c197436f9c823fb424d8fe886db3aec8a28457093612248ad911b268244ba197d001093613ca187c60d02d90c0e1ec82ffacfa5f6214dcc9b193a2e244538c8a850f06c414341fda59e1e6414d8c9d062a07f464d42f3a46e0bbea08936f148647e2174cf911c6e0a647ca425d84ba44a4759847522250b368a5849b1d7d0abe24c84a31d5d0ab66728ce319ae302c63c888919850aae9488022816f37046258daf1b06348c05b8d78851f0a3475c8e99093e3afa146c28d2232117488e428d894612848ac4287ac5637f2057c0af0bed09deb6283732f061b62134cfb92fe600cc749425d84ba441c2448e9a84bb126c273405980b232e212dce550c41057e1ea815e84a709dc706423b8c5651ec21f8a1d282a08d42ec81bb095908de11b8b8907862eea11bc3d5077e2e1a117c48f1c8d086e0908db2842f129c6d941b1882215020d2c4f31c8d068e72585351c9106561ee82bb06e50616257811282df08ec84b90b1093639e2098c1310ba206e41ef836f041505463258409072104962f585ed024904c612987ea816b02d40989001029f118c80641318932121c7fd402d9fe23fa40168ece824b4a9c2ca412385024212083c49308761f52082c30109261f4a07fcb1324f503ee0a586ca81db048424a827281cf05a407381ab0f3a2a7c09c40e787be0ccc10287e501220ff417940dd80f607b2064c053051a04fc2878175013902e6196813f0a3a04c47f640b5a0123ff423990188163026c0d840558986156a025c0130162037c5288055161a2d541b8804b16de02d459380b901922d0cab883dd15fe1814b0b917b32221ddc3be8b37050e2d9c1bb82ee819302d4593804b16de01545868013087e0dc43158b55079a46dc3bf844d15fe225c49682352d4a556c93c89c903762d9c3758b6d12be145451040b996aa2c641eb80b5164e012c5b7801301be294402a8b0d06e21824b238897106e565c57f957104360db45a140b580962dbc00980df14a22d548bf8aff236e2d0c08b8b1907ae591c44b889b106e24b443291b32346052c3bb863b0496090a025c0b100aa2c3405a8b37020a012c5aa80df14a2004c1b880e30c5602e45938dd323720b5438b8429032a2d0c06e83cd05fe))))) (q (q (q (ReplayFast.packedGroup 6 0x125c85e40118022042400c8077027e14743ad8e3f1fbe11747ee4077821201da00cc109024603340dc81231856042400880190eea166c3d780b90a4a50c42f585630abe043409fc519089d043626881230a3a11a43aa81db05be4ef40bd8407080a608a05cc123017204260088019037218a42e8864b028204fc0918c2b2aa250c4c348037021a17d40848634827f0504008864b0ba200640dc820b0cda081c1ef9195021204fcbb0814524821ebc8f341458ba2081c314986903ae17d4baa8634827f004431480190a4a2824261845a82631b6c1f0802500d1004600881258ba201de2e78076819b173c05cc2630171028e36c937116e501a60838b730da9004603481b90146166c00881bf0f5e006429294310bd6157c344866d0db101a60dc80a30b3600440df810704160494a5c8068803b125c24283cb1d2100460dc83430022024409f802f0246028c0dc859b00321dd400e80cd021e089c78a8f13090a3c5a066c0cd04f61d441a282c10d2e04b200ec019065a041c24e9146802304c4017812300321fac3f7801d04c204fc2878011021247947ad8611207252bcbc897a4826306e41a140a38372028c615812387c20132051c1b9246e028c40c83a100320e943f540a38f5e490409192cb0145048e0dc818729724b8c10381312ec1041e36d8025240d006600c86290246041ca4e85150fd1041e00c85d103721e641b4967124e2041a091c14500320a142e886290372182c3ef87e10c9e054c0ad819702460604a86847f30d1065e01d85fa830314b40a280190ba2048cb268035031e55441f0850682b700642e881b9040e19b41b4919524e25d84a86924103ad054e00c86290c1606e42928ec90f121e3c3d781db097a17da0a2c0190283174433d4123803217440dc810706d1006613181b90246173c2878fd50032081c2ae811c824700443f740b98a1e004405c401987c2006208ecfdd1c7e12847eb410d837217441ef8c2b0b361eb43b4810d0fd21b5c205410d8ba20d8a083c1b90ba218a43b4881d07be30ac8cf812c820710d4bcd40f1ada24cca06dc13f1582635444d89110fce2bac06d986315be0eac55340db953204fc14280db0c16174431484f90c9d036e09f8a7d0fce2bac56083c1128e635444c88071136244444b91c7112a2214314840f01b62ae4c87832715ca06b41808adf0f421d24313871d119e1f3c39080ff033a06843bd878101e2093c7e8835081b704fc53e8ac10862635444b88370ba2296457286032f92052c56f8627050e064c1048465040d030e3da80271fcd02c6071974c813b065c108975280a70b54b088318805f014c01781d5087e5444028809d042208c42ed83bc80a700bc287813f0fde01dc025805301b6030c19d844d112e226c43281030162047415181dd0485040e0178053027e01dc06d850f089a030c19d8251236e0b440d480510fde184444c88072f221ddc04e8103020e0a8a081c3e10242048a06dd5a1086d00bea88818d0de2007403b88ad0186172c196802f0a1a014c16884110892225c28c887481630b7412840778fde01a6b1e8069022a0042034c13f058a0b42017c3f70205004619d801104a1006e29d84a88023014c017837107a20044017833b0192056c00d818b2a2201442d4807680370324034802f00360b42034c3d1005e264c1b84011835e1cec008806907a21804a8940698e7600443eb833b072a00be1108053067604fc21b802f0a1e01a2017c33b027e10dc06180c9023a00bc12883d1054647d49ac83c910720fd44409448805f032408e833b027e10dc061837d07e647d441c883f110224dc06183f306760df40b0802f0a1e0b5c1ac88050496099447a8384814f45dc012930a810756942a440218042020ca63833a81070084041917f04bd020e01080830fde006c3f540839396029a010c0830042029695c81088043008401e83ed098d008604182690c56185c1fe840125825a9411a80a501b6257c23a89972e4206f40a284cb02a609e401086da814b18ac1fe8235084610ac960917f0c2e4a5c0a0818104e21454058800525a202b4052844b206614c4a99829c816318ac04183fd046a108c94b8141030209c428a96a508024b04086862b2d4a1d1c058427188464a5c1fe862b046a05040c0842b25821004041826922fe185c138951107ca0aa41b740838a2e0354bbe8083139652ec09c83fd25a200dc22c44c785523f5223ac60d0c56036c4af84c7132e05040de98e913d1112e9ef83fd0c561834c89891d08b215448d4429d846204b20c0d1490a9a0602138c4e109be12f4c7a960116ee09e2134c26900c228549cf891c84d318ac940823500be0ff4b1b425f8b960cb40ee89f51f65077612f853d0545067e304936480bb1b6c01286d480b713645f1405780ae016c89a84632295016e24c84732249015e88e9105090e443a019d0d521ce12847444025833e1a240ee8025056a48dc1df40258d16067c0ee8fb9004a1a2434286870da6195414a805b21d6443c8a9907300664f04426885900ba11fc9658f3523fa015a02ec025033e0774342805b21d61a1c8a9868b1f720a54344910f00664f04426885900b9016e36991fd0d16067c0ee8fb9004a1a2434386550ce20a54138847f25964f0c134805b08960a7402b8f211e6e4ebc777429da0ce41d473384a120e2) (q (ReplayFast.packedGroup 6 0x12647f444a1a03e12648154485876e09e223fd2970aa2274223bc3b7016911ce8518473212911d6895915108e64452232c363046a01ac040844126c24f1a225c30122b5108685e84211cf1110e97692728347093c0d143f78926457a128c251213242f42508e7a825b11fc09641a38346110c22e84a307ed110e81084a120011086247900a880b1d5c903438586a20c64821401d8842007421083851d2a118c75042e7a41e0b9a106c6a7082e011410643858842122424d910082cf03f4237812504d205442928ff908ea059c1de415182a203f42378125070a54b40838fe708ee1f147ee4385824a054407e846f0259059e1a894e50b1e08520a8c125007611b48ce8417002203f423791bf316e059a07ec151011e03f4192846d0caa11fc7ec432586b214942618404852f41e48ad83071e7109564df8aea81fb03f412a93f1024a0a5c23f925523ce1194a864297824a0d44292922b03e24f3212ac0fd024a04b207ec0fd0eb6054401286d50d62041c09282bd214a3f9c3e28fea82a3049414b8255064a0d441688011070a4d140a843fb9ec6152a1c2c44906a2165499f812c852f0c94092806100ca0044131812c84ab0c94026812503aa110c01b820904aa0a5c7b08f5f1eca4d1424f8f66852f15ac14b86c3070a164c1fd90d70f82436a1fdc3fb1fdd0a5e8ca8ff084ab04940268443006e082412a8593268a495212ac0391f6e00dc7a58125064a004412a98f71ff61a0c7e5900b052e14dc90a93b084ab0134092825488870d440928265012d0e1686990df21c20fec7b0432586a2049413283251f8e4e22192c32506a2049413282f1009a3faa192c41706a2049413282f1201a1f3420b8351024a0994178803b225a46743e4913085e300ec9c540e181c202a422c42638b361abc1a889aa84c31a24225423f8c4e040c5664227894e0e04575421584d247c20cfc35100ba041cac8416b886225ea019c03302d6126c11f416b9d0a125c86b415d893a0e04657411180ba041c52e40fd84d20e12073c11101ce0b7407e808504ca0d44921816b02ba1c6c09684db0eba0cdc6e540e782d6057438d8091009a03f42ab808504ca0d4492185f10116002418f984b01ce035c06283352bfa05a4bc59247272e1e743c594a081cf057438d8091009a03f42ab831d04ca0d4400482dd010a035c06280e7033d05ae0ae871b0122013407e855704ca022c042816b0d4e3f04c7b819f863a0d44192417b84c605ea0b5c2dd010a09941a8924302d605ee7ff900b08c6405a0b5c26506a20b74042924304c50576132835105ba05740489177010a490c113902482bb0b74042826506a2490c1308091009a03f42ab82dd010a09941a8815d06220be439a91fd124e4f6c0b5843d1cc229920b5c39b054a188a0aec7e904ca0d440ae808b010a490c18f846d0e2a0244026919d02cd057607e816b018a1cac0428265012201342f8817b02ba49520b5c2dd010a09941a892430e9a03f42f98091009a4bfc4849363018a2a7c0b5845930960a9417886211e4a457c243913281fb0b74132821505ba04d40cf80fd010a09941a8924301221cd4221826131e2124c85e830127c909861308485228a122c8934485888e121c8974261a2b644dc242914c833f0b74132819f042b08543ab946e842b0b74132808506a2490c045826104290bc63da8f25088e121489d419f810a022c10a817b05e21fa2017c19f005d08ee11d802e820304040174445888a00ba18fc31f005d05460a8802e82bb0574017412b825600ba23ad81f005d09f613e802e88e312d4017425984b200ba038c071005d072e0e5802e86870d0c01742f185e200ba22dd21d005d1166937802e842b08540174187830e00ba0acc159005d113eab8802e889718e401744498cba00ba21bc5e7005d108e2dd802e85070a0c0174241848200ba20ec6ff005d101632d802e87ef55ec01743f3903a00ba1f5c997005d00f601e802e87cb254401743d192ce00ba088c111005d0f2e1f5802e87933b2c01743bd942600ba1ddca11005d0e96c23802e8743464c0174395aa8200ba1c2d4b9005d0df695f802e86e350540174363a50200ba1acd2e3005d0d46314802e868b190c017433b8c8200ba196c5cd005d0c9e2e9802e8633181c01743118fce00ba16fc62b005d0b7628b802e85af145401742d18c9e00ba151c64b005d0a76324802e850f191c01742858c8a00ba13ac60d005d09c6305802e84d318240174265a8f600ba131c263201211c47fe4263890a0f2c7fd4227844e4072130c02f083a0984804844720190986242848b2031097e3138dee84a3094484b84a31cf1094622e8534849f1934017424b9fc209d47ef4243a69a4d5418e4227890a4042110c6b1246e4b2c18e405b805e18a428b813901a204dc39d82790c72136c26586550cae0cdc399805a83bb373ca3341afb0d600ba0cec19d035e3ad424c8ec2835f128c24d915083431954236419da23e3a7422b91148303121c2478eb482ff305caca8c7682b700bc23e8eca82a72ae45198acc828b01440e687b50621050635892dc827f133473c84892149049e73b90b108ba1334c0290b2822b032405a410d8d4e032601d85a2805f0eec08a80c90fde1cec017817e8213117485340cd80f6127409340b980f6012a03bc45d088e39da00cce7b2166) (ReplayFast.packedGroup 6 0x188409d40d78f6a0b7413c819d26aa5f7c31040cf85ba0f12051c067064e028c067809105924f2409540cf8146019c193812505ba033c0a780d682570494095414f85ba0324236412b85ba1212067c0a3029e019c09282dd019e04e409b8715090a0b74347879d28f21d72067c6570caa028c0a7806705ba04940b9812b0d1e1d7439c8715019d04ae16e80b48147019c0a78031064e049416e810d02c207fc0fc809101461a1cb62831102d204ac4529325161105a6967909e82c30b7409280b785ce0c9c08680b6829f019c16e814f0db604c40128091036a06ac3a58139026e00fc5f7414f80ce0c9c16e814f279203248ce946700ae04e409b805b01660354062879d03020814be2978902d1015e19382dd0192519c8ce93c9024a07fc2ce94bb06e6002402b8d791b5e2f2413f8dc102c204847b6414f80ce049416e80d781ae07e425980b481af049416e8139026e09e49aa806b24521aec3ce83ac816f00c41bd4067864e019c9e480b680cf0b741018139040252ec0fd812501ae136c0a7848505ba04e426d82e70db604c4271839100cd053e06b82dd040604e426d875705ba080c092848481af0b74101813901a2035c10094bb016604dc1938125016e1a9c236805b02c600240a783e103021d7418891cf14ea07f46e64181824a0024193828304fd053e16e83e72baa0b0c14993550eba094c0a7416385ba080c09c80d1064e11b432a86a7026e04941f183df2baa578c19d825b029f0b7409dc181219502de10182dd006204941db837a80cf170c132403185ba11840188459096e138406880c514a64e94482812509fa126c2318e4501660c9c092808503fe07e40488129153e0d8c0a4978b25ee100c203805704ce00242fc8fb3053602dc156894d049a0b1420d8d571ab235741708c2880630b7409283b705ba053c09c849b08c611840ea81d904ba078c714803108ce14ec454882700ce07ec718813d02c60d041a782f51cb1019e71482dd026e04e40ea82051d0e019c688813b0669078e16e814f08c2076412e849b08c60804743846105ba09e434284050f7e09920ecc14f08c20b7413c813901ae0c9c346414f824a024427e81d90db612640a741d983fe52ec09284fd011602440fc82030932118c38687090e2252948068327024a028c284937104ee00242f785c3227d06261bd8463093639d202dc0230e860b7419b8e7b0912429c02d936e80af015c16e8189066e04dc9eb81d904f1016e16e805a83b30b740c483370e76032427f405b826e4f5c02d418980ae1cec16e892f00ba1ac4086838c80af1cec16e818903c6076402b952d020e0174875902d2a1a636202bc2dd00ad07660f1818905ba076402bc05726d20cda0ecc1e303121cec02e86b103b1078e16e81e283130b740c481e3882e0cdc01d846d0e7647f20c4c73b05ba0624497805d0d62085c7ed418983c604940c4808705ba0cdc12b874326ce11ca12bc2dd066e078c0928189010e095c84c846326ce429a12bc2dd2031062639d82dd0db606220f1c73b05ba176404280910db60cdc8e280b483130fbc3cf83b881cb4b3c0f1843501ca35ec1da8e068047008c0c48e4d0912406a011c023201d091617d90411531060e02086a703064c820fac345021a5b0409c41899c9a008c127900f091a408a011c02308c20624147824f0312008c15782cc8313008c02783572035013e358802b85ae0172011c023218a400cc02921700060c9435340238d86008c74c802b027e3ae42238eaf009e3b149388e2b04d2130c0d39237205a39b40c4856b06a209142fb903b0b1a13c471c41a784d2130c1ea418980a2290c2b88e38809f00ac3e38eb88057013c19693c91cbe19dc2c38e390b0a40b42bf83510d864c8470e9237005639b481d818910b6213c12b83410f763b1498482ec809f0cec2a9841f1d89008e146802308ae0a1c80d4023851a008c22e8457228604fc03d82d7023d008e22b845d0d86013c8a1802326aa0d9c9aa907b148650440408faf205a134c79d818905563b9a011c45d08ae013c8a18351048a413c15381f5246e41ec2698ee706a215ac13484c30bee0e8c2c6902d1f5e0e1c0c4885f10c220ac409930500463de479d804503430684965404f88ae0a1c1ca84e50ad60cb42c28587279240b47d68fb92fe648dc0278677054e41cc1c3818910b6217c427882b04ae4c140d383411ee604ecc8044e5850e0cec2a99153083f46bcc20433ba4860cec23d4395824a0c9c1ca92430677195420f4287850e0cec26184e50bee15fc921847b001e5e32146c4570d860a34127910e89fb0b741db44f59ee2121c7bb44dfa6424cb20c0c1811d52115c8954421888e125c761426589fa126c2449108827f04fc26f8420827f1084132924d201604fc16e9021090e405a279c9c110320fa2273c4112d2904fe2108265241e0b741874127827e049a19ec33d039a1ed40a492712e151336294932088430b741348421099a04fc16e9016899b0b74266426586a2099226fc0e709bd108616e82d106a20eda084c1090841139618c833b208d137e108804a80a748dc029448ba00a3fec2778efa8213122c2468108891739d42458e7a89b31ac402e4283850637044538d7889ab40a480d8487201d0e361c683be898f14a42ec44b5887e06ec51c44a18942401a254cfed1fe2))) (q (ReplayFast.packedGroup 6 0x4ee2ec813e825b177c514411b8012012a085c4ed1e3d038627484ef1e41031e06387231eb901be038922900de0ec2068ce3502363bc2047d77b15c9002616b80088117396c0d2845d05d1013624b8421088e15c471b400981a20024047808b009a04b40df404d809a0af4189408b811649340459355001204fc0478081248611ec9b782891cba55fa068c10b01a2022c14040d180120c4c068808b00120ae4070410b8012022c08582b901c2042e085800901a20c4a096c7570791042e004808b28224c7c92a40e1801205ea068c009086e023c1068757249d023e004808e81432cbc20c8508811f0c3c045813f0016023c09f97a52485023e045936f300a1a72045c351024a0fca044c12514e502160968250803f05cc1004009803e002418880a0806b07f47f340318f6a1ad43d88773074d007e16b8125249a00c497a820303fe0c9c9e48373007607040048311068a0a740fc803506e2613c1b1972100be02249b2801e806b0494028800b064e094a018c009010a0494101805103f202d43ab84e1006a4c1c1d680308113017c2a24085824a0c9c1d78715250602d419381250e2a4a0c3da837103f2080c0058757264a1abc136810f09c2023c04483cb149e0382018c2171fcd00260688203012207fc01882dd064e04942d0826902ca52ec188808527423ee40458799001229d42f781d91b9a355c6ac8d55129a180c16794048117022c0ff81f904060b741938373233a116c2fa84bf2f162a7a042c1ff2976049427e808b012202140fc820300620b741938129018a0cd408595fd2f160ffc2fa852f07fa09f40e8828b2d560dcc13b82a50f6a2ce43108474821700c416e8327024a1e642f790b881a30c4416e8125076e0b7409c80d1064e04940b4810d08da1c5409d82dd024a0edc0188327049a042c12e91291d660434247838a82170c9c16e8125076e04e406a80310f7e17bc0c393c9021a058c085418785ba0efa050c24d05ae061c193812504b6095c7f387b506e202840928fe70f6a0dc4117814c814305342d08a7d15da2b7c5668ae514d2189409085230141095e12d8125029a085c1b88257045e14fc56f87bf0242404a12dc125072a60141974257824a05340c38327042e0dc41ef8253845e5a02126c125064e0c44bc1847b05ae093409c8b3902d1093616b8311024a01441939783261e11ec3cc92b90eee16841348fe7042e0dc41178aed14d22b7c572860523460484167900916720622117c327097236cc6fc8c5f0b0237aa10bc0c309722f82102c2531fcd061e0c3800a82e705cc244845720190806804822f203107f6c548f7e83f70ad4c71831c83cf0b7cc5541d987f660920e9c43f096a08d2022c041008a4a5a0cdcfe7039e15cc7f59009201a0dfc11384571c8a00ec04a8063075a066c5a341cf9f063e242438f84836b079c24e8a3a834b38d4717849f1c6d06061968250823f12f425f81db08f2007a08ac9b517e9042e08a810b21ba115c870410b891e1224874406d82160764240806d0b0e0602085c06d024a0694036812503fa047c025406d83fa0a741a2806d02b606d40fd83710172076424093c9005e042c02084cb08da19649a5410b9cba4b5c545402fae96495c0859467005d056e05c85d880db01b42c3812503b2120449e812b855214fa036c0b90bb208140ec848101724f240fd806d28ce11b40ad8655040204aa036c0b903b24f240fd826900da08140fe8481000613241ca812b053e0e6caec835482571ed4095406d840a076405c806d039e640a036c1d903f6188c24080b927920a7c03682910cc2195422f846d0bee0b7c0e9420583b202e40f14201964a0a7a0fec1d9090202e409c81e3808211b432c845f068a4c820ecc47d016906ae05c98ff07d9033e1999355244a5aaa05cc0cf064e067405c41a580fe012a05cc327019e026c05c8e4303561b6c7258499049e06920d5c327019e026c05c8e43065a0b5c72381890932601472540b9864e033c1968547068a014405c831108d608540d5804b01860f945668aed323a29f20d5c327019e0d14127809b2d8257620cec04b02bb01fc08fc07b151502e60678327033a057405c811e82bb067436d824f035601f40ae90188357067406786db049e0c9c80c8227150e01fc526419d819e1b6c193809b1c960d14067824f064e026c08f832d1c8e5b042438e5d010239120c0ce4702e7392c2438e44822b3a2474384871d19033e1a282dd022a04d4b6080cf02c30b741858fda822b0b74067832702c21b6c0b9811500cd05ce1a282dd02525b0413c416182c20b74067832702e604a402f8067144203243ab80b482e70b741a281392d82033c0b4c2dd01ad058606782dd068a0c9c003830d00ce133406bc189077d033e16e80b7865a0eda051c2dd026e04d4032954880cf0b745ba405b86320b7491384bf049101667f484631fd500c616e8125064e00c403380a300b2043402d8091181a3f9c2e1862107ae420a02dc2dd024a02dc02cc0a300ce0c9c0928059010a07fc048808b00b64f248ce859d250652ec1b986552baa002414882a529760b7418a85c309ea3dea02dc12505ba11da02cc2dd024a121409283270062019c05180d7019e0b7409b80c928ce053c02d86552bc6345c02c8ca081af033c16e81370f6a035c06494670eba4f5c1498d170257) (q (ReplayFast.packedGroup 6 0x1dc02841338092047c237816882472054458842c823f002409d813f068a5b0402487f680ff2c845d08ce5181e0f6431380fe80b70c5ca9f4049801204ec09f80b9068a0b5c03f85470aa6155402482bd057608542b383730e5e0e3c12480590242016c091811f1f65048e5908ba12e5a339208fc373072e0d241a58ee31eb1016e16b80091ab2333c98c83968093047c004813b027e02e403f85550aa6151c046834505ae0c4402d856700b204d40908049007e1ed46e28d9717e2383c7f387bb0f8618144ab411f823e0b5c80c411f890e3f7a03fc46f05ae0284094807e814311bc16b831f0ea2016424584633169012623782d70252012403fc219016901de090805880930b5c02c81210092121c7ed4049801204ec09f80b906320d1416b85470bee02b419485550aa604a4043846f08d20e3c25e80590226012403b8fdf0e3613a40ca82bd05765c344bf8fed26323392024c0090f6a0cf402481da80ef01dc7ef8751032a0aec7aa970d32c2333c15e834d1fe901de8178751205500aea9384350449008e3bb83a0801f01fc011826905ae0b4414a800f005601dc011813f00b20d440288121033a391203fd3b70056012c03b802300fe10ec1088eb68047093c011403f85be074a011c02300ee003c00f4023852a45dc14a93b7007e4c7435786b301721a9c00293432f6601341a880a100b20b5c01180770056003c7d897e107da0fbc1ba83812f1e413440c831b08be071442a838f02663c2c2758244807f4edc16b8077001e035a011c2950db600fc03b8757004500fe3758077001e0a5436d868b01720b5c02c804d27924dc436c835109c2116452986ad007e4e6c25f859f038605948f181893169022e03c804a80ef0a540158077009a047a03bc2950056022c03b800f02c2026a045c12300560a5405c808b001e02d49e481390076025a09cc06324ed048e1a882950056022c0ec411f827e026a07ec03b061a04fc04b80670a2247fc05c930901aa15b45d493c906e902660f990491b99022e16e809a80ef105c04d80b9027d00ae00482950db600aa023c31d087a0c6c20382db23c62082015c00f03c600d4084400fa46e00ac14a800f0f1a00e60328039012d003e015800f246e11bc14a804700ee022c2bf847d052a00d41a89237054a0fb41f79511042a028c965806b0309022e0458e5480ef003c015804708de0a5409f8077011703f404d4077801e00ac1284047a46e0a5492694111486013409f804700a1013601a815a808f022c72d81230ae2127c22e8e9c80570a5435886d90d1600ac0078141242e1ac496593c3268a601491b829502de5f84785803501721b6497891af09b2195c831805906220e04276928d1e163ec414a83ed2d46301439c866500fe39fa007c295263e0a5404c8269001e0b74048813f00ee132c09c400f852a026400784d104064f2405c8018801f0a5404c9237001e047c1aa807d1cee395491b82950132345c02393c920620d9405c83a103fe5044521804d00a1047e08f8295013248dc68b82d709a6080c9e4804704d640c41b28b8d017205e49a383a10be2020452180511e1e08e412a873d092a081c3324203852a026491b8e54823f48dc14a8099023d003e91b82950132003c08fc6971ca9003e9b38003001e4dbc1a8846d023e40ca03bc29501724f1c2ec401980ee00620ffc0772179026603281fe812f0264048809683ff0bc401d80910131037610880dc83f35b44998407780ee39e422b90b083ef627c8ec904483e307dc02b41e3812200240f1816700a1078e01a84ba824b07c402b4091827e00d60048327012200d409282dd0272078c1004125806a0244092824f08fa007a092c00909b224bc0488327049e07e435397b3000604941b8802f1cba2b7c11398b4824b0024127812509b2014410b8009020e3f9a0fcc0090122080201ac009064e02440fc86db004a07fc08384d9006907fe16e814f040107e612781ff012307e404841239cb60ba42b88ec321020a6482a405780ae11bc07e924c80af024402b800904060a14151816700a208b429c831f041a082409187b4845b015c004816700a202440838538841b130c2fb80552945080e04883430406002408381fc8407015c048834301cf14e402840918012015c092924d049e024405a8107006b049401a4091824a493402b824f04060c9c20b928325ea073c926841700a2024438a8fe6812315ccc26405780120b740738091024a080c36d83b700ae0c7a01ac03500a1080606b84d9065d07fe12d801e83fb493418941d984d20b420ebc30107ed054600481508397166c0eb91bf2619045e2b5985682030404028405b80b604fa02cc3111bf2072c188800903b2072c6f79857062236cc0e58009009607f416b82df074a02e41ec843f06fa5a941188235037607fc5ef93eb1ada0f7408b8fed0a7e0164198846b03ba28820ffc2df087e5a941be82d7074a0024456847f006e0fac02280d683fb37bc2098deb0b5605ac1168d8d089e2f7a0e5cdb305ae00241ac81fd009637ac1ec816b039654446c641fd862237e20eccdef1b662d846fc991d18bd074621a8c5e839737ac22a8c5e82b308447f7403782b200dcc75982906c5070616f9829012a08cc00781ca834b14ac29385d8830f0d44ac641818a5a131a0b9c32d0709058e292819f0301) (ReplayFast.packedGroup 6 0x3a2a05bc01519f65c8412c81a0815b005416b8009013606fc028849502ba3aac02c936f01023aec2768e2280db028403680a985be0fca051c2d70ea24c7c070406d802a0c44004809b00420b5c05c804d0b0e01b4a8881bd07da0aa416c86f7252a4f2413b40a1802a1fe204fc015013502666038cc1323a329204bc01514f9024600a810e811b0a5c2e384a30b89005e91b83fd0802005c2b64087840e5d540c7407f802a4b9a032c0150a4a0cb40ea807b04220c040b9819f1d6d016e188805b00ca01fc00d8bf480ff00540498311003631d42e081551fb9019600a805b062229a457583d90b82113444d88991222201c0324067802a29f4a1d823f0706064c2a18ac080cb0054180822708a21f5202dc01500b62b7a00dc3d9089a226c44c88bb1062201c2e0807b093a0c0400d81ee80b70c446fb8bdf07b2113444d881f241a02cc066401b80361f5201fc12d09cd00e602c8df6805b01646574029a93210b200ac05b027e0a74016803f016e0b741db857f0bee005419480ad0071005616e813f007e0edc196801505f205943f44015827e016c16e803f076e4b7400a86550afe00b4043923708fa485c046802900ca0b0413795fd02920dac254802d00b6021c01f813f242e0ebc01482dd1fce1efc2504065827e016c16e803f076e019400a802d010e02342bf847d01220ecc03395fd07ba05244cc814b00fe1bac04b82c50132028c04f80a123f62f32050c18d1506028204fc18d00b601d409f85a101223734541809e8147109c04c813f05ba016c01f83b7065a00b40439217005212840508dcd23f60d4a050c05b00ea04fc2d08091013f648406f4097827e016c16e803f076e00b4043808d0afe0ecc033847d002a57f40a4814b00ca0244025813f05ba016c01f83b7065a00b40439367242e01d42d0817103de20bc41b813a80ff00b402d8087007e0b74069840b0fd1019e09f82dd007e0edc032832d01220bac1f44065807e48dc09f847d005a016c0439217053a0ebc014809105ba29840b6890509e65df202dc02905ba0cbc01f82dd277204da01fc02902c100e60548134805b00b436d802905ba00e401f875100b604a402c98b5013e0284c57405b805a1b6c3ab802905ba138201fc03905ba00a406b403985ba0504016c091009604fc01f802901220c7c0518065007204a404b890b252e48dc002927700520c7c92086990122028c09f82dd00da013405c802d02260bf425782a907da12a2016c2dd00520c7c04880a327ae05c409f804d2a2206ac154802d1fd900fe16e832f00530244025810b027e024401480b705ba03240ee8b290302031419481a5001e00fc02d875d066e32fa02dc02905ba0324048813f0a8e02dc0ee8b2901aa5efc0c0810b018a0ca494586970cae19540d2800f25ea47f439c82c501fa0dcc0634029827e042c03a80b705ba032403f803f0b42024410a838f005217649e4814f09f605bc08f82c50eba039404c9321026a019c02d82c107660434cb08ba127ce3402072c2dd0052047c09f810b007e02dc1c7875d058a01fc0648215012217640a7816f27924bd403a85a101aa531c83f806700b60b041d9817901ca037a0bcc2dd219242e424390ac823f02dc03f82dd0192085409f8091005217640a7816f082a047a0b7c0b72a22070c8dd411f807e02dc1c7811f05ba092a08fc03f016e01fc16e838f00524f24048804b09f61354990995f19fa33a46098ba1009310d4b4f4029816e0e3c09f807f007e0b7419680490eba0cdc09f802904761ed41024049816e0854085813f01720ca4266832d071e4bd403f803f023e063401480491fb1047e16e8135059608ec39a87b500923f9c80987bb2019043604880de82170b7403f803f003d02de1a2813e80ff04fc16e80b705ba0f0c0a7403f82161d5c085810d027e02e416e803f28ae0aec397403f827e043405c8547068a0b7410a807f027e4d0c16e94bb021a0cb4173810b007e047c05c816f05760cc4820403f827e043405c8547068a0b7410a803f00ff04dc09a84cd065100fe08582dd027e0324086832d00b24d0ca5d80b90da2151c1a28215023e154c36184610b42038c0b7807506520cc425588b511a60a842d080912e161e843da9349007e064c139807e82df0b740fa813e821b0b74086410b85ba043409f805d068a151c1c78553065a1acc04882dd042a1fa42058445030607d4595952d047625747ea40e180b2042c86e80e121d9042e2b4810b21c505a602c8dae82b70e0402c4155806a00dc196824f0fd2278c100413d8b0e119209dce051b962c5c5fa40f7ad4e549204fceff09ae3bf2031c31f125e04fc04d844331c607ec03198f10981018e18f8107027e020a01dd26d0d2617dc2ac91da805300ec1278029063e013401a85d900960d142aa8547071e092c07b8063013e35e40aa8f511e96121c7a6409f8aaa154c1ee898b0fd1018e0e68521039d00ee014831f006a17642aa94ba805300d42ec831f0aaa151c1a284df006a1764127831f00a2007c256803b3052073c02682950aaa154c2a385a10ace0774014819b1fce0adc2b995db048900a6c14809500c601443d089270052089c0258199188a2dec62d83d9082207441808f92805340247e68f4d1dfe3b4c80e813d0052027c183823c8273048411390a2826700d402540778266)))) (q (q (ReplayFast.packedGroup 6 0x3e00a800105be29f416f8001001e317a000c01500020b7c1a8800500160024412861b2b4a08ac8c38895002e1cd40878f07313e045200bc01505be569400280090e6a043c0194001802a0d44002800b001201440008aeb1bee372c5fa80eb08221592000c015000210d45668db3001f141400a8351000a00d400780508003000400b8db2800300540008adf002f0054002803500120d440288227001f0a1424990168003005400b841106a2001401a80510c36627c8c78895112e226c07180eb230e20dc40f8b8f0452064c0008cf701760c840a5849d2b0900066c6843d05c60b544d48001196237e4007842924a1005e00a8351000a002c01a80510be229a45e68bdf01d6570c049944f0aca21145d08bf7081a235c5dc8309237202f45f4400d80ae082a002c015000a0d4416f8021000600bc00b810f1756003421e801904f600c200bc01506a20144025802100b2005c56685b5003a5bb442388bb008603ac16b8199000a01041a28ef11e463ccc241990680871b0c03d83810242010a020c015002e008402c804b003a0d440288acd2dda211c40480eb0e360d7a00bc015005e0084001801d00960d440288199000a5f64422883107b207a400b8075001a09ec3a882c6805f005400e804b06a201440cc800505be0102010c015003a012c1a880510332001416f802f004201060e687b500820f647c040419b0e296c494402f802a012c00282df021e1cd4ad2802f006717f4783402f87b2005a010c0150096008401783d9159900be010804b07b20054010801d00960d4402881991b660f4c1ed96ed1abe3294422867511ae1e840764021802a0074025835100a200cc0178021124e5c3402082ff1b6603ac03d80f68083005400e835100a2066430d8acd02062a62019c01500960d442da8050805f005421e800506a20b7c010827b299619d49b583a925da2eac1918339135247f459a826f057d008600a804b003a00141a8805100422b345758a8b131e64744e7815302963f145764021802a0d44028801d00960664010807901ee07b4075882d319a36ca010c01d0c3632c44f38ca4803b001416f8c4f2d22012a00cc015000609ec21e835105be532c1d48bab073d005e00a82df021e569477c400d802a000c1a882df29b656b45d583f8800b0a1400a8351000a176416f8051001a05ec18997b30d4e1a241e492ed080a14e2006c35106760ae2002c285000a0d141a8807f03f900161a28285002e00140068015037e01c41a8805105be020402584951fce3c04ad282ef0cd61af40688faa802f00141a88285282206fa002c28506a20014a588126800b0d4400b8715240e0d4400b805928221d440024017802a00341a8805105be005c1f682b3003a0064368847b0962020a00cd341003100762f585f10abe26642b04019802a0d440734017809600541a88051001a005c26c8015003a1a2417b8389092a24bc1b6807b23f20caa00bc01506a20b7c00186d1133a11ec041400d85be0d440e6839907260e740068019068a005a00cc3510d6201ba00bc28506a2049a006c351068a290c14281be800f00d42ec4005b16a0ddc07c8f06800700540018009013600cc16b8005037e061c1f94005802a000c16b84490012026c01987510442007498e86af0d6606bc05480150066011c00c4003802a002404d803305ae01340018005008a035c00f974b263a1cb43514005802a000c026800901360b5ca8883ed0255000e02683510066161cc278015002e00240268587235e48dc00280b9013600cc16b8007001a000cbd2806b00e639743838a8b0552345c98f836e800f005490b8a03005e0cba002c2d7004200149b392170d39001600a8021009a002404d82d7008a035c002800724920104b364021802a0134004809b00060084022c2d7003e098406b4021802a000c0068033009a002404d8053246e161c035840300e603147ea4019802a002405f4017802a002404d8045006600841a8827505ae0064197801f002e15fc990821e808b008401982d70ea2088406b804504c1006616b80188043005401988c70622008400480510132003c33080c70ea2090c04f809900b20b5c00480a10116002404b804b002a0c0c56640c785ae00cc063804d2b1a06fa04cc0090192026402c800916022c540498b0e8193005451f8a6b06062a12063c0150012026a039c04d006600241f683ef2e2a01cc60240c5806600241d99485055102fe1f682a90289028673b81e51ce901f6208815e806700cc05480a08067028401080bf179a02fc05c80090066326c58a947d0622328a019c07d006502fe06280330172046c1ec89b3196e01f600a800900fa02fa062c0b90142008400480c515e62bbc57b84330c3a0c4457e40c5802a00cc004807b017d02b600a8acc81470054534806d802a16645724033802a028408d802105be0b5c004809b062201b401980b9009a0a7411a9511027a100c1fe83ed05520b6416986f6806700540368009013602b4019805100ee12540ae98051d4100ce00a80090136028416b80c52d460fb415480a30065031600a80090136028416b9529018a031c1548263263e00ca063c3ad10761ebc1e7931d0065031600a800901360b5c1f683ef087e5b4c3d7931d25960072056c06d014202b4a8880150012026c16b83ed0552077c0f0821108ae) (q (ReplayFast.packedGroup 6 0x5fc00240db802a32ca06cc00106b5035e00a8b4081ab127400240d3800206b203dc07b0009024e049800481a3000426740cf801e14c2066c00f0229032600780010845031e00785fc818b0054c7140c38232001205fc175000902f600a82408177003c45140b9801e4c0205ac015255902b600a8001208502a60009658814b0054ba540a3aca20012028c01500a1028600a98ea813b0054bd2409bae9e001204cce5d00090256b338004811f005400095ca811b55cc002408b802a4b92043c0150129020e05d8004810303a4002407d81d60012039c00f1b9501be0078e0480db003c63a4067801e2fd2030c00f0e69017e00082d080b7000402f80610465009e00a8051092a009a006c00100190156000826905a20424128858d2789014e1278074809f0b940278250804f001400a807b0446066472484431f0d007600a800f0105002e00a8151039100260078106800b005403c800900b60014249821100a206a40254005802a003c03c8adf0012016c0028aeb0016012c1b881a9004e1ed457381d702421364899400b802a003c0ea805b000a021c00a800100122b9c005800d8102290c119400b802a2b7c090806c801300540058adf001e00540568a69003a2ae453e8627000a2bac0a18aa7079a03fc27380e303260024025815904220c0403390208013003c00a8001000a02b4b9b8895110a038c02d82270012014c02b800d00aa019e007840900050026007801515d60c041ac8ae7234e124c56080092281007600a8a7d015a00740468aec803b003c00a80ad14fa2bac02d8143154e189c00e98cb2d9e2a6437596c3047e225444d8193230e244411586c91516150c0338ac1009628bc52c80508017005400e8adf14fa189c0378015001e02b402d8627000a002c02591651582268c3f4406f802a001402d800b00962ae40008015001e02b402d8005318e28cc44a8051230e149493282291582064c97d87af0f5a1fa4b0f845308e1002e00a800b02ee01ca02dc00f0fd2005402d8ae500de022c0258015015a023c20e807c811f005400785c1000a0cac39a90c08117003c00a800515d6618c0d9832b0e6a0444252844a80b7003c00a8ae500de02b4575801d01162a6402d8a69038e2bb4047804b0022036a047c01514d20074b4f405b802a003c57580ad041e029402581c700b62bb2045c00f002a29f4056801d15ca01bc0028aeb22fe29a456f836109ee064c045408d801e00544a380ef15d501be00a808d15ca2b7c53e806f000a2b9c24880990136038c090808f15820bcc805409b802a2b9c090851f092229f400e8191158256dc4218845106e235c2ba85770f42064c0cc804b00164eaca9b4099801e0054087832b0e6a569479e408d800a026400780150e6a0cac5738ae515be2a9c2488121225e60149aa8081249a0cec0464099802a11041188adf002a2b9c0908ae5092201b6002900a803300540078154800b003c00a8019000a02b40368155002a00d4572804b00fb29a41ec807d2d3e15e454583f52eda10c40c997591582150c55c406d802a006403c8005015a030c21f81e70776064c00a80350b42012c0368a6880330054002832d003210fc0614019800a0cb4118800f002a0cb4573824f02722b7a002c015015a0264028832d003a00d4025800515ca0064b4f917f00b62a6204cc01514fa005405680350ad6001c025800502a6581cc6595a10361025e007810709060c7a02ac05504a1023e24884dc8117003c18081110439021e192808382e6058a03fc00106b60d6203cc00f0fd1001600a800515d901b61ec806c80ef00840434075801e0802039c02f01b10026004813080e3015c1b4406f8c4a097a035c0352331016601a975480a7015c103404d82022f5a024c0591bd1011e02c8cf4808b01646c5404380b234ca020c05917b500ce02c8df4806307c403f402f8012059a006c0350019000e00186da80430054052401d802a025c21a8acc802f064c0f340138002151c2aa84de801f003c0ad82d71fb5003e00a800f1582005c0048013062200140104019802a29f4534804915c9001600a804b159a29f41ec8435323a00141968050802f000400a801306220b5c004843f2a225a9411a837d029a064c0dd804b159a0f6400c82d1002e113c55c97b915ca257c23f4017802a5444004804b00062b341ec843f002629a49f58ab900ee0f740678fea802700541888aec801f00541bc8311001e27b40a6400f801e005c00982d706b20074000807b05ae09d416885a1078210c41bc831122fe3c2464399211132052c41888a511fe027406e83fd2d1a5f4a00ec01d05ae003c00b801307820c44001807b2dee321c44c883101ba0e1c0ad8e471fda0ac47e6401d85ae003c1e0843106f20c440108fe70b0a16841ac91bf2dee00743618f92804300041f9401d803e4a0c05a401386f200240094017802a0de400b80c2803316d413a83190145005e00a831115da005416b835915ca05ac007c0ad06f20024009800f05ae0de42e183111b9a0d646de807b0b820f1ca3b8d5f28fa2f3447f814b03de20bc4969589025d003e1bc82d7001e3f9c3da83591b79003e00a85c10a660f1c1bc831105ae3f9c334800f0efa3fdc813901f25e601ec8098e51090e4b94815400f86223732002c015011e2bb2000c00f0002001400482df18e9) (ReplayFast.packedGroup 6 0x2a0cbbb804b180e11341f09521079a30dc19986750a86280400a8c67028e004c41f89372ab631dc13884250002641200ac007000a012c0108b8300da05f44fc86cb01b9004e0038005009600845c18603011a084c07d8c16801f00140368899100e0412006c007009600d400684f901910036002806d11362444180874880130024064400b800e012a004c133000f01ec108800903aa001c01b8012800f001c006800b00cd001e03c8009000e00340ea8bcd2b4210ac20e920d007a031c03f895d07d2170c05c4009800a313c004800b81aa01ec10883d9004e00cc0188fd4800f01e4006800b002a001c5e6821103aa062c1ec800f00a254441f497271e8e093c0728fec801f00342b58019002e003a00cc3d927461c7c0f54015800a002c0068b82800f10940058007002a10fc0f3898907ba0ccc1be82d30156025c33a808e802b002c0038211084a00340ea800f002a065c02d8087016a019c013802f00622c0a00ac00b00f60844006802b1c8e035406f8040800f01ec108800d03aa027c00383ed046e3902003d511000e39e2007c00d0195002e002800f0016319c002801b00d9002e1ec841d017a052c22688991062002a007c42b001e107401e8061018e005400c8211218100563da85c321a1003e0028c4e801b003c02885b5001a035403d8033001a003c02885b5004e003c02880eb00623f547ec83d90435003e00680d5042201ec0198005003e0034007803927ba075404f8417004a00c4107801501ae084403c802f06e63f541ec83d312ba30a40e2806880730844013800c805f1f7c013964d09c2093c071401f80f2003410781d523d60354108807b004e003c019800300ba00c400a89bb2a190036039800d144a01ba005c211001500360398009001a0cb4014400d80f608441ec81d500a20034017831f08d603c472480d1003d00be01c81211c8a402c0458fea801301b4002c005001200bc06f821100f600ca017c00503aa002403e822301be0844062803e800b002400280a3230e2254c4f803a800b01cc01d8009094e012c01a826900f20c040228051002200bc6c38439000a33b48f5805f006a088c021804f014a0c948ce40458012124c090802701d6402a021c035001201f4781803f01d6124c1ae84d3013601441928416807700ec0228042807700ec5e64045808a00ec004807d0c4e024c21a918f174202fc04a840d07ae02cc5dc92451725011601d8066808700ec004807d0446024403080cd1e0d00fe780824f1dfd00ee00480df001201f401d80790042012c111920d01b6084403d8012807700840258eff049e084478040339c8e00ae1278e48804f0c04810824f0075004e724807900a6004c4f1400980121f5c03c40098012009c8bf8cf6801337e40158033001200fc5e08041001e006c5ea403f80f608446d9840f07b2568c07a403380120134015988d1b6500ae0048bdf0042012a013c00917bd002e03d81ee80130024107802b00160274269802731da093c027402789a600d4027802f003b12ec028400b803a00d40138ed50926002c02880eb005e3b442468e18804f00240418cf6803b00ac004820f049e0074261803f042201ec0138ed51c9211c404180b70066006c678403f805600742618009049e2c745a7808303ee3b545ad849308e22d7200ec02b0012093c00e804f2c9a00cc180803f163a020c766403f8422009c0719020806709a4025803f015a009a015c01d0012083c11180c9006a00cc0158359007e00ec13097b3082e029404c403380ea035c270401d806609a402f80090066134400e80cf00ba021200ec2230066134402787df008600749268062803b011401984d1009e1f7c021801d01c200fc0058246808b088c01984d1009e1f7c02180ed014200740608dea8087015c0f88503012e3f9a019c24f00560d64019803f8012011c0b48049010607da01dc30101aa4062015c24f006a00ac028402d9fba093c7ed4009841e002401a824f005a0144196813300f600ec0b48dab01aa055c72380e91e9900ee21a969f009200ce06a8fda805b00241278035005700ac2089607009500ae2b58035044605a45a780d500f662640778e46801309a402f800900164084180843b02d200b421a8411005601445179607018600cc022804b00860c7c1f0806b23aa495436e856f258500ce134805f282249340d191e7098600ea015c16904d2017c01480492d3e012c0178011009e01540198059085217ea014c26900be03642388325098a17a402781250039002e134805f0422124c25280510016013c261847104d2017c005804f098602a40848b5b034e01548f3807100ed002e01780e716b500261118003014e0024075805d1fce1acc0148211092612943e28051077a166c6d58b5b032606dc0dc800b082200fc058802a805340948058fcf1b660a542088029022e030cb868d36805300a40918081060a0d1a019c03302d201140b58048816f2f040418ce0815f02fc6034005867e0012000c001015d019600080b6801f001400780648037006c002403b800200ea00ac01503f1018e0078062806f005401b40f1802a0702077c015095903b600a844281d7003c26c40e9802a03c2073c01502e5039600a800f0369038e007819e81c3003c08840df802a003c1134069801e01a2058c0b100090176007805c81bb))) (q (ReplayFast.packedGroup 3 0x225c8e38837170601b400687a10022034c6208a8318ce643c9d684a5011a30dc0598027182e4914001400d800a313c003804b000a003405d8005004201b40008b83112e22642088837100e004c62083c1001e31ac00a8c370032319c3019045011a084c0598c17002e4914c9180ae803300140108b8307a203ca00ac00500020f040078c6b112e20dc0108b83006a47d40148c66802700140108b8300021044009800f002231aa009c0050002225c41b83cd07ae30dc60380150026319a00bc005029600441808c3b07822d243e7802318cd00360068001800e0014000804b00425c045c14001800e0014b23842f07e2) (q (ReplayFast.packedGroup 1 0x22407080650395001608e8003800e078c0254001800a002427c806d189e317c000889b12220eac613800300a2124c0164003800a313c00580210002) (ReplayFast.packedGroup 0 0xe04cc00080790006002c1b88005003a541c0d981a930c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38110 : (runProg 6 (evenMask 217) (s38110,get4 s38110 0) p38110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h96 h100 h102 h103 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s38110 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R (R Z7447 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z607,(R Z4536 u96 96),Z607,Z607⟩,⟨(R u93 Z1486 93),Z5203,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z5845,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z162,Z3566,Z7621,Z162⟩,⟨Z970,Z4785,Z970,Z970⟩,⟨(R Z1815 u100 100),Z5328,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2531 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z332,Z3811,Z7734,Z332⟩,⟨(R Z1147 u88 88),Z4921,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2038,(R (R Z5493 u63 63) u127 127),Z2038,Z2038⟩,⟨(R u102 Z2768 102),(R (R Z7075 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z503,Z4162,Z503,Z503⟩,⟨Z1374,Z5071,Z1374,Z1374⟩,⟨Z2219,(R Z5658 u96 96),Z2219,Z2219⟩,⟨(R u60 Z2961 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R (R Z7468 u16 16) u80 80),Z35⟩,⟨(R Z722 u77 77),Z4674,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1531 93),Z5230,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3620,(R (R Z7650 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z999,Z4820,Z999,Z999⟩,⟨Z1833,(R Z5369 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z6849,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3860,Z7769,(R Z375 u16 16)⟩,⟨(R Z1199 u88 88),Z4960,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2089 45),(R Z5537 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2793,Z7120,Z2793,Z2793⟩⟩,⟨⟨Z529,Z4266,Z529,Z529⟩,⟨Z1401,(R (R Z5101 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2242,(R (R (R Z5709 u96 96) u100 100) u103 103),Z2242,Z2242⟩,⟨Z2999,Z7344,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,(R (R Z7503 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4736,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2466,(R (R Z6782 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z275,Z3680,(R (R Z7669 u24 24) u88 88),Z275⟩,⟨(R Z1037 u88 88),(R (R Z4848 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5417 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2626,Z6871,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z4022,Z7797,(R u65 Z434 65)⟩,⟨Z1307,Z4989,Z1307,Z1307⟩,⟨Z2159,Z5572,Z2159,Z2159⟩,⟨Z2846,Z7161,Z2846,Z2846⟩⟩,⟨⟨Z555,Z4374,Z555,Z555⟩,⟨(R u60 Z1420 60),(R (R Z5140 u96 96) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2258 60),(R Z5739 u96 96),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3060 60),(R (R Z7408 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R (R Z7572 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z923,(R Z4758 u100 100),Z923,Z923⟩,⟨Z1712,Z5292,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3735,Z7699,Z294⟩,⟨Z1091,Z4884,Z1091,Z1091⟩,⟨(R u102 Z1973 102),(R (R Z5456 u96 96) u103 103),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2708 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4094,Z7830,Z478⟩,⟨Z1345,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1345,Z1345⟩,⟨Z2184,(R (R Z5609 u100 100) u103 103),Z2184,Z2184⟩,⟨(R u49 Z2895 49),Z7239,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z575,(R (R Z4466 u63 63) u127 127),Z575,Z575⟩,⟨Z1447,Z5172,Z1447,Z1447⟩,⟨(R u45 Z2298 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 Z3197 128),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R (R Z7453 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z614 u80 80),(R (R (R Z4586 u63 63) u100 100) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5209,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5855,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z175,Z3578,(R (R Z7636 u24 24) u88 88),Z175⟩,⟨Z981,Z4794,Z981,Z981⟩,⟨Z1821,(R (R Z5339 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6831,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z3823,Z7739,Z347⟩,⟨(R Z1169 u24 24),Z4930,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,(R (R Z5505 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u102 Z2772 102),(R (R Z7079 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z507,Z4182,Z507,Z507⟩,⟨Z1382,(R Z5077 u96 96),Z1382,Z1382⟩,⟨Z2225,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2225,Z2225⟩,⟨Z2978,(R (R Z7301 u16 16) u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R (R Z7474 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z4691 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5236 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6755,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R (R Z7655 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1009,Z4826,Z1009,Z1009⟩,⟨Z1837,(R Z5377 u100 100),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6854,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z380,Z3868,Z7773,Z380⟩,⟨(R u29 Z1260 29),(R Z4968 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),(R Z5545 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,Z7126,Z2810,Z2810⟩⟩,⟨⟨Z539,Z4322,Z539,Z539⟩,⟨Z1408,Z5110,Z1408,Z1408⟩,⟨Z2246,(R (R (R (R Z5716 u63 63) u96 96) u100 100) u127 127),Z2246,Z2246⟩,⟨(R u60 Z3009 60),Z7351,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z87,Z3465,Z7516,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4740 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5263 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u128 Z2473 128),(R (R Z6786 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R u102 Z282 102),Z3691,(R (R Z7675 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R Z1041 u88 88),(R Z4854 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 Z1956 102),(R Z5432 u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u60 Z2646 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4046 u63 63) u127 127),Z7801,(R Z455 u77 77)⟩,⟨Z1321,Z4997,Z1321,Z1321⟩,⟨Z2166,(R (R Z5580 u63 63) u127 127),Z2166,Z2166⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7192 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z559,Z4394,Z559,Z559⟩,⟨Z1424,(R Z5144 u96 96),Z1424,Z1424⟩,⟨(R u60 Z2262 60),(R (R (R Z5746 u63 63) u96 96) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3067 60),(R (R Z7413 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,Z7582,(R u65 Z126 65)⟩,⟨Z931,(R (R Z4767 u63 63) u127 127),Z931,Z931⟩,⟨(R u102 Z1755 102),Z5298,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2516 113),Z6811,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z3759,Z7706,Z308⟩,⟨(R Z1116 u24 24),(R (R Z4897 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1983,(R Z5460 u96 96),Z1983,Z1983⟩,⟨(R Z2731 u125 125),(R (R Z7038 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,⟨Z1349,(R (R Z5046 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2188,(R Z5628 u103 103),Z2188,Z2188⟩,⟨(R Z2916 u61 61),Z7243,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z585,Z4486,Z585,Z585⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5177 u63 63) u127 127),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5819 u103 103),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R (R Z7434 u16 16) u80 80),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R (R Z7457 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R Z4630 u103 103),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),Z5217,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z5864,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z184,Z3594,(R (R Z7641 u24 24) u88 88),Z184⟩,⟨Z986,(R Z4802 u96 96),Z986,Z986⟩,⟨Z1825,Z5350,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3829,Z7744,(R Z351 u103 103)⟩,⟨(R Z1173 u24 24),Z4939,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2053 u38 38),(R Z5521 u96 96),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u102 Z2776 102),(R (R Z7108 u24 24) u88 88),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z511,Z4202,Z511,Z511⟩,⟨Z1388,Z5084,Z1388,Z1388⟩,⟨Z2232,(R (R Z5692 u63 63) u127 127),Z2232,Z2232⟩,⟨Z2990,Z7314,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R (R Z7486 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z4708 u63 63) u127 127),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z5242,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6770,Z2435,Z2435⟩⟩,⟨⟨(R Z244 u77 77),Z3649,(R (R Z7660 u24 24) u88 88),(R Z244 u77 77)⟩,⟨Z1023,Z4831,Z1023,Z1023⟩,⟨Z1842,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1842,Z1842⟩,⟨(R u113 Z2604 113),Z6859,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3876,Z7779,(R Z401 u80 80)⟩,⟨Z1278,Z4973,Z1278,Z1278⟩,⟨Z2133,(R Z5561 u103 103),Z2133,Z2133⟩,⟨(R Z2835 u127 127),Z7143,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z544,Z4342,Z544,Z544⟩,⟨Z1412,(R Z5117 u100 100),Z1412,Z1412⟩,⟨(R u60 Z2250 60),(R (R Z5730 u96 96) u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7398 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,Z7552,(R u1 Z91 1)⟩,⟨Z901,(R (R Z4750 u63 63) u127 127),Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5269 u100 100) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3715,(R (R Z7683 u24 24) u88 88),(R u102 Z286 102)⟩,⟨(R u29 Z1057 29),(R Z4861 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1962 102),Z5438,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2661,(R (R Z6937 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z465,Z4058,Z7806,Z465⟩,⟨Z1328,(R Z5005 u96 96),Z1328,Z1328⟩,⟨Z2175,Z5593,Z2175,Z2175⟩,⟨(R u128 Z2871 128),(R (R Z7196 u16 16) u80 80),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z563,(R (R Z4419 u63 63) u127 127),Z563,Z563⟩,⟨(R u60 Z1428 60),(R Z5150 u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2275,(R (R Z5763 u100 100) u103 103),Z2275,Z2275⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7417 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,Z7605,(R u65 Z130 65)⟩,⟨Z936,Z4772,Z936,Z936⟩,⟨Z1770,(R (R Z5306 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2522,(R (R Z6818 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z315,Z3763,Z7710,Z315⟩,⟨Z1128,Z4906,Z1128,Z1128⟩,⟨Z1998,(R Z5481 u103 103),Z1998,Z1998⟩,⟨Z2749,Z7061,Z2749,Z2749⟩⟩,⟨⟨Z495,Z4122,Z495,Z495⟩,⟨Z1356,Z5057,Z1356,Z1356⟩,⟨Z2199,(R (R Z5637 u63 63) u127 127),Z2199,Z2199⟩,⟨(R u113 Z2933 113),Z7263,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z593,(R (R Z4510 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1468 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R Z5830 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R (R Z7438 u16 16) u80 80),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3385,(R (R Z7462 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4658,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z5223,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3616,(R (R Z7646 u24 24) u88 88),(R Z191 u100 100)⟩,⟨Z992,(R (R Z4812 u63 63) u127 127),Z992,Z992⟩,⟨Z1829,(R (R Z5362 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2575,Z6843,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3847,Z7749,Z357⟩,⟨(R Z1195 u88 88),(R (R Z4951 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z2072 102),(R (R Z5531 u63 63) u127 127),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2782,(R (R Z7112 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z519,Z4226,Z519,Z519⟩,⟨Z1392,(R Z5094 u103 103),Z1392,Z1392⟩,⟨Z2238,Z5700,Z2238,Z2238⟩,⟨(R Z2995 u124 124),(R (R Z7334 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,Z7495,(R u65 Z64 65)⟩,⟨(R Z776 u77 77),(R (R Z4731 u63 63) u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1565 29),(R Z5247 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6774,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z258,Z3654,(R (R Z7664 u24 24) u88 88),Z258⟩,⟨Z1030,(R (R Z4837 u63 63) u127 127),Z1030,Z1030⟩,⟨(R u45 Z1885 45),Z5404,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2614 113),Z6864,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3881,Z7784,(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R Z4980 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z5566,Z2152,Z2152⟩,⟨(R (R Z2839 u103 103) u127 127),Z7152,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z548,Z4362,Z548,Z548⟩,⟨Z1416,(R (R Z5126 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u60 Z2254 60),(R Z5734 u96 96),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7403 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R (R Z7568 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z908,Z4754,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6797,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3722,Z7691,Z290⟩,⟨(R u93 Z1077 93),(R Z4878 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1968 102),(R Z5446 u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6971 u24 24) u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z474,Z4071,Z7818,Z474⟩,⟨Z1333,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1333,Z1333⟩,⟨Z2179,(R Z5602 u96 96),Z2179,Z2179⟩,⟨Z2878,Z7210,Z2878,Z2878⟩⟩,⟨⟨Z568,Z4442,Z568,Z568⟩,⟨(R u60 Z1432 60),(R Z5167 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R (R Z5773 u63 63) u100 100) u127 127),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3553,Z7612,Z158⟩,⟨Z962,Z4777,Z962,Z962⟩,⟨Z1811,(R Z5316 u96 96),Z1811,Z1811⟩,⟨(R u49 Z2527 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z323,Z3773,Z7720,Z323⟩,⟨(R Z1143 u88 88),Z4916,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,Z5488,Z2030,Z2030⟩,⟨(R Z2760 u38 38),(R (R Z7071 u16 16) u80 80),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,⟨Z1360,(R Z5062 u96 96),Z1360,Z1360⟩,⟨Z2212,(R (R Z5649 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u60 Z2947 60),Z7273,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z600,(R (R Z4522 u96 96) u103 103),Z600,Z600⟩,⟨(R u29 Z1477 29),Z5194,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2329,Z2329⟩,⟨Z3320,(R (R Z7442 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R (R Z7448 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z611,(R Z4546 u96 96),Z611,Z611⟩,⟨(R u93 Z1489 93),Z5204,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R (R Z5846 u63 63) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z165,Z3570,(R (R Z7633 u24 24) u88 88),Z165⟩,⟨Z971,Z4786,Z971,Z971⟩,⟨(R Z1817 u103 103),(R Z5329 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z6827 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z334,Z3813,Z7735,Z334⟩,⟨Z1148,Z4922,Z1148,Z1148⟩,⟨Z2039,(R (R Z5498 u63 63) u127 127),Z2039,Z2039⟩,⟨Z2769,(R (R Z7076 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z504,Z4166,Z504,Z504⟩,⟨Z1375,(R (R Z5072 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2220,(R Z5659 u96 96),Z2220,Z2220⟩,⟨(R u60 Z2962 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R (R Z7469 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z724,Z4686,Z724,Z724⟩,⟨(R u93 Z1532 93),Z5231,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),Z6741,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z218 u13 13),Z3632,(R (R Z7652 u24 24) u88 88),(R Z218 u13 13)⟩,⟨Z1003,Z4821,Z1003,Z1003⟩,⟨Z1834,(R Z5371 u96 96),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3861,Z7770,(R (R Z377 u16 16) u24 24)⟩,⟨Z1200,Z4961,Z1200,Z1200⟩,⟨(R u45 Z2096 45),(R Z5538 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2794,Z7121,Z2794,Z2794⟩⟩,⟨⟨Z530,(R (R Z4310 u63 63) u127 127),Z530,Z530⟩,⟨Z1404,Z5103,Z1404,Z1404⟩,⟨Z2243,(R (R Z5710 u96 96) u100 100),Z2243,Z2243⟩,⟨(R u60 Z3002 60),Z7345,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R (R Z7505 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4737,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5258 u96 96) u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u128 Z2467 128),(R (R Z6783 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨Z276,Z3684,(R (R Z7671 u24 24) u88 88),Z276⟩,⟨(R Z1038 u88 88),(R (R Z4849 u96 96) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1951 102),(R Z5420 u96 96),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2628,Z6872,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4029,Z7798,(R u65 Z440 65)⟩,⟨Z1315,(R (R Z4990 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2160,Z5575,Z2160,Z2160⟩,⟨Z2852,(R (R Z7176 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z556,(R Z4377 u96 96),Z556,Z556⟩,⟨Z1421,(R Z5141 u96 96),Z1421,Z1421⟩,⟨(R u60 Z2259 60),(R Z5741 u96 96),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3061 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R (R Z7575 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z926,(R Z4760 u103 103),Z926,Z926⟩,⟨(R Z1735 u38 38),Z5294,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2513 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3741,Z7701,Z300⟩,⟨Z1095,Z4887,Z1095,Z1095⟩,⟨(R u102 Z1974 102),(R Z5457 u96 96),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u113 Z2714 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,Z4095,Z7840,Z483⟩,⟨Z1346,Z5036,Z1346,Z1346⟩,⟨Z2185,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2185,Z2185⟩,⟨(R u49 Z2902 49),Z7240,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,(R (R Z4467 u63 63) u127 127),Z579,Z579⟩,⟨Z1453,Z5173,Z1453,Z1453⟩,⟨(R u45 Z2299 45),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3199 128),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R (R Z7454 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z616 u80 80),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,(R Z5211 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z178,Z3579,(R (R Z7637 u24 24) u88 88),Z178⟩,⟨Z983,(R (R Z4798 u63 63) u127 127),Z983,Z983⟩,⟨Z1822,(R Z5341 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6832,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3825,Z7741,(R Z348 u103 103)⟩,⟨(R Z1170 u24 24),Z4933,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2049,(R (R Z5508 u63 63) u127 127),Z2049,Z2049⟩,⟨Z2773,(R (R Z7083 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z508,(R (R Z4186 u63 63) u127 127),Z508,Z508⟩,⟨Z1383,(R Z5080 u103 103),Z1383,Z1383⟩,⟨Z2229,(R Z5683 u103 103),Z2229,Z2229⟩,⟨Z2979,(R (R Z7303 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R (R Z7476 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4702,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1536 93),(R Z5237 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),Z6759,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R (R Z7656 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1014 u24 24),(R Z4827 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1838,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6856,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z386,Z3873,Z7774,Z386⟩,⟨(R u29 Z1261 29),(R Z4969 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),(R Z5547 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z7129,Z2817,Z2817⟩⟩,⟨⟨Z541,(R Z4326 u96 96),Z541,Z541⟩,⟨Z1409,Z5113,Z1409,Z1409⟩,⟨Z2247,(R (R Z5725 u96 96) u103 103),Z2247,Z2247⟩,⟨(R Z3025 u63 63),Z7370,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨Z88,Z3467,Z7520,Z88⟩,⟨Z883,(R Z4741 u100 100),Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5264 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2475 128),(R (R Z6787 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u102 Z283 102),Z3708,(R (R Z7676 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1042,(R Z4857 u96 96),Z1042,Z1042⟩,⟨(R u102 Z1957 102),(R Z5433 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2647,(R (R Z6932 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z459,(R (R Z4047 u63 63) u127 127),Z7803,Z459⟩,⟨Z1322,Z5000,Z1322,Z1322⟩,⟨Z2170,(R (R Z5583 u63 63) u127 127),Z2170,Z2170⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7193 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z560,Z4402,Z560,Z560⟩,⟨Z1425,(R Z5146 u96 96),Z1425,Z1425⟩,⟨Z2264,(R (R (R Z5749 u63 63) u96 96) u127 127),Z2264,Z2264⟩,⟨(R u60 Z3068 60),(R (R Z7414 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z7589,(R u65 Z127 65)⟩,⟨Z932,Z4768,Z932,Z932⟩,⟨(R u102 Z1756 102),(R (R Z5302 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z309,Z3760,Z7707,Z309⟩,⟨(R Z1117 u24 24),(R (R Z4900 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1984,(R Z5462 u96 96),Z1984,Z1984⟩,⟨Z2734,Z7050,Z2734,Z2734⟩⟩,⟨⟨Z489,(R (R Z4117 u63 63) u127 127),Z489,Z489⟩,⟨Z1353,(R (R Z5050 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2189,(R Z5630 u103 103),Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7245,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4490,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1463 u124 124),Z5178,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2313 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R (R Z7435 u16 16) u80 80),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R (R Z7458 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R Z4642 u103 103),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),Z5218,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z188,Z3613,(R (R Z7643 u24 24) u88 88),Z188⟩,⟨Z988,Z4806,Z988,Z988⟩,⟨Z1826,(R (R Z5351 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3830,Z7745,(R Z352 u103 103)⟩,⟨Z1186,Z4940,Z1186,Z1186⟩,⟨(R Z2054 u38 38),Z5525,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u102 Z2777 102),(R (R Z7109 u24 24) u88 88),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨Z1389,(R (R Z5087 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2235,Z5693,Z2235,Z2235⟩,⟨Z2991,(R (R Z7320 u24 24) u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R (R Z7489 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z4718 u63 63) u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z5243,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2446,Z6771,Z2446,Z2446⟩⟩,⟨⟨Z247,Z3651,(R (R Z7661 u24 24) u88 88),Z247⟩,⟨Z1024,Z4833,Z1024,Z1024⟩,⟨Z1843,Z5398,Z1843,Z1843⟩,⟨(R u113 Z2605 113),Z6860,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3877,Z7780,(R Z402 u88 88)⟩,⟨(R u93 Z1281 93),Z4974,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R Z5562 u103 103),Z2136,Z2136⟩,⟨(R Z2836 u103 103),Z7145,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z545,Z4346,Z545,Z545⟩,⟨Z1413,(R Z5119 u103 103),Z1413,Z1413⟩,⟨Z2251,(R (R (R (R Z5731 u63 63) u96 96) u103 103) u127 127),Z2251,Z2251⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,Z7554,(R u1 Z92 1)⟩,⟨Z904,Z4751,Z904,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5272 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6793,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3716,Z7688,Z287⟩,⟨Z1065,(R Z4864 u100 100),Z1065,Z1065⟩,⟨(R u102 Z1963 102),Z5441,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2667,(R (R Z6938 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z466,Z4062,Z7809,Z466⟩,⟨Z1329,(R Z5007 u96 96),Z1329,Z1329⟩,⟨Z2176,(R (R Z5597 u63 63) u127 127),Z2176,Z2176⟩,⟨Z2872,(R (R Z7197 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z564,Z4422,Z564,Z564⟩,⟨(R u60 Z1429 60),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2281,(R (R Z5764 u100 100) u103 103),Z2281,Z2281⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7420 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3540,Z7607,Z139⟩,⟨Z941,(R Z4773 u96 96),Z941,Z941⟩,⟨Z1788,Z5308,Z1788,Z1788⟩,⟨(R u49 Z2523 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z317,Z3764,Z7712,Z317⟩,⟨Z1139,Z4907,Z1139,Z1139⟩,⟨Z1999,(R Z5483 u103 103),Z1999,Z1999⟩,⟨(R Z2755 u38 38),Z7066,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z496,Z4130,Z496,Z496⟩,⟨Z1357,Z5058,Z1357,Z1357⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z7267,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z594,(R (R Z4511 u63 63) u127 127),Z594,Z594⟩,⟨(R u29 Z1470 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R (R Z7439 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3393,(R (R Z7463 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4666,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R Z5224 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R (R Z6719 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨(R Z192 u100 100),Z3617,(R (R Z7647 u24 24) u88 88),(R Z192 u100 100)⟩,⟨Z993,Z4813,Z993,Z993⟩,⟨Z1830,(R Z5366 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z6845,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z3850,Z7750,Z360⟩,⟨(R Z1196 u88 88),Z4954,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2076,(R (R Z5532 u96 96) u100 100),Z2076,Z2076⟩,⟨Z2787,(R (R Z7114 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z522,(R (R Z4249 u63 63) u127 127),Z522,Z522⟩,⟨Z1393,Z5095,Z1393,Z1393⟩,⟨Z2239,(R (R Z5701 u63 63) u127 127),Z2239,Z2239⟩,⟨(R Z2996 u124 124),(R (R Z7335 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,Z7496,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4733,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5250 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3656,(R (R Z7665 u24 24) u88 88),Z261⟩,⟨Z1031,(R Z4838 u96 96),Z1031,Z1031⟩,⟨(R Z1894 u38 38),(R (R Z5407 u63 63) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2615 113),Z6865,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z3990,Z7785,Z406⟩,⟨(R u93 Z1293 93),(R Z4983 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5567,Z2156,Z2156⟩,⟨Z2840,Z7153,Z2840,Z2840⟩⟩,⟨⟨Z550,(R (R Z4365 u63 63) u127 127),Z550,Z550⟩,⟨(R u60 Z1417 60),(R Z5127 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2255,(R Z5736 u96 96),Z2255,Z2255⟩,⟨(R u60 Z3054 60),(R (R Z7404 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R (R Z7569 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z920,Z4755,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5288 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6799,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3724,Z7695,(R u102 Z291 102)⟩,⟨(R u93 Z1082 93),(R Z4879 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1969 102),Z5447,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2679 u100 100) u124 124),(R (R Z6972 u24 24) u88 88),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨Z475,Z4074,Z7819,Z475⟩,⟨Z1335,(R Z5029 u103 103),Z1335,Z1335⟩,⟨Z2180,(R Z5603 u96 96),Z2180,Z2180⟩,⟨(R u128 Z2883 128),(R (R Z7231 u24 24) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z569,Z4446,Z569,Z569⟩,⟨(R u60 Z1433 60),(R Z5168 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5774 u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3559,Z7613,Z159⟩,⟨Z967,Z4779,Z967,Z967⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5319 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z328,Z3774,Z7721,Z328⟩,⟨(R Z1144 u88 88),Z4917,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2035,Z5489,Z2035,Z2035⟩,⟨Z2762,(R (R Z7072 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨Z500,(R Z4146 u96 96),Z500,Z500⟩,⟨Z1368,(R Z5065 u103 103),Z1368,Z1368⟩,⟨Z2213,(R (R Z5652 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u60 Z2950 60),Z7281,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z601,(R Z4526 u96 96),Z601,Z601⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5196,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2330 45),Z5839,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,(R (R Z7444 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R (R Z7449 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z612 u80 80),(R (R (R Z4550 u63 63) u96 96) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z5206,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R (R Z5849 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z172,Z3572,(R (R Z7634 u24 24) u88 88),Z172⟩,⟨Z979,(R Z4788 u96 96),Z979,Z979⟩,⟨Z1819,(R Z5332 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6829,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z3816,Z7736,Z340⟩,⟨Z1161,Z4924,Z1161,Z1161⟩,⟨Z2040,Z5501,Z2040,Z2040⟩,⟨(R u102 Z2770 102),(R (R Z7077 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z505,Z4170,Z505,Z505⟩,⟨Z1376,Z5075,Z1376,Z1376⟩,⟨Z2223,(R Z5661 u96 96),Z2223,Z2223⟩,⟨Z2965,(R (R Z7299 u16 16) u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R (R Z7470 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4689 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5233,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R (R Z7653 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1004,Z4824,Z1004,Z1004⟩,⟨Z1835,(R (R (R Z5372 u63 63) u96 96) u127 127),Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3864,Z7771,(R (R Z378 u16 16) u24 24)⟩,⟨Z1254,Z4964,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R Z5540 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,Z7122,Z2797,Z2797⟩⟩,⟨⟨Z531,Z4314,Z531,Z531⟩,⟨Z1406,(R Z5104 u96 96),Z1406,Z1406⟩,⟨Z2244,(R (R Z5712 u96 96) u100 100),Z2244,Z2244⟩,⟨(R u60 Z3003 60),Z7346,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R (R Z7506 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4738,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5260 u96 96) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u128 Z2469 128),(R (R Z6784 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u102 Z277 102),Z3686,(R (R Z7673 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1039,(R (R Z4851 u96 96) u103 103),Z1039,Z1039⟩,⟨(R u102 Z1953 102),Z5426,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u60 Z2633 60),Z6875,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4042,Z7799,(R u65 Z441 65)⟩,⟨Z1316,(R Z4991 u96 96),Z1316,Z1316⟩,⟨Z2162,(R (R Z5576 u63 63) u127 127),Z2162,Z2162⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z557,(R Z4378 u96 96),Z557,Z557⟩,⟨(R u60 Z1422 60),(R Z5142 u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2260,(R (R (R Z5742 u63 63) u96 96) u127 127),Z2260,Z2260⟩,⟨(R u60 Z3062 60),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R (R Z7576 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z927,Z4761,Z927,Z927⟩,⟨Z1736,Z5296,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6807,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z302,Z3756,Z7703,Z302⟩,⟨Z1102,(R (R Z4888 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u102 Z1975 102),(R Z5458 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2720 113),Z6990,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z484,Z4102,Z484,Z484⟩,⟨Z1347,Z5037,Z1347,Z1347⟩,⟨Z2186,(R Z5626 u103 103),Z2186,Z2186⟩,⟨(R u49 Z2908 49),Z7241,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z580,(R Z4469 u96 96),Z580,Z580⟩,⟨(R Z1460 u96 96),Z5174,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2302 45),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3209 u125 125),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R (R Z7455 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z617 u80 80),(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),Z5215,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z179,Z3589,(R (R Z7638 u24 24) u88 88),Z179⟩,⟨Z984,Z4800,Z984,Z984⟩,⟨Z1823,Z5345,Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6833,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3827,Z7742,(R Z349 u103 103)⟩,⟨(R Z1171 u24 24),(R (R Z4936 u63 63) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2050,Z5514,Z2050,Z2050⟩,⟨(R u102 Z2774 102),Z7091,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z509,(R (R Z4187 u63 63) u127 127),Z509,Z509⟩,⟨Z1384,Z5081,Z1384,Z1384⟩,⟨Z2230,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2230,Z2230⟩,⟨Z2982,(R (R Z7304 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R (R Z7481 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z750 u13 13),(R (R Z4706 u63 63) u127 127),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1552 u96 96),(R Z5239 u103 103),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2421 109),(R (R Z6767 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R (R Z7657 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1015 u24 24),(R Z4828 u100 100),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1839,(R Z5391 u103 103),Z1839,Z1839⟩,⟨(R u113 Z2602 113),Z6857,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z392,Z3874,Z7776,Z392⟩,⟨(R u29 Z1266 29),(R Z4971 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z7130,Z2820,Z2820⟩⟩,⟨⟨Z542,(R Z4330 u100 100),Z542,Z542⟩,⟨Z1410,(R (R Z5114 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u60 Z2248 60),(R (R Z5727 u96 96) u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3041,Z7372,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z7546,(R u1 Z89 1)⟩,⟨Z894,(R Z4743 u103 103),Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5266 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2478 128),(R (R Z6788 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z284,Z3710,(R (R Z7678 u24 24) u88 88),Z284⟩,⟨(R u29 Z1044 29),(R (R (R Z4858 u63 63) u96 96) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1960 102),(R Z5435 u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u60 Z2648 60),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z460,Z4050,Z7804,Z460⟩,⟨Z1323,(R (R Z5001 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2171,(R (R Z5586 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u128 Z2868 128),(R (R Z7194 u16 16) u80 80),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z561,(R (R Z4417 u63 63) u127 127),Z561,Z561⟩,⟨(R u60 Z1426 60),(R (R (R Z5147 u63 63) u96 96) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2269,(R (R (R Z5752 u63 63) u96 96) u127 127),Z2269,Z2269⟩,⟨(R u60 Z3072 60),(R (R Z7415 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,Z7590,(R u65 Z128 65)⟩,⟨Z933,Z4770,Z933,Z933⟩,⟨(R Z1762 u100 100),Z5303,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2519 113),Z6813,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z310,Z3761,Z7708,Z310⟩,⟨(R Z1119 u24 24),(R (R Z4903 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1987,(R (R (R Z5463 u63 63) u96 96) u127 127),Z1987,Z1987⟩,⟨Z2736,Z7059,Z2736,Z2736⟩⟩,⟨⟨Z491,(R (R Z4118 u63 63) u127 127),Z491,Z491⟩,⟨Z1354,(R (R Z5053 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2197,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2197,Z2197⟩,⟨(R u113 Z2927 113),Z7259,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4494,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1464 u96 96) u124 124),Z5179,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2314 109),(R Z5826 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R (R Z3314 u96 96) u127 127) 128),(R (R Z7436 u16 16) u80 80),(R u128 (R (R Z3314 u96 96) u127 127) 128),(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3363,(R (R Z7459 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R (R (R Z4646 u63 63) u103 103) u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z5220,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z5868 u63 63) u127 127),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3614,(R (R Z7644 u24 24) u88 88),(R Z189 u100 100)⟩,⟨Z989,Z4808,Z989,Z989⟩,⟨Z1827,(R Z5352 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6841,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3831,Z7746,Z353⟩,⟨Z1190,(R Z4941 u96 96),Z1190,Z1190⟩,⟨(R u102 Z2070 102),Z5526,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2778,(R (R Z7110 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z513,(R Z4209 u96 96),Z513,Z513⟩,⟨Z1390,Z5090,Z1390,Z1390⟩,⟨Z2236,Z5696,Z2236,Z2236⟩,⟨(R Z2993 u124 124),Z7326,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z7490,(R u65 Z62 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z4719 u63 63) u127 127),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),Z5245,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u64 64),Z6772,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z249,Z3652,(R (R Z7662 u24 24) u88 88),Z249⟩,⟨Z1025,Z4834,Z1025,Z1025⟩,⟨Z1844,Z5401,Z1844,Z1844⟩,⟨(R u113 Z2612 113),Z6861,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3878,Z7782,(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z4977,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R Z5564 u103 103),Z2150,Z2150⟩,⟨(R (R Z2837 u103 103) u127 127),Z7147,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z546,Z4350,Z546,Z546⟩,⟨Z1414,Z5122,Z1414,Z1414⟩,⟨(R u60 Z2252 60),(R Z5732 u96 96),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7400 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,Z7555,(R u1 Z99 1)⟩,⟨Z906,Z4752,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3718,Z7689,(R u102 Z288 102)⟩,⟨(R u93 Z1070 93),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1966 102),(R (R Z5442 u63 63) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z6939 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z471,Z4066,Z7813,Z471⟩,⟨Z1330,(R (R (R Z5011 u63 63) u96 96) u127 127),Z1330,Z1330⟩,⟨Z2177,(R (R Z5600 u96 96) u103 103),Z2177,Z2177⟩,⟨(R u128 Z2874 128),(R (R Z7198 u16 16) u80 80),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z565,(R Z4426 u96 96),Z565,Z565⟩,⟨Z1430,(R Z5165 u103 103),Z1430,Z1430⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3542,Z7609,Z141⟩,⟨Z959,(R Z4774 u100 100),Z959,Z959⟩,⟨Z1789,(R (R Z5309 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z318,Z3765,Z7715,Z318⟩,⟨Z1140,Z4908,Z1140,Z1140⟩,⟨Z2001,(R Z5484 u103 103),Z2001,Z2001⟩,⟨(R Z2758 u38 38),(R (R Z7068 u16 16) u80 80),(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,⟨Z1358,Z5059,Z1358,Z1358⟩,⟨Z2210,(R (R Z5642 u63 63) u127 127),Z2210,Z2210⟩,⟨(R Z2942 u125 125),Z7269,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z595,(R (R Z4514 u96 96) u100 100),Z595,Z595⟩,⟨(R u29 Z1473 29),(R (R Z5189 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z5833 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R (R Z7440 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3394,(R (R Z7464 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R Z4670 u63 63) u127 127),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5227 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6726,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z193 u100 100),Z3618,(R (R Z7648 u24 24) u88 88),(R Z193 u100 100)⟩,⟨Z997,Z4814,Z997,Z997⟩,⟨Z1831,(R Z5367 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6846,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z366,Z3854,Z7754,Z366⟩,⟨(R Z1197 u88 88),(R Z4958 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5534 u96 96) u103 103),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2790,(R (R Z7115 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z524,(R (R Z4250 u63 63) u127 127),Z524,Z524⟩,⟨Z1396,Z5097,Z1396,Z1396⟩,⟨Z2240,(R (R Z5704 u63 63) u127 127),Z2240,Z2240⟩,⟨Z2997,(R (R Z7336 u24 24) u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7498,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4734,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5253,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z264,Z3660,(R (R Z7667 u24 24) u88 88),Z264⟩,⟨Z1035,Z4842,Z1035,Z1035⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5411 u63 63) u127 127),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2616 113),Z6867,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4002,Z7792,(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),Z4985,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5570,Z2157,Z2157⟩,⟨Z2841,Z7154,Z2841,Z2841⟩⟩,⟨⟨Z551,(R (R Z4366 u63 63) u127 127),Z551,Z551⟩,⟨Z1418,(R Z5130 u103 103),Z1418,Z1418⟩,⟨(R u60 Z2256 60),(R (R (R Z5737 u63 63) u96 96) u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3055 60),(R (R Z7405 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R (R Z7570 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z921,Z4756,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3726,Z7697,(R u102 Z292 102)⟩,⟨(R u93 Z1083 93),(R Z4881 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1971 102),Z5448,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2680 u100 100) u124 124),(R (R Z6973 u24 24) u88 88),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z476,(R Z4078 u96 96),Z7820,Z476⟩,⟨Z1337,(R Z5030 u103 103),Z1337,Z1337⟩,⟨Z2182,(R Z5606 u96 96),Z2182,Z2182⟩,⟨(R Z2889 u88 88),(R (R Z7235 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z573,Z4450,Z573,Z573⟩,⟨Z1441,(R Z5170 u103 103),Z1441,Z1441⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5777 u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3563,Z7618,Z160⟩,⟨Z968,(R (R Z4783 u63 63) u127 127),Z968,Z968⟩,⟨(R (R Z1813 u100 100) u103 103),Z5322,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,Z3793,Z7730,Z329⟩,⟨(R Z1145 u88 88),Z4919,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2036,Z5490,Z2036,Z2036⟩,⟨(R u102 Z2763 102),(R (R Z7073 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z501,(R Z4150 u100 100),Z501,Z501⟩,⟨Z1369,Z5066,Z1369,Z1369⟩,⟨Z2214,(R (R Z5655 u96 96) u103 103),Z2214,Z2214⟩,⟨(R u60 Z2958 60),Z7284,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z605,(R Z4529 u96 96),Z605,Z605⟩,⟨(R u93 Z1484 93),(R Z5197 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z5841,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3323,(R (R Z7445 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R (R Z7450 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z613 u80 80),(R (R (R Z4551 u63 63) u96 96) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z173,Z3575,(R (R Z7635 u24 24) u88 88),Z173⟩,⟨Z980,(R Z4791 u103 103),Z980,Z980⟩,⟨Z1820,Z5335,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6830,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3817,Z7738,Z343⟩,⟨Z1167,(R Z4929 u103 103),Z1167,Z1167⟩,⟨Z2047,(R (R Z5502 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2771,(R (R Z7078 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z506,Z4174,Z506,Z506⟩,⟨Z1380,Z5076,Z1380,Z1380⟩,⟨Z2224,(R (R (R Z5662 u63 63) u96 96) u127 127),Z2224,Z2224⟩,⟨Z2971,(R (R Z7300 u16 16) u80 80),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z7471 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z4690 u63 63) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),(R (R Z6752 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R (R Z7654 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1005,(R (R Z4825 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1836,(R Z5376 u100 100),Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z6853,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3866,Z7772,(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R (R Z4965 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2806,Z7124,Z2806,Z2806⟩⟩,⟨⟨Z536,Z4318,Z536,Z536⟩,⟨Z1407,Z5108,Z1407,Z1407⟩,⟨(R u60 Z2245 60),(R (R Z5715 u96 96) u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3007 60),Z7347,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R (R Z7509 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4739,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5261 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2472,(R (R Z6785 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z281,Z3688,(R (R Z7674 u24 24) u88 88),Z281⟩,⟨(R Z1040 u88 88),(R Z4852 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z1954 102),(R (R Z5430 u63 63) u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u60 Z2645 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4045 u63 63) u127 127),Z7800,(R u65 Z447 65)⟩,⟨Z1317,(R Z4994 u103 103),Z1317,Z1317⟩,⟨Z2164,Z5579,Z2164,Z2164⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7191 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z558,(R Z4390 u103 103),Z558,Z558⟩,⟨(R u60 Z1423 60),(R Z5143 u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2261 60),(R Z5745 u96 96),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3066 60),(R (R Z7412 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3524,Z7580,(R u65 Z125 65)⟩,⟨Z930,Z4766,Z930,Z930⟩,⟨(R Z1737 u38 38),(R (R Z5297 u63 63) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2515 113),Z6810,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z305,Z3758,Z7705,Z305⟩,⟨Z1114,(R (R Z4893 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u102 Z1976 102),(R Z5459 u96 96),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2726 113),Z7017,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,⟨Z1348,(R (R Z5041 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2187,(R Z5627 u103 103),Z2187,Z2187⟩,⟨(R u49 Z2913 49),Z7242,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z581,(R Z4482 u103 103),Z581,Z581⟩,⟨(R (R Z1461 u96 96) u124 124),Z5176,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2306 45),(R Z5817 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3304 128),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R (R Z7456 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z671,(R Z4625 u103 103),Z671,Z671⟩,⟨(R u29 Z1502 29),Z5216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z5862 u63 63) u127 127),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z181,Z3591,(R (R Z7639 u24 24) u88 88),Z181⟩,⟨Z985,Z4801,Z985,Z985⟩,⟨Z1824,Z5347,Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6837,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3828,Z7743,(R Z350 u103 103)⟩,⟨(R Z1172 u24 24),Z4937,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2051 u38 38),(R (R Z5520 u63 63) u127 127),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2775,(R (R Z7095 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z510,Z4198,Z510,Z510⟩,⟨Z1385,Z5083,Z1385,Z1385⟩,⟨Z2231,Z5687,Z2231,Z2231⟩,⟨Z2989,(R (R Z7305 u16 16) u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,(R (R Z7483 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z767,(R (R Z4707 u63 63) u127 127),Z767,Z767⟩,⟨Z1553,Z5240,Z1553,Z1553⟩,⟨(R (R Z2433 u103 103) u127 127),Z6769,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3645,(R (R Z7658 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1018,(R Z4830 u103 103),Z1018,Z1018⟩,⟨Z1840,(R Z5393 u103 103),Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z6858,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3875,Z7778,(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1273 29),Z4972,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u109 Z2128 109),(R Z5560 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7138,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z543,(R Z4338 u103 103),Z543,Z543⟩,⟨Z1411,(R Z5116 u96 96),Z1411,Z1411⟩,⟨Z2249,(R (R Z5728 u96 96) u103 103),Z2249,Z2249⟩,⟨Z3045,Z7378,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z7547,(R u1 Z90 1)⟩,⟨Z900,Z4744,Z900,Z900⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5267 u63 63) u96 96) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2483 u80 80),(R (R Z6789 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z285,Z3713,(R (R Z7682 u24 24) u88 88),Z285⟩,⟨(R u29 Z1050 29),(R (R Z4860 u100 100) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1961 102),Z5437,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2651,(R (R Z6935 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z462,Z4054,Z7805,Z462⟩,⟨Z1327,(R (R Z5004 u96 96) u103 103),Z1327,Z1327⟩,⟨Z2172,(R Z5587 u96 96),Z2172,Z2172⟩,⟨Z2869,(R (R Z7195 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z562,(R (R Z4418 u63 63) u127 127),Z562,Z562⟩,⟨Z1427,(R (R Z5149 u100 100) u103 103),Z1427,Z1427⟩,⟨Z2272,(R (R Z5762 u100 100) u103 103),Z2272,Z2272⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7416 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,Z7603,(R u65 Z129 65)⟩,⟨Z934,Z4771,Z934,Z934⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6815,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z314,Z3762,Z7709,Z314⟩,⟨Z1127,Z4905,Z1127,Z1127⟩,⟨Z1996,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1996,Z1996⟩,⟨Z2743,Z7060,Z2743,Z2743⟩⟩,⟨⟨Z492,(R (R Z4119 u63 63) u127 127),Z492,Z492⟩,⟨Z1355,(R (R Z5056 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2198,Z5633,Z2198,Z2198⟩,⟨(R u113 Z2928 113),Z7262,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4506,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1465 u96 96) u124 124),Z5181,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2315 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R (R Z7437 u16 16) u80 80),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3372,(R (R Z7461 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z696 u13 13),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1506 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z5871 u63 63) u127 127),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R Z190 u100 100),Z3615,(R (R Z7645 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z991,Z4811,Z991,Z991⟩,⟨Z1828,Z5358,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3840,Z7748,Z354⟩,⟨Z1193,Z4947,Z1193,Z1193⟩,⟨(R u102 Z2071 102),Z5527,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u102 Z2780 102),(R (R Z7111 u24 24) u88 88),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z518,(R Z4222 u103 103),Z518,Z518⟩,⟨Z1391,(R Z5091 u96 96),Z1391,Z1391⟩,⟨Z2237,(R (R Z5697 u63 63) u127 127),Z2237,Z2237⟩,⟨(R Z2994 u124 124),(R (R Z7332 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z7494,(R u65 Z63 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z4730 u63 63) u127 127),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),Z6773,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z250,Z3653,(R (R Z7663 u24 24) u88 88),Z250⟩,⟨Z1029,Z4836,Z1029,Z1029⟩,⟨Z1871,(R (R Z5402 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3879,Z7783,(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R (R Z4978 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2151,Z2151⟩,⟨(R (R Z2838 u103 103) u127 127),Z7148,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z547,Z4361,Z547,Z547⟩,⟨Z1415,Z5125,Z1415,Z1415⟩,⟨Z2253,(R Z5733 u96 96),Z2253,Z2253⟩,⟨(R Z3049 u124 124),(R (R Z7402 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R (R Z7567 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z907,Z4753,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6795,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3719,Z7690,(R u102 Z289 102)⟩,⟨(R u93 Z1076 93),(R Z4876 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1967 102),(R Z5443 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2676 u124 124),(R (R Z6941 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z472,Z4070,Z7815,Z472⟩,⟨Z1332,(R Z5016 u100 100),Z1332,Z1332⟩,⟨Z2178,(R Z5601 u96 96),Z2178,Z2178⟩,⟨(R u128 Z2877 128),(R (R Z7199 u16 16) u80 80),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z567,(R Z4430 u100 100),Z567,Z567⟩,⟨(R u60 Z1431 60),(R Z5166 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2291 u124 124),(R Z5769 u100 100),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3158,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z152,Z3543,Z7610,Z152⟩,⟨Z960,(R Z4776 u103 103),Z960,Z960⟩,⟨Z1791,(R (R Z5312 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u49 Z2526 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,Z3767,Z7716,Z320⟩,⟨(R Z1142 u88 88),Z4914,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2002,(R (R (R Z5487 u63 63) u103 103) u127 127),Z2002,Z2002⟩,⟨(R Z2759 u38 38),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z498,Z4138,Z498,Z498⟩,⟨Z1359,Z5061,Z1359,Z1359⟩,⟨Z2211,(R (R Z5646 u63 63) u127 127),Z2211,Z2211⟩,⟨Z2946,Z7270,Z2946,Z2946⟩⟩,⟨⟨Z599,(R (R Z4521 u96 96) u103 103),Z599,Z599⟩,⟨(R u29 Z1474 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R Z5834 u63 63) u103 103) u127 127),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3319,(R (R Z7441 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3395,(R (R Z7465 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z4671 u63 63) u127 127),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),Z5228,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R (R Z7649 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z998,(R Z4815 u96 96),Z998,Z998⟩,⟨Z1832,(R Z5368 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6848,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3858,Z7757,(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1198 u88 88),Z4959,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5535 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2791,Z7119,Z2791,Z2791⟩⟩,⟨⟨Z525,(R (R Z4251 u63 63) u127 127),Z525,Z525⟩,⟨Z1400,Z5100,Z1400,Z1400⟩,⟨Z2241,(R (R Z5707 u63 63) u127 127),Z2241,Z2241⟩,⟨(R Z2998 u124 124),(R (R Z7341 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,(R (R Z7501 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4735,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5254,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z3665,(R (R Z7668 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R Z1036 u88 88),Z4844,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5414 u63 63) u127 127),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2617 113),Z6869,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4006 u96 96),Z7794,(R u1 Z414 1)⟩,⟨Z1304,Z4986,Z1304,Z1304⟩,⟨Z2158,(R (R Z5571 u63 63) u127 127),Z2158,Z2158⟩,⟨Z2843,Z7156,Z2843,Z2843⟩⟩,⟨⟨Z554,Z4370,Z554,Z554⟩,⟨Z1419,(R (R Z5137 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2257,(R Z5738 u96 96),Z2257,Z2257⟩,⟨(R u60 Z3056 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R (R Z7571 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z922,(R Z4757 u96 96),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6801,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3733,Z7698,(R u102 Z293 102)⟩,⟨(R u93 Z1088 93),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1972 102),(R (R Z5453 u63 63) u127 127),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2682 49),(R (R Z6974 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z477,(R Z4083 u100 100),Z7821,Z477⟩,⟨Z1344,(R Z5032 u103 103),Z1344,Z1344⟩,⟨Z2183,(R (R (R Z5607 u63 63) u96 96) u127 127),Z2183,Z2183⟩,⟨Z2893,Z7238,Z2893,Z2893⟩⟩,⟨⟨Z574,Z4462,Z574,Z574⟩,⟨Z1442,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 Z3195 128),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z161,Z3564,Z7620,Z161⟩,⟨Z969,Z4784,Z969,Z969⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5326 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3794,Z7733,Z331⟩,⟨Z1146,(R (R Z4920 u63 63) u127 127),Z1146,Z1146⟩,⟨Z2037,Z5492,Z2037,Z2037⟩,⟨Z2764,(R (R Z7074 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z502,(R Z4158 u103 103),Z502,Z502⟩,⟨Z1370,Z5068,Z1370,Z1370⟩,⟨Z2217,(R Z5656 u96 96),Z2217,Z2217⟩,⟨(R u60 Z2959 60),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z606,(R Z4534 u96 96),Z606,Z606⟩,⟨(R u93 Z1485 93),(R Z5200 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z5842 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,(R (R Z7446 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38110 ok38110)

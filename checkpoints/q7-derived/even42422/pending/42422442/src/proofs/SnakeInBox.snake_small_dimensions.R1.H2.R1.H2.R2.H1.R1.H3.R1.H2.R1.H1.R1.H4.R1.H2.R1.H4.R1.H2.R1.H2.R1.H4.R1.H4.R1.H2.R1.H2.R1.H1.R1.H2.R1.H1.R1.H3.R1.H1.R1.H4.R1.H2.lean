import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s32984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 140753998905462) (lf 57349)) (node (lf 88859811084653856798556166) (lf 12080234548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 1107970729880502284) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122313) (lf 786499) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 810734799445983262) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214667) (lf 1062934734277804054) (lf 5302214667) (lf 5302214667)) (node (lf 974903) (lf 7305649325995941199894) (lf 974903) (lf 974903))) (node (node (lf 83418980840614172431630340) (lf 98966985883700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 1135001672419475500) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191327264458147414166) (lf 138003206160422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 1099009158747635744) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 7822239225953552613400) (lf 101715094446217) (lf 101715094446217)) (node (lf 94298575369917379513745432) (lf 138546787385416) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1990885) (lf 1062958374113345606) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 1071957873766367280) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 10201096216) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 116561118134336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624304824) (lf 1130512367651176462) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104127590573) (lf 8781541966586139164680) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 107212987531294) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 86866653708318) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7718215763) (lf 107762541953056) (lf 7718215763) (lf 7718215763)) (node (lf 206716105818216) (lf 828752495148040224) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 30238650343447) (lf 13086851144) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 864786791201767470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 138001997414448) (lf 778267) (lf 778267)) (node (lf 3277089) (lf 118758262046756) (lf 3277089) (lf 3277089))) (node (node (lf 18144022421519) (lf 95668115193886) (lf 18144022421519) (lf 18144022421519)) (node (lf 516157) (lf 1130494775062216712) (lf 516157) (lf 516157)) (node (lf 7047258181) (lf 138005085618292) (lf 7047258181) (lf 7047258181)) (node (lf 3293523) (lf 1108019656671526960) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9463472261) (lf 11543085091) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 14362001486) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 1130504671472320532) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248919785) (lf 1044953870201847820) (lf 17248919785) (lf 17248919785))) (node (node (lf 43433863667727) (lf 1134999476013858856) (lf 43433863667727) (lf 43433863667727)) (node (lf 855780147877691534) (lf 7084360464600666636328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 17181138976) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445872513900345131196) (lf 14495907872) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171532435) (lf 10201186328) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 98961281613876) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 891813891691561016) (lf 6510321741) (lf 6510321741)) (node (lf 3391789) (lf 9076843009546522525732) (lf 3391789) (lf 3391789))) (node (node (lf 303139) (lf 11274879016) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 1130537656016338952) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813)) (node (lf 3408225) (lf 972886384317087812) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 6420241643651337650206) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217785703672605851654) (lf 137998775877654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852433461) (lf 1153022669206519822) (lf 7852433461) (lf 7852433461))) (node (node (lf 1155209) (lf 1135001675037114412) (lf 1155209) (lf 1155209)) (node (lf 1466419) (lf 783720898397323308) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 1130533259848810532) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293443) (lf 1107993268392067104) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 756688306724732952) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737953558569) (lf 100060793241654) (lf 35737953558569) (lf 35737953558569)) (node (lf 6375989279) (lf 118760410406980) (lf 6375989279) (lf 6375989279)) (node (lf 3277113) (lf 9076626837863919976486) (lf 3277113) (lf 3277113))) (node (node (lf 125905692598437) (lf 11543511084) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980123837) (lf 137998104920076) (lf 16980123837) (lf 16980123837)) (node (lf 15638257831) (lf 828737101985218568) (lf 15638257831) (lf 15638257831)) (node (lf 3178861) (lf 140751985492038) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 9076897092324469669996) (lf 286731)) (node (lf 96218610196615) (lf 138550545711156) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 1130485979371716622) (lf 12819226783) (lf 12819226783)) (node (lf 59930564993069) (lf 882780298319101960) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9740205152082650513412) (lf 16912449603) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416781) (lf 810734800788160542) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285601153092) (lf 1098963531296833558) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 135805995245751) (lf 6789149499130388987926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516071190661) (lf 1135014320561684532) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 9298113870836938735660) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1130533259983028262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 140753863868448) (lf 3195157) (lf 3195157))) (node (node (lf 828746454143238280) (lf 864774696439644184) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719529) (lf 138005084799003) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990887) (lf 1098987171132375110) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 118760409694256) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 783715955561054232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 622664) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922744) (lf 1130531059349127182) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927759) (lf 8781695088973470040072) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 1135014319085289502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 86867861684254) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 14496784416) (lf 16309199059) (lf 16309199059)) (node (lf 206716105719864) (lf 1071946878649925664) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 47832447049751) (lf 5235114019) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 1135002771931070510) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 138004279394352) (lf 2056413) (lf 2056413)) (node (lf 3227941) (lf 140748494602276) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572064459407374) (lf 10603790366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516123) (lf 1130504670667014152) (lf 516123) (lf 516123)) (node (lf 7315693605) (lf 1062977065811017832) (lf 7315693605) (lf 7315693605)) (node (lf 3359063) (lf 972885284000137272) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 11678277678) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 14227865684) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926090784102505085681668) (lf 1130512368053829652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140753462198504) (lf 738668406630514702) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9961593105864873598982) (lf 878297596391964716) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176664227982) (lf 819747495990444072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 90170355744804) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652382) (lf 134148203610144) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782210711) (lf 6420178589958019465240) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 954862083492184116) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 1130531062167699512) (lf 8389369933) (lf 8389369933)) (node (lf 3211569) (lf 1153052357497307172) (lf 3211569) (lf 3211569))) (node (node (lf 1368227) (lf 117659019165736) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 698136016963354636) (lf 2056363) (lf 2056363)) (node (lf 7986815079) (lf 140753327317100) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 1062968272469459012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 622659) (lf 4764917767) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 7895981169550786134046) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126458200121538) (lf 1130494776001740822) (lf 126458200121538) (lf 126458200121538)) (node (lf 139104664461525) (lf 9076861011850404134926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422740499) (lf 878301994572759086) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 810742496161595436) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 1130538757407031332) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 140750776483872) (lf 3482023) (lf 3482023))) (node (node (lf 31338296188949) (lf 774702704026288152) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825655849) (lf 100062001217590) (lf 3825655849) (lf 3825655849)) (node (lf 193520556818524) (lf 1062957274601717828) (lf 193520556818524) (lf 193520556818524)) (node (lf 3506491) (lf 1071975469710950438) (lf 3506491) (lf 3506491))) (node (node (lf 125906229502117) (lf 105564793733166) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 891797947766325260) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 140746615422984) (lf 16577781959) (lf 16577781959)) (node (lf 3162479) (lf 9076861042636729712710) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1153056760912593012) (lf 1204357)) (node (lf 127004935774343) (lf 12214452278) (lf 127004935774343) (lf 127004935774343)) (node (lf 96716463925156082222497824) (lf 747682759824424974) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13429788191944845590572) (lf 7231952413996934955016) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268778631) (lf 878296495940796446) (lf 10268778631) (lf 10268778631)) (node (lf 90673421238059478307651596) (lf 819741998834958366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 90170355646496) (lf 43435743043599) (lf 43435743043599)) (node (lf 135805928128694) (lf 972878684648570902) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 810731505810817156) (lf 100066497511478) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 7084369475098456277038) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374647448) (lf 1107976778201088038) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277079) (lf 972868789983297572) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667656) (lf 9298023787849274884120) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703129) (lf 1130481580922486792) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925315) (lf 140750776483867) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 127557845188656) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 878307490654584856) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 786504) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 1130538755930636302) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 9076861008551869251592) (lf 16040911023) (lf 16040911023))) (node (node (lf 1207006482449645572) (lf 878297596123529256) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34637770711055) (lf 6420241649148895789096) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309182611) (lf 129752774836256) (lf 16309182611) (lf 16309182611)) (node (lf 2056427) (lf 91262686642208) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 963865983540903982) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 138004682096688) (lf 1826971) (lf 1826971)) (node (lf 3162407) (lf 9002839860469435924516) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459918) (lf 117658348077086) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 1130512367248523272) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 1099005862830047336) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 8560181064089500958776) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 12080930868) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 16912449632) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358554259650) (lf 1130531059751780372) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577896691) (lf 140747018076174) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 878301994438541356) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622121) (lf 92364211814440) (lf 35737416622121) (lf 35737416622121)) (node (lf 8117540287063797563540) (lf 1130511269615927332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1720439936224313406) (lf 118759604289568) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7896026205551489900690) (lf 711652309108768792) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 864791189248278582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 118758396264486) (lf 3375413) (lf 3375413))) (node (node (lf 29140078370853) (lf 98967589650476) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 1130485979237498892) (lf 4362575925) (lf 4362575925)) (node (lf 7449927751) (lf 1108016360619688046) (lf 7449927751) (lf 7449927751)) (node (lf 3260771) (lf 8781695121958818873412) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208302727) (lf 1597518) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 7084333437505344225310) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 882790749182656534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135041812513980596) (lf 140747420729364) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161191059) (lf 107214061289518) (lf 14161191059) (lf 14161191059)) (node (lf 16308920467) (lf 819749695013699628) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881943) (lf 137999849750566) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 17181638688) (lf 3227913) (lf 3227913))) (node (node (lf 10330428900450345598984) (lf 7895990173451506008088) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543157) (lf 105558351380544) (lf 4362543157) (lf 4362543157)) (node (lf 193520556818464) (lf 1130537660042870852) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408193) (lf 1153049059096592422) (lf 3408193) (lf 3408193))) (node (node (lf 8412526040113757855906) (lf 116559910174766) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532543) (lf 1044920335097200652) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 972867688592605192) (lf 1908841) (lf 1908841)) (node (lf 3342703) (lf 1062977069904658536) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 138550679928886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806208975238511067168) (lf 1130504671069667342) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 139104127639725) (lf 972885280778911752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520453) (lf 878300893987373086) (lf 11342520453) (lf 11342520453)) (node (lf 1062952877763674276) (lf 9297978755151535980574) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339946054) (lf 10402267168) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986913385) (lf 140751985098774) (lf 7986913385) (lf 7986913385))) (node (node (lf 954862087250813060) (lf 107215269199936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6936804533563976614036) (lf 7896026214343152943150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 138001057775664) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 9076545771971115532324) (lf 3440927) (lf 3440927))) (node (node (lf 1302683) (lf 1134990677303214104) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 137997836353544) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8929278100447367282850) (lf 129756868862060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408207) (lf 1099008059235991600) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630618117) (lf 10603749406) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 14362001484) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 738675560972320788) (lf 1630403) (lf 1630403)) (node (lf 1958125) (lf 1071933684510359564) (lf 1958125) (lf 1958125))) (node (node (lf 94567463469188) (lf 878301994170105896) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943850287122169870) (lf 774711499985092648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 138005084799008) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436585662906428) (lf 1098969576328445984) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100615582834823) (lf 100065759117336) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 7822239241346715402292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 138005219033136) (lf 1663131) (lf 1663131)) (node (lf 3309863) (lf 1153030367264423972) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293663) (lf 95668786282536) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564851) (lf 1062934733338279944) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 140754334580840) (lf 16443613413) (lf 16443613413)) (node (lf 3490139) (lf 9076861034940148318264) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 1130537656821645332) (lf 1630279) (lf 1630279)) (node (lf 8389566549) (lf 1153011674090078222) (lf 8389566549) (lf 8389566549))) (node (node (lf 783713206178758790) (lf 94568939356204) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369121227842879528) (lf 1134999473396187176) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9003002018649834291348) (lf 138003206144036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 1107986671322202144) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 9297870665461944008728) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 100060793208886) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054863) (lf 140749837656120) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 972878685722312742) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414891845003001860) (lf 11543347244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 1130493675819008012) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 140754334679156) (lf 6912794663) (lf 6912794663)) (node (lf 3211625) (lf 1153055658179723332) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 7895990176750040891422) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 118757658902550) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 1044953870738718740) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029715) (lf 819754099167117364) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638464533) (lf 94563100852268) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1130511269750145062) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 1071986461069115424) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 810731502253277208) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953443865) (lf 963875879816708160) (lf 35737953443865) (lf 35737953443865)) (node (lf 827459) (lf 118760544624710) (lf 827459) (lf 827459)) (node (lf 3547567) (lf 1153055656166457382) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 1071941932861472780) (lf 4228243487) (lf 4228243487)) (node (lf 15638257833) (lf 1153011673687425032) (lf 15638257833) (lf 15638257833)) (node (lf 3408249) (lf 1108015265201700972) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 9076861061328427384936) (lf 90117)) (node (lf 88859811120682653817520134) (lf 116560312827956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 140754333827084) (lf 12953575583) (lf 12953575583)) (node (lf 9224444023324234301610) (lf 8707610875103090622472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 40134926082057) (lf 1597536) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416811) (lf 810734799580200990) (lf 59926672416811) (lf 59926672416811)) (node (lf 128656485138570) (lf 1130533258909286422) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986667575) (lf 8781388851895389683734) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190675) (lf 107214463942708) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 963864884029276204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1044926383417786406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 1108016358136594464) (lf 3211535) (lf 3211535))) (node (node (lf 119307280490633) (lf 819738701508034584) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719541) (lf 138546787237964) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876163) (lf 1130533262130511942) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 1098979471933243440) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 13087473688) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 117660629778496) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 118757658837006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135037413930598572) (lf 1153030365385375752) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2885804043) (lf 107212987547678) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 963857187447865374) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 138001863180320) (lf 5704933395) (lf 5704933395)) (node (lf 1693418338862825528) (lf 891802890870751264) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47830836387863) (lf 116561319460936) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 7896071250339426730030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765570287955020955674) (lf 14496784432) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293473) (lf 1044925280483147812) (lf 3293473) (lf 3293473))) (node (node (lf 86441664234464075638292494) (lf 98966650126366) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499763) (lf 85221278351368) (lf 499763) (lf 499763)) (node (lf 7047258149) (lf 138005219836022) (lf 7047258149) (lf 7047258149)) (node (lf 3342675) (lf 140753863868464) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 786510) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336097181701) (lf 882790749048438804) (lf 42336097181701) (lf 42336097181701)) (node (lf 1941737) (lf 9076861010750892507148) (lf 1941737) (lf 1941737))) (node (node (lf 9961448981879698046982) (lf 1135014319756378152) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1071961176664260774) (lf 810740296735686696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237829) (lf 17181925408) (lf 121510599237829) (lf 121510599237829)) (node (lf 9445872513900345000124) (lf 127550328537120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 954862082686812212) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 1130512370469748792) (lf 8389402717) (lf 8389402717)) (node (lf 3457325) (lf 1153049058962374692) (lf 3457325) (lf 3457325))) (node (node (lf 319523) (lf 11274911784) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 1130538755527983112) (lf 1466523) (lf 1466523)) (node (lf 15369543845) (lf 1108015258624950299) (lf 15369543845) (lf 15369543845)) (node (lf 3440993) (lf 8781541999571487998020) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 6715389548831227346974) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217821732469624815622) (lf 738675561106538518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727329169461) (lf 972885281181564942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9530605704) (lf 810743601377476654) (lf 9530605704) (lf 9530605704)) (node (lf 3691421747) (lf 783720899605282860) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 140750642249760) (lf 3326211) (lf 3326211))) (node (node (lf 31338296188951) (lf 6420241640352802766872) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953558553) (lf 100062001201206) (lf 35737953558553) (lf 35737953558553)) (node (lf 778271) (lf 138003206406212) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 972885282792177702) (lf 3359035) (lf 3359035))) (node (node (lf 99517145063557) (lf 138550008840236) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058221) (lf 828747552983023628) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 1044909887320227848) (lf 16577847527) (lf 16577847527)) (node (lf 3195245) (lf 8781695123058330501190) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 1153056760375722092) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 105565330604086) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581121) (lf 85221680873486) (lf 1581121) (lf 1581121)) (node (lf 68726792429613) (lf 891787497708060680) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79791760605869319544422404) (lf 16913031292) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052438445024641036) (lf 1130537656955863062) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 135805189939383) (lf 9076545764274534137878) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117108257235077) (lf 864791194952532022) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 963864884700430380) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441764505) (lf 1071947981182058534) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277077) (lf 140753998102560) (lf 3277077) (lf 3277077))) (node (node (lf 972861642219094152) (lf 864774696573861912) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 698134917183275016) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892547) (lf 1130537660177088582) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 1044942872669356080) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 810737553325326360) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 639048) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441906360) (lf 1062934733740933134) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449731119) (lf 9003056017858387312648) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 774711505823563816) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 1134993975838097438) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 16846094368) (lf 14295916691) (lf 14295916691)) (node (lf 206715971502136) (lf 1098968476816801824) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 84023517546404981246148614) (lf 117660831105102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 95662746730542) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 129752774836272) (lf 1810587) (lf 1810587)) (node (lf 3260709) (lf 972878685588095012) (lf 3260709) (lf 3260709))) (node (node (lf 855771350710796430) (lf 10603823134) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 882790748243132424) (lf 417835) (lf 417835)) (node (lf 7852564549) (lf 1130533264412213352) (lf 7852564549) (lf 7852564549)) (node (lf 3408215) (lf 8560172056890246201400) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 11677491246) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 138552693194836) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 118757658886164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990771) (lf 828740400520101902) (lf 1990771) (lf 1990771))) (node (node (lf 10671480971) (lf 810742501865848876) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 819747496393097256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 137999715532836) (lf 134704738771093) (lf 134704738771093)) (node (lf 210014640652350) (lf 135247849455648) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782145159) (lf 6641539518842936737816) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 1135006070466150452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 1062950677531951160) (lf 16980353237) (lf 16980353237)) (node (lf 3244337) (lf 9076897052742051069988) (lf 3244337) (lf 3244337))) (node (node (lf 1400995) (lf 11275075624) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 698139315498287116) (lf 2056347) (lf 2056347)) (node (lf 7047274567) (lf 140754334613612) (lf 7047274567) (lf 7047274567)) (node (lf 3539297) (lf 1071975471724216388) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4765048839) (lf 1597516) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 774706003769131038) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 117661100425350) (lf 85222217875478) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104664461493) (lf 1153052356020912142) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570224147) (lf 95668450951214) (lf 5570224147) (lf 5570224147)) (node (lf 16308936883) (lf 7896017206044386557996) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 140748495478820) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 127557845188640) (lf 3547567) (lf 3547567))) (node (node (lf 31337759285257) (lf 9297933715856727310360) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 1135007169977630774) (lf 3825655833) (lf 3825655833)) (node (lf 1585320401457348640) (lf 1130533261996294212) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522875) (lf 1108004266729979942) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565637) (lf 11677532206) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592311) (lf 1130512367516958732) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927)) (node (lf 3211631) (lf 9076897071433748742214) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 116560447045686) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 1130494775464869902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13429720636300764741676) (lf 7305739390291907379208) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11342520455) (lf 783715955963707422) (lf 11342520455) (lf 11342520455)) (node (lf 90673421238057828838834188) (lf 7822239229252087496734) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028197556239) (lf 137999715434528) (lf 61028197556239) (lf 61028197556239)) (node (lf 1112522164304265398) (lf 9076626829067826954262) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954846693886673028) (lf 963877534855512118) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025301) (lf 819750794525327406) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374647448) (lf 1130538757541249062) (lf 119311374647448) (lf 119311374647448)) (node (lf 3424537) (lf 8560036937906308562980) (lf 3424537) (lf 3424537))) (node (node (lf 972878684850651272) (lf 83568118824984) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101716973658265) (lf 1130484879457419272) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925283) (lf 140754334302278) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 17181638704) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 107212584845336) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 16912449608) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 140754333843470) (lf 614467) (lf 614467)) (node (lf 131407344877742) (lf 747674506507845644) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887797121270128132100) (lf 810740302842593320) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 6641602578033813061672) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 138004547862560) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 828753594659684384) (lf 2072701) (lf 2072701))) (node (node (lf 87421443301511) (lf 94568200896536) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 963865984212058158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 134150821412912) (lf 2056403) (lf 2056403)) (node (lf 3211559) (lf 9076626836764408348708) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140077751713934) (lf 10603986974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 138003205914632) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 1130537662458789992) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 1044953873154637880) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 6420223629252828135454) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561454579844) (lf 1062934734143586324) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577880275) (lf 738668407435853838) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745353871) (lf 878307491996762156) (lf 11745353871) (lf 11745353871)) (node (lf 35737416605737) (lf 954855485617012776) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 891802896575283236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249050817) (lf 1044936275599491104) (lf 17249050817) (lf 17249050817))) (node (node (lf 7896026202252887867526) (lf 711652309242986520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 7896071254737473241142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338127) (lf 1130537659237564472) (lf 6510338127) (lf 6510338127)) (node (lf 3391797) (lf 1044926379994775590) (lf 3391797) (lf 3391797))) (node (node (lf 88253503491431971867082756) (lf 100067101294636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 85221546655756) (lf 4362575917) (lf 4362575917)) (node (lf 7449927719) (lf 1130538762373087342) (lf 7449927719) (lf 7449927719)) (node (lf 3309923) (lf 9076843027138708570180) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355786375) (lf 14228414548) (lf 13355786375) (lf 13355786375)) (node (lf 11745468587) (lf 783713201681711134) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1130511268676403222) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135041812513849524) (lf 8707601874500905631764) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12013723795) (lf 954870335063883822) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 819749695282135084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 828753601303609382) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 1071984262045827104) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345582600) (lf 6715425574329711493144) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638497305) (lf 963875879145537600) (lf 31339638497305) (lf 31339638497305)) (node (lf 193520556802080) (lf 1130538759554515012) (lf 193520556802080) (lf 193520556802080)) (node (lf 3473729) (lf 9076861025044543668262) (lf 3473729) (lf 3473729))) (node (node (lf 8412490009117514285188) (lf 117659421818926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 1130531059214909452) (lf 4228309039) (lf 4228309039)) (node (lf 7047258153) (lf 8560027915313891016712) (lf 7047258153) (lf 7047258153)) (node (lf 3482023) (lf 1071984269159415912) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 12885491776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806208974138999439392) (lf 882790748645785614) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16980484325) (lf 8781532959386884407304) (lf 16980484325) (lf 16980484325))) (node (node (lf 92919001325701) (lf 878301993499017246) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062944631225090188) (lf 864777994974527518) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339945998) (lf 16844718112) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913337) (lf 9076861016248450646038) (lf 7986913337) (lf 7986913337))) (node (node (lf 1237015) (lf 107215269232704) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 819750796135940142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 107762541953072) (lf 761939) (lf 761939)) (node (lf 3473695) (lf 1153012775078117412) (lf 3473695) (lf 3473695))) (node (node (lf 1269907) (lf 9298122867041077215256) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 738675560167014408) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1876069) (lf 138004548747372) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 1108015258624950320) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 13087522846) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 786508) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 1130494775867523092) (lf 1663171) (lf 1663171)) (node (lf 17248936169) (lf 1107962482066194444) (lf 17248936169) (lf 17248936169))) (node (node (lf 1171471) (lf 92363808899107) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 6715398561528040243240) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 135250333057056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1711436585126035516) (lf 1107976775717404704) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118207768879239) (lf 105563317338136) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730988573316399126) (lf 819754094670823476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956932425629850) (lf 17181925424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326247) (lf 1044953871812460580) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293657) (lf 98967321215016) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564843) (lf 1130533257969762312) (lf 1564843) (lf 1564843)) (node (lf 15906676933) (lf 1071986464089030764) (lf 15906676933) (lf 15906676933)) (node (lf 3539291) (lf 9003083065844430651448) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543577607) (lf 13087719478) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 756691603649003550) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834058006599) (lf 1130538756333289492) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389566517) (lf 1153012773601722382) (lf 8389566517) (lf 8389566517))) (node (node (lf 9597722761) (lf 107213927055404) (lf 9597722761) (lf 9597722761)) (node (lf 1369129474381430828) (lf 6641611587432091074604) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 1044925283906158628) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 140749836845088) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 6420223625954293252120) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813353) (lf 963870381587365942) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 140754334187576) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 8560118003799113007142) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414894044026257412) (lf 11543363628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107757) (lf 747682759690207244) (lf 8389107757) (lf 8389107757)) (node (lf 16040927463) (lf 140754334695542) (lf 16040927463) (lf 16040927463)) (node (lf 3228009) (lf 1044953874094161990) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 9297942726354516951070) (lf 15772016811) (lf 15772016811)) (node (lf 1477237857281687620) (lf 138003206029334) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 974963) (lf 9003074038853966594068) (lf 974963) (lf 974963))) (node (node (lf 46732801122323) (lf 878301994975412276) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864357) (lf 94563235069996) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 891803996086911014) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244301) (lf 1099008059235991584) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 7084369463003828371480) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543145) (lf 5235114056) (lf 4362543145) (lf 4362543145)) (node (lf 843811) (lf 138003206422598) (lf 843811) (lf 843811)) (node (lf 3178821) (lf 882806686598234160) (lf 3178821) (lf 3178821))) (node (node (lf 30239724216359) (lf 105565196386356) (lf 30239724216359) (lf 30239724216359)) (node (lf 516143) (lf 1130534357749841932) (lf 516143) (lf 516143)) (node (lf 15638241449) (lf 747672308155727880) (lf 15638241449) (lf 15638241449)) (node (lf 3424633) (lf 140753327816812) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 1153055660595642472) (lf 90119)) (node (lf 88859811120685952352403462) (lf 117659824472116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 698139315632504846) (lf 12819292335) (lf 12819292335)) (node (lf 1941613) (lf 1153012773199069192) (lf 1941613) (lf 1941613))) (node (node (lf 9740061028098481635332) (lf 16912449571) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055082509) (lf 7822230222052832739358) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1071941933532561430) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896983) (lf 9076536757075279380502) (lf 7986896983) (lf 7986896983))) (node (node (lf 117108257235091) (lf 954870335466537012) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 94564443078700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1130531060959739942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 140753461166112) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007061) (lf 9297978751853001097240) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974313) (lf 117654187327566) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876131) (lf 1071965573368102982) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 1107986671322202160) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 756694357796782104) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 12885688384) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 138003205963790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1957999) (lf 1044953869933412360) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 954870333990141982) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060971) (lf 1134993975838081054) (lf 61026184060971) (lf 61026184060971)) (node (lf 102158438002440724053245970) (lf 108862053597216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 206716105818168) (lf 1044925280483049504) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 47832447000599) (lf 117660831105096) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 95662746697774) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 16846094384) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 1098968476816900132) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550798358) (lf 100066161770526) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499739) (lf 137997836484616) (lf 499739) (lf 499739)) (node (lf 7852630117) (lf 17181638683) (lf 7852630117) (lf 7852630117)) (node (lf 3391829) (lf 140753998102576) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 16912449614) (lf 31339370061833) (lf 31339370061833)) (node (lf 55531042086981) (lf 1130511268542185492) (lf 55531042086981) (lf 55531042086981)) (node (lf 2105581) (lf 1153055654421626892) (lf 2105581) (lf 2105581))) (node (node (lf 9961593105863866925062) (lf 783720904101576748) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1071952929991475342) (lf 7822230227550390878248) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 747687708499165220) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445872513899808129212) (lf 129749620228128) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615985488007) (lf 10201333784) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 963869282075770932) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 138003206307896) (lf 6241820749) (lf 6241820749)) (node (lf 3457327) (lf 9003074047650059616292) (lf 3457327) (lf 3457327))) (node (node (lf 417827) (lf 11274928168) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 140747891343368) (lf 2056371) (lf 2056371)) (node (lf 1892455) (lf 1108015261108060268) (lf 1892455) (lf 1892455)) (node (lf 3473761) (lf 1153030369411907652) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764852231) (lf 1597512) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 7084324430306089467934) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217821735768159698950) (lf 1130493676490096662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104664576213) (lf 972886380693209102) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 878300895061114926) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 810742495758942252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672326) (lf 1130534359360454692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3350935) (lf 118760543928352) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301641) (lf 6715389545532692463640) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 1135007169977614390) (lf 4362543159) (lf 4362543159)) (node (lf 14967038111) (lf 1044942876092203076) (lf 14967038111) (lf 14967038111)) (node (lf 3391803) (lf 972886382303821862) (lf 3391803) (lf 3391803))) (node (node (lf 125906229469349) (lf 98967723868206) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 1130504670935449612) (lf 16980091061) (lf 16980091061)) (node (lf 16040911047) (lf 1071931485487104008) (lf 16040911047) (lf 16040911047)) (node (lf 3244397) (lf 9076843028238220197958) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 9076897093423981297774) (lf 1106053)) (node (lf 100616656707719) (lf 12214403126) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356228145) (lf 137998239006734) (lf 35738356228145) (lf 35738356228145)) (node (lf 59930162339885) (lf 1044909887320358920) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9740205152083657170950) (lf 756694358199435294) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 90671650296583557193433100) (lf 7084369466302363254814) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124504285601153036) (lf 1130538756467507222) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 135805928259798) (lf 828744798566744086) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117110136316053) (lf 878307492667850806) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447589) (lf 810743595539005486) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564376788) (lf 1130534359494672422) (lf 14564376788) (lf 14564376788)) (node (lf 3162391) (lf 747687701318516772) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667668) (lf 7896071238244798824472) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107875993) (lf 1130480481410842632) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892515) (lf 1107994370387132486) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 118760543928368) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 878300893584719896) (lf 872488965) (lf 872488965)) (node (lf 31339370061863) (lf 14227767368) (lf 31339370061863) (lf 31339370061863)) (node (lf 1597507) (lf 1071941932995690510) (lf 1597507) (lf 1597507)) (node (lf 13503516619794991923246) (lf 9076842994153359736840) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217674763) (lf 878296496611885096) (lf 42334217674763) (lf 42334217674763)) (node (lf 25841409253391) (lf 9298113863140357341214) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 127553751547936) (lf 16309215443) (lf 16309215443)) (node (lf 2072827) (lf 1107975676205760544) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301523) (lf 1135023667417153620) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 1135002771931103278) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 138004547862576) (lf 1827027) (lf 1827027)) (node (lf 3309861) (lf 8560118002699601379364) (lf 3309861) (lf 3309861))) (node (node (lf 999886538786652302) (lf 10603839518) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11584834534455200006170) (lf 1130511267736879112) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7852564517) (lf 1071984265065775208) (lf 7852564517) (lf 7852564517)) (node (lf 3424599) (lf 9076680890955053170744) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 13087653934) (lf 13221601413) (lf 13221601413)) (node (lf 89462576903014139050622984) (lf 14362083414) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 97926681115941660810297348) (lf 138003206012948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986913395) (lf 1062927584633028622) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222795) (lf 878300894926897196) (lf 11745222795) (lf 11745222795)) (node (lf 26941189365801) (lf 7896026211044618059816) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 828752501791981604) (lf 134704470204565) (lf 134704470204565)) (node (lf 210014640521278) (lf 17180262432) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6715326495144419672198) (lf 6715326495137909162008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 864791188845625398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16913244372) (lf 1130533261190987832) (lf 16913244372) (lf 16913244372)) (node (lf 3309873) (lf 1153055656032239652) (lf 3309873) (lf 3309873))) (node (node (lf 1466531) (lf 138549740404776) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 1130484879725854732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274535) (lf 1099009161364930670) (lf 7047274535) (lf 7047274535)) (node (lf 3162467) (lf 1108004268743245892) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597689991) (lf 1335374) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 6641611579735509680158) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 126457193447558) (lf 137998776008726) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104664330421) (lf 1071938082556870676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659219) (lf 107214061240366) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 810742497369554988) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 140754334023716) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 130856380121120) (lf 3178761) (lf 3178761))) (node (node (lf 31338296188937) (lf 7084333434206809341976) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737953542185) (lf 963870382258569270) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348640) (lf 1071964473856475204) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3350935) (lf 140751985229862) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 11677564974) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 118757658820620) (lf 4362592303) (lf 4362592303)) (node (lf 15503777959) (lf 738665108900970504) (lf 15503777959) (lf 15503777959)) (node (lf 3244399) (lf 1153055658313941062) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568160) (lf 85221681004558) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980484331) (lf 8560117987306438590472) (lf 16980484331) (lf 16980484331))) (node (node (lf 92919001325703) (lf 878297595452440606) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 7896026205547059920926) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 91269867290656) (lf 61029271330887) (lf 61029271330887)) (node (lf 135805122822326) (lf 972885281718435862) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 954862087250813074) (lf 100066497658934) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 819750794793762862) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564376728) (lf 140754334040102) (lf 14564376728) (lf 14564376728)) (node (lf 3359007) (lf 8707610890496253411364) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 1134990677303197720) (lf 1269787) (lf 1269787)) (node (lf 106115288604825) (lf 1130485978969063432) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990851) (lf 127557845606504) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 1108013059601662000) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 107212584878104) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 639052) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 698140415546802196) (lf 680003) (lf 680003)) (node (lf 16040960233) (lf 828739301008474124) (lf 16040960233) (lf 16040960233))) (node (node (lf 11610988683) (lf 878300894658461736) (lf 11610988683) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 7084324435803647606824) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158341) (lf 130852286480416) (lf 64327135158341) (lf 64327135158341)) (node (lf 1711436585663037532) (lf 1044926379994693664) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 100615985504407) (lf 95667712540696) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 7084369478396991160372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 138005084799024) (lf 1728667) (lf 1728667)) (node (lf 3227943) (lf 972885282657959972) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749209) (lf 138549069316126) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548443) (lf 1044920334828765192) (lf 1548443) (lf 1548443)) (node (lf 15638241477) (lf 1108013062084804712) (lf 15638241477) (lf 15638241477)) (node (lf 3440987) (lf 1108004267937939512) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335497) (lf 6641584558137745408030) (lf 101716168335497) (lf 101716168335497)) (node (lf 125357547602052) (lf 1071941933398343700) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224480056519836713138) (lf 972867688995258382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938911371) (lf 107213927022636) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215908654132681343016) (lf 963862685005971496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9002984002601856041108) (lf 1130512369127571492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249042624) (lf 1062950674377408544) (lf 17249042624) (lf 17249042624))) (node (node (lf 7896026205551489900678) (lf 7822131139562495524888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 864791190456238134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1107986671322202139) (lf 794719) (lf 794719)) (node (lf 3424565) (lf 1107976775717486630) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414894044227608610) (lf 105564659515436) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389140541) (lf 137998104789004) (lf 8389140541) (lf 8389140541)) (node (lf 7986798663) (lf 140754334629998) (lf 7986798663) (lf 7986798663)) (node (lf 3342691) (lf 1153049061109858372) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 783713201815928862) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 891797948437413910) (lf 40136939708425) (lf 40136939708425)) (node (lf 1103514964915290292) (lf 8707691946493453205524) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 1135002774548742190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7896026213243641315372) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1130504672680280102) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 1108013059601661984) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 7084360455804573614104) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 963875879145553984) (lf 3825639465) (lf 3825639465)) (node (lf 843877) (lf 140750642962500) (lf 843877) (lf 843877)) (node (lf 3506497) (lf 1153052357631524902) (lf 3506497) (lf 3506497))) (node (node (lf 8412526037914533249156) (lf 11677728814) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 1062934733606715404) (lf 4228309023) (lf 4228309023)) (node (lf 7047028777) (lf 8707601867903835865096) (lf 7047028777) (lf 7047028777)) (node (lf 3252619) (lf 1099005866923688040) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 12885524544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744825) (lf 1130511268139532302) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676909) (lf 1153029265873731592) (lf 15906676909) (lf 15906676909))) (node (node (lf 11342651529) (lf 878307491057238046) (lf 11342651529) (lf 11342651529)) (node (lf 1062952877763674252) (lf 864777995108745246) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644899552838074382) (lf 101165472088096) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986815033) (lf 747687700647411744) (lf 7986815033) (lf 7986815033))) (node (node (lf 17044108140563) (lf 107215269249088) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 864786790799114286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 138001863180336) (lf 761931) (lf 761931)) (node (lf 3490079) (lf 828752495148138532) (lf 3490079) (lf 3490079))) (node (node (lf 1269899) (lf 92369580261406) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 1130493675550572552) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7315726437) (lf 130856380489838) (lf 7315726437) (lf 7315726437)) (node (lf 3195219) (lf 1108016358136594480) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 16912449612) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728707) (lf 85222083657748) (lf 1728707) (lf 1728707)) (node (lf 1958121) (lf 972885281047347212) (lf 1958121) (lf 1958121))) (node (node (lf 43432789794827) (lf 107213658587176) (lf 43432789794827) (lf 43432789794827)) (node (lf 131404458746023) (lf 783718698971414568) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308434414017740820) (lf 138005219033120) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088509751603462204) (lf 140748628738080) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118209782161559) (lf 10201137176) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 864790090944610356) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 882806692436803640) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 140751985213476) (lf 3457321) (lf 3457321))) (node (node (lf 1297071879269629976) (lf 100066832859176) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1564827) (lf 1071941932593037320) (lf 1564827) (lf 1564827)) (node (lf 15906676901) (lf 1130534364192292972) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 9076897063737167347768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 12885426211) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 7822176178857304195102) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630151028807) (lf 140754333892628) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852564565) (lf 1062927584633159694) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171597) (lf 107213927071788) (lf 1171597) (lf 1171597)) (node (lf 1369129474381430824) (lf 7084333445201925619756) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 65426781003847) (lf 1130531060825522212) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 118760409694240) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 6641584554839210524696) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 100062001168438) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815)) (node (lf 3473719) (lf 8707691956389057855526) (lf 3473719) (lf 3473719))) (node (node (lf 99517413531813) (lf 116559775957036) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559221) (lf 1130494775330652172) (lf 12953559221) (lf 12953559221)) (node (lf 16577798375) (lf 747672307484590088) (lf 16577798375) (lf 16577798375)) (node (lf 3309929) (lf 1062968272603676742) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355901063) (lf 786467) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 6715425577628246376478) (lf 1417261) (lf 1417261)) (node (lf 1477220814650114056) (lf 1044920335768289302) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 974951) (lf 9076861015148939018260) (lf 974951) (lf 974951))) (node (node (lf 46732801155093) (lf 878307492533633076) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 94563235102764) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260685) (lf 1108015258624950304) (lf 3260685) (lf 3260685))) (node (node (lf 119307280507017) (lf 819738700165857304) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543129) (lf 6443089992) (lf 4362543129) (lf 4362543129)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 1044936275599491120) (lf 3195205) (lf 3195205))) (node (node (lf 88858040197222780681601030) (lf 12080185396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516127) (lf 1098963530625744908) (lf 516127) (lf 516127)) (node (lf 128108541542568) (lf 6789149491433807593480) (lf 128108541542568) (lf 128108541542568)) (node (lf 3449251) (lf 140753462034542) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 9076870070726705397868) (lf 155659)) (node (lf 100617059377319) (lf 12080382004) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 698140415144149006) (lf 12819292319) (lf 12819292319)) (node (lf 68726792478765) (lf 828737101985349640) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740205143286557491204) (lf 16912769148) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416805) (lf 7896017198347805163550) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 1130534358420930582) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986667575) (lf 747680004737122326) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 1135006073083625524) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593222676) (lf 1135001672419491884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 1062940781927301158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 1108019656671526944) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007049) (lf 864774696171208728) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 1135023662652194900) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925351) (lf 1130534361642156102) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 891820483057057840) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 774708756306296856) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 138551351017536) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922748) (lf 1044920335231418382) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449960527) (lf 140751984984072) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 1134996726899245086) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 963857187447881758) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 138001997414432) (lf 14430150867) (lf 14430150867)) (node (lf 1693418338862825528) (lf 1062939679260966944) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47832446984211) (lf 138551552344136) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772796951) (lf 95663954657326) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 127553751547952) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 1107975676205858852) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798350) (lf 105563719991326) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516147) (lf 828747552714588168) (lf 516147) (lf 516147)) (node (lf 7315693637) (lf 17181925592) (lf 7315693637) (lf 7315693637)) (node (lf 3539285) (lf 7305793459875714990136) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 11677319203) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 117661971955796) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734412128261) (lf 891797948303196180) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105577) (lf 6051198666989325418510) (lf 2105577) (lf 2105577))) (node (node (lf 9961593105864873598986) (lf 783720897659125804) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071961176664260750) (lf 9297969753449839362088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 1130494776941264932) (lf 134704738771141) (lf 134704738771141)) (node (lf 9335178535360133824700) (lf 130849266073632) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532423) (lf 138548666662936) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 98962489589812) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 1044936279022436408) (lf 8389369941) (lf 8389369941)) (node (lf 3178801) (lf 9076861023945032040484) (lf 3178801) (lf 3178801))) (node (node (lf 1351843) (lf 116559507521576) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 140754333794312) (lf 1400987) (lf 1400987)) (node (lf 7449944167) (lf 1130538762238869612) (lf 7449944167) (lf 7449944167)) (node (lf 3490145) (lf 1044953873959944260) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617434119) (lf 1335372) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 774706002426953758) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127008023044231) (lf 747682760361295894) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104664576181) (lf 1044953870336065550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 810742496027377708) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 1107975678689460260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 1107994367903711264) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 7084324427007554584600) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772715033) (lf 963870381587415094) (lf 31339772715033) (lf 31339772715033)) (node (lf 14967029918) (lf 1130531062973005892) (lf 14967029918) (lf 14967029918)) (node (lf 3440955) (lf 1044953871946678310) (lf 3440955) (lf 3440955))) (node (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 882790748511567884) (lf 16980091053) (lf 16980091053)) (node (lf 16040911015) (lf 1107960283042938888) (lf 16040911015) (lf 16040911015)) (node (lf 3309933) (lf 1153049061244076102) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1153056760509939822) (lf 1138821)) (node (lf 127005875314855) (lf 12214435894) (lf 127005875314855) (lf 127005875314855)) (node (lf 35737953509409) (lf 738675560569667598) (lf 35737953509409) (lf 35737953509409)) (node (lf 68726792233005) (lf 140746615554056) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9740205152083657170948) (lf 774708756708950046) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 90673421238059478307651620) (lf 819741998700740638) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197556295) (lf 140754333909014) (lf 61028197556295) (lf 61028197556295)) (node (lf 135805928259766) (lf 1107967979624464406) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136283269) (lf 107214598111286) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 810743596881182766) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374647448) (lf 1130537658029604902) (lf 119311374647448) (lf 119311374647448)) (node (lf 3211543) (lf 6789149506826970382372) (lf 3211543) (lf 3211543))) (node (node (lf 7969822186296669536392) (lf 864774697781821464) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703145) (lf 698136016694919176) (lf 106115288703145) (lf 106115288703145)) (node (lf 1990891) (lf 1130538759688732742) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 1044943972181000240) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 819744752580083736) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 14362001480) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 1130534357884059662) (lf 565315) (lf 565315)) (node (lf 16040943791) (lf 1153049057083326472) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206988890263601156) (lf 783718705078321192) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026049810471) (lf 9298122870339612098590) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 138004279394336) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 140748494503968) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834835) (lf 86871619387416) (lf 100615582834835) (lf 100615582834835)) (node (lf 65425170161703) (lf 954858784151945262) (lf 65425170161703) (lf 65425170161703)) (node (lf 2056415) (lf 130852286480432) (lf 2056415) (lf 2056415)) (node (lf 3326245) (lf 8707691955289546227748) (lf 3326245) (lf 3326245))) (node (node (lf 999903581552459926) (lf 116558836432926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 891797947497889800) (lf 1564861) (lf 1564861)) (node (lf 6778560549) (lf 1130534363923857512) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 972886383511781432) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 138552827412566) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 1044920335634071572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986896979) (lf 1107963581577822222) (lf 7986896979) (lf 7986896979))) (node (node (lf 10671480967) (lf 819749701120606252) (lf 10671480967) (lf 10671480967)) (node (lf 35737416622125) (lf 864783493874843688) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 882795697320525860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014103650366) (lf 882806686598234144) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7895918115861830975622) (lf 7084261376612771282968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 864791189114060854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1071957876786708536) (lf 1826911) (lf 1826911)) (node (lf 3195187) (lf 828753594659766310) (lf 3195187) (lf 3195187))) (node (node (lf 1351717) (lf 95669054717996) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 698140415009931276) (lf 1548349) (lf 1548349)) (node (lf 7986864231) (lf 1130537662861443182) (lf 7986864231) (lf 7986864231)) (node (lf 3195235) (lf 140751985475652) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134560903) (lf 639043) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 6715398556030482104350) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 1130504671606538262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135041812513980628) (lf 1107966880112705556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013707411) (lf 107214061273134) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 7084369473998944649260) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881991) (lf 91269867372582) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 135254426697760) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598996) (lf 783709903146827800) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542169) (lf 9298122883533751631926) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348640) (lf 1130534361507938372) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375425) (lf 9076843010646034153510) (lf 3375425) (lf 3375425))) (node (node (lf 6641602578041397330052) (lf 11677581358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 138003205947404) (lf 4362592287) (lf 4362592287)) (node (lf 9076870068535266164902) (lf 6789140484234552836104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 1153056757825585222) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 127005875298439) (lf 12214599734) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806208975238779502624) (lf 137998239137806) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15906726061) (lf 8707691939896383438856) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268778629) (lf 810737553727979550) (lf 10268778629) (lf 10268778629)) (node (lf 846771849111306380) (lf 819742000042917918) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 137999849668640) (lf 61028197523471) (lf 61028197523471)) (node (lf 1112522164304265398) (lf 1044953870872936470) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7822230218758660702340) (lf 1135007172595253302) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 819750794927980590) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564360344) (lf 101165472088112) (lf 14564360344) (lf 14564360344)) (node (lf 3408159) (lf 9002758795676143108132) (lf 3408159) (lf 3408159))) (node (node (lf 253979) (lf 963853888912998424) (lf 253979) (lf 253979)) (node (lf 864792845495992488) (lf 85221278220296) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990819) (lf 138004280311912) (lf 1990819) (lf 1990819)) (node (lf 3359055) (lf 140753058463792) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483134469) (lf 10940039198) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 14227767372) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 1130485979774369812) (lf 1614019) (lf 1614019)) (node (lf 17248936173) (lf 1062926485121400844) (lf 17248936173) (lf 17248936173))) (node (node (lf 11610988677) (lf 819747502097350696) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122169894) (lf 774711499716657192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158293) (lf 138004682096672) (lf 64327135158293) (lf 64327135158293)) (node (lf 1711436585663037500) (lf 1062940778772611104) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118208171548823) (lf 98966247473176) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 819754093328646196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 135250333057072) (lf 2056395) (lf 2056395)) (node (lf 3260711) (lf 972886382169604132) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793625) (lf 94569274638376) (lf 53328528793625) (lf 53328528793625)) (node (lf 2056381) (lf 1130531058946473992) (lf 2056381) (lf 2056381)) (node (lf 15638241445) (lf 1130538761970434152) (lf 15638241445) (lf 15638241445)) (node (lf 3473755) (lf 9003074058645175894072) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 6715371534432717832222) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026937276495052932) (lf 1130534358286712852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007157) (lf 9002749776382260445198) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 94563100622883) (lf 96217938911367) (lf 96217938911367)) (node (lf 11215908654132681343016) (lf 92365419773992) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9003002017000365523092) (lf 118758262923300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 1071957873766367264) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 7895918115857467949080) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 9298023804341949300790) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 1130538758749208632) (lf 6510338079) (lf 6510338079)) (node (lf 3522869) (lf 140748628820006) (lf 3522869) (lf 3522869))) (node (node (lf 88255274378863047984037892) (lf 11543314476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 738675560435449868) (lf 4094074925) (lf 4094074925)) (node (lf 7986798631) (lf 1130538762775740532) (lf 7986798631) (lf 7986798631)) (node (lf 3178857) (lf 9076861041537218084932) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 7822203200455068467230) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1130512368188047382) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135041811574325428) (lf 9076626827968315326484) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 819749696624312364) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 882796796832153638) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 140753058463776) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 810731500911099928) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 954868680561950784) (lf 3825639449) (lf 3825639449)) (node (lf 942181) (lf 140754334285892) (lf 942181) (lf 942181)) (node (lf 3522881) (lf 9076897053841562697766) (lf 3522881) (lf 3522881))) (node (node (lf 8412526040113556504708) (lf 138550143057966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516151) (lf 1130533258238197772) (lf 516151) (lf 516151)) (node (lf 13282128667113555558440) (lf 9002749773083725561864) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375481) (lf 140753059381352) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 12885540928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197728441) (lf 891797947900542990) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980484269) (lf 972886380290555912) (lf 16980484269) (lf 16980484269))) (node (node (lf 756688309476966532) (lf 107212987498526) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709974640019669132) (lf 9298023791147809767454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 138001057775648) (lf 5839167571) (lf 5839167571)) (node (lf 7852597305) (lf 90163174998048) (lf 7852597305) (lf 7852597305))) (node (node (lf 17044108140551) (lf 963877535526600768) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002839869819446395028) (lf 864786791067549742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761883) (lf 108862053597232) (lf 761883) (lf 761883)) (node (lf 3522847) (lf 891802890870849572) (lf 3522847) (lf 3522847))) (node (node (lf 1302559) (lf 94568603549726) (lf 1302559) (lf 1302559)) (node (lf 864792845361676440) (lf 747682759421771784) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7852597349) (lf 138004682965102) (lf 7852597349) (lf 7852597349)) (node (lf 3277139) (lf 140753461166128) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 14227767374) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 137998641790996) (lf 1613893) (lf 1613893)) (node (lf 2105583) (lf 972886380558991372) (lf 2105583) (lf 2105583))) (node (node (lf 43432789794823) (lf 107213658619944) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384938639) (lf 783718700582027304) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509764628) (lf 17180131355) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141304224719069) (lf 101158828245024) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 100615985488019) (lf 10201169944) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 98962489540660) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 1130511270958104632) (lf 6510321749) (lf 6510321749)) (node (lf 3375405) (lf 9003056033251550101540) (lf 3375405) (lf 3375405))) (node (node (lf 1297089471455674392) (lf 105564391079976) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 2056383) (lf 1130534357481406472) (lf 2056383) (lf 2056383)) (node (lf 16443547845) (lf 1099008061853302892) (lf 16443547845) (lf 16443547845)) (node (lf 3375457) (lf 1153056756886061112) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 7895963155152276619294) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435608825863) (lf 82465519788054) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564533) (lf 140747018207246) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171593) (lf 94568939520044) (lf 1171593) (lf 1171593)) (node (lf 1369129474381414440) (lf 783720898263105580) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 47834326425623) (lf 1062939682415673380) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 1071964470836232224) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301653) (lf 7084306412609045069848) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 1135007169977581622) (lf 3825655861) (lf 3825655861)) (node (lf 778319) (lf 1130512371275055172) (lf 778319) (lf 778319)) (node (lf 3522871) (lf 9002839861568947552294) (lf 3522871) (lf 3522871))) (node (node (lf 95119098552453) (lf 117659287601196) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559213) (lf 85221546786828) (lf 12953559213) (lf 12953559213)) (node (lf 15638257863) (lf 74770012176392) (lf 15638257863) (lf 15638257863)) (node (lf 3342697) (lf 1071975471858434118) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13356032135) (lf 1335392) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 810734799177547806) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 1130531059885998102) (lf 5302231115) (lf 5302231115)) (node (lf 974935) (lf 1107967979624333334) (lf 974935) (lf 974935))) (node (node (lf 46732801122309) (lf 107214463893556) (lf 46732801122309) (lf 46732801122309)) (node (lf 64324987297813) (lf 963864884029259820) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 118758397141030) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 140753326932000) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007063) (lf 819738700300075032) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825541145) (lf 138546787237960) (lf 3825541145) (lf 3825541145)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 1062950674377408560) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120685952419553314) (lf 12080218164) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575607) (lf 1130537656284774412) (lf 12953575607) (lf 12953575607)) (node (lf 7449976939) (lf 972868788104249352) (lf 7449976939) (lf 7449976939)) (node (lf 3539321) (lf 1108019663248212084) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p32984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b439d876d0fe144e62da84c922711d8e4098763075944d60e1822f226945862e8849708c1457e194913689b3072483844d589aa149c26c515d87be0a5a22bc43708ad456e06287050f1145661e082c0a1a7080416e8731a1a61cc28abc13d0d1945562c0868ca2a70ffc1a583b1084145462f0825921e11c36400870ca29f0ca4101514d886e013422a408d83860232309c5ff0c25452e073812aa293177c84851478b161634014433f867e0f328a2c4310662448c89b912ba2561e2a852c4390bba42928a1c8030f9e15f210fc1c9043d43c62da85fc811f13341898674811b175c8784001811a00040475141868a087a89fc42f0066113289ec177213d44e621b9138a1b309ec1e6477da1b21df21c0c40f070144ee328868ca273014422b51378386176410150a98bc242a2870c1c302ca0ca4870808ca26b0a9c100513385460362898c78b22560802897c049217544b6006801d0b7e131c22b47858f0a059440086ed011544ae3de87388b1f178c34b84f18b1e18ca276c4f109da14ea283c2a904011416282852d0a0d44a603f9082a24f19442df8598a18f16fc26390c6a05f10dc81751258662444a891c5d509c6118a890c7dd01161bce3de86f2a23f05f4037809e86a717a4039846e86a30d441dc8352a23b16cc2fe50bf838242fa889c1c32225446e0e182a70402030c88cc7350e0b1fd43825117802200340a65115838608cc10090df0115444e2e68067040544460e180e702be0ca4101871182561cdc3f78710864701e4236431f86460ec418f507180fe41c2234c1370aca140a0aac4f308d105460aa801902a1443e7848eaf05fe39c2886c1c7009607ba885c3ef0aae42c233bc37f06f625d2339c6770b0219ca3a1c7f30e8544262e181f6a20f194433851058b7e19c2881c40506951f7e3b687de83af070401b828b03ad1a5635686d48d231a442c48694a2030724110c5eb044143fe2009080a1fb20743b5c3ad0ef21daa87dc33521f3205c3adc7fd0eb543de347868d06921402254c4a90ca943d60e582750051434602f90d0a1e740641ca8110a1e30cac10150ef88021082876c01b0b3143ae2ec846188621182007c43708aa003c24150e9886201ac23150e785ce0f32872c1c90bce1662871c1c302c20cc404290e18406437e81586eca1bb09542f380710439436e04487278e4e436640186ee8e971fd43a550d78bee080486ad02b0fad434e4008746a1a310c42308089219f1e1440086eca19b1a6465c50cb84e60b02864c6591589431e21b804708ad194e2cc86af0ca614ea835c1c120d6076a862c3ed08251fee40586a50dcf1b9c3fd444b885e112a752c8010f093a768628e9d1d6a08947524e9d847a08c474e50c59d3e3b0c1158eb0a1870cac56450c18382075a85fc2f90b4600ec0ec50bd8cda1b0a85dc0ed022542e623f8541091540c62039030a16f065c1fa8121034919a60cb83f90182069a332c6690cca166285ac67f0d9142ce1ed860f0d7542c62b78417215f1f1c3e48774835f06640d741198a7e15a208ac11500220462215c1c7008a1704188825b03e910a621583af08511b7602884528db7002c36e86da88e301f423850ad8ade1b3c855d01b0f7d1c4e3fe871288e310e427e85e908e142a60e4834304ae087a853c5a303ad424621c9090a14b13cc237509586924252851c2ef07993dae34e8f6aa1430b9c1a6509f81da054a3b0c7ef0ec111ae21c846aa13b10dc0e3805300511c2640187088fd320043f4509b985e30b429d50998b86014c22a47818f7a1e0284bc8030e4d4256328869288d713d423550938bbe4232848c4f508dd03be07783cc8e5f03b40278317022d1b96372872e81530674054508f887211aa846c43908d9422e2f682c2a10710e484546eb8e3e15bc37587ca8e2b420c38a50298c4a0b1a38dc6e90e351e6e814879aa11717b423650898bd6087a843c1c904414216076814ca107204c3df410b820a042c014508184e60b1a83fd06f0add41f60e485ed044141ee25384d6a0f31dfc37dc7f50df541de1f084268f2f204c3cb470b8fde1c2a3f2c7f50fc941d6328866e8eaf1bac3ab46c58d5a1b12839c8030ef941c62f6821e8f53204c3d446e98dd21e6a3a0c8090e8141be40387c08f5f1f243d7506d8dce1eb2835c7810f7a1cb2834c77d10061f62833c6ab06561a82832c65b07b21ae2831c7550ffa202a408c81110261d42830c2730585417e2bf868ea0bb02ac302904ca0b7178c3475059a036201282bc3df084141561ca8420a0a70e4480b505186aa0f04165504f839607341e6504ba0961052826c2730539412e20d86cea0930fac81b5047a072104a822c1dd07c60a5a3a9c8090ea5410e21d843d0a75410624f84e6a07f0c2481d503d85ce40ee13983e3079940e64038770a06f0b8c19a5035871a0642819c10d032540c60cc8135035d40be2df8456a05b1c94815c8010e611f3640e84130eef1bac3bb46d98db21f342be50298fe62062813c6cf05730ae440c87458fe61d12812c5630d9d06c60cc81b0a047129c26948079012201a810c76f203f204c38a501d90361c763e4871ca037204c4085019871e405e1ee8420a02b0f8c14c5013882e106e40888130edd10662a9856e8743106c1d084188ae7065c2ab83ef034915c62b985190ae1180e30183c70a75) (ReplayFast.packedGroup 6 0x390c7fc91c322fa3f5c01c8f9b223e01147a391c9050a16bc8f387290df6037c73491df814202ba8e1c7db1f723e6c111825b04c209547a390031ee6168c8f387252056448c8c2c0df1cd11f6e8e18ff920061a7c80490c71fae46147f484730fb546168f58f7300e2420a3edc0df1cd2400c80591df1f36091c8f48efd081e18fc2fb90070fb60aac8c251eba0063e6c12380df1cd23bf420791c6a3d3470c80185c70b96401c8c58fe8a33f467c77e51e7806e0a1486051e5807a0be40ec51e380ce0ca410151e189ea457a8efcff90b42167c7eb90c7201147762e081f4a3b70b9c202834ea3b3149428151d78afe4232811c10d2045475609880f4a3a708c41538abca3a301bc0bd809ea397097c022807123811c862db81f28dfb100480c4579a12e472a0dec1a101420a1401b80610382039c05786f70dfa1bfc38086d70e421cb40618579037a0b4486051cf8e521bec05751cd80d6176428351cb8fb217da8e4c23d044a08e48018f7321523ee28e3c063054e17348695193a3263f5a8e2d0032387191c80551c18bc216dc8dfc21f043a07d481e81f2a37b0eec14e51bb8b8607ca8dcc04503dd1cae385872aa36f173411b8200a36b0afc2f39086a12b17ac84a51b3871610828d8c3ff084546be2b6879d0f81456e03291610556456a8d6c2e7063146ae2f5821ca35309ec2cc40c98e02031e0648005018d469e07a8028a34b19fc4cb4aa78342138c55351a386921a428cfc061233d41e620184268167169c0508039051202cc83c844aa343133c08b519f834203228a7c067229d467620084248fa318043e8519b820e03d28ccc5ab0899465e1538200a32b011c8c9c5b508a943de15390f6a32317742fe518f8356101c2048218a303100c0d55177966204a458b513b8bba44ea871d0e31e5a3c3c1188f1ca05f115422985bf09a51336266902ea2bf01cc847514580e642f289accd319aa14ea828c40520a144c63708738a257446c2d0803d0fb241cc2265127836a2502891c063054e1734100511b8b4217da88cd12b226d44562dd8454a1ef031488c8200a1c7438c791822d1e25438e11a82471e194386385800aa1af17b423750bd8bbe11ba85ac5eb21ed429e02d90e2a09301b48464f6b80c6446a409c05d2229202611990e0900706e488548018b9a435a3fec59d23011fce2e891308fdf3dac7ac46038d62180a3eac05922ed1f4e02e91348fa310dc89347c980d645123e3c43122451ef6035915e8f77070485347b98d5a42f23dbc55b2169069e0cb81a683ab07040ea41db8382076a0e9c1c103a507660e081d8889310bc224444f885e113a3bcc359209106a60cb81a8834b065c0d241a3832e068a102c1c3040907f60e181fc88c710c42314201838608020ffc1c303fd119621884648ebf1de43af471f8ef21c7a3cfc7c90f3d1e563e487c68edb1f243ca46e38eda1b8a37ac76d0de91d9e3de87668dc31ef4370478b8f7a1e2a391c7bd0e451c1e3de87068dff1ef437f47938fe61e4a3c7c7f30f1d1cf63f9873c8eab1ff43aa479d90121e7236fc8090dbd1e4640487908f43204c3d0475990261d623b2c7ef0ec91c863f787208ed3200c3b442e590060b9237cc8030df11b5e40086d68afb1f542be47b38fa615f23d8c7d10af9148e3dd85228f471edc29147a18f62148a3cfc7b90a451e763d98522894b1e8c25247698f3a12923b3c7a109491d963cf84a4875b1da41d6474f8ece0eb236fc76507590b963a782e480171b7c00546d78dae002a370c6e100151b8e371800aa2c301948b0513780d644da191c439064544260e39108a1bb072486e44a98d5e12a20ebc5a903ad43ae03590ea8cd3158433450bf848242fa36ec4370db9415e200905688d701f4235509180fa424207ac19b01e919563578654843b072410e421b8392086a241c43b090515ce0dc857283ef071c0fb41f5838e07d20f8c1c703e107ce0e381f28433072410c4453886e114a361c6ad0d851b0635686c088df10e423742f3839a0bca0f7c1c703dd06b60cc81ac836706640d941ab833206aa363c6ad0d8d115621b845488a310dc228508980f64222854c07b215141f603f907ca13310dc84c518d87820eec1a642a1825a00a214dc29b07660a8286bc23121ad462e03991898bca42321a9c43909e60d4a8c3c5bb229940f6202903ca30b1d2c16e518380e209548a0473b8eda1cea8c0c2470bed453e11a914ea2ff0cf41e650d783860aa486b50d5a1aa17da8bec047223d42b62aa90ac8f5b148c3d684e6a11307241a49088a2f707241a285eb043545060e4914082ab17a40aa47a590121e928bcc2f502011136217844c8407070c101514f838617348a75131838645841599130844301ec0e48349044141c60e490708a0f070c28347b58992061428947ad8f5a1ff43da5071868641c28bbc5cd226945d62d085c70bed023e32885bf011d45062f59140a2e717ac34647df8dea1f7c2fb51718fbe1bd28b1c18122c545be86f8084a2db1cec2be876d0fa9452603e91488f9f18b42be87eb10061f3a888c067222145ae2ef846d887201cc23647f58bfe18b23f1c8030fc51c0640087008fdb1fd43f651698512169c24386128e23017c0ae80e70e21459e39882d8a2cb007c06c47118662138c3889136a1a7070c86941838306458e021809e8fe3)) (q (ReplayFast.packedGroup 6 0x482e34086cca4130e54214520781a60b1a902c045013d480e04e80e28f5f1ebc40d52018bd211b28ffc5c103e147f60289114a02f0ffc1c19016a3f7132c33951f9809e07ba8f9c11b23cb19e41a751c5840e0b028e0c5b703e1423e03e908ea36b17d4717519f87fe0e2c21251998b5e479a8c9c5b722fb01140f9516580b2021287bc16b23ca433e3938000a01717641005009a1b6479a16ac27d05a9401e03b91b4a00701d48b281569ff300c486d8e428fab15940d747a380f2462239fc4b9233112062cf85f685631f742fb42ada0e601740e180330b421b6c226844b0902151424d86e90f450a462d180310b9a016437786ed212e40ac3dd81d90faa46dc10182e307ae0ab415887630e7e0a427f4c18502293f5e02581f29f730be40e94dc78b86371a7cdc23b0b5a0bfc042872703b10b7602782dc9ee715940d84f47843a40f410f4e9b80f60d0c10f4e7d809e170418b81f488a701342294e438b46479a3edc3ff20a5001e003863f201512562e584770062030e2d184ea801f00cc0454007a00e1f6c0039003092a390c00780c31e8e3e6c734c5a30b8e15e48f34e31805a15de02c8088898703b4187811681873fe406186f30fba39a2061c4c31d36030c718857700ba017c7b98e7d1fd13bf627a90d69cfb17b48488ff88aef003c0618e31092a390c01687db0111130e00780c31c621254721802d0fb6016c2bb8ff90de61f742618f471cd3003c80380072006171c3ed85f72236166c2cf8fd72012131c6e3c05308ad15de867808a89d71f7c04444c3800e400c2d180c31c62016c00784951c8600b43ed80890dde425c8f38f9a801f001c80184c31d3613ac7a385a3001d13ae0618e31000e400c23c90991fad130e0039003018638c423b8fe908d63fe2007c4951c86030c718802d0fb6016c00790cf0109003e0618e31000e400c23c8fd71ff211dc7f484951c8600b43ed8dc71b8a1bbc3769097205607642bb8e69098613ac846857f0b0e003a261c4c308a21b742df8e7d05fe40222bbc0072006401c0618e3100fe01e42bb4e69818638c4003900308ee423c7f445779ee615dc73444eb89de13ac29d4495800e400c3ed80c31c62125423b84791fd23fe47eb804d229a4264229859b0afe16fc7a384b30992424480480311cfa3a6c17f815d01ce1cae39581d89b871f743798000892b12543ed80c31c62037473480590112401c00390030b8e1f6c37987dd223617dc7eb859b229915de15991b68a0f132436e4495818638c401880331e8e3f5c2e1914c881b16d48a64007800e3e6c3ed9007018638c46e38dc50a0e3fa402f849522fa11d47218ff91fae00b489c8e7d0aee1bbc37690972056028c7b985e100ee1e4c7a3828523ce074c2d682f9201210347dc4577a27239f40618e311c8600b477e8084892b401c2838fe90ba2030c718805f1f361f6c24a8fd70b6a15dc7b982a904021ce4379914d011200b47214577892a3f5c2838fe9018638c402f80070fb6371c6e280770aee1e4e02982f68aef16d48a68e431f36030c7188f4700620224377909705360a148f381d3156e16b412b90091f720be473e84cd80a2133224ad0070a0e3fa42e880c31c62017c7cd87db1b8600cc8688089091e125437786ed20e6425c8158ea50146118c7b985771e8e16bc8f38701889a112c2a2849f091a1e4c3d145778bc216dc12985fc8a0f47d4003440d84ae447217bc2532381028e2e98506800f3e6c80380c31c6239a415580071f720bdc815870101463dcc8548e9b233e125c0638fe885ef001c7dc82f7018638c47cd80590fb6401c3768089010a15dc72180a1081a39f48e2815d1fd23a6c2e88497215243dc7b9440d818638c48c98fd708ea10347f451938b6a014422a4577a2fa3fa40618e31081b3fe48a4919285ef030c718802b006200bc7a38e7d05bb09742db8293861e07d2003c0c31c62001c019802f1fae39f489c8ff8818f01fc84940a38ba61f4a004c2fb23e5001e7cd90071b861f6c15580c31c6247f402c91fb0dde1bb4378874b23f21c0406380c50012001c051909705b20b741e9840f081a158c366881510361d0436f871d05260bdc0d281d9064e15dc17251fd818638c47cd9007055601643ed802d014247ec376870123f203128fdc0c31c620224042816502d63fe474d8e7d229244e47f484751fad47e60618e311f3601643ed9007092e47e47f48e9b2126059403f80851ee61bb42e9902b0fa547e624b8fe900fa424a8fbc5af089547d62ef8322a3e716b40ec51f185ce0d3a395c72b020145f60618e3122fa11d40268fd68e171c2c39b51ef86522b228f6c08923d7437c10051e98b6e17f277ec1671df947262ef85fca38b030c718815d1d3645247fc51c38bc217f28c9d0cf1d3546162f6821ca2fb030c71884752325433e0b08efc8fb7030c7188f9b04924712383d0cf010d0b6e038809e8187038406182230fb63ee412a8f731f3645f474d806704c2400c2e6825b1e8e390c01b82850f761c9481591972309030e8be8e9b1c863fe43ed8fb9030e3e6c06f8e691dfa028403081a12386003403980711fd23dcc15385d901863dac383822504621ce43a68f47200608142db832503e60e7413e840b05b5470e7fc87db1f72061c77e80df1cd245f474d8e431f36458c04f8e7d008a056c0de8f46a2fb) (ReplayFast.packedGroup 6 0x72401484370872160c96a8bf51ad2360401c92dd19be07cc111825104a62ee46d4847900be4b862e592df8b4213aa96ec28510894b5e21b8d690b5e0a1401c84391b0222b412c8bb908ea4b5a96dc4391b0210dc6b4847311a94b5621b843925a60a1c2d488db25aa2f9c5f4803f0c7a2fc42e5847325b308f42bc87baa5ab121c96a52d780be402296ac4370c7e35d2969c583087210dc969828910894b4e0cd8be717d22f5c2d381f30446093c128825317c62e2c5f8803308f2017c2e585f70fb21f7483986f3089a022c259815902d6044c5e552d197f22fd42ce83b5078e0a745ef819b077a06745ed82c3055223241438bd7038e42740148be708722fa40358473100123260cd819d1192231401452cf850e2f5a966c1c903360674966822304922e2c02280290b0607ca966c19d033642745f385c703924b2c01484390b062fa40f9847304a217dc5c587dd0066017c3798088a59706740cd909d17ce01140278b8b179611e489585f709721f745fe86f30b8200040b58be3049e4b223dcc54b07ca1ee2964c31103e14b16103838d04d54b0e0e581c90581051e0a0814700514aee1078266a57309e4163448d8a82123295ac61b0c2a166294fc6670cd6166293dc55524fe42ac2b6525f880e15940a481aea4b716242bf8674a4b3101c09a81aaa4af159409b81aca4a7159409b81aea4a3101c0a281aa8e2b1c542b852498dd6069a91ec207058927f64fe925f135148ee2a0923ca423082413142c9871a083413142c585920eec16250b38a8242ca905c541247e42ca8c6c55d24f52e06202820716bb46341614b598d9a487c59fc37124b52ca633f904095af106c3664a2d81ba0b1a4fec9a9249227f491d42b98c560ae436849fd965227f41d883af07ba28cc92b8a0d071628c42ab9253100a406c1fe92ba93fb2ca44eb8a2d23662e04214842706ae0e441f4840113fa2d7456b8b27167e158c92649fd96b227f25c0d1b3170249445064b81a3662e04200841d141a46cc4e0868113d60b340fd8f851e9e086e2f5821a970346cc210905306ae27f41eb8b5917022d7456b865b0ac60b8c0e8921106052d665068b5907ae0fd4171920b060607444e0520ba5721d425afc54320c92d6632d8a329653275c1f091b3032e1b4c214921b084e0e441f489fd13d628341eb8563258528b64eb839516524a7451683dd13f928b61ca91b308420ee44fe8a31256a28cc50685570a86483440a8807244a1ae492c8a2c965328c496292c1072a4a748d983fd0aae0f5c0cb8b59241643f440a881704e21d4c3ad86e7253e2ca25accb5f1626150c832880520362d6481252c7895e03d2962c55705ea0e541d883af07c228cc2a183fd24ae4194506880520364aee36686790cfe4aea961c27121f94b062009054a57f0f8436252ab8ac60ff434392aa884b0f741c88424a57b01dc10c52bb945e04f41a7502587fa409295cd01b24154ade1eb81d106ea0c1a95ac3db14654ace2de81f2a563100482950fd8d020b8c87e86cca55f0824109839a860309fc18052ad868601ec842523ba47626a287cd0f90da14aae09492a98da240740d45029817640a2953c07b04314a962de81f08e9f1d6c3a75063a0c60c0a951c3ab06054a8610382c2a53f0b8c1fb865b06be1a0418186a30666073c2f881f904c94a763698428a5370e44214520b8aaa482a94cc54921654a5e1d5827f06054a561d38302a5270e9c182448d88fe1232948c2132205185e30e86170b3149862ad9260a51f19fc946c3f10d994a2e1b690c4a49349244d451b387fe46ca944c7af09cd4a1e1c48420a50b07741748318a5071efc940d01b24ff1554906527d8aba406c93dc3fd24c149de05b9276a4f3077418c5277816a00a2823d0470d7149d62b1920ca4e7104c938d0390d7549be23f84888eab0f643aa526d87ea1574094868303520cd43ad8718a4d7179c10d526980ee0b1a924d24924bd499e25580f4a4cb08a47a9526381c20a72930c67f0d99497e50d81b91461497640290648eab0c143aa880b0d71493e0ee831aa493158c1fe923b07be49248cf8427085210041ab8391072a493c50652498da648ec924838b0722283492b8a32a4934924519525b8cc21a92924d24907be10841ff8a0d24af158c9068815100e28c4929c54320ca27f25acc62b16b149261ef842107fe283451983df08420ee42b183fd241a1a0440a8817100e1d6c37392532492495c5185259821a195c18e52578a8628b4086831d0632195c0ee86b913820e8c1b4925583f60cca929c3df08420eec32c85470d6a181414c81dd0d4a49461b489c0a49f27f44e089eb249b0b8c34081fb06661d6c40b920ca4971a043525249a0ae27aa923c47f09354916086831ca48701dc014475d8e8a1d7291dd23b1279490630f86c4a47f203491ec7950ad148ee0db8a30a4730dac340920d0cb24882902c25b240948de2a390648e371c6c24d521d8d0e0b8c90e523587c2486a919c3fd0d9a40740d352318abe11fc915522f8c561b3a916c815100e4192915c6cf0f36126a914c321244f0f0414c52258a8e196435c5223a0b21ae2910c6a5243f1b9c40b476d8eda206a90ed0fd0da1486e2008426a43310041635217898214ea908d2110ea148562af845b0d0e127c27252138d0e1b32908d01b2419483e2af920d87ee))) (q (q (ReplayFast.packedGroup 6 0x1f9c3c0844a8fc3174421882890bfe178457f8ccd1a7a16dc2d39169090e16643f088d70c97192c36c4aff8bc20f0c29a90a922822bfc2db8ba78b324b2432a4aff8a62116429a8509199e318c673848709c62bfa579c013002a0f0c29a805319b64b6c6664ab98de2088c1e383bd0fca0b0c29585310a7214d43018485002600541e18ab915e610fc96b823d04722ed45d392db8bc216d48a08599223a1952579cab917160a241da83c7053a23745d54ab9878e0ef43f280df058d1bc61e387e5054612141da829d0de200ac57992db1716011c0228be7259e2f5c2d38ab8a5e3425c3a452db85120b643a487e3212e45a40eb92d7a5ae014c0238b9aa5af2eac0228cce95e72fe45de8289008e4b5c6b646f1878e0ef43f282c3058e0a8c242802b0de24b3c96d85a9157343043a6c7290e960b62378c3c7077a1f9416182c7090a0ed414e804f033a066c84e82a3005606649788ab90de22bcc14482d90e921d343f186f322d20214621815902ba05ac6388d3d259b0d0c88b4af397ce11d497946f1833a066c84e80890dde1bc4839874b05b20a245f38bcb0b4e1cfc5fe92cd17e2094c2f0911c95732fe46b68289090e2ae40f18207049e2b9c579835f1a9d4bc60ce819b213a017c97992f125d63612979d2eb17d14bc614482d90e921f8c8b48d5d25d717b419152db805614e4298852b0a6a4b3c5eb8ce325b60b643a4874d0fc61bcc8b48ccf00a230e4977808500be4baa977c19b033205640b5815d199a318c1a1814ca5db155c92452eb864644d296dc5c50bda17846698cdb00be167423b84eaa2e345c404447e58fca06740cc92cb81b2038a56fc05d0145232602d815d22951f961da83c7053a121446492cb259e1f9406f8bc90556273a3f2c485008e0ed41e3829d11924b2c9678adf25b6075c39487e50e9645a497480df18354ba615582d8a5b7011c66792d7890e026455c4adf808e2b7c96b8cce95bf088c023823d044a2b7c2438d6511b233da965d2cf17f2338c96d92e9177a011c6b68487157208f411292caa5d34b6c11d89b6a5b72fe4015822303ae1cb437992db008e01445de8c5525bb088c29c85310a5614d40ce819925ba459496fc0d921354b760b38cb4a5b72fe446e8d6c91930ed41e3829d0336067484e88c91ada23dc5fc52d385122762965cd0b1b5a23662f0821c919306740cd909d090a013c022802b076a0f1c14e85ff11b24b4c5f38b8b1796169c4648bdb043a17142f08bf104924b2a464c22f11914b4e14492d325af121c56fcadf0c562bf2969c2891756370c67b821d0bda17846ae8d6508ee092455b4dc3855208bc55848d9809e01140ce819b213a088c46c828911ee2eac6218dc319ee0aa42e9805d05b21cc41004dc3844606740cd909d049e094c69e8d6502d6171c9698dc30ff94b4e1de83c308ee35746b0907d21ae17b484892d189e60d3a47bc28911bb121c4ec48d9844617fc0278045033a066c84e802b17ce2e2c5e585a711922f6c1298bf10b8e4b2a464c19d03320aa42e9805d04021cd439c87ed0de618b45f680d91792125c8b28be902ba11ac5e74485876a0f1c14e819b077a067424288c9038e073c84e88ef11ee00a421c92dd11b20a249698bf917ce2fa45ed92d105860aa45f8825f171611d447648d988720f1c1de8bf51b7635a46c088d90586341c154884c91b3174401c822304a2094c5dc8da908ea017c96f48c9890a0ed41e3829d03360ef40ce88d911920b0c0e48029259e2112464d2cf0336067446492e911ba36ec66f82a91a0e0724014858b25b608746d4822325ad2376464819d033203640cd819d25ce0724014843711b94ba6464819d03322fe415580d917914b3e97492cf17e94ba6142828919bd4b9e97382ab054e342a973c5390a6214ac29a8c1125cb0aa484d52d5833a066406c48d9876a0f1c14e8d2b11b22f7a242c3b5078e0a742428d2b17be23dc46cccc90516066c0ce88d9090e346c21b80290b0a115247bcbdf1a56066c0ce81c7213a00a468d848710d523be0cd819d25c9121624283b5078e0a7496a819b033a4b74143828917ae071c014858303e6088c144843917d206740cd828717ae42745f38bdb078e0ef497382c1179223dc153860f11dd4b9e03585d901be2e2c019847523d923de5ed83c7076a0ef429582c117920a9c31f86c511ed47b60ce819901b20a8c8f652e583e6071c2c18028a5bb0ed41e3829d25b9236e1f7841491b3066c0ce88d911b600a246ec19911ba236c44880c11836121c5e452dd833606744218845005144ce899822504762e7a899ccc5045e2e6a3ccc799047a08c4662479999b608946814485833606745fa84850052071c66f8285076a0f1c14e8842890b0ed41e3829d25aa341c5fa8625033a066421b84391ad2360401c85d900d6121466f82850b5e089486087990e49121668384391b0201ac2ec84371ad200e42c1819d033207cc0fb8223090a36a412f8bb908ea02243768799a056465c1009133185512161118d070872360403585d9086e35a401c83c7032a0ef423985a125ba4b943c0878b089a112c23084630a8a121424f85590f3a1e6424d80bb054e0b0442652e58e72448c971c0df18554b7621b8d690872360423985f10446341c0358039177209ac18783110112314c6df86ef20e61cfa96ac19b033a) (ReplayFast.packedGroup 6 0x2ba07cc237015f420c677405583da349c05882bf00aa00ac6918005078e0ed429580af0c062e8c23c84771a36347c0298051052e332461e8451098e192c0ec872d0de603e42c386230c8a1b0a301c0470086346c61e84731a3e326406f8c15012e06640a78c6b02b60684497414f8336066427a814e857f16842d18d1b00a6332202ac0b10056004c00a8d2303da349c002819d0332166c2bf85bb0b7a16e468d8cc91a66180c37d8ba300aa11e437f84b3021611343c186f50dca002468b808900ba016c15f472780be017402d8d1f19de41c463546ff9a4e2e8c23c8cc90dfe1cb40ec800905ea3fa468b46ff8de6022402f805b1a3e424463546fb9a66332468d83b50a560f0c29a8043187a135c19084b905fe280a301ccc91a660904121822b1a2e2e8c67791830c051bde111824b0486345c1498cc88163348c0f68d27000a445468d819d033602c401484391a3e1b5e23980ae8163001488a8d1b08be07b46938bdf038e07246648cef045602bc2398d1f212246241918c6b1a5e305403380b0815f0664057464b8992131c61e82ff1a65180e34c8d36890b0bfc428445f833606748a342bf98d64ab467741ed8c860012058c5d301420acc10087350e0a031424b908d1a3d02be4fe8c98800b121405780051a36014c0238cc9174602c411182430452349c67781c18b6a470a058c3b5078e0a7424280af1a562f7c0028d1b1a46014c0288c3d008e00ac0e08d271992075c39686f305162e8c05880f91a3e11dc4eb40f9a12203e2058cd271992075c392902b1746171405884771a3e17b42f48cef1a6e01743408202816333241458ba3033606640588ab702b2057495d814d18d507060298cc91a562f7c0eb872d0de61c948158051187a011c5d1802b002600540cc81ed0382347c2f085dd00be33bc69b91370e2202341928c6b1a2e05fc88b41c18b6a332469581d70e5a1bcc39285a9038230f40f68d1f0c7a10c469585390a6214ac29a86031a5e16642ff85d10c9507b68a480f98de231aa059c727010902c686781d6800b02bc5ef8d2b090a0ed41e3829d0b4e121c07c828b1992348c0278c3d008a2e8c21f802b0a5614d400280b108961dec3c1902b0dea02cc0f885c11a66135c25c8a368167013c61e80451746066c0cc8223000205640ae816b18d6345c88b814f049e0c9427a8cef226e347a058c47908ea02cc6934005808a2e8c0f181ed000a11e423a8d272392347a002c045174600ac225877f0f061bec37a82bf010e001405842bf809e30f40228ba302ce326207cc0af17be34ac24383b5078e0a744ec40b3a126347a057c485076a0f1c14e80b317ea117c6b482bf1772011496788dd25c636040228cdf0b5e07040218c53085e00ac0508065015e025c37b86ff12661b5c39680f903b523de0cc87e091bb46240598485057e2ee40228cdf259e117c6b48bf51b7623748cc87290e964ba497141bd82b606f246ec3c7077a088c112823d1a0e36a42f0821d20920b1a3f0c9fd19610afe059848508be35a401587e11b52092423c88dd11ee360415f8dbb22ea0c8c3eb85ed20562b7c68342bfa5aa0afc55c8d0691ef11e4124819d0332017c2e580890de603648f687dd1a0e45d415f8dba91bb02cc242845f1ad22fd43f08da908f209242d08c2b1c621bb43798d9920561f748918d070bee17242e58dc51b0213cc86b47e18c8e372222fc02b00a6011c02892cf19be2ee4629823b08be36643788c810fc236a43dd872520562374000808508ee01746c08efd1a0d23760cd819902b205ac88b814f1a960c9427a83431b0244dc68347e180561bc464091491b02017c042816719611bc602d815d0109117e11d86ef212e43042cd85ad1b7e366422ec4c708a102ce05983b5078e0a7424286f10fc20a2446e83b5078e0a7424286f1016623dc3f092d7172e46245d781cf051206644fe80e325aa276c15182bf08be11745cf913304022bfe81681d691ef1f841448047008623dc96b8c431942026404b89b71266089411c823d02b633dc69e8d65215231c2579cca508e632b23f0c02b1716011c0228be7259e2f5c3f085a7047a1eec84b87d923122fa423985cb0bed02ce37880b315e646245f44af381661bc4242802b0fbe1f8631e8bf081671bc4242802b076a0f1c14e87e115e6017c05987df184e4b5415182bf1a0608bc2ec820123da1ccc23a90971aca075c0298cda8fbf017c2ce824908ee172c27540b3851200ac05087df016635940298cdb0476473c0eb40b388ea02ca3efc59d049211dc2e587df1c612bce0159189051235f41248af30dde1ccc3a482d905462bfc0288c4725aa307c891916519f605740b585e7210e31d41a18d4095ff3574243847915f12bce2ce8539033614c42958535033a41cc84b81d7226a42746ae848708f2112a55cc05d0b9a47b246bc2ff13a11f960ce8199057e03623f0c63d0de102ce24380b28de312140098015076a0f1c14e85390a620ef429583c30a6a180c3f282c30de2088c55c823b0492091457987e119c636b446b8d4e95e70f0c29a8bd717e22f8c46bc5b70bc245045d347e18a5614e424285310a6a180c1e383bd0fca0b0c3788223157208ec124824515e60b1c0158013002a0ed414e82890fc2235c969848723ea357246bc8dd1ac91f863f08d650b4e45a424384750fcf)) (q (ReplayFast.packedGroup 6 0x11cc6bc4055800a190c570819d03362adc014800500a2256c0f68055076a0ef447886390c8a2bcc12a8251084633ac69b88d295e70f1c1de82c301be4b9c42648f1833a066c55b802908720014028895b03da088c02a83c7076a0ef413e829704a22f245798d5d19ee18e41618d6d01be0aa44788c1a979318e421c8d7d1a060f1c1de82c31b5a037c1548c2711e3125c4784af388720f1c1de86390586037c97388ed08e633ec60f8d8522461cc49744ae1833a066c55b8029087200140288be912b62f9c0cc864317e211cc6ac4ab7800a014402a83c7077a072431c82c301be4b9c424495b8b7623ce023845483db07b402a88f3038e07243cc883c91e723cc02880550a720f1c1da85310a5614d40cc8e43008a0a5c6e68ab7136e36744ad899d01be025c60789fd034211cc6319135029e335a4adc0511c860ed41e38045052e37344db804300aa256c1428bca92b72adc6e683b5078e01447218045052e01545708be711e6014402a83c7077a066406f8097179227f42398be917da46240a78bf9058e2f3c155815b12b52ade6e683b5078e01447218045052e23cc0f680551f722f4c65082850c961ca43a58ab715e646246888cb525d2302a7dcc045192137360288e43008a23cc0f68055047a3734648819913f937363cc90831b99390e4798055033a066c014883f0b0610e40f68051046208f4123845f0332027c7dc89fd1b9a07d47f4847319ee390c69e4fe999f6390c6a04dcd847a37342398cd29f73117c6488c95193a07d4721c387043d36265798ca091e701446c48dbb11e536260f68bf100aa0f1c1da81c70026072414b8cdb0f320a146c448f3800a18e44794ae1850a26da479c1ed00a2015400288f31c8607b46d68055078e0ef41638c2705562b82721c0df00a12b860f68dad17e2014402a83c7076a037c8c2821d184e35f422f8497008a0a5c66d828515c123ce6d68d65078e066c1de852b0a6a067468182c3055226e43cc822d0b7a01140fa8d47005210ac1878db109ae313c25c88f29c63192c2d185789b9b359411e8cce91df01144774d9d9b3a2f9a69bcd371981372664882391939371661382a71a05370e66282a7181d36ee0cd819d086e011c0144d9d850a333a6c6c231107d36260cd819d115622b401440b381663ee2675c28519d535d61c982628efb14e41e38531077a14ac29a819d03320b0c96f44498efa11226acc9fd17a523768c8850291af19045e246fb8112437c05140f980ba45bc051405180a2237468880e280a303e40f6805517e2237400283c703360ed41de819d1afa1bec16181c900a235f45da8d6508ea235a5ebc2451a8d235e0cc8bd68df703e40f68bb511ba36b45f880551ab2072446b8d6508ea1bec96a8c2691af01545f88005078e066c1da819d00a310dc2dd909d00520a5c02888d708ba365246bcc4f19b60a141da83c31b620c8446b4d5991ba03e40f68dad0ba22ed402f805517e200b41e3819b076a0674681822f0552080439c86f3011211d46b2909d052e336c13382851b85353e016803317cd34de2078d589a67328423a8ca4999b40b40514c3988ea46246be4c05a0561f4c6134bd793fa32b2559cea509b6161a46ec639000903e6002863901f11be68c4849508f211dc6664495975e11cc5d540f981f2015400283c7076a34cc14b88dd08f211dc37c8bed17ae2f9c5f480310b7647f42288d111796131c5e48bfd00b23e6c0ac815d09291be612483c7076a0ef41e1802d0442344416386f919c636746b682851c8616ec8fe84510e5a315426386f31b9a0c8496e82ff15651be66888249180a1be466b8d37184530166678d3718351be66888249222a014437c8c39180a34de1428e4325e24ba237cc3c7077a344416382490be21be41428c0f174f0aac5d389b88df300b41248d370df2425c32591df181d34de01686ef0e921bc497482d9180e3bf49734221805a092429c85310a5614d489a8d5d1b0a35e41428e430b76445402884510e521cb462384c70e961bcc6c482d90de21a6415182a918ea36341108cfa91bb23740024d3381f2001446e819d0336427400284790c8a35d2688c3c7077a06740cc80d921160c8a673c05900b6308c8488c06999b46246ae4ba7a106099a56fcd5d02ce333a24ac14f179d03e63c18adf000a191431c8055049214e4298852b0a6a03e424a8ba7226a39a46c24ba78492059c675449597ae2fa40b3c05f092903e6002863900aa09240cd819d213a03e45f38bf917d200cc8ba805f22e103e60ce819b213a09240b38d6d1b0a172c07c4167833a066c84e82490332171c07c89fd194103e601685a122361f643ee90730de6113400080890966056402f80f9188e059c6524adf800a18e402a8ab983320f1c1de819d211a17b416180d925ce27aa46ec64517891e0e0cc870793fa2e5a37fc06b10011bee05086e5892e456a36bc40f137d192e11e8e428c07180c2f385e31a21180e6e885eb1a15161e02f846281f3066c02781128163180487240af868a1a3a02ac1ed1a4e348c0588055015e347c07c8ba3008e0afe36b8d1a81f3088c0158243049611dc11b805f1992345c677804f228230f469b80f902b205fc63587070f8d03e602f802b03324b3463587c702ba1c1a057c05503da349c05780f9174502be02a80b103da349c0228cc90456) (q (ReplayFast.packedGroup 6 0x173404486ed2056080c75286ef00ea02ec0068005032a3614642843121a2118c2ac84df024e44541568d6c8df7014402b8d2717e2340c6d6802d0df50886028800d04421c0c3c48d7c8f332fc45e78bdb180211dc3e4478988f242646ae47278bb21f4a382c7d11b610886028800d183e1c0c6be8be908f218e4110470388ee11d488a8d648def307c68f8c151a4e34bc2e3849721a11b6e69384791a3518061598c148af7340c685917519ed0f0e0288079018b020407140878c72001202ac0050446190c02a8b8b07862a9c028807f0446190c02a83c3154e014456d8b8b00ee01ec1e38531077a14d404382491afa31f4613857b018a23bc1638dad0a1236d415587988af735f424b86391b59021e32180551716088c1e18aa700a201dc03d8d1f182a021c24b86391a5d0f0e1e18d27048633221e1c2490476336a02ac64300aa088c3c18ba3176a2a9c11e8b9a818b18043218223078614d45c585e715b63a6c0438249047635f46138c7d19b610c402f85bd154e01445f8801d001a00b405090e503ea0c3c1888c4f0caa039c8bd82a3018a1c0c38286db0f1215ec84190991ac9021e3218adb0446307c6358d1f1a4e1c9c12185cb199211842de8aa70f1a01445ef86f5001a00b404386f702ba30f256dcadb0496092468b4adb97ae349a553c04b154d23be1e383bd22f649a48a048dd836e290a3f0c5f513f91cae09e818c80ab4124048904900e601c403688ef077a01541da84210c723564321872b0fc2237424b8d0b046a36b23f0cd470fc2345a553c5bd052a07ca47bc8630372220a477c8f7192a01c402a8223193201444778dc891ef015464e822d1931237667d822d1a3d1f86123823119e5015611185310a6a066402a818702f62a9c3f081c9228236ec281864321ae234c4fe8ca88fc301540bd8187044614c429a88f70fc216c446e914491ef037c02a82230fc216c40bd85310a6a061c28083c7077a0f0c8c883550c6a0b0463c88f719fd1f865538055030e088c3f088ef00a11f863f08cd6954f024402a4a75892e2a9a47bcd790a6214e42958535033223dc6e88cb521360cc427181a1152923de0cc8c2305bb0acc24b917714e901561e383bd0a5614d402a904900da01c4039806f0582319c6358c0718ea08c411282a718fa318c31a82dd085632148ca8c351912135c24b8c7109722cba477c29511dd015602a8041801a010402847e19b2a08ac67f479989c62cc2395cbc518290156111895b01c20144038807300aa16f40fa830f0fc101563218199175e1e644fe8d2719de0154239872a8fc30384028807101be256c29585350856135c28b83bd078e0b0467f8c4b1a46308c65482a702b624d2395cd7d0456334a02acccf04563592002c005001a1f846b488f71a96341c02a8c2b00f201b403a8d811772320423b8da91b3210342da9139225a2fd422b8c531b7e32c401684b301ce057466f82290b5a0bfc39540559a96341c47b87e11ad2001400683c7076a0ef41e180bb00aa3204037807d1772360423b8da91b32103489c912d18a636fc6588cdf053e0c8417f8d2b05820a9c9678ada996344e420683c7076a32c414e91ba99630f1c1da83c304ba0a7418e910880ab32c46a587e11ad20014006809300aa103422a85c304cd01560028cb101260152658c0bb1a96341c3f08d69000a00341e383b5077a06646e68bb901c234ac160829d19620a9c8dd81a1259e29826e6c0bb1a96341c1e383bd033234ac160822f054e37345294d4b91ee1f846b4800500ae01fc038807b1b022ee464084771b52366420685b50bc244e48968bf518a636fc016815d0bfa094c6958f9b19bd1f860cc87e11f722ee423c8475006636a46c08d991a96001400e800d1fd2341c66f8229000a01f4640801d001a3fa468381551962001c845c5d7214d352e002807d190200740068fe91a0e01e461580570b6e34ac8388d4b04ba4722838c22f054e0594194916521be07f27dcc005001a0f1c1da806d00e201cc0378c2b1a0e36042ec84731b523ee412f92630e413ee66408d071f7203845fa4fb999be32c40d080a11a5608947b540059f72001222ec5bf08b93ee68388da9078e066c1da819d033203845dc8cb113fa11e46b4909d009a3ee2841c47508c141c68388bb9212636040cc8051081a35a423a87e0a0e30384002504981c201427f4c19b033a072403f80289f730a6405c4e438b5e00fc86d90c09b9b06846584d9d849605940004d618452022222fc45f211935660cc8a1f224e26b269bc563034d33ae2ce82370bed32868108414983f349c23b8d1e97cf256c0398c1b08e6307a5e9c85f103e06ec43f4bc980fe46123a1c7430ee52f16613823118212ebe64c8cad046232525c5cb8b19de09246814b8b845e08dc6934ab78ac649d480e90b691af1d34325478380a2015c00683c7076a2e8c5c58055171e01dc3c188d7053a2ee41448ab70c762f1255bcb9f17460f1c1de8bbd05860aa455b822315e5235e46b878295e70aa48b380a28f07014402a8b8f00ee2e7c5d18b8b0f060aa45de863f17891e0e5c78077173e2e8c5da823100f22ebc2ec8057001a080439a874b03da2ee43c1911509292b868708100956f1c848998ab083db0a2416c40558176038a028c00500a2256c0f6809900a923c65f38bf108e62fa2469cd611b2a) (ReplayFast.packedGroup 6 0xf041d881dd0531029616182c7014a490a24ac3e3244e0c6a22fc3d524490f0e26e879c86730774136429580960a540fb43378b7202c215fc339074e0cda156c05d236d0a4603780ed02ea054a093c19b033a049a110c4f30d21065617f81d8818712e417f8ac480ab435410040418342294a002c39504c5000e00180c300e6010422f40038006001402a8643176901560018783000a461c5d58ba3018610e402a819d01ba2e3c0ca8fe901722e7c13e829522462e6c399803f212e1eea0cac0030f0603745c785f11746030c02a83c7077a00340259189177a0b1c5d340c3800600140cc822101861e0c8c384950e0d030e11080c300aa00141e383bd12b60384028807100da0b041568195057e347a0cac06f00e20a4467d8be9194a31d42e68194855b01b40cc8be713fa302a148c06f00e20a446c48c950126474a148c5cb033227f423988f119ee065463842218186000c02a8d27176a35f40708cad00a22fc4038806d00de340c6138c7d0bb2065605081a11ed5053e03587f2818b00fc2d790c08187190c0024003800a190c001408f803a43b2043c1b9125d00b612b91c88007020402a8005078e0ef40168003230e1b6c043847708f23574047800d00961be46b68d11058e2e9c60d408f88720154002819d1fd202e467b80dd04fa0a542e68c1b199e1f4c018902d0f75021e001802d000a461c36d808100aa0f1c1de819d1aca11d46be8439010e3fa405c80dd052a0b046e282671371021e6ca84751afa00cc1e383bd001a012461c8c4f1b5a344461382c700b2021c04280f90dda340c38685ed21ae41f484884db064a452c63e408782b205740a78c7c800700b402a80031a4e021c6b28033011e340c0628d7d0186176402e80890442301437640c38006023c681805d005a349c0438d650066020402a80050186022466d86ef0b7a2a9c14a81f720e609ac1878311189e1cfc6d840c58006023c681805d005a349c002819d018a0034061829119b5031621c8003005a066c0ce80c519b6049e0e3804b0051031604780550102073c13389c0811f000c0168d27011e01fc00286391571023e002819d1afa03140478cda818b017c0438d650186012462785af00be00cc02a80050332022487b86ef0dda351c83990971d4a113439f81d9096636c46ca82f50b7219d43288db50f8e31f40bf92cc8187021c6b28055033a1b94721408780aa00140cd819d086e013405c827d052a336c01880871a0607247f480291afa015c03b807b0112309c63e86ef0dda425c75290c122c21f1c2d68dad1b6a180c38240878062017404486ef0dda425c81590c10aea1f4c06e8c26800700b40408005000610e4043802b006600c40178fe9230e030a043c0050c7200b40018087087201540628fe9009a01240258126818b00b40438055000a461c67b80dd00ba022468d92e70329021e001802d00aa00140ce843f010e0314006805700f218e405c827d052a02247218cc91b860652062c0050c72021c2d0843f000610e4016808100aa0f1c1de82c3018a33bc697805d055a012c1338d110c022af2156c0550336067401480b9038e09f47218cc8818b037497380c500b202240cac6ed0de640ac3ee91b70af5031660882ad00ba2002043c02d000610e47f4804b0092168402a8005032a021c8ba863918a9021e02a8003005a16841e186ef20e6425c226808700fe10e47f4804b0b42031404083c7077a03741638bc920fa09b41c6893c878710e47f48049009616840ca85ed00fe022402c8ce70fca45d4156c5390a6214ac29a80dd2135065600687d90fba41cc84b86f3089a0224000805b02b2031461a814f1895031606292ee824f06646678c430b4635b42e385f70fb21f7484b86f3217e00043788d3d02b24b3463840c581fa0762061cccf188616f4553829503ee0c3c1354003810e00b402a819b033203140e48127000606546c285c7018645d42d087d90fba41cc379844d01120004259805700b6056463a814d068635040b5912f188d030e02a8005033606746ae8437009a00a426f80570185065602a8005033a017c2e590d101121bbc37686f320e6425c75287dd08c60ab40ca83c30f761b9613e80b8832b15640558195009a012c6b68ce30b4247dc23f8700855b0154002849722ea059c156804d00962b7a156c0dd0559000e0e48055000a066c0ce802b000600cc01883c309be1b941568077005210dc1488ade89bf14e4298852b0a6a06741489134878706741488ce2855b06741488c0e824f00b402a8005033a037437b802b055903160168055018a01740938d1f1a5e1fcc06e8c14855b00c46648291852a02e2110c05d001a00ac8f64127818a017401680ab00aa06540938221001a00ac025808919c60a443be4221824e01740558055000a06540ce80b901ba0a546168ce300620a44044412780ba01540ce80a315e61ce413e86f3011200ac05c40c5805a0154002819d19f6059c662808f852a012c05c402d80aa0014028800d00ae0f0c0628077010e08840478bdb005a022437987dd222a15ea047c05500a2031403b8087000a0f0c11086fb00ea015c2e681271a9e00b40178bdf17d22f3c3cc8bf917961bfc404859f17c6023c5fe41278b9a014402b800d00aa001404486ed0de640ac3ee91b7024e0aa488a911b1a35049e028805700aa))))) (q (q (q (ReplayFast.packedGroup 6 0x433c59e514186e20d7c5aa4ded87fa37b2671c207080a338a87cc2e30605412e1f8904a86770fdc87c833a85e31abc17883cca267407c80d8c38a263156c2af8b84a25f0f44876512787fe4a1a28ec51d0a3248aa157c2e3055d448e07e8a48a22b077c04d826ca213071c0e48264a0ab100c82a5103824a4122880c40321ef0f7c21342af8d020aba876c3f1210543863b790dba036498284ec431213943661b88377131d108e1ff83890845435e2ef8598a1ab0ec41a750cf86ca2cea6bcc4071af11946328925b0d1d42fe2018600a14f081c828509d80d644c455c4b5d880a081c1c4909d0e3a206c3c190250cf218945ae509d87120ff42b18d37034a02ec08d9095a12a15d284dc2c3071a42561e0870ca1070dc420a507785da1c32838c3890851417e1d98420a0930fdc34390fb0e0d357692c81351aba14d281fc213058140ee17683cca05316dc0fa500ba03e406c62183c1187140262db829a9ff31d4c1814fe987d6105261cc3fd18712ef61fa8bbc9faf16cc3384fb9853a0a647cdc04b23b93c8e02580490631348e3408d229e1b1004300442588021b4c2124efd87a60a3a760c681244139a62d181d898f3078c63c4e5d8ac60ff40d24e5387ca19b4721c54b0d8d1c0e1fe87029a6f0ff469b4df99b9a011418c4983930628926f6c4152042334a6f5c3dd21dd139e28d84e68fff189405d82c48ebf1d7c3ff4dd1839607241614dcd863236040f94dc984160b126e2c6b121b105160a2813f0051370e6df807b05812fd63578bf49b7f0b1c16085e7043d36ee28b8ec09b6b285c55b89b29b63194482f866e9b5b1ebc2724da98cae1a926ccc3d3082d365638c871302dd36166c08fd70631310e2b183fd203e406c6214d818632170418e4bd785ce2f5a15cc55f057135f640d86d08eb339741458e528c07206c38e8602855f0fcc80d8759055e1d8a6bcc565029206ca6b6c5e90d1d35a62f5868e9acb100c829424184823d4a6aeccfb069d35666fe8deb048238026a7c5330a5213426a0cd411e4649947064d419a8208dc1218f0c9a97157c915413982724a42567c3c106160a624b0c961159e0dfc4c74d478d5a0f8c5f182990a560c443634d419bda08ac6fd4d3d802e0862625c6790236312a697c6d30c3e1922695c245049208bc7ad4d279c5e08f46fc4d238cfe2db2671c3fd19c5347e173834a9a37191414d4d17835e01d40d84d119a162ea41238bb69a172e9468c824b1a51341e337831a9a0717e42cc4cff8daa3bc267dc5eb00ee087267bc5dd0d1d311e2ae83fd0e0e04a46234cf387f64982677c75b057d338e13982c120c202ec3128ce31a6d33ae038821e99cf09b413280712201338e80e902499bf0b8419041e98c3a07a266dc1210669335e08d835499a7158c85b4ccf801a0862664c21b20fa086403d85048e0b1c145264cc5824a1a1c15f4cb187aa1ae2656c6951985329613983e50c3e1b1c1888298993319e43c146cb87a62782157c2af0d95325634092549913043418f4c8583ba0a6a395c3870e5532062ed859898fb0dec75f4c7982120c6263ac55f245d31c636a8ecc98d701342684c6782fe06ba62acbdb1039314e8948504989f13642824c4b8f06311e80e81a498871e0c8f981a4987b07346054c39a04a40a469b4c358d6209dc1e64c2d8e062f6a150c133054130ae2858a48855f0eac157833281af066c174903a81ab035c06a4c2783ce042418f42b587560ad2611c365142d307e4fa81fb1395260e1be8365130525861bd837d12c1306e1e083b3078e301260ac3c107660c6a06ac0d50051304608180288cab0bac32a4c0f8a9228ea605c2e90051301e553832097fb0b0c5fe82c6980b413c8d483cc98030fbc1f58a9697f30fb45fc4bfd80ee087a5fcc3eb16352fd617583cc97c70f8c5f14bf1994242da00fc01f02a52fb6038821897d309cc1f18003207e0a5a5f3c1e705352f8e14c830986120f325efc37d1db52f6e3bb841497af101c1e64bcf83ba137c18c4bcb823606325e2c37d08292ef6094855d03492ee61f181dd09be0c825dac2790ae92ebe1bc83a083d30f8c0f48bab84e60a625d3c62f0c6216625d1c23b201103e611780f8973f01748384b9b8b9a33aa5c7c3d7252d2e2e11e8ff8966308c48e345ad8aa241020cac5ad03292cbe02f90828593025416446f1805e1bc2570c56324652b7e1f1924e95b708f473441678486059a56bc063232d1d9e21a87668ecb10d43b24769886a1da2252c43509490b960e282e48f07158c3c1470787ee1c1a55cc06b2015294e2e092c88e7f00f439f493d89ee4252478c07d1df923be118912282ab10e40aa47c780d21f1a3fac4970ba20aac3fa42958b7a0a52404c05323751fce12f91928fcb01fc86b47d187fa407c80d87d08fa7100c92947d18ac61e0c0d286790236140a3ccc5410add0a36951828c8f1342648c382968f070ff4366477d87ca0434336831c8e1b081c88147078ab6484a382c55b07e219fc56b86f68e07158c80f901b034a0cb436647018aaa15b237dc20b0c62418237cc7bf0ad91bde1be83a08dcb2fbc5f6853a8db70eec1d78298806b028401a8ae08c07157409181a48c031b4c83b457b8ada42ac3664575880a4712291c47f0a8a148a29cc51b0a320fc433f92890d9914d609a8407069514c60d889fc89bf) (ReplayFast.packedGroup 6 0x1ff467a8d3f0b9a446a3fec4390d6214dc35783cb0a5e14a40e387fd0ca616642f2931326331a746b95313a2ea35ae34e8dd28ffb16f42e087fd0b9a1a7c68747fd8ffa1a7c6e0459b808a166c9898d6aa62f360c3228d929ad74c546b5911b1a7d4c562e585cd19f935ae3fe911b1ad618dc6bb53138d621abc0e384370b8616642f18dbca62333d4987c69d1a2536f66de8d451aae431c34c8d529b7b1a7c6de930d8d3a368a6ded0c70d3a375a2cdc59b1a86361c8ba869f1abe362c8638d7a8b37172c2cd8d510ffa36f43228dd48b37172c8ba85f70b36167422a930b9ad619146bb530992b63532983c95b1b354c169818c2118261bfc61753039d4a40ac4778d0d22c233f2980cd7f1ace11d45db459f8b42167c6b852ff8bb2089456b902d01894bc697882d6a5fb0a1c86052fb9c7e11cc71e52f9a1820b7e97882dea5ef176c2f3826680ab173402a4d7d8ac60fec334862b0e3a35f2973c3f10a864b9a890c53f0e0143a60d789fc9fd30d947f4444f8066169c22643818b5e113a0b1c16307013e6e1888f9aa0d700cc12585cb2242446a713ce271fc13c5619291369c4f389c23a8fce8e6301ac15480a30e620b5a01ac0e7006935860188d609c2f017411780889c07176487447e7890e00e43f3916883b700fc0ed4df586da104a114c2291bea385c1138e02845308a411f82331e2908a679782291eb9113e835844ea5eb0f8436052f382420fd418652ef85c6440a973c3d50e0215ec3e087cb100e1ddc658869b08294916173838724894b8e3fd8cb0a5bf0f7c8d952dd882a42bc2b852db8ae242bc87652d7a15615c296ac37123bd420e1e89082a5a715442b648d980ee2362967c3fd035144c633f84e89f0f0fec2bd4e1f9c3e11e423b8f8683e307bc0f8800d0afe087a2aec3f50ab941de1c6907698eb15548984c0f8a86303a1e3c3fb18e9065601d8194876b0f1c0018605076a0a72052cdd101490a361eb828ca43b0fdc90e50fd87ee43f25acc3f116b13ec61fb8b1085e3066c1784fab907606dc4114931933a06dc4984f8fa4f628627c5c3db0d713dee2a1888a9e1f3c3c42f4017802e003405c4e258d1a0d42257c103095d23de47b883a9c2717b42cc4e119c2211cc7094245848a092412584791ef5091670c82451c3f3e2c23a8f8e9c333eac23a8fb09c1b49a4705ce191c3e3892704ce0d1c1211cc705446f8afe11ba966c3e50d8d4b262aa928ca5770ee41d7831aa55b15541f890b0a52315c485783a081e303c4089519b838e4a42761c2d123bd3ac611b8cf09a230fc48564d0b9a22342a255c4ab2335377e6ef8ec3046e3ac25ebc19917ad4a8e30f8e529a23344412282491a9137ee6958dfa984f0f8c0f38c27159e0c6294bc43d0b2a162c3478508a4d349a47e384751fb54a460e58298a50f16743084e1f88e6387a934c47708f23f02932c5430a7e24b28eac605000512be25791d4a4bb04f468f4451a132114436e85bf063d49562fc90869eb316cc2db831a9d233a447da83311eb1493e2a0853f146d49363408a14959f0f8c567524987ca4a7c3634e01877606ba2bdc5550af534ae6958e010462091c6fe4e019a5638041168e14a453071c0e482689c0f071c70352179e4602e28cdc2e9233547f62c285930c4545f62de917ca3ab0ba48ea4f538a86150451e4f2d898a485a789c9bf03722672787c1b9106d30462a1853f149501260248c109c0f07241314dff943a06e44d54df387c648a2043c0871be6269c043c1bb010d37ce0db893a8087010c608809e9bdf47f41bd836514ad2be62438af88dd70f4c1ea89e2861b155c37581a486130c341844d599be637fc6f7822b048635626ffcdf3049608d46ac4def9bde08dc7874df39be637fc113823f1ab137fe7ad82291c2937ce7968f13046637ca6f8ce071be208ac1218dfe9be337c411b8f109c0f3cec71282291ecd37ee7038f4f1ea6092c6fd4e07a492383411a8e06a49308dc1198f7ca48701d403b8d1ea467150c2a08aa49817413c60583cca45f13d42864f6985560a9c7b4522b8b1215fc3374d07838e073468352278bea1aaa6bac1dd1ae9341e2cb85851a0d487e4039298a4270fac19951fd94b20da454651f787e649528f9c55707de49228f6c7950ae1007e00b801e9873406c80f8273080a30e22aec55d025206a28efc3f10f9a49828e9c5950b0619d26f6c1b51bd90ade16682b689cf139c83242b784e20ada1adc35b249919962a586650d85436682c86ba970f0b8c8b34b4b8b8219c25a4cb49170e2d2a5a4c65b16912cf61c4838f05e525e686c8979167947260bd81ae8b0307d400c858105e5471e1c981e30136098a8e2c21917da01ec0c451c3832e26ca8ddd01b0f6d3fe67fc88148a43148492e5077825e41da8dbc7cd0e0d46a690f86a8a32f0e2c2145193825241228c2c35b07f64932805c40520152d2632c8b48a2f747fc95286c0a2ef006408b516f85663d5a4bcc40b12f10c161e88304a2b7070c8b681fe8a430f64157d01b055e148490646538bd2194a669ccd30e321d6c8ad516784e20f5c36f515b8d02336a8a5c54920c9336e171835d19b5451e1ec86bc89e31624278460387fa180c9304c4b880a081c1fe85630e1a312c1a64979a1b20df44bc514587ce0f32681c5fb1a05450634186a4970f19845c350cfa282)) (q (ReplayFast.packedGroup 6 0x48040ff83c5077e0d2c29785330a021a420ffc045076e0f141a98c490b86371c86384c9063a07dc1a98c490992431c98a83c5077e0d2c1e483b70d22136c62c93090c0a07fa62cc69f1a1e31648888c8a98934c541e283bf069631242398c7319f234fc35786ad0d3e1a3c3488d710afe136c337911109963112624d315078a0efc1a586af0d5a350c67e8c770d22136c8888c490d3e1a3c6c5857f1833132c3374c098d3e375a598c50322bd2c761548b188fdf096c3f781629233021c4a287fd936606d451247ef876e0efc21086950b37356c34e8dda8b1f163c235825b0b1e11c42cd81628b1f0944022825b00ca058c2c787ef00de0edc1df83c50e6e05f427b87fd069a10848428b1d08e6350c6908cfd1b1e312448c8ca6963b0edc1df8421078a0d346b98cf91a7e34746228ca312330cac990458f877e0f142c7834d0b3605f40a887fd8a5e0efc06f81b08fdf170c22a476192b60a722cdd30d1a89163e2c787372626166c69247379af611cc6b1459b8afe178c6bd83c9077e0b0c1db84731a0235146cf8d630552256c8a69307084232ac14e8bef081e0a2456e458f82fa145227ec40f166107fe8a6829c82c7096c128825f0446352468281ff02c613f4192832b1b6e166c34844fd89fa36e431f8d291a0a0f241df82c31b5e0aa42c744fd9a0a35fc2ec806b077e0f141a687370bc636bc6948d49195e103c27e47378d5e1a342cdc4f71b2d13f615490d282c7097c1288d0503fe35fc12d8d4904460efc1e2834b18fe1ef419487370ec234a46a486af076e0efc3568421195e103c0b18b5705ea196c5a58db283ff097c69482511a0a096c27e81ff1a0a352463f8329078a0efc1a583c90b361e8c161858e8b3734146a48c7f06520f141df834b07921fba27ec25f04a2341412d8d4907920efc1e284711b6e0d3419584fd0b361fbe160858f9a5235241db83bf0b1d166e27e825f04a2341412d8d4908e236dc19583c5077e0d3469483c9076e1e8c161858f884232bc2078b1089fb097c69482511a0a07fe15482a71b5e1e8c614406584be019427e81ff1afd13f6032825f04461ff481582511a0a34a4752806b0bb22ae489b8e0301462b5c15183251232136c2c78dae83ff019412f82230ffa40ac12d8d4904a2341469481ff18fe1abc06f8c29054e018c56b81fd011a171419284fd1b6d07fe358806723c60ca405185c503fa36f46d740658ffa3a94815825b04a2088c35883bf078a3c54032834b0b3617340ff87ef18f507fe47785cd163a31bc6048c19191a0cac89b81ff18ee0aa43d18c8698330d4c63b806b1572380c05182a309b6163c6434b1d8b9a1ac43f7c06723c6449410080a31aa2355c151931a8b370194128852f077e07968748c9680cb088c128825b0ffa3c542cd87d920e601942e285cd03ca4c52032c22304a2096c3fe8f1520561abc03287ef11de080c1928919163a17a427ec4fd0d2d2c7675282232056028c101832504020a8c34886b109b6118c58e491984461ff481580a31d4a096c48c8d57183235443d18d43130f1a1c701491984461ff4815825b076e0efc0468421197a103c50d47ef80ca088c128825b0ffa3c5475287ef19fa118c26d8987263e24624c3d30301be304a48cc25104b64c423f7c25104b633d4238930e83cb0f141df825104b611c41a68439008a1ac435785290a66071c989859919f217040f28d0f0e7e30ec148817501da13d48d040658fde11c43f7822304a2096c3fe8f1520561ac4032806b1232261c1548b1da636361a4c3cb13076e0efc2109323081e2c7248cc3c90d5e0efc15182c303fe178c192869709ee35ea032c25104b6088c3fe8f15008a071c4c38cfd00ca304c58983b7077e1084991840f13fa24640658144930f33f40328c1316260edc1df84212646103c994809d130d1fbe128825b0fde2c4c993930ea65301bc0ac816918760a4484289190196051a993c06b264b1a746c75323994e01ac64b4b139a8601ac67a47ef84a2096c3f78b128d6b195c30286b48fdf47843f791e1264641d46ab5323a3c20cac6d1514f8a62325a589c3c5077e094412d834d04461ff478a902b0d620f248a782c116264c8c47782a9263a30ba991c6b118260aac98e8d0ca29f0f141df825104b60d341e4914f16261e8c161514f8446094412d87fd1e2a1ac4151914f1a260aa46e9931d8bca18ca8a7c25b23c241d634e8d449e2b40ac6788d19229e31b434e8d391a4a0d4c27b8d211e2a1a423fec25b04be1ab43bd87fd1a52346434f8d350b821a7469c8d25218e347483a85a109661134265803d187d1ff63eb825b04a2097c11183bf078a166c6a48d050ffa35fc035931d0cf21f24195808d069a365c63f873902fa1e2c70184db052231446a483b7077e10846579321881e05a44bd531d84be0944111825b0fae166c68287fd1afe17640358db7263a080439c878b1c06136c990931f8bc64c7a990cd051b5e053c06f8c28a63f1abc346531d84be36dc1288d050d620a8c1548daf2637178c31953138d621abc0e384370b8616623fec25f0ffa36dc1a98d968ffb097c128825b0872352435886af077e0f140e38679069a1ff42cc85c10d3636ca6dec2a30c651ff6682832b07920efc2f282c31b5e0aa4589459b8d6214dc1e5852f0a52071c2cd84390ffa170c3298dbc8ffb) (ReplayFast.packedGroup 6 0x4c946bf40018fba1bcc000816d194d1e1635886af0872384a18bc69f1ae107fe0aa80ed049e094c03286b10d5e071c5db8ba9176210e42f68c370b3105560aa80650f0a2eb40ff80ed04a62edc2e5824f1752088c35786ad188a1a7c5e08b4b0cde0c5c259912b17253116076825300ca05545db824f175230de2e090848f0b03b4129806502aa2edc1278ba9262617ac6de41ff81da094c0328155176e11cc89e415588b203b4129806502aa07fc397d09926011bd61db83bf08421a52263c63f1b7107fe076825302aa1ac435781ff0b8a17542e88db71b5e1a3c103863283ff03b4129824f02aa352402f822303fe17042e18db31ace1a6c0198db71b2e045c26d84f70b0e1e1463f41ff81da094c12781551a92017c22c82230d5e14bc29981ff1ace00cc2638db30d3636dc08b84db0b0e1e3437a808b216a13dc0b28c7e898f00cc0768253049e352411186b10d5e1ab45a5866f03ba0c5c2598c5102d6022c3779073089e188c6d541ff81da094c1278d490d5e1ab498985eb189236da0aac0ed02aa4c4c2f581ff0d3e1a746d191111bad07fe0768155262617ac12784c71aad055623b85cb00be03b4127822302aa34fc88d81fd806645c20aac15501da07f40ff8da10e5e0594645869d1bae13dc08b472f88ee017c83541ff80be03b411186af0d5a17040ff83170e5e003c37790730cde12cc84f472f82d605946268c37127a1a7462d41ff8d5e1ab45a541fd82aa35c40fe815902d605946b18c4518e6132c39741fd88ee172c11181ff03fa161a0ffc78d0dea00020fec4db01da11dc0fe8c7326321abc2f583490d2d07f626d86af0f8e45cc6b9415581da093c0aa869f1a7d0556111847700be00cc97041178d5e45ca076c065044607fc0aa81fd1742426467c8479261e4c5488d87d920e607f40aa80651742426467c847903fe088c9878cfd1a02175c687873f1876013c84f84b3030a0c3c08b80ed18d2017c3ee86f3001e058464b44c3809e130a987cd010bae343c8e686991a2547363579308a2271a646874d6d8d5e35b2101c4730e7d07f610187d7205601940ff81fd174a055411185d717821a645e18bb3239a0c941a3911317294736357822120b62ec48e68bbe840701940fe8203227b42645d6420380ca07f40aa85cd04062f045d986af0d322f0c89e847317624c262f484f30d1944f6111911a8407175c0ff41fd83fe175c0aa81fd20561f5c1018477044642642e6859f0bed080e0fe902b0fae05541118203213217346b184792235427e2d08479227d080e84c81ff0bae07f439c86f300ba05541118203006611e404442038d5a357c6b886991aee35cc11083890da907f602e8155044607f423c84770405261e6c586991b1d174e34c8dd28407080c84c8d1c8407028c84c8d5f260e35ba0fec1ff0d5e1ab40fe822303fe055484c8481130e1f7437985d300ba088c0ff8155213212043ee86f30fae3a9405188ef0b9a080c19282ad054635bc60e909f224a31cc03a93091abe380c26d913d011200bc62253098d624c7284fcd6f0d624c6c6b949878b3e088c2e685f68903173402e8d1d0bae34d424085a10fb21f7483986f3227e1cfc00784b3187e0564027830f022e03b463681611935175e35786ad03f9080603a909e83fb0c445a54155a13207fc12e8065176e359c019930902aa3414694822303fa1ce43798e1683fb017435881fd1b6e175c1008203054618cc2f28d7f130e1e3437a8e1683fb1ac435785e320b618cc19282a303f94c260aa81ff04ba01945db8d0500ba34a41118daf01461ce437990991ace174e0198e1682ab07fc12e80651a0a34a411183c9077e42646b393011b2e4c1c1618daf055234142e9842f077e0f14235815518fe0d546db8331162e19ec3138db922b6169c3228daaa60f1ac41e483bf0bca1e8c1608632991b022c0b68cae91db1abc346868f09b60c9488c41ff83fe019413541ff8bf207fa409c67f1bb507fe0e385b721ae323447681ff0d621abc98985991026243e3238d9290270efc1e29307006611d4984834d10260f141df834d0d02243a986c67f2231204e69c8d130bb2243c1b588131bb60aa431d8dd2a6134c1c23a82230d5e1a3434784db09ee0c946809119a232380a983c6471aed3236646806524562eda981c4f70d1948ae3238bc6a1af1ac4357843921ad468634f8da0a223170c35786ad1811421634f8bc09e2b178c5df4dbd8d3a2f0a263c6ad0d3241d46a984c7245523b64768d3f262632342fc8d4891db01941358065175236f46a18475038e16dc2fc8d1919ea1ac41e486af077e166478a82c31aa20aa44764f158c76356a6dec6b10d5e071c21c8c8d1a9216dc86b4c8d80ca17c41354c59890e112a624c69b1b66365c604c4c70cdd003e23c800e8a0710e435886af038e16642e08c4918121a5c27986af0a5e14cc347850298931abc6db869709e6365a58ec47708f2357a0ffc06504d617e40ff49138662138c58e47ef9aee11d45e341ff838e0f141df834b00ca09ac2db81630d621abc98985990a5e14cc21c8509078a0efc1a581ff0fde244c5e18d8f08ea35ca489c58f06560cc463747ef974233f423a8cf88b1f19fc48941ff8a5e14cc21c8509078a0efc1a5890f124a1a1c6ab8d13065232320b1c6af19ed0196111825104b601940b1858f0fde))) (q (q (ReplayFast.packedGroup 6 0x1dea2d5c5a1008200042bf85bd1d361a645e08dc11a1e44fc8348b9a8987118453a817f00021fcc2eb85d50862010429485331b662edc2d5864d09861dec752858709b6143c26b82930afe16f474d8dab1a0a070c36c85ff1b5e18fc2db44c38b56010439f913f18a212cc2614a75808214bc1df90e9195e14bc1df804121d2175c86646d78d3234d2233c72f0cf2118422c8041000214bc2998d9709fe119c5d986d718f6138c56a89138492349236bcd6308c2365c3978467176601040008913046e340474d857f0dad244e29784590cf214cc27f85d522362b543eb8687205644dc56483431a011cbe230872f20ea365a03ccda10b8201e246cc7e717e51cbe39784610dea36e23e3c041000214bc1df8d0b0fe6170a397c8d908c21f1c34e872f0b420104322863f1a9a34646858d510fce03845f247c78baa0104000911b0fae1f7475286f30f8e1a7463787f31752017c019808891b311840b6c16d1acd119e21584668fe7011488f4761978e08dc68a472f8cf216dc2eb859a8dcb37646bb820318b90a4e02782928daf1a6403c8da08b6f36e434c8dd888cf1a646d0407980021abc3568e7d00f11186000863d08ce010436b80dd0b6e17842308d311a1a08bc4e044618c861b5c1df80410002119c06e85b70bc20f2431e82c30e5e17441db86ad053a1c8401586e508c243445bf8b7b0ec22bea372c62b0dc91d86166860f1a591cbe64d8c9705521cba2dbc5b700021ac41e486af076e071c2cc8643002a0a740f9472f91b22af41178c968dcb27f406989ea88c31b5c020846113fa034c59244618ba20104233805f08c21e1c3f186d701ba328c64d8bd522d2190c65946d78a5e18f41df80410a620f241638cb7181a326c15584971649194e1548abc88cf190c91583cb8fe603961e483b724c501e66a7866e808301040729099079601e448780e48797191c3f742cb994e2e6423a8ca2825f2ec46c38d2100ba08bc57940e581ca010403c872e81cb01e4020909900872c745d88473175901061df804300da14bc03781b300e201e400083c9076e0384072812f08e60b2c0208761101101061df83c9058233e460e8d1d19460a9c118804085974264639412f80f2010c036807100de03841e4801d076e04bc63f87f30c860a72097c0e5077e14bc0d986b10d5e14cc0e3812f1a0a304c64b85b70b3217742ed85091a2629d4686412f81ca0efc1e482c10d621abc29783c50a66071c0978c29182e16dc2cc85dd0bb60d542848c31122630ba097c0e5077e0f2416086b10d5e071c16581a1025e0a9c1598d291a6216dc64042cb877e14bc0d986b10d5e0f1429981c7195e16dc2cc85dd0bb60d5428482dd196d04be1df83c905820efc29781b3134103961df83c9058214bc0d98c2119fa31dc6908ca7054e06844d04043808a01e400083c9076e010c21b858303e607d4070829d01ca1cdc3218d9681cb027c1df858b20a6037c1db83c5223e061c6248645223a36e407284731a86348465382470dad039629783bf036210dc60e8ca31a3a34fc63981a1081e2272021c3c90a6e010c054c0e10151010e0008045013e01e435883c90a6e1abc1db852f077e14a41e28533038e00a407282cb01c2037c1e5804301ea05ec0978df91b0236fc14e8599238a256c39b8d7b1b2e34943728d63184a351468085db1ed200e4050822d038642721e5c00107920edc0f781f50b7a0a72165d11f030603d203cc07903fa0b2c84c8d66859701e484c86af1ac605b49848d7282db1a7434c8d3f0bae35c20aac699178101e621c86b1079214dc35783cb0a5e0efc29483c5038e10bc0aa85a108f231143c286530b3217142f2816d00ae01f403c807308ce2e541aa82cb17222e845e18bbf06620acc0e18b19162e0814313868522d905b60aa8479038e31143c28c6917421abc35884390b32179429785290a6e0f2c3298bc3176600041df83c508d62e541aa8331177e2e841e483bf05862e94118816c98d3071c35786b1087216642f2878500020f2429b83c50a6601140f9827d18d2447c0c180f5005249dc054c0df015131a66cf80df184a3494680823118b7018c5794c498306061c18e4c4582aa11e42bec5c10b7a15fc2d0842f0646475c02b807d00fe01cc5ca8ba117662eec5e08b910b9a4c1c5df85ff056615f48e68bc28afb070c32683310afa1cec1024253887200041e48537076e071c070809f01520a7401484af03dd05560fe8155176e01cc8eb800103fa05545db8073008a10e40e381ff83ea0f2429b83c50a66037c07080a90052010c07a911f1b2d07f60e385b721ad055600083c9077e365c8e68db708d631fc0aa84d91a0a0cc49838daf1a520b0c117816d85522aea0aad1cd077e0f14076d12906a9019626c92d10fc90006076912900020554076825300ca2ec46bf84792132357a000c16d01da094c0aa81fd1afe093c6a181ff044630dc6c3800122e930de31f8d92862f016c0b2800e83fb071c07687850b8217b40b681ff049e094c111831703fa03b4129824f038e1e142e085ed062e14bc1df85c3a1d232ba0fec07f0b8631bc02d81fd22ea46246a845c38d3e322c6ce86f30fba45d48c48dce862f42446cb91a11a8905b60b6815501da093c12981c71abe34fc6b387850b820c5a0b6c15501da093c12981c70b864c4c3c285eb1a86) (ReplayFast.packedGroup 6 0x349427a88bb08e22b548a186851a7112062e3859d00821f642fb8b9b049644a467a446f88c2112c0208ba5225233c411b848088c300f4690444b8082094e29783bf08c103960ff86050002123c225804500e6037c072825308de07ca225c48f0b8e07fc2ce804108962eb412485f70fae40ac261912919f1130e15482ac8897123c0ff859d008200043f3850f09862e347cd8bc10ab241cc3ec917508961a640578bc28ab30104000873f172615f414944c3808216743f386250c0a0004019824922ea1f643ee90730de6130c020800107920edc14e8a5317fe1cfc5e6830f23f1143e0ff80410b3a1f9c24785f11a1645d43ee86f30a1e2e345f2831717a211ac5f7450f808217c468591750fae1fa424785c703fe17fc00083c9077e15642cf850f0c59167e15182a917922e822acc001008245d40198625091e1f7437984c28a1f1894315912905862af2261c3c9077e037470b8089058e01645e48c12891f07fc2ce803d0082357c3f38beb091e45d43ee86f301c22ec401980dd01120164610448f807a091c11882491a8633f42478bb083ff00f40ff9316891f460c2158986840b1a646c541ff8082000435886af038e10e40fe82051ace36ac55385bd17e61e142cc8d29007234142e285e51b5e0aa42478bb7008a01cc0ff448f845e01748f58e1688cf44a49834205840a44a4020852f077e112c6788237174a118606f85311935112e020852f077e08c41248ba10467037c8a74205808200044e042038cb22b620f2c03918b105b603880798686037c6df8bec807b01e401e820303ca05b2100c48f0f41079610186f482db1a7c6ad407982da11846db8d9700821abc29783bf00f215fc34684f70b8501e60b684611b6e080c6cb8d67007a010400086b10d5e071c03c81e50bd616643e388bc83cb35240208001077e0f1468281e5176e1fcc63f834b0f8e47ba0f2c06b006608cc47685e31b5e053c61481e50dda32320f2d02b1d4a1ef489b8e0318fe0c9426d8179040101e66a48d670cae000435886af076e14a41e28533038e0c7426b8c5103ea0bf425c8015008a2b142cc8bb70bd608cc682403d8406118403c8d970f8e01e423082031b661ab42e086af02da36dc33781e51b562d2c0008e7d1ace010469484b318a200f42d3844d0efe1d2c3bd8ea5076e0f146dc86950c7e102c6d787e722c22fcc6148d8504fa0b5c15182a919f634120f2c6451b7101e603c85a10b3a4c2a03cc20302da0104000852f077e119c3ec87d70fba41cc75286f300f207946a98b891ae208142258bc10fe643a465c444b8b9600cc89f83170b0e2cbc225849f0ab211fc2a287ac83cb05b40208001038e17040f284c31ae63a9481586b10d5e22f42cc85eb0bc633e46b790eb0c562ae2261c0011cfa170402086af0d5a19bc259844d213e00f401c8b9301c22f32233c0790b96080c020846703ca17da11ad0e9198507960008e7d0b82172c101816d00821abc35681e51aae34fc620803d0cde12cc226877b1d4a08d449e811718de136c0348462846b172c22c804100020efc1e28b1319ea118c11b84db17521a443f9834a83cb0104000852f077e092c11a824709862e843f981e48987000473e85c100821ac435786ad038e130c5e18b93127a17ac3378117172a1664285815f1065130e02080010a5e0efc3f990e91935119e0208d530bee08161238d34840705b423080410bae080c6d98dd70b96167c0578d0f040a1f5c2fb82311a6908160578d0f00d6172c3578ea508c6136c34685e31b9e1bfc69a420388ce05b423082031b6e35cc1028bc30066376c3228d390fbe001a102c041000214bc1df87f321d232f2101c46708c2010400080af040634141028c5105260c3c8fc857f0b7a03944768663176d08161028d66840702bc2eb84590082167c1018cf9098630ec39f877b1a2a191431f8d0919e234343f3930501ba2f72261c203015e33e40008293061e47e42de80e51a122e8467880330fbd02be35785eb015d080e2eb859f0082000426186450c7e16ac28782310dfe23b46b7857f04060a4c62b450f8082000468e8203187e0a4c18791f90afe03942878ba48b57172c29783bf0ef641cc75287d91c0617dc26d82310d22326c1a390e8898707e42eb859f0b96010429485330b56135c36b8e0309b61a4419286d9226e08c461f8d1d040641cc3ec84c3030e144a36bc6d70f0d1b6639986d7a0e61b92102c73f0ef640ac75286d70b8a17ac2f18d051b5e01ac70190eb09b6081434846d78d5e1a3434784db068a380c68245ab88c201040008293061e06148fc857f0b7a0e6c1a280e50b562edc68288ed0cc708bc69445ab978e3454287c23711d9130e3b085f688cf05b423084591b2e368c2e58466840b0c94315820488cf175c6d08d631b2e010423384c3189a143c5d944678d5e14bc2998467216a3402287c041000214a435685331cfa0c3c2678da112262b6456986631585130e6b18041000214a429980450856460c2678da11a02119c6269163061e06048bb4467897244ac1188d2482db1cbc230846702da175c2ea84610082000453a87f302fe130c2d085ab09661a645e086d70fae3a9428746d7808217dc12486d68a1f17542c384db0a1d16ae26185a108c229d40bf80010fe6175c2ea80410a5214cc2d5829309ae055489f850f1566)) (q (ReplayFast.packedGroup 6 0x228a469d23f20c922ee2a0886a906710e42b2813724be4a5a360c3e70c3e1b023fac3e724811fce0e882d31e391dee086877a8fe31dfc70c8e148eab0dc432d83d520ca1d5440783a717b51fb62c185950ce219d43f5c54b0da6187c95f47e9a0b240923f3c61f17551f7e36987b88f8f40e446d47bd871e10a23b0c3f10ec11eb61c191b08f0b162c2c18439086e17d42fe8e2d1fa611d47f2477f9c2211dc23c8fa68ef710dc21e866d0a96135a3b0c3d121c243b2397c6810dcb0da40fd8f608db33c9478b822f1bed1b5e1dc84208d3b0f54823468589be2b7a2e2c6590b89198e21b8ee30b8e2192329c86b11162114316d29923da20322f2c65b10a9175e1ff834a8a1f21ac441888b03da2114287920a83db07b488088231106174e0dd88628b8f10e477484c308e63bda0d1c0bb0345171632d89048b870c840c2831a8b571a34409457d90b61c1c43d4559a15615a2247c37b1d85110e11e82251ecd10b61fa8cd2885700d4432440f88063dca16fc3bb052d070e20090ca80ab16a497e4035881e00d42ac805504be3cf40e1842d00d610ac207803500aa0b7c11184371f9e3fec12d87252056028c31e8ffc885b103c2ac803500aa09647b6442b9f26103e323805484b70a1c062405585be070c01a82230ab210dc247842d1f8e399c7f885a704b618fc7f98f910ba217fc24b82ab0fea103c21587eb1ece110c84b825504a23ecc02a8f3a885b123c16f81c3086e11cc7318fc91f1210b421b81c308e600d42ac848f1cc60b7c7e4857d1e6a10e4111872903ae038497d457d8b96088c1288f891ec62b5c39a842d8fda1fd42168fca89fb1024929448f81be1562216c63f1f9d10ae7f885ff0446103c3168f670fd609443f185c30c25103e2e8848e85bf190c322825b9fee070c23984371f9d07b67d58882838710e42ac803503863d9412c8fdb04a23cdc7c682551f5e088c0708ee51c7e103c14282df0c95070e21c8035044615640e18f3704b63ebc1308f8d1fb6173406f80e11cca38fc0f68ad684b710e40e180351f1a0d5c21c8f3703f210dc7e0822304ca096c2078ee484b716bc01f863d0c863f7c7ee82a9050e4bc402a41eda05a192a0e1c439006a156412f8fdb1f1a096c7d780df1dca13f473240358b16160c2fe857d0b56000400a801d0ab2162c2c18439086e234c8df85c5006a3f1c7b1823103d900d62ac8015003a10dc2e280df01c216ac00085830b1610e446991bf0afa027c0fa82f502b210b42398f671c82399c0e1806b107e08b47d9817b08560c3c74b8ff51cf212e401a45c5802a16ac000801d0b06162c21b843911a646fc2be8fdb1b1a3d922bec439086e15f42e28f8c8b57162c2c184390b56171c2fe8fda8b8f10e42d58f37086e3f0401f855901c2037c71f8f8d0b8e39922d5c4370b5615f42e2cf9108e63e222d5c58b0b0617f42ac8439086e038406f85ab0b8a11cc97d8f351cc600dc2e3c0a1050a473c32545c5886e3f1c79d8e411cce00fc0508285239e46622d5c559002a007421b80df013e162c2d58f3b1dd6089411c8f671f66087c92c838b11ed170e79d82871fe116ae239823d1e6915f62c585830bf9156621b84390ab249a43238e268ab31564323857c870300fc1c0459f925a1984484457d887210dc7054559887210dc713450f8aa621c2281c4090361131e33f8006898710e426186471dd1130e26184750c8e37a42c1858b1d9a17f4321822304c2097c12c863d1dfe3b6c7578ebd1e0a169c01f806b199a0152261c4370c8e3b8a247c06b05521fc4051448185ce0f8c93c446f870e4972230d01b078d0d061f8841485ab154c2a8892a83fb0d048bf408b80e2458a02dc05b011507b62e5804508c2038406f8e3d1f123b7473181ed1ec607f47d4840f05aa45f40f781f31f9215fc1448ceb202e2ad20fec0711cc63b7422c91d123063a548c78fcd0a0a06840fe42d5808a01c404f8e631dba3e241ab840f05aa3a548c781a114b20f7c82b91b317d90b56844869d1f9907b60508045054e23bc7b5873503421d2c74a81ed23a23f247d492b3081e0b52230cf8904b63ea41288f6301be3b7427e8e62889b168c2fb408b8062059411f808a88970bd4338442f9c3e38221e5c66d248907962d381e483ff0a2457941fd89c6297a072cf131395019601f844c80ab0a1c11c90c08003426400040418b3636e201ec187013d000601e804103fe181402a800100ca35fc6b38bb70b4e112c07088d9085d01960fe83cb1761000602a803d000235fc01e890e8003015407281fd1a5201946d7804100020f241df91291a0a113e161865281cb07f4694822f22523412032c05503fa131a02ac0e500aa35bc31f8d7680ab039402a8065085e2efc31f8bc6885f010429783bf2316080e06f8531196d019601e8bb11af60104000852f077e1fcc8748ca680ab039402a803d186e361a02ac0e503fe1674020800100ca175c02a8dcf0d5a10bc686823717361f648398203089d10be26c83450ba5015635885e50c660a8c894805504923ac202ac041261e017402a406581ca10bc23385f1008200041df83c51aa2092c230909100ca0d2c6438ac9065a140a230c5e91ad510be0728d9f0c7e369a072c1ff0b3a17c402080010bfe171c072844b08c211bc68e8ba51a32342c21784810bee1f74379831718da) (q (ReplayFast.packedGroup 6 0xf1c44a858b1132163e1e892da8b170e1c8ed44ed898e13b44414583a5ae4a322bec2d50d02226a16ac88305aa066401184c7002a4b9c44586ad0a96410c2b2887b0ec21dec42a42d5910621d4011801510661c043df901b05aa131c947887a8047220c2638015004623dc41984ed87e2155443d926110361e5445d856889bf034c92c44cf85ce310a100c55b093e14fc2b487bf20361ea436686c909ca0ea410044c78046218a261c0d30812420221ec3d106de105221dc3fb086f18ac85642cb8812481a00ec5650a0500564328883002a10f42e34015802a00744418913006a145401186950daa0b2c04f88bb087a152c1e18439087610dc431927b07e21c0442d84c30af61efc92f8d890cf2407c41d84ed01be34dc43890a701822132165c8bb087a152c01182cb0a9e15942b687cb0c8a1ddc72984c710c620ec42a83d111b5131e263802306fa0ddc47e44c7804620c41b8882c887b008c454886284830ffc120442f9cbe45bc7cf42dd880241820f6d00d1eee0aa47d0402787be4b02011c02700460f7c1e1858b236607b4200827325822ff20f6c58b0b2a008c1ef802723661a3c16e8583003a005421b843d210e07b420187d320aa1084829858f03ea1fb42178525098e167c45f84ce898f008c13e840b078610e47f5900d1eee3d2c7d082250e6110be2c585832392319c01a88bd0bfa37c20f6c88311b2008c1ef802723660b740f6808310b50b7601380230da61b0494d87ec83db3dec44140838ab249fa013c02703da220c041802307be007400a86450c8e22ec2aa8865006a137c2b4809f0f7e406c16e8fab1246247a16ec8830aaa22ec2b487bf203610e421b8023085e0f7c486858b003a21c493d83c711423d1c26388e911620e0c695402783da220c041802307be009c00a8437087a04443f682dd0c8a1554432890d0ad2244c3df84d7203614ac43883c7109a131e200898685bb10dc21e853d09ae49920f6c02303da198a041c0230c3e1b4c95f854b12262192011c2dd1106155445d80230b16160c00e801510462114438886510d615ac3df87c1203e201c263883b216e19a442d884d16ba20fc04f80832532222c36985fd2369131e44188bb05ba15542b587c1100e21ac42284030c024a6444542dd910615540118fab10d6100c300888b24162112120c38323e1089e8718227047208f41128f5a844f20d4113824083e742ac08c417da50615c206cc54311a5008e2c180150046027490483950c8e09b406c92b103ed03660118395013a162c2c1801d002a09b413581f70fb6421a011c5831106162c2ca8555117617f40be87d300461b4c2b488910f7e1f0480d880703e600d4285866f01b20ffc8d9838b027a0ec48f2878283e723544909299124d03662c1858b0bfa00540f988830b8622b446880150b0607cc2fa859f24fe22e479f40238fa60f0c2c8858b0b0610e400e80150b2a008c8cb84290c921a3c3118f0d017203640718245830e05ec282417d910622ec2aa858b0b2a1a3412282dd098e00d40be81870ad21efc80d891d0af90b762c585950d1a0f843698f0d236610a483c858f030e0b7401a89fc848b007400a8023048a0f843698f0d20f202e496542458b06162c2fe88830aaa131c456858b0b2a1a342c18439086e17d43c2858f0fb60e2c33882451c561a6c70a44c78b22160c311858b0b2a1a3448d84c71249170e1ee85e50b85248e20183c30b16034c1639181058a0ecc74d8420923f21c41e3884c923b0ffc86a91b29237248446a860f124d24361e4892285bb009c00e81570b16421c01180d9078610e473f8ee71e06393c16e8eba859710e421b82cb1142410a44ed05925310f0e1e18882906b3d3c1158f7c8ca7034c6bc45e58772414a26fc5830b2a137c0ee838f15be143e60c8318878722ec31285550786156481243c38aaa143c45d86250bca0f0c47b925f0ca61eb62ac86ce8ca70fc41fb890c8787155428788bb0ad218943df87c120361e5c36786c907520fc448d891f123a11fc1e184988bcb155428788bb0c4a3444856856f123622741d483f70f7e1f04486901b0f2e1b2448e847f093612643ce80bb09ba35e448f450f8a1e0f7455345d387ba1eb2287c6250ba618fc28788bb215a0fa430090f70ca5174e287862510c622ec688450f8c4a179428785d3106a20c2287c5e50c7e2a9c1f0850e954f18fc2c8858b243618ca2f2c6390c7a18fc55385e525ea4afc2a591d295673ca47a182311e3517962c185950ce20054214839503ea0e2c55985e511152ace2c5801d043e10e421b90051fb23fb47bc8f4d08e608ac45e4aa78c7e162c21c859511ee20cc346886510f619fc438845b1fdd20d641a854107e222a48564a7587ee42b2461ce1d1186388a52fc3df20a9140e069850294b3436481245c581a636fa2cfc5c50b3d230e2398e2e917f061426b48ad915a22fc90588c2930f09cc2c58583004e007400a859507be0a741e6829901ba10841608b3d237d163e340858e9247000414c48a1887210dc45048ff80020f241db829891a323fc4939237124522e647d88b903a2234249ec54307aa442a2e3c4370b8e3b8a43ac53f10e924b61b8865b0cf24b8a495c2d31b31244e28b8034921f42bc20a48a98376208a450cd33172d224646c88a11122482c45449098f7e15c246cc5530aae) (ReplayFast.packedGroup 6 0x136c3488347046901be000808f19d9016e02d8bc7008201ba076c587011f1e2c3ee844c80ff1a04578406f805a364c23b85cb000233b42268477000233b402f803122e1016e6ed804100120f241df818700b601bc03f82550686447c5f685c5222d01fe0168d931a2a01ac0008ced0b4634ec03f88011baa023c0708639053d023e2f8821080ff00b46c985f108e608446bb405b9bb600b46c9800119da0f241db852f077e0f142998c8f0a12138c02d8d1506aa1f2419884731aee256c69d82991b960a1c57a405b805a364c004825500e22b5404f8473008e35da020c00119da08f469d402d800233b4016805b1b7208ac020405b805a160c62e822300b6376c0008ced076e0efc29483c50a66177c88e8dd906420bfc8788d7709ae12e46d391490d0203b459c402d802a016c6ed80090d621abc1df83c51b4e01fc0a78db90bbe45242da913921e2323c016808f0b3231741308d1506aa42f40098bc70662115c0ae850b105d084686385b6829f369c03f805b1bb617c422e85b68187109c48c408d800233b401d86af0d5a07640ca82f5220a376203fcda700fe02342358c8e811b14bc1df811b046901fe6bb800119da01fc6dc8479178e462c6ea80e1180611b42f68d151a760aa4263407f800233b46bb803f1b4e4524647807f178e47d43218c331b9634ec12d872d0de645940b08cc280ff177c6bb8da70012000467683b70a520f14299807304c2060c88e8c5d0642376426b80c280b747346d34041a2523452004c0091ab601040b18ddb0d3637642878da68083356c00086af076e1ab41e28db90d3e166c6d38dd90d1e36c42bf84ca801300240208d930fca016c6dc859b09e6369a02dc0090082364c2f6807f077e0f146d390a521220d3a020c015001207240208d5b000233b435883c90d5e0edc1e2805b1b7217842cc85b30b6a16c47ac8dd90fde372c69d829905f60a1c572405b88b200246ad800119da01045e3823f00621abc29783bf078a14cc23b85a3011a323c1a7805b0dde425c85a835303b1023600483490b3500261928d5b000233b40208bc7047e00c41df83c51a2a0d341a584711b2644dc3999097001237646d3835309ee076489d85a31b7101fe6ad800119da01045e3823f00620efc1e2808d064a053c03f8d150696052c03e8d93226e1ccc84b80091bb2369c89d83531cd236e203fc08d1ab600046768041178e08fc01886b10d5e14bc1df8077041a01fc03d8217042606cc6c9808f042236e423b85cb0a622af452d859121a108466ad800119da01045e3823f076e0f142d985b51eb237643f782fb1585053e1df83c5069a01ec1a7408d9ab600046768041178e08fc35886af0a5e14cc046807f00f6364c647814f1bb6142419684e3159a2d6c10887ef08ee023c2da8db8829f1abc6b4408d811a376c0a78d6d1b25053e0468ddb1a2a356c0008ced00822f1c11f86b10bb2053c39c8ab923c60a8c647807518660acc98d8dd4829f34542ec808d1bb6356c0008ced00822f1c11f80310d5e1e046d3814f1bb20024392902b1572478c647807509ee30cc34b82b30bc637520a7c6ad1b6244b40b184b31aee427c6dc408d9a2a015c6ad800119da01045e3823f006202343999097001237642bc807500fa30cc6c98239029e16546ea863d04d115e66ad800119da01045e3823f0062345402b808d0e721bcc6478165010908e63f7912d1b4d01066ad800119da0f2429783bf078a14cc69d8239008201b4038807300de30cc1608d151b26323c1a582a7065216f46ed850909c62c62020cd5b1b4e01042e18579000233b469d8239076e14a435683c50a66143c6ec831b0b8e454412c8183158e135c86445c78d5e0efc1e2834d06961774981450f80021abc1db86ad078a143a2e1c00119da1abc35682f505f63f5c6ec45798082369c00083b70d5e1ab41e285790a1f16cc2878fd68af3058c6ed8d5b0d363762020cd5b1b4e0d4c02044cba20e132c18c4353800233b435682f505f60be46ec91fb18b901066dc8da700820d4c6c985cb000233b42d18d5b1a7608e42e190c71aee00fc239857903b1170e6dc8d5b0d3e37622dec0010d5e2aec67b8ce68b3f18f46dc4595877e0f1433c834d2185160e0008ced0b06356c11c8d3a8b0734ec111800119da08ec1128bc70116345214fcd771b96000467683c9076e300c14f828b15f115f600a840504e60b9c81e80d7033a0ed47918029248640fa276c3c107660c62263c23d050a235a16ac2d513c11126224895f06e22572224c37706fa2b0221cc0150b7a02c2093c015024e0142044c03308920222215cdff14750f0e6ef83c31bc608bc75a43c3849208c46ee42d5933e06e44ea4035933e06dc49940238746105200ac4390cf200d401184c711060f0c215887507e20c3408d80150d020b542c5885a85ab008c441842b10ea0b5446c856d0f7e406c48f442b89da0054285842a8873131c44182d511b2008c2c143c38cf20f0c340857d11f50f0e01a8023078610e42c8857d120516461e3901d0cd110e62be88e4878713b421c8015027a14142858035098e0fc44418023078615f4482853f224247cc3df87cb017630e43bb90a7119a24ac45a457d9106131c011858e806b13b426383f111060b540118015113e00d428588a50a7e44842bd87bf0cf215f480d813d1146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c0ec80c30e6107664798cf883a723cc6b740af8012022c0ca804300ca045c054863f0c8a1a542058389015e05b65d08bbf00de1cc2057c0090c8a038402d89b681532ec46c7863f02aa329c67e83c90a5e0efc29982c31b0e0aa455880a90d2202bc4b1817b030e1402057cca70a5e0efc6bd84f715c606bc0db8a60815314bc1df834707120e340d78add12c606d4530408b8012065403c811700864c54032800107920efc054808b015e33542d181550c7e19141618d871b0617fc15488c70d0219ec8ad41558002335414386451b0502be0ca800901da02ba08bc3b70c8a2432076c6450187038402d40af88e600240ca80430116019434c80af0c7e1a5420587311b9e07646b740af8e6e368402384cd0185022e67e84731a0201fe67c81d9222501e60ca804300ca002429783bf00f201fc057808b046502be29783bf0422329a045c681032a010c032930c80ff2e845d8867f0d02446203cc065000201e45d08b9d17862ec42d188ed0dfe3c5203cc065000201e4045807f0b4616842ce8cd112b63382045c0010d5e14bc1df8cc7192e43a41a380e120b62f7456d8d0c80ff000429b852f0a5214cc03f913511da1bfc2f18ce480ff1abc29783bf00fe329c874834701c2416c5f58adb1b0d01fe29783bf11da1bfc2f1820280f300046898ce91b1e01ac2d188010c7e374a032c001047a08c46634043832a010400480af00f244a40218bc3015202bc5e18001173a14bc1df8b9921d214c41a19007177e2b6c5c6807f00ca461c5d6407f80020f241db829900de01fa021c009032a44a40208079015e010c00480af01160efc29790e90686065432280ed0a5e0efc298800107920edc14c807f01ba016a076c00119d2059c6c7408b815e022c26d8cbd194e32ac271811718c1022e0ca8009008201e404580af0002324c65e8ca70b9203b2021c477008635ec6c781d9040902a60218bb303b20552045c001047a09245ce4079802a0f1412a808b0a6601e407a807101c205b405781c9079214dc29783bf01be02a40148097046a2f2486e850903a6145439b41d38a5e0efc29881d2846b18fc163407980e209541e483bf00f1065600483c9077e06546788235174a095403880790a6609540458c3f078a03d400a8c6d00e207241e4853701be02a460b918f193600a40d0815b012e24ba0b6c01504aa022c03881c9079214dc1df83c50a66011c0b680a9234d08d60578d390b9207fc6928c9b047211dc11a4239848614bc1df90e9089a05fc3eb85151d4a136c27a85871a4108d68948d20832b349464d81ff032a2e94018822b02ce34848e68d39047205fc11a42399a72326c28a84f5046b422c636419583fe08ac2e682530c7e19146988d2d1a4a061c28a851709b608d4690806b08e634740ec84c91a6a30fc0ca872520563a9455c862b08c908d611591cd09ea038469c8c6d17c22bfc892421181be14c20ffc0011995076635786ad0b7e30220ebd21f0ee1074e0008c93196e32bc56d8bd482c708f41128d04818b223444982cd111d030e2948533205d023e29b852f0a5214cc15392e4811b172c226406f80022e741438bba80b70004037805b19c101be143828517ed01965df8001173a08f401f85a10d621ab48ba87d920e6425c03280c503b209f431185b90cc22f02034c5a7007e0a1c96c405b85122f62016c225190e00b464140418c8e0022016c2a9050e2ac2004cda700b600046768009178e08ec69d4009808236e4004806900b6160c111802d000233b42948533030e34ec1128d150bc2023488e84d70a2501a602d8223008236e40008ced21e2178468a82251a75016e03480411b7200b46c98009000233b42978533011e1774057816300de34541928347226e1404399805b212e464487885b10fde372c0eb80e11805023e03480411b7200b46c98009076e14bc1df8533011e023427f85091a2a05fc02d81d30fde037c66181b10185074e03590f10bb63754321840d1a76372c0ff8c0280b700b46c9806b00d201046dc8009000233b41308bc70fde34ec01885b52272453462e8c03050a074c392902b00b5074e0008ced0d5e1ab40ca81d308963762047cddb00d201046dc802d1b2600241088c8f1b4e023c12b82611a2a2f1c3f787110f6a3172047c009005a364c0208db900d2023c6ed82111b4e0efc1e28681159a0d542f090f10fde061c28a42119b4e002408bc17f0a29023e0208db909b6204c037c6af0bba1a32034c06909b601bc68a8117102501be0208db900d201bc6ea85db09b61abc2d5406f80de18940fc83c9077e113c69d406f802a18940fc80411b721ac41e486af077e34ec16182a911d6340a034c0411b7200b46c9800900de023c6ea85d100d21e3439d808d1a2a01ac0518d3a829f18ac568408d8a5e14cc04640699c06118c68a80692152323a047c0410b3d023685480af0a1101be0208db9005a364c0048ad504ae345469d806b1c061e3439d805b814618f46ea40419b4e00b46c9800119da168c2f8800907921abc1db86ad0082016c0578d1500de2f1c04784731aee431c4ad8dd91a76372c14c82870c92416c19291370e66425c04681d518ba196c33084c91611023e004805b015e3454020800119da168c0168d9311da178c6ea86ff1a7501be004805b008200b46c985cb0a5e0efc23b806f0b0e) (ReplayFast.packedGroup 6 0x1a3c1f4835b119622cc34082cd1d950d6e2b1819706b510be217828a88bb18ac06092aa885f21442b1819700420ffc1f4842f087248241ad8457838e233c45b844d83a20b34794443980420ffc1f4841d08ca0d6c369891686b70b8c8b3835b115510be0cb842f170e10e2145c56300420ffc1f48815051623e434086d10c562402145c02107fe20542b18197051649fc42b428b91be0a2c48a443991be06dc413442f922a06dc41742fb8c4a10bc15582a91cb508a611480210cae0ebc36986c30a9621443308872851709c41eb90fc84530084226840307fe1004145822885f3196c44b428b8cb62142114c907114e245c47a83d7032e158c0b1c27121f900860048020814b0e3c88440658392071c0328d29199608ac67840658392071c032816319b9008605280130042006c0e581cd07c20f3405c8050814b029442188870c1e219a088cfa3050e3d32052c003209e0f740528111083e381c17c8e0704520bec2c681c90b2e073414542298392071c114822685f707240e38457116608a6320822882230f7442181110392071c133883d05f621421a6c0d30581044621483dd079e16140e485970be219c4088838910fe2144266888710ae150c35e880b1ef21b9c83341118b2e16141ee8671108620f408884cd0392071c0e886d885fb3c441188f3a85f707440b4c1c9038e2aca088c3dd10a10296001904f07ba0294088841f10a216142cb8671108605a426681c71e9905a626685850b2e19c40b491fd1f3105a62c285970ce20a140708e44822310a400980250b2e071c0b482f9221202743208fd702223edc79784851ce90be621482f90392071c11386411e5e3d741128f7e85f310a42c281c90396165c45988c10ce2196c7af8f831f6e18dc1618fbb055222ba0b4c58d0392165c0e681c702d2442411388b305170ddc1af8825116e11748ab834c82d310a42c685850b2e19047eb8169013a17f20b4c013004a071c088816905f621420b4c1c702d220ac17c82fd1e8902961ee828b0392072c0e38e9d0872232c0528ea71d3e18d416682c311c5029646581c703923a7400981cb004a13cc1128285059a3adc71988e30c6a0292279c1c703923a7476286411d9910e60e381c91d3a16140e585970ce210e432d844d03a23a9c74f8635059a0b0c47a44398392071c75c8ec9044a3aaa145c4f3051620f217dce751cf60bec739428b87ba161400980250b2e10e40e481cb0b2e071c884842905163f5c32080db1d8a3b547538eb71df60b0472682fb054e238a279c3dd0b0a072400980250b2e071c41e82630873107c8798671038e10e2002c1c9038e001226bc22710790a2e21486410b2e071c71b8ed51d4e0a2c7eb88cb05f63bea266c65b110d132e0e581cd07be466c8ea83cc88af07240e3922908ad1326787887e88e3106c862446782364122232c09d1c0d11760e481cd0bad115e6ac88b2889f16340e485971c491136465865b11c1112e459865b118110e6887885085170a2c75382851d890a2e14582891d3d105e09a868d06a9026e04d81df04c50f163369022876f081c85040b1858e02c4160435380020f2448682970c6e02920a7c2e70afa1abc000890d029e0c6a1a4c12906be1a0c1fa9036868f32840d2433784a233aa195c2e7070e0c72091c12306190ca620480d303550986307826085430f4496a429f859e4312134c55103b109861ea9271082d0966139825884b709cc84082598582413421c829684ab18ac91842539b2a069211fd01f0cd108e61f8857a846b196c1b892e284670cb41948f5484233a3c1958e86840b08bc051420381d20c9c172870f0255076629f856c802b005492441d3802a30f20dec0151815065600a8664809300540244145802a05120c0c0150541035600a80d482db00546024155802a306a052c015014902c600a80b0829f005419b4147802a185a097c015174d045e00a81468217005408540ed802a4ad2061c015253d02be00a92768153005487a408f802a4392045c0150b3100a600a802880ff46ac1a7821880f30004649405ba0b21e0a021c0151c0e340a020c3631bd900b603882590305002601686f5001100b60048041005a010c5db80df1a52010c5db800119ba0f241db852f077e30a40708bf3052e32bc0d88285006a000466e817b030231fc0de8c50808734a40008cdd006208ec32286951b56102c14385a925f100b6020800900020654021805b0102099c016863f00ca0f241df82c3157a01e40a78d0c80f3000402e808f055233945c580dd17f500b6040847708f201e431f86450d2a102c0168cfd02aa04ba016c3c9077e0b0c03291cd005a01fc689402d80020f241db82990b9a022c1548dd319ca32dc2358031211600b2045c05d21a501e623b8065000233646808d7b00ba119c6cf8af3050e19146cd406f80ba358202dc079001201040ca804308ce016c1e483bf0586019400083b71742099c5df82a90c8a0a640378ab080b7002402181950a5e14cc900805b02f6061c598405b88ce037c070800100b6325c5ea8c93011e131a02dc52f077e038406f81b107920edc0008297006a191402d4035806a278203cc009032a045c0218065011602a431f80791786344c6e980ed00d62bca03cc009011601e40ca804300ca045c054863f08e61abc057868f0afe191434a840b02da)) (q (ReplayFast.packedGroup 6 0x1fec832459b862247722ccc011001a054a16dc04505b5165611e8e3085f726d491b89ae84b7066c05783b4829f101496182730582084c2ca908104b618942c18575029e0ed41e683df0b3226fc4e583f105f642b22ccc405258609cc160821304b616540a783b5079a0f7c840857501c618e414d80e5008a496404f414f880a420413992c30582084c12d8595015e066c1e683df029e18942c18575139a26fc4e189bb138a0fc42a4855f245a1b3a2cac40504e60b0484086af0d6223fc30e808e84b710141d882ed05de02bc12d4583880a09cc16082130d5a0f9c2c180af033640ea2c1c3e70d5a101413983b52146096a0a7c3e3029d15e61b882f88a8f156c89843c58a160f1229bc555251d0c5e12583168a670d74977453180021e4a17bc00105ed081602e820487970f941e541db8b5e076a294c563259d05561dd81548a1f00048e545098002319227fc35f244113de2ad921c89af0424613444b837247ca15cc3fb057110e601b8ba286130004184442f87ea336a213c39318f105561e4815486a70ffc3004347a0161dba17dc54313990be6487856c847f08fc3df4163908607b40b1884305f20f7c27942f989e6004c0128849243610041a9834682c7210c0b181ed87ce10ba0b1c1631086217c1ef919b0c0a000c0f686410392072c0e681c700120f3420e910909ad07b60e381cb07be466c14b861f0c0a4404214842707fe221c27b83ff10ae07240e381ed0f7a20f40fd81691e3618d411d82fb01b638120f6c8870b0a165c338843924ea0be40f644398b0a165c33883ff0b1a1a3c214835709fe112c21c44ff8b1a16142fe816889ef205c3ad8815100e219c42b85490d760e8c1ec88510f7a0e4441e84f7103d0bee17d8e6b054e3dd227bc36b07e63252279c16310bd13363569144845308a446d44cb9a6e0aac812448587a6210a22bc06701463c0c8928ef282d307240b484571eae08ac7cb4457844a08f47b8444f89960012217c61f233510462a990b0876f0f9c3f343478802132a032d19b0c820192198d2810edd0a2e80d92c8846b18f41334233870a0eda0b1c88702c6102c5e992e710fd08a63b7901f203605d20b1c28b10ae08a4340816284530a2c2c685970d1d058e11481630516215c1b282330a163ed2119c8870b0a165c439866f046508a6145885706ca058c2c685970d2621dc3418fbf08161b520b1c8870516215c1b2816310ee1a0c114887307aa07340e3887f0a8608d497188510cae0e4c086883d06420f8c42182d323bd08a62a3865925c5058e145885706ca221c1f583d502c6046c09b883710fe102c7878557068d058e443828b10ae21fc2a1816310a21a0411a416390ae0e4c41e82290cb221cc086850b0b1a058c236818a8453150c1b283eb07aa102c114869d101e0b443bb88491fd20084787428b910e0a2c43b813d066220dc2178851082221fa217c1c9039a071c1c38d1f075e0c640868d068823150c0dc835b87aa0dc43e3906486630a2c92f88768517221c0e481cd051620dc29a8135080e0e1c43f835510a2150c496428b910e0a2c1c38851099a21fc0dc854304520c6e83792d285170fbc26d8887089e046c43f81b90a860c32119c6591f7908a62a18cb084230b3c20841759a6e1ffc81241638b1a165c3478504829b210c40f8849059e1bdc088c76f20360f1c43640c5900e2d7a052c5570a8615b2010c1c9039610241a6401b8aaa1b3a002c59700420ffc2c6868f02220014200840307d2072400d8025014a0e3c1c8814d02c603142b18175115e209434081211d160a9c15492a882eb07240e3868102ea20a40908e85044a3a2a0bac1c9059a07ec41381211d15058e0b1868103923d5474781fb112604844144163911a209434081211d1d02962cb802107fe16343478111000a100c1d781c9039a071c18c80a502c620f47038175045208cc1088e8c84670cc41198f4e84533e141198e8e82eb006c01281750299058e34083691f090296010859707fe1634347811108020724052822902c61cbc45542298392071c457868106d23d841128f3282c70b3441e40a5838e00841d78005039a0c6418d86570222100c1f485850b2e02942f8929d0cde043441b85630d021b3440b86e70d460dac40f411180420ffc42b4005804210041ff85850b2e071c114828b0d6600143388111119e23e447388b7059a074479241118b0a165c14586b30ce200841ff858d0d1e001411484010806071c08888c511c622bc0e886811e9504462c285970d6619c4088888d115622cc0cb856307b6058a088c1c903f61a047bb400580420ffc200842f11ce23e4467835b05161acc11485850b2e19c4088841d221204440e3864108ae0ddc002882e88af3cc47c182871f6d04461ed81c9038e3e8c7bc811105521fa435b442f85161acc114802108020ffc2c685850b2e1a3c338842f11c60d7c21cc6811f7a1074808442f8b0a165c14586b30ce208a401081ed8b2e0ffc2c6868f03921a0480881ed083a18ec884435b8042100c41b428b8042100c41b802105161004424428b80420ffc217828b06b610e42c88910887300941ff801b080605342cb858d0d1e0fa421c882b0d02048473f4439832e0b8c8b38cd3104d0d6e002828b085e158c0cb802107fe0d6c47c843908ad001604e800486b7165c01083ff0b1a) (ReplayFast.packedGroup 6 0x16342c281c9002600942cb844f20320f7c210838921e619c40b1868f187e34d40ff8cf11a720bfc19788f880bf0fc442f405d8396071c8ae800480af074418340538b1a07242cb81cd080e494c20b40478a8648fc91b40458cfe001a01ed223231900ee20484cc806f07845d540339012013c26a40318cfe46a4930400f84d6011413240079d96001c0238ef5006e3b8400784791bce11cc773807300ba3bba003c0471dea00dc770800f08f2379c2398ee723163c0c76580310e661f8c7858645000e45a41564031808e3bd401b8ee1001e11e46f384731dce00c47568ecb008a00cc8c580731dde00ec27a8e7f08ae3aec2f6825106460cdc5e4809f0b16053c8dc403b808e3bd401b8ee1001e11e46f3847322be3b9a018c00f006e3b840238ef508f2379c0708e3b1d96011c77a80371dc2003c23c8de708e63b9c8c58f030b4200c2019c0471dea00dc770800f08f2379c2398ee723163c0c0398eef0b42061c0708ecb1c7648147568031a3ce00c414287291d761d2c2f692e90646393a007c03b1bce00dc77080471dea16840299073213e12cc0078ee7007a017c7838063000e079471d80670bee1f7437980331db20c5c777922f1cfd00ce0078ee7007a00dc77080471dea018c00380331d5a01a47654033801e3b9c01e80371dc2011c77a85a10076379c02f8f0700a641cc031800703ca38ec03385f70fba1bcc84f84b300660c4492d805680cf011c77a82230496090c76c8f9b1d59017e0238ef50076379c01b8ee100a641cc84f84b30d3e1cfc7778ed91cde061428b4057864615dc727403d808e3bd42e6803c801f3b2c0238ef50b9600dc770803b1bce014c839909f09660924777911b0b96017c3eb87dd1d4a1bcc2c3800f09b6056428940539d961f643c386ef006e3b8401d8de70066011c77a824922ea15dc7818e4f0f463b9c02f85cb1dde118c00784db02b2145201dc03b1382014c75d80571dce3b2c0238ef50b9600dc77082511d5a01a400380638c8a3c2a01dc0471dea00ec756823d1d9500ee0298ebb00e2011c77a80451d9600ec777405d847a00ec0228eac80af014c01e405585da4b1a029c0471dea014c1188eca80a700dc77080471dea168402980071d96015477386ff0b290156765805700aa393a02bc0371dc2011c77a85a100c6200402e40559d96011c77a80371dc216843d18f031002019c21c4053806e3b840238ef50b9a16842fb87d920e6079471d87d7040a3b2a023c6471e1500de01b85071ddd00de01b8eca807b44a475d403b8446091c01e403780d600dc72780531dea037c01d87d9212e192c06e8e3a8077379c77a823d008e00ec773404780624bac75d403b88ee023201bd0991d5a00c475d80531dea39bc01d805705460aac7818047000e00dc02a8de6806f014c77a90dd006e3b6202ac0531dea4264756823d1cde00ec02a872d0de600c475d86f102ce39fc77388f11ddd011e84c8ead00623aec0298ef51cde00ec02b82ab1e06179c151823d0b76461c71d864b0e5a1bcc22a800d008e08748438de704da1bc41a18e7e80af131c71d823d230e001c02a82870e99014e73780571c9e3b2c0368ee722d6379c01780c71d7600c41178ead00a6424c6e3807d096639fc0ae80e7173e1bc476c86ef04ba1c248bc902880db3b2c737840d1c7601b475d909901663ab2036c03100d7426475640579cde01ac03a806d00ee39fc6f38ebb00de3ab4765802f01ce057402b800d045e371c25980f91db2097487890290bb60bd478181010e16028a035ce6f1976070475685311d763b2c035825f04ba379c76c80f9805e05ac07c85a680d7070475680531dde3b2c65d85311d76424c773806b0e4209f412b8f0315e608b411781d484af176c87841d59bce00f601e8ed8838339bc0378ebb1d9610348fa8e3b1dce02ce142803b22a2379c11d805f0382095c76c80b302d705ac77791391cdd01be0188eca806f3bbc863869f1e0d00c60188de7006e3b9c0378ee122d63bd42d182252316256c781800705520a1c2ff859f1c9e23bc39987350fc6425c3a586130c2201540ea82d70a9200ec3aa459f8062037c6f3406f8062379c03780df1c9d10e673f91e11ddd01be0188de700de0ab60708e3a80df018c0188de7006e3b9c11291990e4a40ac051805da3163c0a018c05d1dea01bc7708031006e3b9c156843880bb01bc77085af00ba173423c80691002001c2cac6391e0501be02e80371dce08940378ef50b2a028c4778f030f46393a2cac0310e66425c32580551c76461c0034439a3ea393a156c2a7044a10e402a8007055a190c77a42ad844a173423c82ad2056167a21cc05d0e4a40ac05188ef1e0618f477a406f806e3b9c8fa8e4f044a103471d828518b6169a01bc22500d6165403780371bce11d4770840d1c760a1431e8af31e0501be2d9859500d616ac71d84390b5201bc00386351e0516ae0188595044a16d437685770b5516d6035902b0146169e31e8f028b2b3bd42da85d90b2a169a2dac5b51de9169e77a85a70b6b11dc2d9c0371bcd169e71d85d9044a169c6f3859f20561c9c2d5c0dd1c9d167e2d1859e8b4f168c2ec8225040a167e3eb85f6840b40ac06d88ef1c9d00de2ec822501c2037c71d8e4f050a00dc56b92ff0e663b8484b91950f763bd2037c06f21be08122cec5430cb6))) (q (q (ReplayFast.packedGroup 6 0x16261cc8edb01f316cc07c85888b6703e42d9414b8296050c01445b386fa0dc44b9458992f60ddc59a43a186f60b441d042f385e6162410f45af87e21efc61687ca8b57149c8ec45a98a2e3bc22d3c38523e116961f8843c857319e415c44bb8cb212ea2d0c6cf0b4218ac93f8b108b470fec7d8407d881201f208bc1171185168693f8b508b3f49fc5b5413b827a162a04ac39303ba02549084131827604c223dc5f508f5165e30f904c8b2b0bb4266459383ba0eda128c2510e0116361c8929c8b0f0da48fb45858c02187c36986c107760a64904842906223ee2098c1310051160e330857da4fe1a0427f457787f214c606082548233154c08c451383e60f1a280c68121f649fa27ac563230913ce10a82c483fb07f422b80730585013e02781f689df198435544d581e60b02267d0af0e01132e2a08a388993188430c8052898f14447c943058cc203f418244bf820227ca041c555010512f66778816893b1f34907448b8882122a24cc431087112163408af488cb0f6c12d446387b6155412d44578d5e428a227c1dd202904061e38a4080170404005444382021b8a21cc1010f6510d60809142886704043d8443182021b8219fc40107be09cc19f9056882f18a436485d5093110362a9899687530e3c19c436386ee167219bc36317e10cbe08083db0f7e1f0480d8807204a1e0c7c586bb0c9a173c2d286070f9d0c6e80587be862f0b9c6ae42fda036326217dc075025d0b6e94a86cc85af02ec0e142ada44a0aae82c927e850b155423f8669018218ac38d415386fa4a42079c0f302a5099e1be82f884bf0fc41e983c7059e404a0f7c54303dd096e912906f03b1054e03d815284af18ac68842518f961ddc89741efa0fe4a62019c1ef23fe00ca125c2e7070a312a118c3d5241a106c7f4422f8f7e1e62116c1cf060d08ae1dd8c42844f0ffc1c184ce844b0f8404f421d870637aa102c4ad0ca907b62b2806f036507560f281ac8397154c90541c98be21aa2080c881039222042aa810110f210d421981cb10c2081444481d51072065c1fe879f235e206c40681b70d9e208410e884b256207b210ec62b10dd075643088810aaa10c42198565080621bc0d8801d0176087442541cb910215540ea8839020221e421a8433044a08e48d781cb044e0df441042278aca04dc8188c5f065a2162112c8810aaa10c421981bb003a20844259257017621bc10ec62b078e1e6c24e42059102155421a8433040a100c1ff883910b2065c3cf881b24fd0816369810110f210c410281971b22369441c84ef09ea06ba102c3e1110215540808879086a10cc3cf91af1036081411281b71042467c10e4225840a20e492f821d8d022162102c8810aaa1b343c183f71072497c42c41ff87aa3fa20f6d06510a5079606780cb00510786067925083ab10d42198197037246ba080c881039204020e5c435086615b40e587bf074a1e820e6c543063641920e5c43508660be41d491ae838f19fc0e341c98a8221a20e0c1fb057d05ae07e81c0820304041d4816a838f0ddc3524101886a10c4219855b02010706330814e832b14042f48322804b0c9401241858ede44ba0c0c335057e0e8c1538412804b1a44012416b886a10c433f92610ab636b20b4c79d102a49820b3c37d02c70f5446d415d87aa32c434d88da82031e743d58100829f12f428d84be829b07842fd826c828f110c17e407d80fa06ca0a2ce530cda301a097c27307620bb414c904d009600a208bc1171faa11d47f3411788f211dc7e2411185f6268a085d01f2036132a080c67f09c903e61b2836b06be25d2076c543245a49fa073c13524b2062406580cf00d903562a08700818f16648e840c381a60b12059c25105b500160028582815f001412d40a3800a15f200ac0050029027e002819480930014024408d800a0512045c005030101f600280d480eb00140a34073800a04ba037c005022d01b6002810a80d300140764067800a030a031c005015d014e002808a805300140144013836e4bca002c0670026071c0e48e9d00c600140298bd280c7004c0e481c700c5014e0e48013038e014c031c063044d014e02980678c8e019a029c013038e072402980691a82061c032cf911e4208ac7a84053800a014c1c3890b002616340e485970d1e1a04032806d1f2a08ac7aa406d80ca004c0e48225047a3dba032c0130392071c7938f4104623c62029c053000b019c009800507be0194033841d089d01ae29281ae80a7004c111839700a6132400982230b1a16140e481c70bfa3a72034c01305a6058a033c01302d2018e111858d0b0a17f202fc3d1255901762a1855311a500861fd9026802720f40e481c70042004c00283df04fa466c0b18c9b1d9a113c20e864104c9004e010801300ba217c279887f03da121440f837d082a1dbc80d805f090a207c1be84150ede406c2aa86cf029a18946e8405f83da49fc0a6840510ad017642f8021002620f423283570726017443f885107a20cc420a405d871a215a012c683000d0086010885f107a00141ef81c703960a640e480250c86099a012c0e100b9008620584f30816004c26481ed108612140108849059e009442b8365004221240888412804b008442485930b1a165c92f886d0c661a3443b862b0cfe3e72009c013000a017a009c83d07e2217c0f6827d07d2) (ReplayFast.packedGroup 6 0x2c177925f0a860fec2aa856f215a1efc315901b24fe2d82177c08100160fec2a182ef086e2a82177c3fb0a8616444c98ab7014a3e1c1868b610f8219e408d880704822d7c5a0420d94220904500410b8a82037e04189d28143201c92f90170b89002e06f808100161504050810b05de0f7483c83510b51042e05080df0102002c10685710f82201c3df901b0a820f1c2ea859f20f244041ee810a81bf0284040800b082e0f0c17785410b52100c20790190ba2037c0418aba8b53020c53743c38102002c05085a881bf191c06f83c28b53105c2b887bf203615041e385a90aaa17542018565081e345c80c82190c8e037c1e1920d159517560418a908b5315c43df901b078e167c2b887bf20360f1c3e088070b52100c2b2840f1a2e06bc0a0810b03ca018c1ef85d503bf077c68d45a98ae21efc80d83c70bbd105e10683518a8224d400989e685df15c42a087c1100e066a106c5410ae21efc80f8669203617b40098a1081430284106925f0ae21efc113d01b078e26b2106c0a10102002c2a085710f7e1f04113901f0cd2201c52290651401042e94c8b5f15d100e61a7835107820bb4177820f041a00e2050d25f0ae21f04403800b0a8202040508383033502864d085710f82201c3df808107fe002c2a08c4305ce066a01cc0750c99002e040800b0da642fc2b887bf20360f1c4d6810b1d99002e04090bf0ae21f043c887bf20361b4c1f0854109b615542d484b30a961b144f789350c0a11fc246926f0072211c4d0819707fa1e0c976830d235e193c05080bf023a002a0f5c5710f7e1e5c80d8555082e065c1fe90250f060c348d786270c9e04742d0405380c6132414e829b04ee02a40f580528cab019c32a400b8eca002a339c3fb129114062a9879885e70034179425587f60952182c3f70a0105ee1be8304818f05ec063414587ca05122e4c3e32509009626d8024814b06dc05245a5837616922ddc3d10b75165e1f385968b7b09cc2ba4233880a08ca1dac38f0ce50c2682b827308020ed41ef830889e323fc5f14123836e048a051c3e3014513ae0dc893c88fb02ec01042ab87ce187c36341538a86054a12bc54304ad059e2ab856d0f961ddc0b38a4484af0f5417c418189e219d20a9c3d504cd05261559298810306040a98257010205242de847d0aae15bc3e087cb0472201c3bb815d13ed11f69738a7a8103054c04081a58a8227b2040c18102a6095c27583ef126a155c68882390ade112c2e787bf0f821f143e5901f0f221e3c3bb81a5087a047c08e89ed13ca1a5c33d83d3139e4a8c4f889ef108e02ec05e8627092e05cc85c80ab01c6020423e89ea89d7054c0a489a084af27a40a9c2570292060427585c902a61a362a089aa82a7054c08589088b93060427582570aaa15bc3e587770f7e344431585c9029226b22e4c10b0ded13ae0a4818109d6150454d859116e113ae0c0868d093315542b787bf203e111e3348a1e860f05ac0b9c447088a126201fc3d706ee198407e816b0d4a1aac1838173256e00fc22284410b9213aa346c181029215542b787bf20360f1c54e42578d1a05240c082570d5e15042c889928d5f0604346814904ae112c060894084af25442a0825712a5120e13a827709051a8e5ab929915dd1a7e4c4899103de259a34ec5411439104616784108d3327dc94c89ce8d2f0df496e469385a22eba21dc3ed087505260c0814913da28d4347d2d7078d169e1e983f1178910ee1678d988293150421d81810d1e0fc44f789410aaa08e42b786790f961ddc21e8a0102a6020c1688a11138a101c0a485a68d1f150421d81810c2e16de04185b68c2f150412b45a18ece10e22b5ca272166275221dca1d0a82060421d8b210aa615ac3df901b24be168221dc18124be150421d86168d1b262c4b689890302150421d468986ca49fc20d829e8b4701bc0d7429f87a60a7a0c0c5a3037624644a0893f126a159492f81811271046622f906f023106061b283ed0d0209541e380bb102e20740d6875b0eee046c0c0467180c64112326c0630539168e2d1925f0c9a06dc54e8a71153619be2a986658a82198e1fd862b0f5919364c4896d131615dc4a745a3943a15542a085590b4315542d185a08c97020c50546358a82020a311c68112f518662aa85128c2f49ec5a845e984e617a2309c645053116062c08dbe8ba34af42e8424384863ca22e8cd791a7a1742308c24904763d0a12ec3df0c3e34bc12e82988c0f154c92345f781520a5a2f6d27f12fd17a610982fb024e0f322eed0ff03860cf42ee45c7842a171a16ec63f05b9093e13983df21fe070c31b824f0531177e5418aab01da2a42179c01103be0bca2eec40104e60f7c1e6863711fd0bee177821505f5176e036819286130c2414b45b18b6240222ecc3c101ea02a22ebd01b07f61b322eac4030fa6497c1cd84208ba335e466781ec8b9b49fc56445c78d160d422e2ca7b16be29b20cdc9f720ca27920a1c3c104ee0d3c344805280ab050c02a41478c7609aa032c14700c903be0cd80ee8b87150c2a089948b7b150c2a08b2c8b770f64513448988fe150485c905d091110668319146847f08fc20c43c58a960f120edcee3212e076a2dcc3e3179d16de92f89e6851719e414587be8b6b420c50045b38a86289a234c53f1441065609b8565032a11a201dc2730075)) (q (ReplayFast.packedGroup 6 0x82c1cd411f800217a201fc37701fa00fc08f816e82bf402c8538205073d03be4e99299143101c62ab82730f7e1f043e5901f100e1ddc85b8a0b07e210f44fc913314320ee41ea86b902c6195c1ab837915be26f2015c39d1bde3b6a009c02b00e20c8403880ef0056021c55b8a0b06fa004a038c1db01de002c015808700e2057c36a818302ce4a8c6f78164830700ac04380ef00e215543cc87bf0f96406c3bb82b70b4a269a0afcedb0b12059c6f740718056021c07781db00e2155c0af92a302ca1e643df870306fa282a0b2c5171da1057e0058597016e187c1db86b30aae09f42a082a301f23b5475f815f04460b643a487e30df2327413e901f203605d4812820905ee17fc9438ed282bf155c2a091dd0556149c292854b0ade1efc28b87d080e3002c36a8edb0b12059c0af80710f7d057e2ab879880e3407c80d8e5d02ea057c0b28ef11ce237a4038818283b7002c077802b073a0e641ab808702ce0c1c1ab801282cf059c2c986d48027155c2a080130ada1f2c3bb8a0b06820f4c4e941679d9a0bd411182a304fa09cc0ee83e305b2113c757878903b61d22077c00b005603bc0b3831b00aa0c86183837d134d0c6e36a808717be269a0b3c35702ce0154183c0870aaa15042b687cb0eee269c1f88415041b0f4c4cf4167810e32b41ab86d502ce021c2aa85410ada1f2c3bb820d0dd60d02106ca9f241629920b3cecd19821014151827d207a0e7c11182070b7a1bec16c8ebd01a21d1c8158ab9211a3ba2077c00b005603bc2ab80870a820832077c1670056021c00585570a8215b43df80ef040b406c80f8405226639743c1817504f6046c33c821500ce081403480151ca6145c2d540ef8f7e406c80f839f040e05d202ac6ad080a09cc1f38597000a02dc05a80d1005203bc02a420d863615b20b3c00b0056021c10685410aae15b43e088070f7e406c80f86d502ea409469b91291dd2125c0b3856a841b1b546608cc3207a338c0f5c39f1db611241b9867681ab18fc16240b181ae351c302862100062fa45fa806301a202c2015c0d5001600ac0db816a8057002c06a802b02d73c344da402b8aae03542a0856d00160c242ab84010f7e1f043e1901f203644cc3a987a50e261b9c85b8e5d02ea1e0c1d9827b0236047c33c802b13a62864369919d02d61f7c1c784d90a2e14120b5c39b13f2082c01f809f142500ae00584010f7e44cc80d901f02ea09ec13c83b304de0c245ae900b0706085410983570f7e407c72e811d023e046c80d8783204a34dc2ab90b70f861b9c38987c10f221e542a084db03d61b4c04f811500aa00a4015816b0cf2173c2a089d1109e0834501867b017a189c0b9843124de183421c416b8b9e1e943a983fd032e0c8423f80bd0c4e1e74327830707ae0eb40e28431088610e4252844502d50c1e420830713b90c864ed803f147d07ae3df901f1cba047c3e186e70e261f043d287530a8228244e689e3110a291423f803f03d6197c2f986aa8613155c2008273045d0ade93f8a7c845f44cc11742938a82029400987bf0f82201c94c8b5f13a627441c1900a81ab002c06a8293036e00d40e589ac852715042aa927b0ada1f04403929916be274c80b89d081ab150406a81b70aaa15a404187c1134a201c80b8b5f13450356200827320ae0f7c06a87bf0f821e4440382b716be122421f832107921bf40f4830901561234302901509e23e6c149852b195241ec28b43c993f22adc4d14321a02e30e44d142b7a26626b2040c321127d01961f982b6801701944f68065127e020400590bf001602042018565035e046c92f8065147a283c51a83c7102a205c403875b08060f2215bc1fb056d0f265af836b0d0227fc15f901903f6270a005c00b00ca24fa005c06500160c860db89aa84bb06dc4d0406580ca0974005431199ae06a212ec9350a8206dc2db89a080cb020403290bf07920c820c0c6d307c21b0430f87eb053a0a647cd85c10622060412e440f9d8249fa1e4c00b010201942a081b70c020ffc20b4149859a3e92032c065001602040a483c90642103c05d825512d2266444e85ec8293119421b840f0176095452289db02922842232c1b724be077e33789ac80cb002c0408065220243dc1ff84370641050649785571272483491d881a80cb1194032808107be0c8420185651a2e06bc20784210282079403181df0736079c68d4321864224ba232c0650793020492f90170a820c844a5895920ca201480d83c712a50c862bb8940852f154c33142278aaa15643644065801606dc04083df0a82089c032854d0642066420185651a2e06bc20784210282079403181df073617440f3829705360f2424186370c8214ec25684f909f617bc03a4321934a26d44d7855524710196040800b0a82089c1ef84370332100c2b28d17035e103c21081410176079403181df073617440f3810f052e0a6c1e083c9090619041908f2d00ca09544e24437836e150420bc0831349089e0db925f202e268c4da9065044e20121e1c80923f213421b3c36703810d461dd860085df2d7c4ff42418aa61192050c7c1100e2d7c80b8a808017002c4f680a10016020412090bf24be2d947a9927a848328d42c889aa8143002c04082ef1656154c2a186b30ada49ec3df87c1162a407c80d8807014239743c18b5f023619e41208b0c85df) (q (ReplayFast.packedGroup 6 0x270c80d875303a20b6a040c1fd010200fc04f8a1d202e0892108c2790051027e04f90bf1439027e51e809f13fd02060fe803f0102180c4d541fd801600fc51c41efa0420f4c1f6821083070e1468f41538aa607ba0a0c279030500fe01f81bb0a8207ac0a9803f001605040dd8541099e06ec2a085a70376121411c4141828200fc00581bb0a8207f426783f10376150411c867913e608cc4ef892b139107f60dd85410c2e133c0dd843b1605054e01f81bb0a82002c0a981eb0a8206ec926823882a7054c0a0803f0376150400581eb0a8206ec951861f04721c0433c87cb0eee08140dd81fd13921a4c4f942058d5a40f4051852b194907f60ee8385190a16e436d80b7217647c20f7c7750f2a1e620a9c03f0016054c2a081bb03d5054e1f885550376054c5274141807e06ec2a0800b03d6050450241eb8cfe08e20a0c1bb0a820f440a0406ba17601aa0e2c6872511027e33f8362807f027c2aa803f0016288c043854102ca27a4194811b143e15a43df87a90a8e116c50d41658a8203e204fc09f007d03f6343820081bf1c1c07e40a181a6370c194409f836e1504005809f1e1a02840b28167038a020c06f8a11039628620e2c67f0a82070c312822683870ca416580c307660d0c87741659e1a06dc2a089b50cfe0d8c4d18123a02e105a050c9b1149e059c52081cb13bd027e2a0809f014242fc2a8854102ca048c80b819b8ab205ae3838cf313cd05962a88541247d048e2a88541033603e62ac8cf2814306dc4d08cf3102a205c403875b0142268c8328533136a0d4c4d240a1836e19fc80b869102a22694092836b057e3a4c0fd838f1261027e2a089f30aaa1564080403f81421504005803f0aaa288c091856d0cfe49ec06987bf0f86282c80d86e70f6e189491e89bf06fe1aa42fa8a1a807f150401f8503217e059c2a7832902ca15b43df901b0cfe1edc00386252346030a01fc5550a82070c01f80f90ada267c3e08807253205aa01fc555080215044d889df05262adc1fe8a4f142a42b4976856d07c21b4c31280bb0f821f0c2e982c5058e1d4c3d287130dce281410a827b007e027c52341c38802150413981c301f249ec4d2821d1e1a268c0e689b4838708bc4d8416f97ea01ca022c6910089059e19485030a5e034c20481992202415c0e19081067e093c03d8631043d0596527862d13bd048e51189a701f30ff409140a18a82002c0508165217e03e20b2c5550ada1efc80d81650c0633cc4d041658aaa15b43df901b097d028600580a10d2215042aa927b0ada1efc80d804516320f1c5b340fd99e629ba07cca2300e227a2050c541001615542b687bf0f82406c40380a11446029667989e88143405c0cd808999e60402038c67f1f0d002e00580fc80ab0cc47f4402b87a62762005c02b0016004c05080710ae21f2c3bb8a1d0b4e2762015c00b00260284038802b0b2e02dc05a80550812034c0f640558016004c05080710056165c02a83b702ca088c2c98589073203e431f864701ba038405282c51da644a484c8e4b1bc214fc3bf8ecf00b202220b2c00b00260284038802b07ce015430f8273014a14f4927811d85564a8c7dc40a581421554005801300e215bc05287bf203e0ada038c01d085500ae7a9800b04e6028400985710056034c1658d790c4a344453a8b4e80571efc7a980a10daa002c009802b02ce07bc2c4402b8daa330465681eb207a01c401540fd802624fa052d27b151d0286009893f0026002c00e80a1080202042aa80a50d5a0f848ce80fd0a7a493c95f89ab0c0a185430d8ab7000615c450781fd0f7e0f0480f816e81fb002c009801d010215542b787bf203e0b64009800b003a028420080810aaa15bc3e087530f7e406c80f80a507c2467413385d3071226ac899817504f605944ec89ff138603f451b40a5803a15547a985710f7e407c16c85550ae21f0440387bf2036407c2008f53003a099c15184db040a02944d5819707fa44cc72e8d37204a1e0c137811d0c52189c249879d147a193c1ed86bb0ec6182c0e28433244a1d92133c40104e63c347a985710f7e44cc0f7826685df0f6c15640a18da63d4c050801324be08960418a0e81431b4c00980a10102004c4a883fd0aae26542e1856f0af61f04340880712fa2d7c80b897681431b4c0098225036e48cc552855504ce02842b440a597062a844948afd0a860cbc0524225802615543698f530ade1efc80f822505b3099c15bd0b7141d099e0418a8e844b15543698f530ade1f04403901705de28f2102c7c1100e1efc5808a6716be402c1c18ae683df30e44d541e383c609b207ec0fd0cc2015e1bb83d700ad004e00985650a06002a0aec0630b2d05062aa83f104cd004e009892f02ba002c0a08f0d010d05060ae80130016021c2a0894702be24dc10e814082bf155c469415d8016004c102815d07fa155c2a0856f215a15ec97687bf0c4a02ec80f8e5d023619e40af8681127105762ab801303de0814009854107fa155c005856f0af61efc3e087cb100e1ddc1128c390d3e05744b5422587fa155c2b787cb0eee1f04403857b0c4605743408984840b002c0098f0d0aae08140f7c1ef128d0816184893283b718c46e441a3a036407c72e81750236313a0c1c40521cd05be3698401044a0594318868b06aa0b1408d81a282cb1b4c3ef8225042a) (ReplayFast.packedGroup 6 0x654881822d13e906561eb8261053d061651280ad1232260c1cc8ebf032a30048e183d7142e0b8c3b18184832b0a04141827f1c6a3b5414a8ea0815b0d4c51289e1015a06541468961073e246406982b113961fcc50340ad851a06544a280ad01a635e44e582d30e0902b61cf896107a60fc405689b2851b06541468919046b081c06980c303c20ca42ba813f04f200a404c80e3009608d2146ca250d9606541038979051a034c0618d790c4a31d4825428d832a25e4114c2070d9608a44d9419592f2065448c925f144a07be36589f513c2293416791de832b2894365819524be0bc415d8302832b27d40f78195151107be0f7828c86072c3c3b08b3285e32bb43b08b0a85770fc420a876f2036498412f925f17090ae617181970e9e10ba158d10d2372038a126c35d04990a4e27f86cc851f027481a403f96ee263c5bc849f007d0a362118a6a84c72adc50b424d86ee2cea0e2ca1713ea272c09081c4836b0fac0da8336845b007452641ef93ea07bc4d942218cf204ea0f8c3cd05760d520e4c27108761d0c77e41bfa2b20d52029c2c904ea0d8a01cc04f0072014a0cac591168d010e19c82770cce010a029c94507ce187c50389f5254629240ca89b300a6290c0df925724a612bc06783bb0c9906fe1e388170dce41b42af847f142e1a0461183ed0d22293400382f1093e48548a081bf0d520e94272865d0e46172c24782b080a707841738387080e0c5c029820f0a6906561f68531148505a60ca925680730bd401c90cf17f20f4450b89f505c61a04157876f0826290c23f862b078e157c40b88190eb61ba419982a70935053e32b82aa8073013c01c894481ff19fc9108cf2807327d401c89b324be03fa01cc9f506e20f4401c89cb05a210dc86240398ac60dc41e883e70c3e02741c680ff027a06440c4850b01ee28c452484410cc22d640a786790f4e00e43ab822d0db503fe1b88a4d0cfe33cc40b86e7167e29242a58da9055503ee24b8f1e809f27844a282b9009e03ec07f41318c8a18fc00a827b059503fe1e986ad142e03fc50383e5184626cc0cc84fd06521024526811b23be412416982e11396109c1e68279011503fe50b83eb07a6065c2b18a0707ca308c3408783102e206c40e875b0dce1ddc18389cb013a0e4c07f8a4d078a29242a2816905c2109c521847f0f3e04c40e486a508a212d47d64131813a046c09882bf019a07e4162863d04d507260c8818904421b74354877f146105a690981f9039209aa07fc6810f06205c83685630252464c82082e10efa292207dc9e105ea433c07d839713961fcc8dc91c103e237ea07dc09d142e0b8c07d89b309fa0ca42338a4c81f71a0417183f107a2065c2b18783232643f440a8817103a29343a9875b0eee1de4209811b05262e3c07b86611856062a027c9450572137c8e186cb07e227844d98563009e281c1e58a490a8a03ec526816908fe290a07dc38705ce04f409d870d0cf2272c20d8782815b0d1c20a404f89be26cc43e89e10d960fc420282f506e2110c526813d009e272c16981d1060e1dbc3b88773203e406c3a087530e7a1e0c33c867d0cf602b4524854b094e142c1e18f20815b07441928661256e0a3418180ff01f602b41d582e1051e0d54306860903f210d421c824d0e1e10c446480590a51013e04e838d040e4b140c482630bf6013a221c37109be26cc150867f231a0b4c40b89cb0dce02740e492c485730ae44fa441b88360c1a15cc2b913c2308c21fc29f086f1dbc80d83c7148510ce31584f68847164458243ad819602741b18188873702741c680e6857325141cd89e1059e09c41d68a0713660b9c1c3813524b2101c1a780bb0572290a1d6c2cf1366497c1d64203832e406c3b187830cf6080a1cdc39b13c10f262fa84ee875b0a84526439b8042290a0f7ca4306e207bc3344373a06249642a7847c820709cc1b940958726025408185c885fb0fc48db41a385fa068a1bfc4af012908ae1e0822a80a70e341f381dd05ce2b7c18c86670206014a1b9c32909be1024069812d0266028403192028137081c83b85bd071a0344066809b00510256139809486c7040c0848028812b02543384341820600a219fc35f0a410cc61fe8672865f196c1ec803c86431db417b431b893e12ea188c89d24c10c2616180bb07820c42183c2d306f6104a010c271059e158c0104301878e469494642f78a8a11fc24542f18a8a05a2010c62b0182008215ac36903f607042c381a105690b6e0ee838f20321b6c35a92ba85b31fd4292861f089e32141dd80dd03610af62b285a2856f034410480d4852743f4171830084df24e4343894284cf19fc4cd40238ac60fbc340836515c24a3405d8817103a0b143ad877703f2008c1994169893e05a2130c2af0edd08762a4821c849f1354266411d87ce0472117cacf1f7108961398209057a0bc4031403787ce188401b421f84e610142ca421d859e0fb413041fd8eee058a0f5cc47130907161b3875d00c9027e2aa83f70d0e00fc28d857a810319fc113403f8e0e04940e2402b807e002c04081bb013e132c7a9924f07e207ac951802b06fa315429b41eb83761d844ff409f810206ec01f800b03d628e2040c03f0016020429e851909963d4c9278a1d07c21f7c3f586d30d8627fc4ec86570cfe14cc1bb83d7141e1a9421187f70ff2))))) (q (q (q (ReplayFast.packedGroup 6 0xd618482c480634a948e086488023388471484731c350036008800d02ad006601a83e70d5a00dc01f8199003209cc16580d3081200ec5fa82590582035c05b80630bce082403d84c900fa08bc29292cc803300fc85f804b006a00fc01b803902b20f9c356896100321ee430f86c10fea2b3c293852500d600c41ce804f011a01fc1dd829d016a01bc07a81d480ff0664266807f04ea01ba046c1590d2214440478b6d0cfe3ed203fc0f503ca06ca027ce7d2176380414c403180d62f5c13a8031009d01ae05b8be6809f09d420385250a4e02342ec80cf036500c62038e7d053602dc046806a8033012c01c815912c200d401b861f2546013c1ce8a1700621afc567801903ce39f4047807f0a2e332203fc03f0072023c2b28037006a2b3c1f3807f07760a7405a806f258e075203fc039011e00fc0cc8035099a09d4037807e811f056434886810a223ed203fc039057a056403f4019806a00fc0cc8037007205641f386ad05320a6c18c8483016e044c07890bb003214ec10c856500ff1a442888e90806300e401a803f009605644b0803713ea013c50b839d0c3e0f9c15584950a4a079c03f831d07720f04174829d03ca02d40d981ed183e03cc0188f4f05a2272a03fc037006a00e40ac804b007e2584951804f073a187c24a81e70556149450b83e7022642ec00c821900fe0eec14e8c1f1d12023c0b081ad01b637f2047c03902b22584759407f806a0aac29281af007d013e01f8199006e00e40ac803507ce1ab4173840717ae30d413a804f00ce01fc0f3859b011a47c42f5834a80ff00dc01f8407006a0f9c3568bd704ea187c14d80b7011a03740d5406b85ce0c4c08991f1011e0d2a027c6ad07ce2f5c13a840705ce4a8c30f82ab0a4e149402781e7011a06cc06785d9061e01fc1a5404f853637cc05b80b0809700d401b803f05b200d401b81dd007e00e40ac804b0c3e113c64286db04ea02dc0358657057a013c018406b8c3e321405b81dd0db64a8c155806b177102c685d81ae807f00dc01a83e70d5a00fc08a82731bd610040584115807e060401a403f936600e401f81591232098a01fc037006a081480b803e811f00648d5404b8c3e012c227403f8072056448c803e809709dc1dd92a30c3e32140ee8385016e16e460a90bb00ce083c0c1403f807e26ca01bc0371e1a00dc0258a070da600d436087eb007205643288115049a00e401a87eb2246285c34081711ced012e01a803707fe1b4c87b4037806a05ec01c815902ba285c01b8919045a281a01bc597076e012c0ae827307ce066416580d3081200ec31782c10b02089401b808e82f728945038035038a27d40bd854b0556195c50b8a430d0213fc1e3417b807207144fa836f07a2285c52482e302f60abc3a841c5944a00d430f803907ce07143fe925f140e29342ad867f009e2d6432b8e431491071650389f507e200e421b843c807300d41f389450b0a00d44a28039020626cc01a81c5007208142cb80ab2546285c3408783147629245218321146106363c882f6828714340c640a987760e1c09e84af08de050c10b80a881170a6c14e81e7077609d404581af035614b406783630bb1010e30f844f013a0e4c0218684838b00d44a28039076e073c0ae90cf020607142a58a25006a0aac32b821f152e2aa4544855f03dd087e50b8a070ac600d4155865703df0f4434090f910224a320e2c035128a00e4081815d219e0edc0e78a251366281c1e88563142e292434082e30cc23fe4946415d800a03440ae80af043d00e65128039147504762a5811c83031b4c214817186a20602034d257095e0792024c08b0a4e14940d781ad0772033c0f2804901e9013e1f88a4d0cfe49841be9220807f27d42c88a42806b278401a804f0fbe42fc369929b0ba625148e183e5136628ec50b8a490d0200fc3de9235038a27d431588dc807f174c50b868102420dac1fe85631cba094c38c871f0e261d6c3738171057e00fc8ce838f1486272c2918237096e1a9a01fc9f51afa290a018cb550d020fdc0ac89830d222de42ad9103024a1c1c018803f05c2205c2f8866d1ca612a43ad906d0c6e01a466284e903f211642f7404f809e28920c2c63f0595013e027815904fe260c01a81ef0f72061414681590d22348c288900084ff013c13f818483df013c0ac818504fe260c0f7828d803a10fc4fa41ef84fe285c1e98199006a0f9452681ef23be440c28180d308120b4c1708525139637140ed8645002909fe1e9925f149a0df48ef81ef05a608d44e5426190321d1440b875b07ea0b3415a4185830a2892114c189043702746fc40e981d20ff42b1918d0d9a04ac33d82e50e1d06160c28159009d06164a28185123236d20c2c945030a246411489f504363b3416989ca845325140c28919006a27d410d89cb05a619147298dba84370df41144185928a10dc16783d306fa4312036c3d704e210ca00bc017017201b46354105819a4ae2056c2ed020a499a01ac035015a42fc36983e1243646cc9048185140d06567ab821b1f49061650b89b313ea13d44e540ad806a0564512804f809e28ea01ac185217e065453580ad15ee2bb44a28035085906560ca818507c21b4c85f8a0707ee25141eb921b0d0227d413882b9136508b621689b2832b02b450b418593c2281c5128185015a285c1718983128a) (ReplayFast.packedGroup 6 0xca42aa80d302de067c15186d51bd239440f582231ea603cc7788059197e05640bc846b1ce23ba401784dd010a46bc3768491019107ae0b786d51de200540b786d501a6137c20492530d22001c194817903d607fc27680a083ff0c541858d8501c507ae76d869b1e1107a62fa86a083c71b0c32286c682df1024829801481df03bc5074015802a05ba0e9c9a5046626720dec97d12ca4a644c2416f805608342aa856d00561efc80d892f231a05ba046c26b04da0824093808d04d600a40e981bd041637140aa84b10ca905be0058942813f027c3088d26813f3e5c1218e0e811b02640f140158086136c00a808c808b10240cc827303d20f8c0b784c2802b0bd404f80d305ea027c0229017081206c429286d50c7e13cc00a40458086136c0224161842236fa00ac6450c7e005413d82c682a30f046c24147870a4252092cb291425010e005804281e707fc5114087802605ec024809f01e6021c0929017127211744a04125925e03ce0439017010e06dc26d81510d2226941fd92610cfe04941b588171d261d6c1c781c11261027e0a39017013e051c009817b009203cc0b083f903d6150c10e4161929a25641f9816081e7136c34881510fbe1b4c28880f3098e3a64800826909c61efc7f0901b20fa3db415487b681e703cc4aa421d927204a418641df8e2a2ef204fc013028e01243019017013e269206fc7bf2036037a0a3c17b002600ac0a381df041b150449f41df87da023a0a3c17b005601244a7801307f2051c4c441838a7e01c2079cc471301004e0bd8049002626c451c85771481010e01589428027010c0bd820d0a82004c1c881df0aae16343ed822d0aee03cc5228a11102a205c34088070eb61b9c16d89c506d207ec0c182bf043a28fa116c577148a276c2ab9299100a406c07941df82f601240ef422ba4fe1a04130422582360c3210fd27b14210876285810d1795085e93d89d2841f267c4da89af05de2692106c0430232002c2c68f530fb6283c93a881b0f2a02e451a41eda4f6283a08cc0491355010e021817b009204640a681ed136107fe9738a4e83db06e42a0823f148105360218a228233010c51c40a98c2e26b2034c5911469010e08c820d02f6002c107804300d206e42a0823f03da085c1c382e707c612bc0ee809d029a109c05441ed8a8206e42ab856d0f961ddc0dc8a1103fe2912034c1b90a8208fc03492e7160d01a610e8068808707b402181b90a8208fc10bc1b90aae15b43e58777074227120f6c1b90a8207b2107c119041a05ec10b8f53041d085e00583c5249e083e0dc83f925da030451a420d823205ec50f8577143907562bb8a1e82330834005817b0092075491981190a16043439584168233083c4d781191359083e4da81d580160f140ea420d8092269a102c10d0a161caa0f7c0c113b507b62ab844b0ada03043e587770876276a0f2c5b3093107564d785550a7e198c4d641c5841a42c20d9c53f135d06be04b8028835b150c29f8aac83570a5c4d641a5805626320c5c4eb148905ee07489e482cb16bc2b740e982ca03a40bd83dd0a8646cc04541838cb2492a0bdc04902f603a497389e881d30594074858d13ed0606173813d045103a602480e902f726840dc89e881d30124074817b034a06041f7808f13e50606591927d0f7e4b4c2a08b1e82f729c453c83f1011e150453940e9809226844fb8165078a155c4f4817b0ada1efc3e0879124f603a430f83c507ca27c44f3838704560a744f680ab13de0bdc4f540e982ca0f140bd85570ada49ec3df901b08960fbc186806102b203a41f783c502f6155c2b687c10f961ddc3c88197139e0f4c6cc876b05060a044f6848d13dd05ee29f89f0815302a4164867082cb05944f241718ab246320b2c04902ca24d412e89a102e20ffc1738383188624220b8cab713cd059602489e9001600ac4b8894912de06e41f781478a82023a024c1470092279485f89f7202e279c2a180828093051c02489e8828f059485f81471412155450085430cc505960a3804913f505862a1808e82af289c50f89d504822882087c10f2359051e02480f11aca1a7407a85550cc6020c5a841378a8615a208ac6a3169d03c62aa802b128203c41e341139422497c52041018cb2271a079d20d142102e62a9856881031c1c4bd40498092279402480b91402020431589ff140a19fc2a0822681730124500893703761a3a040d25713fe02ec12a4049809202040d280f50117020c4f34081805624d2034cf530dd60fb4522841113c5012607980f50aaa01a405c810107c6020430f92a3011601ac05a80490556195c0858a110a26284a085c365081d02067a98083142a020450841018216276205cc5550d1228540b28a0e80d302e4034850b249e0a5c4ed8689142103d620382e724b20e1c09a8d5d03c20eb2079c02b0016155418080f190361e5406dc93f0a8215a206bc551081902de09f84aa80d30f8c0349253016e079c16f40cf8202227451c40b980d204240348137012e062a058c7bf203614da047d2d321b61efa040c62b0101023628a8ef080ff1a1c38387af0b5901f638389d280df02e4071404f880248249609203076618fc516403f840e027490492c1076600fa025c50b0bb500fe1ca8401028e0b0a01dc63f020900e632d86a50fee1fe43d4880709cd00de1a4875f2281)) (q (ReplayFast.packedGroup 6 0xbe0038023001a155416a802f06ae0e4c1c38f1313fa17d42b487c30f961b9c3bb86a900b21a04546405987e2021a017c007001a008c16a80590aaa0464084800901e600bc1f289b4805f00bc064819280b3001c006802305aa01c42aa80590a1a03cc1e589b480b301c42aa800d000e0b54011850d0ad204043368e53011a32248be805880e3003400382d500460464038855501e626d208cc023082d021e1e98306801b003417a80870232007480b832901a6166437e801f07ba43bc8e8806e824f12f438341238f7e1f0480d88070e0e06f208cc023024500361ee82f50722046400640f98e0e284a006d2b101f21acc1c883dd0046414c8d983b9077a0efc006820e823343bc02440f99aca008c2c689b481ef06343e040f3a41637fa01ec6590079037e44e920c814f0a5c50f40238046155c17a80a701d203e400940a7833e001c0dc891900ce206c3ca80b9143d019e93a918d0f06282c1108a228047001c0db85570046405c49c920d10361e5405c894080470f74011819f05ea0e4403380e90026414c8d983b9077a0efc06f800d01e6284a006c2f50026136c086831d045200346e6809d206613142608567200614ec07180a700dd03ce22e8a3e81bf0bd407480130aae01fc3318a10812f2774509822b138d019e1c88067085101fe094807e8047008c003855702e206e40cf891905ea0534511864b00e30f943568387005e0602011c02305ea3c340434023804601562ab817080470e4417a8deb0025001e17a80070092015403892330045015602a854100e20bd4003811880ab0bd4003804900e2005402a83cb0026154406f856c80e303dc2a1809700e20bd400380e90b6603cc21d876f203e19a452240f785ea001c00985510ada1f2c3bb80e907f24bb4060809700e2276c21d81e4812f0bd400a8071000e004c26d80970a861f6c099409785ea00541c883dd00aa001c07483f9021a0c3408d86d7045101c617a801500aa01c47298605079619b41f2800701d20fe40cb810d0026136c093809704e210ec16783d303921dbc3b181cf19bd025e0ef89d280e31f7c02ac2f5000e01240098551012e01540d680710ad9015604b8c1100aa0bd400380e9012e004c2a8856d0f821f2c403877701ee10ec0ab40f793c6277422f89d480ab0bd400a80971822001c07483f90026154426d856d061a1f0408d81290f4a015407b87db14320c6c509409785ea001c0098049012e03a40c189ae812f0bd400380e9012e04b429f846913ba10ec3b7901f0cd228fa096c2f5000e004c04b80e907f21544976856d01821f2c3bb812d0876287a096c2f5000e03a41fc81ef25d9025e2c6801480e31efc80d8cf301d101561c8814280470bd4003801300e203a2003c023012e001c096899f07a6015497389b480ab00541e58055134904b60118015000e4ac44d34023812e04b4011813125ce00540848387079627341698c7c826304b4011813125ce0f4c02a8a18826728640ef8a4e826304b40118015012e0f1404681310a82132c0ef8a0e82630f4c1f7855721620be4186823905a60cb44de4023825a005404b802325ce278a011c7b91ca60f2c31b802313a504b600a8097256204b41e582050b6627545138a2325a61f044039299143904b60968015012e4ac42ab81270a160f142d9856d03461efa096c015012e4ac40868393013a0424505812707ea142c1e2818f0b660892046c109013a0e4c35683e50f72394c3be86370c82186c34883b9020a0232093ca0b03be288a084c39305ce081c83b8139238e00a40668bb482031efc3e0901b100e040494c8a8f0e0e2a8a080ca990e0e2aba04bc1010212001c00a8097084a29941f881b324f6023c531812714d1042608089dd0a7e00541fe857b011e085c33c813b13bd040604b8007021206cc0038015084a269c1e9810104720154169867903a5049e00a83e5070e1ab4017832b0cce0b9c6c091ad0272101409e85c7024e05b2084c10907de0f4c00a812d00aa284c1738387080a092c62189c70ede0c1a096c10907de0f4c2ab82f5002a056429f81d91006112c17c830d0f7e1f041ab80610f2216bc8058a0f011e080c1408283091a087a084c097002a1094234801507fa15ec93d830d0cf2282c08d858a812f025c00a810925624b9c4ea410993c6025e0038097021104062aa83f10389025e6088015025a4ac41ed8557012e096c51040978aae15b43e0880707b61aec7c587bf203e065c1f788030896095c2b982d3050602ec08d81010ec6051c1938096825b155c2b687cb0eee1efc80f80152562289c1e98803089615cc16980bb023627340a38fe9143104264da8463135d03261738387019103ce2a189e2819300bc6fc40978cb2284a033cdeb0da900be1738139005e0d8a02cc3c5021a394c3368189063e0034959402f833a0502003c015000e00961948133025a137c0698409012e02740b0400780b20054194802f02ee0e4c26f840924a61a44003811b0aaa034c6e180e307820514927856f0f7e1ea492680250249016600a8329005e05fc0b78cfe805f140c29280d3005e0f9402c81db03c604c403386150d8902161f281e30cda143202cc015065204cc09684df01a6102402c81930212058202cc02f07ca005419484df0812034c0bc8dc302a2038a017c01509be10249298691000e) (ReplayFast.packedGroup 6 0x2ec23f8d4b0c4e18a42a092ed000e27ec7898375134e0ff42ab819710ba27f405c85f50f7e1f0c80f901b0f421b9c294878324c203ac35584ef0cf6197c2d04061803601840dc855701760fbc0d3901f0f7e1dbc003806d0a0216d2036c007210627fa030c087001a26ac00d80bb00c2268412a89ac80c300341f8899f07a626ac34680071346006c05d89ad08fe352c312806105a63c4c04189a5071a2e0414580b880c30dc41f884130eea1e5405c401b814a01b400d855500c2056450e8a1f07fa15040cb84b30a0211fc3df92ed0af61e8480f901b017e193c72e84e101d61da4387927f025501b6006801b1bfe01b405281d513d101b60068dff0a82006c03089a7143e02e404187bf1416406c8c68783204a01b433c86250a1604f46299050814b003400d89a6811b26ac05489a08037006c006807d000e029405e83d100d21504046406980d227b205ec17b0b22280203ec1b90aaa26b4346807c815b4b9c51e40a5934626ac4d68153225d006e00d80870b1e0fbc2ab800713a227fc1e98541047242b4052830d05f20dec33c86250236429c4dd4087801a1a34006800704a2268a00dc1b9001a1a3416a89ad07e206e405c80830f7e1f2c4d2901b0eee006c0438625247a3c4a052c55702ca27e2046c3ef0aae15e2030c0a5011a493c00689a70aae15b43df901f015a023450e924f014a00344d385570ada1efc80d901f018a26fc50f83fd215a15ec2e785570ada1efc80f8d371cba01843e2878f032e288442e847f092e02f431391af094612840b9847b143503160ba820724fe282a052c08d249e00344d38557144202944f48663143d02962ab800d1bfe001c02382d513fa15a43df87c120361e448128625058a0294789920301560bdc50f40a58882088c0e882b1143e44a417b926f0c0a0a2407d8758811b493c062808d0aae0fbc2b687cb0eee420c052408d818a0034046924f04a10316927800d037226bc2aa8569001a27f40dc83f11bfe001c02382d5135a1f2c3bb87c10f220f5c22082f724de02ac144920308260db478940ad888e27a2052c3ef0aae15c43e587770f7e001c50189d10a7e0f4c21d82f90b5e05ec1ab900b13f1023600389a2810b06e40d989ad00fb198c4d04047808e27ea036c9b10372288a023c1b913450036006807d00da011c0408a1509be02b2006c06d018a0124023800d010a0294046816a8193283c0468a1c818b137c03e806d13a602c650881cb141d01f6036807d01da0122056c9df019e27ca03ec07d00da011c04080070a060ca42a7811b015a032457540ad8192037c5a2407d80da1c1c40d87950aa204da036c047010201b405680b101960314046807c8197137c062cb6f217e2d4a058c047010202b4036840b142a496426f80bb13be290407489f2815b00340368047016202b492c808d143e02ec4ea80e913d102c626f80ad943242fc505400d87e215440568049001a15042ac9260801b276400689ec815b0fc42a883290236498429c8558811b49640f081350716032c05681af01cd01b6023808100da001c0468a4f016242fc51140b1816227ca046c01d0652281408d80c88103142c046406d8e0e205440380c5064a136c3488551000e036c024808101de03cc036869881e7031485f808081df28f44f683e1230a41544e14081864a020450e40db8652046c06d90bf0192282206dc9fb01930d7c1718304818b001c1f586870e0e205c40c875b0dd2031402482e306b20ccc06489cf07a20bf415482a713b6181c4ec40c98e0e20743bb840b064a0324040c54101010316343832902361de431a89fe80db289c52289e3143219fc1af918500da27341ca8d5481631a244ef408d894e05a2042c0c51029011e023924f146e02340428a46811b495c27e80bb13e2095451f4085947e1554331856913e21efc26f901b01f101f692c925f01762dcc591825516e9011e9278007011a01f40428555008e42fc522851313ed02162aa87d30652137c08d80850ad21efc3d4867f0b5901f692780b101b6496492f80bb00fa28e44f98255148101f6818854f00f903a6138862b04aa0dcc1678a1c81b7493c05885550106284433189e681930f5c4f68a1d141e0b3c1ac90c48163493c27e802501a6137c2aa80b11472290407180ab0ad203dc51740b18aaa493c07180ab0ad21efc3e0901b0f221c1c5078a1105ee2832046c04909fa137c5028a0101fa27e2042c083142902062a8819a80fb15a43df901b0cfe4b241008a1e80e346ec4024023942246144e2400d859e0a82003c00d0a82001c015893e800f001c006854105ea493c7a980710092008c6ff40719ea6493c1e284cb0a824ac450e8dff0652046c29c4023872217943be400d804600ac006893b00b3002c01580d7128602c406d402f801600ac2b487bf203600bc04081a4805f4b240dd826e80470bd401180490812494c2aa84df001a15a43df87c12036201c017805900e203bc1f5807d2416498451c407d8e0e293a038c5690f82201c041811480b31efc80d807d13bd00be17a8023009210249298555004a034c2b487bf0f52406c194908f01c6046c281852509be00341f2808503c619b4333866b08a601cc16580c325720f040aa921703b617841ab8e0d145e17344eb802f07a60b4c17e8124805f020c5a6402380460bd401781ab01d1))) (q (q (ReplayFast.packedGroup 6 0x102c0448665135a01540dc80130b1e00ca00dc009009e003400d810314be008c4f68a35143a283c02e8297021628f429e814e809f497c09a839b0a1a0a3a011c541001a040c0048a5f0046029c04540238a8215542b487bf20360fc401180830a6e044a011c54101720a5c04187bf13ce406c92f80be80130034011805f001228ac4d489fd14520ff428085410f7e15ec61c868114190026006802300be00244d5804f143a4b7c7868a0f1ea6020a027c273037202b40ae808d009d0026011805f0aaa00242a0800d00ce287c96f807c80cf150400680671e1a057432540678a82003404180a500ce4b7c9588a1900ba27e2033c54101721efc80d807f00ce27ea052c9a725be2692004c05f0a8215540068009135a020c0dc8569014a2842004c541001a09cc2aa80090b2e057404680ab0ad21f043c882f70106284a052cc390f7d00262a085550ad21efc2058009001a020c03f80a5037230e49738f8e814b26944d18097870e028a03fc54100ba01fa046c61f0239017e02f89ed146a26ac1fd82970c56030428e405f8aaa00342a0805f010b022c2a0800d014e4b7c332807d8106284202fc0b10a821554205805f017a0214019808d00aa004a02fc0890816150405482d1001a017c01992a3014a06aa02fc54100fa017a044c17b134206e42c74023801a155400d8103004627ac51589c1145209548c280bb24b22832011c00d0206025c927802313da0a5c51a40238112008a04bc089001a040c00d8555004627b44e191850191008e0068103003615542a0808b012e4b7c3318022812f1504053408b93d24b7c0454089801a040c00d855508160f4404b8541017a02042b483f10f7e406c04480bfa4c227ca05ec5410aaa15a43e187cb0dce1ddc05e80bf138a18644e340bf87a20b4494540bd937227c41b883c8816327ac51589a913fa0a1451440a9938a039411f899c814b06e403480a513de2714168818a814b06e42bb850102f627dc4dc87cb06da07f204bc9ed143a28d44e183c705a20db4238407f8b76289c4da89cd07e206e41b682f880db155492789ed0cc628d2019c00d0066006c05e89a2809f493c0f6404b8aa2482a024c687024d011e10982fa807f079c179403b8056083201bc4df01e900d62e1894480270bd4009402b82b200aa019c0470037040c024400d801a00cc01a400d806600344ed801b006627642bb8f0d139d00360068033133d00d64f1800713a201744ed4033806e155c03680d900da006c01992090da600dc01a803b13ee3d4c14b8a4480774824369809d072a100401f82b7009e00ec50c804b01760d7c171926d149d01b600d803324121b4c0038a090a86280414b808302f600fc4fc403380da01fc019854302be00da019c037003600d400389cd01521a0433f8a19149e0e2c2858033010d01fe003806d141200dc2ab920b13fd01b600d8035001a001c1f086d30a963c348d9917b0d86195c036807f089a15f44f3407f8afa26f2036c9ff0a8201b201bc00d006e006c01a800d000e0f84369854b1e1a46cc21492090d86294c32b868d00fe01b2043c1d106ea3caa01ac03513ba025c04380350036001c4e889e3246e201480d83fd24c249d43c189df13a619e41c583ff236604f486a4097812e006c1f086d32412467c78680870aae00d44e789d3230a26da04bc035000e2742043c00d006a267a02dc375244d00de00389b5134601744d640358036021c01b8035072a016c04b813d07fe449c1d8834f0cf2155c60885590f05016e01a801b072a021c01b800d000e016c09e83ff224e00fc1d8834f0cf204444d088050aaa175a02dc00d041d00d6043801b006e003404b838b027a0ffc8d983b1079e0d3c33c8035014a02a402d8b5e81532734519878306ea17d48d440a5801a021c00d809707fe00dc09e838b23660f3c1d8834f0cf200d40038a091406016c9124035800e00d44da859d06ea267201aca5515162a1453f80350cb2202c37381e8812f021c052809701da02c2052c087000e28241ed8a03055a27e204bca4b0b062862043c01b001a001c1f08f0d0da646cc904917b249e01b41eb8087032e155c04b8271089a43f44de409793ce160c4f840878aaa0294330807f8afa29bc2268a5680db05ec03689f9137608ac93d406d94fa295434081fb059a065201ec9bd2582279a01bc037007a1504006806d032e155c03f920b0ad2293c3e0849f0f3a11fc522407fa416292a036c06d0aa226c2036d20b136900de01e801b001a0f8478686d30c0246cc214920907d20d5c2a0800700da01fc01b8a470b06285201bc08f006e025c4f840378cc200dc07f89e680ff1554052866100fe021a052ca5d14ee4614549407f8cc203fc4d0406d8d2205ec0368a7d14aa2a1c3418148807b001c006807f007a304405289af14960cbc52340a59472001c006807f007a02942a88c11001a234c4da403d982228244d18a03140a0f6c01e407f8036003400383e1236601fc4d58a0f146e00dc51c407f966e2a045a1807f168902962ab81f32319021e2be8a9480db280c502807f13f100de330835f006d01861698df4806b4894545401b80c2287c0308a1d001a269c1fe801b017611fc6a586250a8215dc4f4806d134e0ff42ab80b901061efc505901f2036101410387830cf200d2036c061143a00344d383fd0036) (ReplayFast.packedGroup 6 0x32016c3f101550056202801480230fc4188400b8d2a356a000d2df00020e4495890530016024404e82190022013c03184af0d22004c025805f0dca00ea008c6450141002e000805107520e440058dfb00bd002e96f800107224ac46b2905307d201441d4805320fa49ac95391c50322141c008803f0fe2002a008c05f002218ac02a83690fe1004600889fd0059014e0428059010618ac029923080a3191c050403f86d201ca000d2df00320f7c00090ef0152303c01a400181420f7c05682730c2602b41ca80a1083a4b7c057863f000209cc1ef921917fa01442bf83cd007e07d2057c0ad05ba0282056d2df014702a46078019006902861ef921b00760f7c8cf804b08520e448808023241201f42b1918500bd01060ac89190142008c017837900fa010403882d31d7d01060178379193e006401e83d51d7e0b4401d80a30082012a050c07d02b224640178019007a303c1ad40798802028203bc02f009601741ea849c80b7012c0fd803a80af1a040254039872635d419c807724a900c62368244801f405c0118069015200e48a54003801e000c200803120be016a01cc00f000619e420080570766016c402901b0071016e19490890699015e402901b000619e42008421006200e63c1807c801f41c41c482070006405c200842120ae454c1d98575254203342f1863b04ca003c0fb814b22a9000e00c8003007900c6069918100620d0c1d980c30c7e486a018c40501a646041a1834c800702c4001840500ba157c80b80230712017c87b807103a2196c1ec838b06ae01a4607860f2532106440283a7203e406c18886cf00fe1894329803100fa02ec02b81a8800702c401c811b017a01e408d8329083e1acc1c4838b202e101402f802300fa196c0568051019a015c0388273000604bc47f83cc80af01d40118057016634da02bc65b02b6015c3a987f900b601b2056d01700460e2402f838b00ea02bc03882b103a2395c724815b1c8e47ec72a4079823602f405883290712405c05d80ad00be008c03e81a100ba02bc03882b103a201e4754849722523a8a01cc0b1007202e405d80b10712405c02f802300ba02fc05e80c5015f02bc2ee40c5816202ec056833d083e0e2480b840500e20ac40e8850918c607c4741849722523a0205fc34301a900e61ab90170ca601fc01c8022817b02c41c59017255e034405640b9a02e02e2058d017080a02c487783b107660f841a782cb2432046c05d803d0173008c03e852901671c5c013c807004d02c631f842880f3101420f833d068a01e464881f080630b140188f491cb2125c8948f38815b10140df40ab87a6075c20a40a9803200f2053c3e303ce043a052c6910026403a040c0810055023e1bb803880230044047847708ea3f42047cfe308f23f0a03dc21b032500e62ad867f0071014606880dd00a1014e03d80c10109010e02981dd0086120405a82c90681022604683710112008a046c07506fa00ba045c3d524e502261b2837b0096042402f402d84463b1c0458ef30bc200b40448de4805b022c77985e104463bb488e8f010c863be47638cb50a1e00b48a88ea91cda3b7c14384b905fe0e0424380e11c71022e7768ec7049208f41238de51d523b5c0c380b2811308ec8f48ea8800b00145a44087800a470a042c0051635020e0028b6280ff0014526407d800a26ca03dc005152d01d6002894480e7001455f4071800a2782036c005146101a60028a3a80cf0014524405f800a272a02ec005148501660028b6880ab00145be400b800a2c9a001c6050c3a000c005405383ba0f8c82280532359013e1d791bc8097001450b404387c60e4c88a84d7084e17e41758074807b0014528403b800a27d201ac00513ea285c528833f140d00ce015802f800a2892015c0190046001452683f124c22054403800514a2009e607906480470014503401b98721dba00cc00500310056103909a80270014691400d838e1fdc3fc901b0ea64a4c366400b84e6101422b807304e6101422b9061042a047c03a82988013100c3ea400784e21b7a002c009001600ac4a18009000a00ec02a4005801200ac0038005002a252c00589570036004c78680090056001c4a885410016255c0028331011d001e00980070019006e0e68958802700240028015005624dc004802b0b1e24ea002c00d000a0024015892f000f00240158167000e24dc0048f0d02ce002c021802b01ae00d400981230ad1004e0048f0d02ce010c0e1862500560024009893f0012006c0389298803700ac01a800b04ce089a009c00b0056035c01a88d312d500160048919001a00240028013001600ac49f89431266012c4a340138652046c281854f01a61024015800904e6011426182c10c4a07e403d8013027e24dc005802b127209bc171833a8027018c071863901660a6a002c32901a610240cc8009001600ac0028013000e24da009c0090076140c2a7802f05ea002400581990812034c1948005005608d41cf82b100b2259c4af8515010d00161398005049d0036004802b01e224d2004c00d0012006c00980230136009c507842b02f9008e4d58a350aaa27b4034806d0cc637fc3f58f528027006c0048013001a026c15185410446008c31a8a0b07be00f2011c00d0136020c4d28055037228542c7837f13f1004e00d85410aaa003404285410aaa)) (q (ReplayFast.packedGroup 5 0xbc03e8015059e0b4c01d824b00bd0056000801918e1003e000802f005a01f4007803b00420172007c001003e00b448c8007009601f4007813d005e0fc41e98033100a203c80d8777204a189400a806100bd00ce00c804f007900b600082f5000e012c92f8032803f00040178371000200bc00c803d005a01a2007c2f5000200ca003c0a9003e00040178365000200bc001803b059e0fac19280768003003c025800706be0dac0118075003200046b2803d00e2007e03e927500132054403804e800f001c03e840300a200ec007804b003202a402e862b0abe015c90688170eb6007c0008075007e406402f805b06ce331408d800900fd007e007804b241a20643a28051007601c4021827100ca017c80c8023006a147c87e4007801e012c00382e30046006401e83a30ac6067c9068815100e4894033804900a6013403a80010a16007a029c00f0096014401d8563000e0b8c011920d10361c7440b875b00ae070415f852900be0a9c159838f0f7a18fc7c04049801e012c2b1800705c6008c906881b0e3a205c3ad805700a200ec03f8691025201242ae81c1054e017c1c78f84800f02a42b18197033e003c025805100760fcc02b920d102a205c3ad8335009a01d400080710086001a028c0a900a2201480d800f0096483c02e4051809e01c482b8357000201d4007804b00ae0fdc001807d009a49d42b1881710361d6c38e82bf035207e416b404fa53201a2007c353001e00f2006c65b07b2497c03f808f02b60032020c04f00d1003e007803b202e008c607906500822012027c04f00fa00ec00c803d0c1e152413e804314b218ac02e404f80760fec00c803d00ba18ac2af804f00ae0c4492f807e809f0fec44e86d0809b012c090807c808b02a401fc05700ba012c011865b0abe00fa021c3db00e10106230805c805301d4020805e804b0e34021401fa0a60f740868391077201ea00ec0190da9005e01d82d1005d004e04c80930051004603185f6800b01b408b9099013d000e00c8329003a004400180130d22011400b801f004a1444063838f076a00147ff401f802e004400e832901a6038c00f8453076601b4847850d009e41e200bc0450022000c0b3840901a606c4292852d003a0ca402880e3003e09e4037859902fe005a00fc01100060ca4022801d02ce034c84782cb00f218f41ca804d003e01ba028c011000600740698409036214942968329004a1664148851509a613442df8454808b0044204842108520ecc0c2401180a2011400e8019005e00f4034807f002201c2028c01d0065013603680e3009a1454706404f8c8e383201fc3f7052500361bb867f0ab6) (q (ReplayFast.packedGroup 4 0x26000801d000200bc00c803d0096000c03e836507de01dc000802f003200f41ea804b00ba000c03e8561036a01d4004809d06ca001c038800d00760304007839300723982007c05d000200bc00c803d07aa012c001807d0ac20fbc034847f181e0304043802305c6419440287970ec60a9424d400d800200bc00c803d07aa012c02e800300fa15840da80750012001c038809500890026000802f003200f4025805d000601f42b0805f04621f84000802f009601741b280572352483a001c00900ba000c01d83c7103a1ddc40a8807000200bc00c803d07aa4894033800f00460204897800d00e9003e02e800300760f1c40a8807003200f4000802f07aa48940338009103a1ddc003807107c602dc01b808d218a0b440f0805f070a0774053801080130174001803b078e20743bb8815100e18ac000802f003200f41ea800700e2012c004805f003a4894033800f03ba303c35c86bb0cae1814642806b089e2ee436d80b504ee041c15e8013014a4bdc319400f8006028a004c03b000200bc00c803d07aa0d8400b90c4800f0004017800f0046001c02580090082042402f82d307e2006401e8069181e183c044808a8013000400c803d002a2464001805d007600241e34015800200bc00a80030076097c02e40158002003c01180070096) (ReplayFast.packedGroup 3 0xa0024000802f00ba006401e83d5000e01c4001802500be002c01d8017078e20743bb837b2189002e1c380970112002a001c00100120014173800300fa017448c800d0b220d5c01d8c4b005100160118003000200bc002807512320dbc006c009000601f402e8019007a001c0388001005e16440b1801b007500160118001005e00ac002803b00ba006401e83c7004e2052002c009027a0174001807d0ac2000401783ef003200f4003807104e6101404d805f181e1b54832880520361b3c3c186250cf2420408282c3008e08541a7803101ba0c8c00285b10bf9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32984 : (runProg 6 (evenMask 217) (s32984,get4 s32984 0) p32984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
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
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h44 h60 h63 h64 h72 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R (R Z7832 u44 44) u64 64),(R u1 Z3 1)⟩,⟨Z959,(R (R (R Z5119 u14 14) u78 78) u103 103),Z959,Z959⟩,⟨(R u93 Z1581 93),Z6094,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z141,(R (R (R Z4171 u14 14) u78 78) u112 112),Z141,Z141⟩,⟨Z1098,(R Z5238 u102 102),Z1098,Z1098⟩,⟨(R u45 Z1886 45),Z6274,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7311,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z483,(R Z4438 u103 103),Z483,Z483⟩,⟨Z1328,(R Z5479 u102 102),Z1328,Z1328⟩,⟨Z2237,(R Z6424 u44 44),Z2237,Z2237⟩,⟨Z3382,(R Z7483 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z605,Z4995,Z605,Z605⟩,⟨Z1434,(R (R Z5781 u100 100) u112 112),Z1434,Z1434⟩,⟨(R u113 Z2508 113),Z6582,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R Z7639 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4051 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,(R (R Z5141 u14 14) u78 78),Z988,Z988⟩,⟨(R (R Z1653 u80 80) u88 88),Z6136,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2778,Z6852,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),(R Z4220 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R (R Z5277 u102 102) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2089 45),(R Z6310 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7400 u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4556 u100 100) u102 102),Z518,Z518⟩,⟨Z1358,(R Z5534 u103 103),Z1358,Z1358⟩,⟨(R u45 Z2305 45),(R Z6460 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3472,(R (R Z7505 u44 44) u88 88),Z3472,Z3472⟩⟩,⟨⟨Z729,(R (R Z5059 u14 14) u78 78),Z729,Z729⟩,⟨(R u29 Z1468 29),Z5980,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2525 49),(R Z6644 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3704,(R Z7685 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4129 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1004,Z1004⟩,⟨Z1723,Z6192,Z1723,Z1723⟩,⟨(R u120 Z2877 120),(R Z7016 u44 44),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z320,Z4306,Z320,Z320⟩,⟨(R Z1195 u88 88),Z5341,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,(R (R Z6346 u64 64) u80 80),Z2165,Z2165⟩,⟨Z3206,(R (R (R Z7427 u44 44) u80 80) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z551,(R (R (R Z4913 u14 14) u78 78) u103 103),Z551,Z551⟩,⟨Z1391,(R (R Z5617 u102 102) u103 103),Z1391,Z1391⟩,⟨(R u45 Z2331 45),Z6498,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3528,Z7555,Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5078 u14 14) u78 78) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z6020,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3759,(R Z7734 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4147 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,Z5208,Z1035,Z1035⟩,⟨Z1788,(R Z6236 u80 80),Z1788,Z1788⟩,⟨(R u60 Z2962 60),(R Z7127 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4362,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1254,(R Z5423 u103 103),Z1254,Z1254⟩,⟨Z2205,Z6384,Z2205,Z2205⟩,⟨Z3325,(R Z7451 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z570,(R Z4947 u112 112),Z570,Z570⟩,⟨Z1418,(R (R Z5672 u102 102) u103 103),Z1418,Z1418⟩,⟨(R u45 Z2397 45),(R Z6542 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3585,Z7586,Z3585,Z3585⟩⟩,⟨⟨Z922,(R (R (R Z5097 u14 14) u78 78) u112 112),Z922,Z922⟩,⟨(R u93 Z1530 93),(R Z6056 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2605 113),(R Z6782 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3810,(R (R Z7781 u44 44) u64 64),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,Z7846,(R u1 Z13 1)⟩,⟨Z968,(R (R Z5125 u14 14) u78 78),Z968,Z968⟩,⟨(R u93 Z1593 93),Z6108,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2744,(R Z6819 u88 88),Z2744,Z2744⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4183 u14 14) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1111,(R Z5242 u112 112),Z1111,Z1111⟩,⟨(R Z1945 u40 40),Z6282,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3041,Z7321,Z3041,Z3041⟩⟩,⟨⟨Z499,Z4464,Z499,Z499⟩,⟨Z1335,Z5492,Z1335,Z1335⟩,⟨Z2241,Z6432,Z2241,Z2241⟩,⟨Z3413,(R (R Z7487 u64 64) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z612 u80 80),(R Z5003 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1444,Z5942,Z1444,Z1444⟩,⟨(R u113 Z2512 113),Z6590,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3645,(R (R Z7645 u44 44) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4066,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,(R (R (R (R Z5148 u14 14) u78 78) u100 100) u102 102),Z992,Z992⟩,⟨(R (R Z1657 u80 80) u88 88),Z6148,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u63 Z2804 63),Z6870,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z244,Z4248,Z244,Z244⟩,⟨Z1155,(R (R Z5287 u103 103) u112 112),Z1155,Z1155⟩,⟨(R u109 Z2115 109),(R (R Z6322 u44 44) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7407 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4589 u102 102) u103 103),Z531,Z531⟩,⟨Z1368,(R Z5549 u100 100),Z1368,Z1368⟩,⟨(R u109 Z2316 109),(R Z6472 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3491,(R (R Z7511 u64 64) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z750,(R (R (R Z5063 u14 14) u78 78) u100 100),Z750,Z750⟩,⟨(R u29 Z1475 29),Z5988,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2529 49),Z6654,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3716,(R Z7690 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4134 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1008,Z1008⟩,⟨Z1734,Z6200,Z1734,Z1734⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7068 u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z325 u8 8),Z4316,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1199 u88 88),(R Z5353 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,(R Z6354 u88 88),Z2177,Z2177⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7431 u80 80) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,Z4923,Z557,Z557⟩,⟨Z1406,(R Z5633 u112 112),Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z6512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3546,(R Z7563 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5082 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z6030,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2577 49),(R Z6686 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3763,(R Z7749 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4155 u14 14) u78 78) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1039,Z5216,Z1039,Z1039⟩,⟨(R (R Z1812 u100 100) u103 103),Z6244,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2989,Z7165,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z420 1),Z4376,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1286 93),(R Z5435 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2214 u44 44),Z6396,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,(R (R Z7460 u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z577,(R Z4958 u103 103),Z577,Z577⟩,⟨(R u60 Z1422 60),(R (R Z5682 u103 103) u112 112),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6550,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3595,(R Z7614 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z927,(R (R Z5104 u14 14) u78 78),Z927,Z927⟩,⟨Z1553,Z6066,Z1553,Z1553⟩,⟨(R u113 Z2615 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3818,Z7789,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7852 u64 64),(R u65 Z21 65)⟩,⟨Z972,(R (R (R Z5130 u14 14) u78 78) u103 103),Z972,Z972⟩,⟨Z1627,Z6118,Z1627,Z1627⟩,⟨(R Z2756 u56 56),Z6829,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u72 Z172 72),Z4196,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1119,(R Z5250 u103 103),Z1119,Z1119⟩,⟨Z1990,(R Z6294 u80 80),Z1990,Z1990⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7346 u44 44),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4482 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1348,Z5521,Z1348,Z1348⟩,⟨(R (R Z2291 u112 112) u124 124),Z6442,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3427,(R Z7494 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R Z616 u80 80),Z5010,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1451,Z5960,Z1451,Z1451⟩,⟨(R u113 Z2516 113),(R Z6597 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,(R (R Z7667 u44 44) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4080,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R (R (R (R Z5152 u14 14) u78 78) u100 100) u112 112),Z996,Z996⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2820 120),Z6876,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4260,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1165,Z5313,Z1165,Z1165⟩,⟨(R u109 Z2128 109),(R Z6330 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7411 u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z542,(R (R Z4905 u14 14) u78 78),Z542,Z542⟩,⟨Z1380,(R Z5560 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R Z6480 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3498,Z7519,Z3498,Z3498⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5067 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),Z5996,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),Z6662,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,Z7699,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4138 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1018,Z1018⟩,⟨(R (R Z1759 u100 100) u102 102),Z6212,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2921 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4324,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1206,(R (R Z5374 u100 100) u103 103),Z1206,Z1206⟩,⟨Z2184,Z6364,Z2184,Z2184⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7437 u44 44) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z561,(R Z4928 u102 102),Z561,Z561⟩,⟨Z1410,(R Z5655 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3563,(R (R Z7571 u44 44) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z894,(R (R Z5089 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 Z1501 29),Z6040,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2587 49),Z6694,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3771,Z7755,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z5224,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z6254,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2994 u124 124),(R (R Z7201 u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4392 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),(R Z5444 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2222,(R Z6404 u88 88),Z2222,Z2222⟩,⟨Z3353,(R (R (R Z7473 u44 44) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z590 u44 44),Z4973,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u60 Z1426 60),(R (R Z5717 u102 102) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z6560,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3615,(R Z7622 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z931,(R (R Z5108 u14 14) u78 78),Z931,Z931⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6078,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2628,(R Z6799 u44 44),Z2628,Z2628⟩,⟨Z3825,(R Z7818 u44 44),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R (R Z5136 u14 14) u78 78),Z983,Z983⟩,⟨(R Z1631 u64 64),Z6128,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2769,(R Z6841 u44 44),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z179 72),Z4204,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1143 u88 88),Z5256,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1998 u40 40),(R (R Z6302 u80 80) u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z3054 60),(R (R Z7382 u44 44) u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4516 u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1354,Z5526,Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R Z6452 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3463,Z7499,Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5034 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),(R Z5972 u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2521 113),(R Z6634 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3682,(R Z7679 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4123 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,(R (R (R Z5159 u14 14) u78 78) u102 102),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6178,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6942 u80 80),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4268,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1172,(R Z5318 u102 102),Z1172,Z1172⟩,⟨Z2156,(R Z6340 u80 80),Z2156,Z2156⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7420 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4909 u14 14) u78 78),Z546,Z546⟩,⟨Z1385,Z5591,Z1385,Z1385⟩,⟨(R u109 Z2326 109),(R Z6488 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3505,(R Z7538 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z787,(R (R Z5074 u14 14) u78 78),Z787,Z787⟩,⟨(R u93 Z1489 93),Z6010,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2553 113),(R Z6672 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3739,Z7725,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4143 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨Z1765,Z6224,Z1765,Z1765⟩,⟨(R u60 Z2958 60),(R Z7094 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4334 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5380 u100 100),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2188,(R Z6376 u44 44),Z2188,Z2188⟩,⟨Z3318,(R Z7442 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z565,Z4935,Z565,Z565⟩,⟨Z1414,(R (R Z5664 u100 100) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2393 45),(R Z6530 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3572,(R Z7581 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z907,(R (R (R Z5093 u14 14) u78 78) u102 102),Z907,Z907⟩,⟨(R u29 Z1507 29),Z6048,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2591 49),(R Z6708 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3794,(R Z7767 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4167 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z5229,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R Z6266 u44 44),Z1834,Z1834⟩,⟨Z2999,(R Z7272 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z462,Z4422,Z462,Z462⟩,⟨Z1321,(R (R Z5464 u100 100) u102 102),Z1321,Z1321⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨Z3373,(R Z7479 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z595,(R Z4986 u112 112),Z595,Z595⟩,⟨Z1430,(R Z5738 u112 112),Z1430,Z1430⟩,⟨(R u49 Z2493 49),(R Z6574 u44 44),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3620,(R Z7631 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z936,(R (R Z5115 u14 14) u78 78),Z936,Z936⟩,⟨(R u29 Z1567 29),Z6086,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u120 Z2661 120),(R Z6805 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3859,(R Z7825 u44 44),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,Z7835,(R u1 Z4 1)⟩,⟨Z960,(R (R Z5120 u14 14) u78 78),Z960,Z960⟩,⟨(R u93 Z1582 93),(R Z6100 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2731,Z6813,Z2731,Z2731⟩⟩,⟨⟨Z161,(R (R (R Z4172 u14 14) u78 78) u112 112),Z161,Z161⟩,⟨Z1099,(R Z5239 u103 103),Z1099,Z1099⟩,⟨(R (R Z1920 u102 102) u103 103),Z6276,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u60 Z3009 60),Z7316,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z488,(R Z4440 u103 103),Z488,Z488⟩,⟨Z1329,(R Z5482 u103 103),Z1329,Z1329⟩,⟨Z2238,Z6426,Z2238,Z2238⟩,⟨Z3384,(R Z7484 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z606,(R Z4997 u112 112),Z606,Z606⟩,⟨Z1440,(R (R Z5794 u102 102) u103 103),Z1440,Z1440⟩,⟨(R u113 Z2509 113),Z6584,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R Z7640 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4052 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R (R Z5142 u14 14) u78 78),Z989,Z989⟩,⟨(R Z1654 u88 88),(R Z6142 u44 44),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2785 u102 102),(R Z6855 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4224 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,(R Z5279 u102 102),Z1148,Z1148⟩,⟨(R u45 Z2090 45),(R Z6312 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7402 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z519,(R Z4564 u100 100),Z519,Z519⟩,⟨Z1359,Z5536,Z1359,Z1359⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6466 u44 44) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3473,(R Z7506 u88 88),Z3473,Z3473⟩⟩,⟨⟨Z746,(R (R Z5060 u14 14) u78 78),Z746,Z746⟩,⟨(R u29 Z1469 29),(R Z5982 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2526 49),(R Z6648 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3706,(R (R Z7686 u64 64) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4130 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R (R (R (R Z5167 u14 14) u78 78) u103 103) u112 112),Z1005,Z1005⟩,⟨Z1725,Z6194,Z1725,Z1725⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7029,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4308,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1196 u88 88),(R Z5342 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2173,(R (R Z6348 u64 64) u80 80),Z2173,Z2173⟩,⟨Z3207,(R (R Z7428 u80 80) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z554,(R (R Z4915 u14 14) u78 78),Z554,Z554⟩,⟨Z1394,(R Z5618 u102 102),Z1394,Z1394⟩,⟨(R u45 Z2332 45),Z6500,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3531,(R Z7556 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5079 u14 14) u78 78) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z6024,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2558 113),Z6681,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3760,Z7737,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4148 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),Z5210,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1789,Z6238,Z1789,Z1789⟩,⟨Z2965,(R Z7130 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4370,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u29 Z1255 29),(R Z5426 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨Z3327,(R (R Z7452 u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z571,Z4952,Z571,Z571⟩,⟨Z1419,(R (R Z5675 u102 102) u112 112),Z1419,Z1419⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6544 u44 44),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3589,(R Z7590 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z923,(R (R Z5100 u14 14) u78 78),Z923,Z923⟩,⟨(R u93 Z1531 93),Z6058,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2612 113),(R Z6787 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3811,Z7783,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7848 u64 64),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5127 u14 14) u78 78),Z969,Z969⟩,⟨Z1606,(R Z6110 u80 80),Z1606,Z1606⟩,⟨Z2752,(R Z6820 u88 88),Z2752,Z2752⟩⟩,⟨⟨Z165,(R (R Z4184 u14 14) u78 78),Z165,Z165⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R Z1946 u40 40),Z6284,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3045,Z7330,Z3045,Z3045⟩⟩,⟨⟨Z500,Z4470,Z500,Z500⟩,⟨Z1342,(R Z5494 u112 112),Z1342,Z1342⟩,⟨Z2272,Z6434,Z2272,Z2272⟩,⟨Z3417,(R (R Z7488 u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z613 u80 80),(R Z5004 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,Z5954,Z1445,Z1445⟩,⟨(R u113 Z2513 113),Z6592,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3649,(R Z7646 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z4070,Z35,Z35⟩,⟨Z993,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z993,Z993⟩,⟨(R (R Z1658 u80 80) u88 88),Z6150,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u63 Z2807 63),Z6871,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z247,Z4254,Z247,Z247⟩,⟨Z1158,(R Z5290 u103 103),Z1158,Z1158⟩,⟨(R u109 Z2116 109),(R (R Z6324 u44 44) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7408 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z536,(R Z4628 u103 103),Z536,Z536⟩,⟨Z1369,(R (R Z5551 u102 102) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2317 109),(R Z6474 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3493,(R Z7515 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5064 u14 14) u78 78) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),Z5990,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2530 49),Z6656,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3718,Z7691,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4135 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R (R Z5176 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1735,(R Z6206 u44 44),Z1735,Z1735⟩,⟨Z2893,(R Z7071 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z328 72),Z4318,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1200,(R Z5355 u103 103),Z1200,Z1200⟩,⟨Z2178,(R Z6356 u88 88),Z2178,Z2178⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7432 u80 80) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z558,Z4924,Z558,Z558⟩,⟨Z1407,(R Z5645 u112 112),Z1407,Z1407⟩,⟨(R u109 Z2361 109),Z6514,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3547,Z7564,Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5083 u14 14) u78 78) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z6034,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2578 49),(R Z6688 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3764,(R Z7750 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4156 u14 14) u78 78) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),(R Z5217 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6246 u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2990,(R Z7169 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z421 1),(R Z4382 u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1287 93),Z5437,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R Z6398 u64 64),Z2217,Z2217⟩,⟨Z3339,(R (R Z7468 u44 44) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z579,Z4964,Z579,Z579⟩,⟨(R u60 Z1423 60),(R Z5685 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2457 u40 40) u44 44),Z6552,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3596,(R Z7616 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z928,(R (R (R Z5105 u14 14) u78 78) u100 100),Z928,Z928⟩,⟨(R u29 Z1554 29),Z6068,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3820,Z7794,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R (R Z5131 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1628 u64 64),Z6120,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2757 u56 56),Z6830,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z173 72),Z4198,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1120,Z5251,Z1120,Z1120⟩,⟨Z1993,(R Z6296 u80 80),Z1993,Z1993⟩,⟨(R Z3049 u124 124),Z7351,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4492,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1349,(R Z5522 u100 100),Z1349,Z1349⟩,⟨(R (R Z2292 u100 100) u124 124),Z6444,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3434,Z7495,Z3434,Z3434⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5021 u102 102) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1453,Z5964,Z1453,Z1453⟩,⟨(R u113 Z2517 113),(R Z6600 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4084 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R (R (R Z5155 u14 14) u78 78) u100 100),Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6168 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6933 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z270 u8 8),Z4262,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1167,Z5314,Z1167,Z1167⟩,⟨Z2136,(R Z6332 u80 80),Z2136,Z2136⟩,⟨Z3158,(R Z7412 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z543,(R (R Z4906 u14 14) u78 78),Z543,Z543⟩,⟨Z1382,(R Z5572 u112 112),Z1382,Z1382⟩,⟨(R u109 Z2323 109),(R Z6482 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3500,Z7520,Z3500,Z3500⟩⟩,⟨⟨Z776,(R (R (R Z5068 u14 14) u78 78) u112 112),Z776,Z776⟩,⟨(R u93 Z1486 93),(R Z6004 u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,(R Z7712 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4139 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,Z5194,Z1019,Z1019⟩,⟨(R (R Z1760 u100 100) u102 102),Z6214,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2933 113),(R Z7083 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4328,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1212,(R Z5375 u100 100),Z1212,Z1212⟩,⟨Z2185,Z6366,Z2185,Z2185⟩,⟨(R u120 Z3305 120),(R Z7438 u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z562,(R Z4929 u103 103),Z562,Z562⟩,⟨Z1411,Z5657,Z1411,Z1411⟩,⟨(R u45 Z2384 45),Z6524,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3564,(R Z7572 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z904,(R (R Z5090 u14 14) u78 78),Z904,Z904⟩,⟨(R u29 Z1502 29),(R Z6042 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2588 49),Z6696,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3773,Z7757,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4162 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R Z5226 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z6256,Z1821,Z1821⟩,⟨(R Z2995 u124 124),Z7210,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4396,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R Z5445 u102 102),Z1304,Z1304⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨Z3357,(R Z7475 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z591 u44 44),Z4979,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1427,(R Z5719 u102 102),Z1427,Z1427⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z6564,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3617,Z7625,Z3617,Z3617⟩⟩,⟨⟨Z932,(R (R Z5109 u14 14) u78 78),Z932,Z932⟩,⟨(R u29 Z1564 29),Z6080,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2643 60),Z6800,(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3830,(R Z7819 u44 44),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R (R (R Z5138 u14 14) u78 78) u100 100),Z984,Z984⟩,⟨(R Z1632 u64 64),Z6130,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u120 Z2771 120),Z6844,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z181,Z4208,Z181,Z181⟩,⟨(R Z1144 u88 88),(R Z5259 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2001 u40 40),(R (R Z6304 u80 80) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z3056 60),Z7390,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z512,(R Z4520 u102 102),Z512,Z512⟩,⟨Z1355,(R Z5527 u112 112),Z1355,Z1355⟩,⟨(R u45 Z2298 45),(R Z6454 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3464,(R Z7500 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5045,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1463 u124 124),Z5974,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2522,(R Z6636 u44 44),Z2522,Z2522⟩,⟨Z3684,(R Z7680 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4124 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,(R (R (R (R Z5160 u14 14) u78 78) u102 102) u112 112),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6184,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2871 120),(R Z6944 u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z300,(R Z4273 u100 100),Z300,Z300⟩,⟨Z1187,Z5328,Z1187,Z1187⟩,⟨(R Z2159 u44 44),(R Z6342 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7421 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4910 u14 14) u78 78),Z547,Z547⟩,⟨Z1386,(R Z5593 u112 112),Z1386,Z1386⟩,⟨(R u109 Z2328 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3506,(R Z7546 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z796,(R (R Z5075 u14 14) u78 78),Z796,Z796⟩,⟨(R u93 Z1490 93),Z6012,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2554 113),Z6674,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3741,Z7727,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4144 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,(R Z5198 u100 100),Z1029,Z1029⟩,⟨Z1770,Z6228,Z1770,Z1770⟩,⟨(R u60 Z2959 60),(R Z7106 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4336 u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5418,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3319,(R (R Z7443 u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z566,Z4938,Z566,Z566⟩,⟨Z1415,(R Z5666 u100 100),Z1415,Z1415⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6532 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3575,Z7582,Z3575,Z3575⟩⟩,⟨⟨Z908,(R (R (R Z5094 u14 14) u78 78) u103 103),Z908,Z908⟩,⟨(R u29 Z1509 29),Z6050,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2602 113),(R Z6712 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3795,(R Z7776 u44 44),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4168 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z5233,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6268 u44 44),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7284,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z469,Z4424,Z469,Z469⟩,⟨Z1322,(R (R Z5465 u100 100) u103 103),Z1322,Z1322⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,⟨Z3375,(R Z7480 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z599,Z4991,Z599,Z599⟩,⟨(R u60 Z1431 60),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2498 49),(R Z6576 u44 44),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3632,(R Z7633 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z941,(R (R Z5116 u14 14) u78 78),Z941,Z941⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6088,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u120 Z2667 120),(R Z6806 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3860,(R (R Z7826 u44 44) u64 64),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R Z7841 u64 64),(R u1 Z8 1)⟩,⟨Z962,(R (R Z5121 u14 14) u78 78),Z962,Z962⟩,⟨(R u93 Z1590 93),Z6102,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2734,(R Z6817 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z4181 u14 14) u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1107,Z5240,Z1107,Z1107⟩,⟨Z1931,Z6278,Z1931,Z1931⟩,⟨(R u63 Z3011 63),Z7318,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z489,Z4444,Z489,Z489⟩,⟨Z1330,(R (R Z5483 u103 103) u112 112),Z1330,Z1330⟩,⟨Z2239,Z6428,Z2239,Z2239⟩,⟨Z3385,(R (R Z7485 u64 64) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z607,Z5000,Z607,Z607⟩,⟨Z1441,(R (R Z5823 u103 103) u112 112),Z1441,Z1441⟩,⟨(R u113 Z2510 113),Z6586,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,(R Z7641 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R (R (R Z5143 u14 14) u78 78) u112 112),Z990,Z990⟩,⟨(R Z1655 u80 80),(R Z6144 u44 44),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2787,(R Z6863 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z4228,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1152,(R Z5283 u102 102),Z1152,Z1152⟩,⟨Z2107,(R Z6314 u80 80),Z2107,Z2107⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7405 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z522,(R Z4568 u100 100),Z522,Z522⟩,⟨Z1360,(R (R Z5543 u100 100) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R (R Z6468 u44 44) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,(R Z7509 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z747,(R (R Z5061 u14 14) u78 78),Z747,Z747⟩,⟨(R u29 Z1471 29),(R Z5984 u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2527 49),(R (R Z6649 u44 44) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3708,(R (R Z7687 u64 64) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4132 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1006,Z1006⟩,⟨Z1729,Z6196,Z1729,Z1729⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z7035 u64 64),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4314,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1197 u88 88),Z5345,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,Z6350,Z2174,Z2174⟩,⟨Z3208,(R (R Z7429 u80 80) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z555,(R (R (R Z4916 u14 14) u78 78) u112 112),Z555,Z555⟩,⟨Z1395,(R Z5619 u102 102),Z1395,Z1395⟩,⟨(R u45 Z2334 45),(R Z6508 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3540,Z7558,Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),(R Z6026 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2575,Z6682,Z2575,Z2575⟩,⟨Z3761,(R Z7740 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4152 u14 14) u78 78) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z5211,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1791,Z6240,Z1791,Z1791⟩,⟨Z2978,(R Z7138 u44 44),Z2978,Z2978⟩⟩,⟨⟨Z406,Z4372,Z406,Z406⟩,⟨Z1278,(R Z5433 u100 100),Z1278,Z1278⟩,⟨(R Z2210 u44 44),Z6388,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3328,(R (R Z7454 u44 44) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z573,Z4954,Z573,Z573⟩,⟨(R u60 Z1420 60),(R Z5678 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2421 109),Z6546,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3591,(R Z7598 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z924,(R (R Z5102 u14 14) u78 78),Z924,Z924⟩,⟨(R u93 Z1533 93),Z6060,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2613 113),(R Z6789 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3813,Z7785,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,Z7849,(R u65 Z19 65)⟩,⟨Z970,(R (R (R Z5128 u14 14) u78 78) u100 100),Z970,Z970⟩,⟨Z1611,(R Z6112 u80 80),Z1611,Z1611⟩,⟨Z2753,(R Z6823 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z166 u8 8),Z4190,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨(R Z1948 u40 40),Z6288,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7332 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z501,Z4472,Z501,Z501⟩,⟨Z1344,(R Z5512 u102 102),Z1344,Z1344⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6436,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3422,(R Z7489 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R Z614 u80 80),Z5006,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1447,Z5956,Z1447,Z1447⟩,⟨(R u113 Z2514 113),Z6594,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,(R (R Z7653 u44 44) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4072,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z994,(R (R (R Z5150 u14 14) u78 78) u100 100),Z994,Z994⟩,⟨Z1659,Z6154,Z1659,Z1659⟩,⟨(R Z2810 u56 56),Z6872,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z257,Z4256,Z257,Z257⟩,⟨Z1160,Z5296,Z1160,Z1160⟩,⟨(R u109 Z2121 109),(R Z6326 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7409 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z539,Z4668,Z539,Z539⟩,⟨Z1370,(R Z5557 u102 102),Z1370,Z1370⟩,⟨(R u109 Z2318 109),(R Z6476 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3495,Z7516,Z3495,Z3495⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5992,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2531 49),Z6658,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3719,Z7695,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4136 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1010,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1010,Z1010⟩,⟨Z1736,(R Z6208 u44 44),Z1736,Z1736⟩,⟨(R u49 Z2895 49),(R Z7077 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z329 72),Z4320,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1202,Z5357,Z1202,Z1202⟩,⟨Z2182,Z6358,Z2182,Z2182⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7433 u64 64) u80 80) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z559,Z4925,Z559,Z559⟩,⟨Z1408,(R Z5653 u100 100),Z1408,Z1408⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),Z6516,(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,⟨Z3550,(R Z7565 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5086 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z6036,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2579 49),Z6690,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3765,(R Z7752 u44 44),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z5222,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6248 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2991,(R Z7198 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),(R Z4384 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R Z5438 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,(R Z6400 u64 64),Z2219,Z2219⟩,⟨Z3351,(R (R Z7470 u44 44) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z582,Z4968,Z582,Z582⟩,⟨Z1424,(R Z5693 u112 112),Z1424,Z1424⟩,⟨(R (R Z2458 u44 44) u64 64),Z6554,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3613,(R (R Z7617 u44 44) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z929,(R (R (R Z5106 u14 14) u78 78) u102 102),Z929,Z929⟩,⟨(R u29 Z1555 29),(R Z6074 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2617 113),(R Z6794 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3821,(R Z7795 u64 64),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R (R Z5132 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1629 u64 64),(R Z6122 u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u120 Z2762 120),Z6833,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z175,Z4200,Z175,Z175⟩,⟨Z1140,Z5252,Z1140,Z1140⟩,⟨Z1994,(R Z6298 u80 80),Z1994,Z1994⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7355 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4494 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,(R Z5523 u102 102),Z1351,Z1351⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6448 u64 64),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3460,Z7496,Z3460,Z3460⟩⟩,⟨⟨Z618,(R Z5027 u102 102),Z618,Z618⟩,⟨Z1456,Z5968,Z1456,Z1456⟩,⟨(R u113 Z2518 113),(R Z6630 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,(R Z7676 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4088 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R (R (R (R Z5157 u14 14) u78 78) u102 102) u103 103),Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6170,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2867 120),(R Z6935 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4264,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1169,Z5316,Z1169,Z1169⟩,⟨Z2144,(R Z6334 u80 80),Z2144,Z2144⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7417 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z544,(R (R Z4907 u14 14) u78 78),Z544,Z544⟩,⟨Z1383,Z5587,Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R Z6484 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3501,(R Z7524 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z783,(R (R Z5071 u14 14) u78 78),Z783,Z783⟩,⟨(R u93 Z1487 93),Z6006,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2551 113),Z6666,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3737,(R Z7716 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4140 u14 14) u78 78),Z87,Z87⟩,⟨Z1023,Z5195,Z1023,Z1023⟩,⟨(R (R Z1761 u100 100) u102 102),Z6218,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2942,(R Z7088 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z340,(R Z4332 u100 100),Z340,Z340⟩,⟨(R Z1222 u8 8),(R Z5376 u100 100),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2186,Z6368,Z2186,Z2186⟩,⟨(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z7439 u80 80),(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩,⟨⟨Z563,Z4930,Z563,Z563⟩,⟨Z1412,(R Z5658 u112 112),Z1412,Z1412⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6525,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3566,(R Z7576 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z905,(R (R Z5091 u14 14) u78 78),Z905,Z905⟩,⟨(R u29 Z1504 29),(R Z6044 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2589 49),(R Z6700 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3774,(R Z7758 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4164 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R Z5227 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z6258,Z1822,Z1822⟩,⟨(R Z2996 u124 124),Z7243,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z455,Z4414,Z455,Z455⟩,⟨Z1307,Z5448,Z1307,Z1307⟩,⟨Z2224,Z6408,Z2224,Z2224⟩,⟨Z3359,(R Z7477 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z593,Z4980,Z593,Z593⟩,⟨(R u60 Z1428 60),(R Z5726 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2490 49),(R Z6566 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3618,(R Z7629 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z933,(R (R (R Z5110 u14 14) u78 78) u112 112),Z933,Z933⟩,⟨(R u29 Z1565 29),Z6082,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2648 60),Z6801,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3854,(R Z7820 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R (R (R Z5139 u14 14) u78 78) u102 102),Z985,Z985⟩,⟨Z1639,Z6132,Z1639,Z1639⟩,⟨(R u120 Z2773 120),(R Z6847 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u72 Z184 72),Z4212,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1145 u88 88),(R Z5260 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,(R Z6306 u80 80),Z2003,Z2003⟩,⟨(R u60 Z3061 60),(R Z7398 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z513,(R Z4524 u103 103),Z513,Z513⟩,⟨Z1356,(R Z5532 u100 100),Z1356,Z1356⟩,⟨(R u45 Z2299 45),(R Z6456 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3465,(R Z7501 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5057 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1464 u124 124),Z5976,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2523 49),(R Z6638 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3699,(R Z7683 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4126 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,(R (R (R Z5163 u14 14) u78 78) u102 102),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6186 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6994 u44 44),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z315,(R Z4276 u100 100),Z315,Z315⟩,⟨Z1192,(R Z5330 u100 100),Z1192,Z1192⟩,⟨(R Z2160 u44 44),(R Z6344 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3183 u61 61),(R (R Z7422 u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z548,(R (R (R Z4911 u14 14) u78 78) u100 100),Z548,Z548⟩,⟨Z1388,(R Z5603 u112 112),Z1388,Z1388⟩,⟨Z2329,Z6494,Z2329,Z2329⟩,⟨Z3512,(R (R Z7551 u44 44) u64 64),Z3512,Z3512⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z5076 u14 14) u78 78),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u93 Z1491 93),Z6014,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2555 113),Z6676,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3756,Z7730,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4145 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z5201,Z1030,Z1030⟩,⟨Z1771,(R Z6232 u64 64),Z1771,Z1771⟩,⟨(R u60 Z2960 60),(R Z7113 u88 88),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4340 u103 103),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5420,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2203,Z6380,Z2203,Z2203⟩,⟨Z3320,(R (R Z7446 u44 44) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z567,Z4939,Z567,Z567⟩,⟨Z1416,(R (R Z5667 u100 100) u112 112),Z1416,Z1416⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3577,Z7583,Z3577,Z3577⟩⟩,⟨⟨Z920,(R (R Z5095 u14 14) u78 78),Z920,Z920⟩,⟨(R u93 Z1527 93),Z6052,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2603 113),(R Z6780 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3799,(R Z7777 u44 44),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5235,Z1095,Z1095⟩,⟨(R (R Z1840 u40 40) u44 44),Z6270,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7285,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z475,Z4428,Z475,Z475⟩,⟨Z1323,(R (R Z5473 u102 102) u103 103),Z1323,Z1323⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z3376,(R Z7481 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z600,(R Z4993 u102 102),Z600,Z600⟩,⟨(R u60 Z1432 60),(R (R (R Z5763 u100 100) u103 103) u112 112),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R Z7637 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z957,(R (R (R Z5117 u14 14) u78 78) u100 100),Z957,Z957⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6090,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6807,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z3861,(R (R Z7829 u44 44) u64 64),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,Z7844,(R u1 Z12 1)⟩,⟨Z967,(R (R (R Z5122 u14 14) u78 78) u112 112),Z967,Z967⟩,⟨(R u93 Z1591 93),Z6106,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2743,(R Z6818 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4182 u14 14) u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨Z1943,Z6280,Z1943,Z1943⟩,⟨(R u63 Z3018 63),(R Z7320 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z495,Z4462,Z495,Z495⟩,⟨Z1333,(R Z5486 u103 103),Z1333,Z1333⟩,⟨Z2240,Z6430,Z2240,Z2240⟩,⟨Z3388,(R Z7486 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z611,(R Z5002 u100 100),Z611,Z611⟩,⟨Z1442,(R Z5845 u112 112),Z1442,Z1442⟩,⟨(R u113 Z2511 113),Z6588,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,(R Z7643 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z991,(R (R Z5146 u14 14) u78 78),Z991,Z991⟩,⟨(R (R Z1656 u80 80) u88 88),Z6146,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u63 Z2801 63),(R (R Z6868 u44 44) u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4246,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,(R Z5286 u103 103),Z1154,Z1154⟩,⟨(R u109 Z2110 109),(R Z6316 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z7406 u80 80),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z528,(R Z4584 u100 100),Z528,Z528⟩,⟨Z1363,(R (R Z5546 u100 100) u112 112),Z1363,Z1363⟩,⟨(R u109 Z2314 109),(R Z6470 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,(R Z7510 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z748,(R (R Z5062 u14 14) u78 78),Z748,Z748⟩,⟨(R u29 Z1473 29),Z5986,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2528 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3715,Z7688,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4133 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1007,(R (R Z5172 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1730,Z6198,Z1730,Z1730⟩,⟨(R u120 (R u104 Z2883 104) 120),Z7039,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4315,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1198 u88 88),Z5350,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,Z6352,Z2176,Z2176⟩,⟨Z3209,(R (R Z7430 u80 80) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z556,(R (R Z4919 u14 14) u78 78),Z556,Z556⟩,⟨Z1396,(R (R Z5627 u103 103) u112 112),Z1396,Z1396⟩,⟨(R u45 Z2335 45),Z6510,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3545,Z7559,Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5081 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),(R Z6028 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2576 49),Z6684,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3762,(R Z7748 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4154 u14 14) u78 78) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),(R Z5213 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1811,Z6242,Z1811,Z1811⟩,⟨Z2979,(R Z7152 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),(R Z5434 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),Z6394,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,(R Z7459 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z576,Z4955,Z576,Z576⟩,⟨Z1421,(R Z5681 u103 103),Z1421,Z1421⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),Z6548,(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩,⟨Z3593,(R Z7612 u44 44),Z3593,Z3593⟩⟩,⟨⟨Z926,(R (R Z5103 u14 14) u78 78),Z926,Z926⟩,⟨(R u93 Z1535 93),Z6062,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2614 113),(R Z6791 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3816,(R Z7786 u64 64),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7851 u64 64),(R u65 Z20 65)⟩,⟨Z971,(R (R (R Z5129 u14 14) u78 78) u102 102),Z971,Z971⟩,⟨Z1623,Z6114,Z1623,Z1623⟩,⟨Z2754,(R (R Z6828 u64 64) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z167 u8 8),Z4194,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1117,(R Z5249 u102 102),Z1117,Z1117⟩,⟨Z1989,(R Z6292 u64 64),Z1989,Z1989⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7341 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z505,(R Z4476 u100 100),Z505,Z505⟩,⟨Z1347,(R Z5516 u112 112),Z1347,Z1347⟩,⟨(R (R Z2290 u100 100) u112 112),Z6440,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3424,Z7490,Z3424,Z3424⟩⟩,⟨⟨Z615,(R Z5007 u112 112),Z615,Z615⟩,⟨Z1450,Z5958,Z1450,Z1450⟩,⟨(R u113 Z2515 113),Z6596,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3656,(R Z7654 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R (R (R Z5151 u14 14) u78 78) u100 100),Z995,Z995⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2817 120),(R Z6873 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4258,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1161,Z5301,Z1161,Z1161⟩,⟨(R u109 Z2122 109),(R Z6328 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7410 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z541,(R (R Z4904 u14 14) u78 78),Z541,Z541⟩,⟨Z1378,(R Z5559 u103 103),Z1378,Z1378⟩,⟨(R u109 Z2320 109),(R Z6478 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3496,Z7517,Z3496,Z3496⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5066 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),Z5994,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2532 49),Z6660,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,(R Z7698 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4137 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1017,(R (R Z5181 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1737,Z6210,Z1737,Z1737⟩,⟨(R u49 Z2907 49),(R Z7080 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z331 72),Z4322,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1203,(R Z5368 u112 112),Z1203,Z1203⟩,⟨Z2183,Z6362,Z2183,Z2183⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7434 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z560,Z4926,Z560,Z560⟩,⟨Z1409,(R Z5654 u102 102),Z1409,Z1409⟩,⟨Z2382,Z6518,Z2382,Z2382⟩,⟨Z3555,(R Z7567 u88 88),Z3555,Z3555⟩⟩,⟨⟨Z883,(R (R Z5088 u14 14) u78 78),Z883,Z883⟩,⟨Z1500,Z6038,Z1500,Z1500⟩,⟨(R u49 Z2586 49),Z6692,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3767,(R (R Z7753 u44 44) u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5223,Z1042,Z1042⟩,⟨(R Z1815 u100 100),Z6252,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2993 u124 124),(R Z7200 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4388 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),Z5443,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2220,(R Z6402 u88 88),Z2220,Z2220⟩,⟨Z3352,(R (R Z7472 u44 44) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z588 u44 44),(R Z4970 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1425,Z5696,Z1425,Z1425⟩,⟨(R (R Z2459 u40 40) u64 64),Z6556,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3614,Z7621,Z3614,Z3614⟩⟩,⟨⟨Z930,(R (R (R Z5107 u14 14) u78 78) u103 103),Z930,Z930⟩,⟨(R u29 Z1556 29),(R Z6076 u44 44),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3823,(R Z7796 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R (R (R Z5133 u14 14) u78 78) u112 112),Z982,Z982⟩,⟨(R Z1630 u64 64),(R Z6124 u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u120 Z2764 120),Z6834,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u72 Z178 72),Z4202,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1142 u88 88),(R Z5253 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,(R Z6300 u80 80),Z1996,Z1996⟩,⟨(R Z3051 u127 127),(R Z7377 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z509,Z4506,Z509,Z509⟩,⟨Z1353,(R Z5524 u103 103),Z1353,Z1353⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z6450 u88 88),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3462,Z7498,Z3462,Z3462⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5030 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1461 u124 124),(R Z5970 u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2519 113),(R Z6632 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3680,(R (R Z7677 u64 64) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4122 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R (R (R Z5158 u14 14) u78 78) u102 102),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6172,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2868 120),(R Z6941 u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4266,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1170,(R Z5317 u100 100),Z1170,Z1170⟩,⟨Z2146,(R Z6336 u80 80),Z2146,Z2146⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7418 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4908 u14 14) u78 78),Z545,Z545⟩,⟨Z1384,(R Z5589 u102 102),Z1384,Z1384⟩,⟨(R u109 Z2325 109),(R Z6486 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3503,(R Z7532 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z784,(R (R Z5073 u14 14) u78 78),Z784,Z784⟩,⟨(R u93 Z1488 93),Z6008,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2552 113),Z6668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3738,Z7724,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4142 u14 14) u78 78),Z88,Z88⟩,⟨Z1024,Z5196,Z1024,Z1024⟩,⟨(R Z1762 u100 100),Z6220,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2946,Z7092,Z2946,Z2946⟩⟩,⟨⟨Z343,(R Z4333 u102 102),Z343,Z343⟩,⟨(R Z1223 u56 56),(R (R Z5377 u100 100) u112 112),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2187,(R Z6374 u44 44),Z2187,Z2187⟩,⟨Z3317,(R Z7440 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z564,Z4931,Z564,Z564⟩,⟨Z1413,Z5661,Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z6528,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3570,(R (R Z7577 u64 64) u88 88),Z3570,Z3570⟩⟩,⟨⟨Z906,(R (R (R Z5092 u14 14) u78 78) u100 100),Z906,Z906⟩,⟨(R u29 Z1505 29),Z6046,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2590 49),Z6704,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3793,Z7761,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4166 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z5228,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z6260,Z1828,Z1828⟩,⟨(R Z2998 u124 124),Z7246,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨Z1309,(R Z5449 u112 112),Z1309,Z1309⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,⟨Z3372,(R (R Z7478 u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z594,(R Z4982 u102 102),Z594,Z594⟩,⟨(R u60 Z1429 60),(R Z5733 u112 112),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 Z2492 49),(R Z6568 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3619,Z7630,Z3619,Z3619⟩⟩,⟨⟨Z934,(R (R Z5113 u14 14) u78 78),Z934,Z934⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6084,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2651 u56 56),Z6803,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3858,(R (R Z7822 u44 44) u64 64),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4050 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R (R (R Z5140 u14 14) u78 78) u103 103),Z986,Z986⟩,⟨Z1645,Z6134,Z1645,Z1645⟩,⟨(R u120 Z2775 120),(R Z6849 u44 44),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4216 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1146,Z5266,Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R Z6308 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3067 60),(R (R Z7399 u80 80) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z517,Z4532,Z517,Z517⟩,⟨Z1357,(R Z5533 u102 102),Z1357,Z1357⟩,⟨(R u45 Z2301 45),(R Z6458 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3467,(R Z7503 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z724,(R (R Z5058 u14 14) u78 78),Z724,Z724⟩,⟨(R Z1465 u124 124),Z5978,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2524 49),(R Z6640 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3703,(R (R Z7684 u64 64) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4128 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1003,Z1003⟩,⟨Z1712,(R Z6188 u88 88),Z1712,Z1712⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z7002 u44 44),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z318,(R Z4280 u102 102),Z318,Z318⟩,⟨Z1193,(R Z5335 u112 112),Z1193,Z1193⟩,⟨(R Z2162 u44 44),(R (R Z6345 u64 64) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3196,(R (R Z7423 u80 80) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z550,(R (R (R Z4912 u14 14) u78 78) u102 102),Z550,Z550⟩,⟨Z1389,(R (R Z5612 u100 100) u112 112),Z1389,Z1389⟩,⟨(R u45 Z2330 45),Z6496,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3527,Z7554,Z3527,Z3527⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z5077 u14 14) u78 78),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u93 Z1492 93),Z6016,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2556 113),Z6678,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3758,(R Z7732 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4146 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z5202,Z1031,Z1031⟩,⟨Z1772,(R Z6233 u80 80),Z1772,Z1772⟩,⟨(R u60 Z2961 60),(R (R Z7117 u64 64) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4350 u112 112),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5422 u102 102),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2204,Z6382,Z2204,Z2204⟩,⟨Z3323,(R Z7449 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z568,Z4941,Z568,Z568⟩,⟨(R u60 Z1417 60),(R Z5670 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6536,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3579,Z7585,Z3579,Z3579⟩⟩,⟨⟨Z921,(R (R Z5096 u14 14) u78 78),Z921,Z921⟩,⟨(R u93 Z1528 93),(R Z6054 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2604 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3800,(R Z7778 u44 44),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z5237 u100 100),Z1096,Z1096⟩,⟨(R u45 Z1873 45),Z6272,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7305 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z479,(R Z4432 u100 100),Z479,Z479⟩,⟨Z1327,(R Z5475 u102 102),Z1327,Z1327⟩,⟨Z2236,(R Z6422 u44 44),Z2236,Z2236⟩,⟨Z3378,(R (R Z7482 u64 64) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z601,(R Z4994 u103 103),Z601,Z601⟩,⟨(R u60 Z1433 60),(R (R Z5766 u100 100) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R Z7638 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z958,(R (R (R Z5118 u14 14) u78 78) u102 102),Z958,Z958⟩,⟨(R u93 Z1580 93),Z6092,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2682 49),(R Z6811 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3864,(R Z7830 u44 44),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32984 ok32984)
